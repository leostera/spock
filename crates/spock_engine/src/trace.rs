//! Trace validation (RFD0008): whether some behavior of the model matches a trace of a
//! system's run, and when none does, the first event no behavior explains and why.
//!
//! The check keeps every state the run could be in after each event, without duplicates.
//! From each, it runs `next` in machine code. A successor joins the states after the next
//! event if it matches the event, and the states before the event if its action is one the
//! model's `hidden` lists, which the system doesn't log. The states kept are all those a
//! behavior that matches the events so far can be in, so an event that no state leads to is
//! one that no behavior explains.
//!
//! Matching compares words. The values a trace saw are interned in the check's store before
//! it starts, and two interned values are equal exactly when their words are, so a state
//! matches an event without being decoded.

use std::{
    collections::{BTreeSet, VecDeque},
    sync::Arc,
    time::Duration,
};

use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use spock_ir::{
    Action, ActionId, Event, FnId, Local, Program, Seen, Span, Trace, Ty, Type, TypeDefKind,
};

use crate::{
    Backend,
    clock::Instant,
    code::{Arg, Compiled, Fields, Site},
    compile::{compile, compile_with_extra},
    layout::Domain,
    order::cmp,
    properties,
    report::{State, Value, decode, decode_fields},
    rt::{Error, Heap},
    search::{failing, panic_message},
    store::{SESSION_FIRST_CHUNK, SESSION_LOG2, Store},
    threads::{self, NoStack},
    vm::Vm,
    word::Word,
};

/// How to check a trace. The actions the system doesn't log are the model's `hidden`: by default
/// any number of their steps may come between two events, or at most `max_hidden` when bounded.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Options {
    /// The most states the run may be in at an event. Past it the check stops with an error:
    /// the trace says too little to tell the states apart.
    pub max_states: usize,
    /// At most this many steps of the model's `hidden` actions between two consecutive events
    /// (`None` is unbounded).
    #[serde(default)]
    pub max_hidden: Option<usize>,
}

impl Default for Options {
    fn default() -> Options {
        Options { max_states: 1_000_000, max_hidden: None }
    }
}

/// A concrete enabled step from a trace session's current state(s).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnabledStep {
    pub action: ActionId,
    pub action_name: String,
    pub args: Vec<Value>,
    pub next_state: State,
}

/// Strategy used by [`Session::generate_traces`] to walk a compiled model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenerateStrategy {
    /// Prioritize unvisited actions, unvisited `(action, args)`, and unvisited states.
    Coverage,
    /// Uniform seeded random walks from initial states.
    Random,
    /// Bounded breadth-first search emitting shortest traces reaching each distinct leaf action.
    Bfs,
}

/// Options controlling [`Session::generate_traces`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenerateOptions {
    pub strategy: GenerateStrategy,
    pub count: usize,
    pub steps: usize,
    pub seed: u64,
    pub max_states: usize,
}

impl Default for GenerateOptions {
    fn default() -> Self {
        Self {
            strategy: GenerateStrategy::Coverage,
            count: 5,
            steps: 25,
            seed: 1,
            max_states: 100_000,
        }
    }
}

/// One generated execution trace: an initial state followed by concrete valid action steps.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GeneratedTrace {
    pub states: Vec<State>,
}

/// Result of [`Session::generate_traces`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenerateReport {
    pub traces: Vec<GeneratedTrace>,
    pub covered_actions: Vec<String>,
    pub total_leaf_actions: usize,
    pub distinct_states: usize,
    pub elapsed: Duration,
}

/// Termination status of [`collect_witnesses`] (issues #37, #39).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WitnessStatus {
    /// Bounded search explored every reachable path/state without hitting any budget, and found
    /// at least one witness.
    Exhausted,
    /// Search stopped early because a budget (`limit`, `max_states`, or `max_depth`) was hit.
    Truncated,
    /// Search explored the entire reachable space without hitting any budget and found no state
    /// satisfying the goal.
    Unreachable,
}

/// Which budget caused [`WitnessStatus::Truncated`] (issues #37, #39).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TruncatedBy {
    Limit,
    MaxStates,
    MaxDepth,
}

/// Options for bounded reachability witness enumeration (`#37`) and finite goal projection
/// collection (`#39`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessOptions {
    /// Optional boolean `fn(self) -> bool` reachability predicate.
    /// - Without `project`: enumerates every distinct `(action, args)` input sequence reaching
    ///   a state where `goal` holds (not collapsing distinct histories with the same state).
    /// - With `project`: restricts projection collection to states where `goal` holds.
    pub goal: Option<String>,
    /// Optional `fn(self) -> T` projection function. Collects one shortest replayable behavior
    /// per distinct reachable value of `project`.
    pub project: Option<String>,
    /// Maximum action depth from an initial state.
    pub max_depth: usize,
    /// Maximum number of witnesses to collect.
    pub limit: usize,
    /// Maximum explored nodes (paths in goal-only mode, distinct states in projection mode).
    pub max_states: usize,
}

impl Default for WitnessOptions {
    fn default() -> Self {
        Self { goal: None, project: None, max_depth: 25, limit: 1024, max_states: 100_000 }
    }
}

/// One replayable `(action, args)` step in a collected witness, without predicted model state.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessInput {
    pub action: ActionId,
    pub action_name: String,
    pub args: Vec<Value>,
}

/// A single collected witness behavior (issues #37, #39).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessCase {
    /// Decoded value of `project(final_state)` when `project` was requested.
    pub projection: Option<Value>,
    /// Number of action steps in this behavior (`states.len() - 1`).
    pub depth: usize,
    /// Full replayable state sequence (`[init, step_1, ..., final]`).
    pub states: Vec<State>,
    /// Ordered visible `(action, args)` input program, free of model state.
    pub inputs: Vec<WitnessInput>,
}

/// Result of [`collect_witnesses`] (issues #37, #39).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessReport {
    pub status: WitnessStatus,
    pub truncated_by: Option<TruncatedBy>,
    pub goal: Option<String>,
    pub project: Option<String>,
    pub witnesses: Vec<WitnessCase>,
    pub explored_states: usize,
    pub explored_paths: usize,
    pub elapsed: Duration,
}

/// Three-valued enablement of an input across a [`Session`]'s current candidate frontier
/// (inspired by F0022): `All` means every candidate state allows the action, `Some` means at
/// least one candidate state allows it (partial observation), and `None` means no candidate
/// state allows it (strictly disabled).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Enablement {
    All,
    Some,
    None,
}

/// An enabled step from a [`Session`]'s frontier annotated with its [`Enablement`] across
/// all current candidate states.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClassifiedStep {
    pub action: ActionId,
    pub action_name: String,
    pub args: Vec<Value>,
    pub next_state: State,
    pub enablement: Enablement,
}

/// A concrete `(action, args)` input discovered in the compiled model's reachable transitions,
/// used to pick strictly-disabled (`Enablement::None`) refusal probes in `mode = drive`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InputSpec {
    pub action: ActionId,
    pub action_name: String,
    pub args: Vec<Value>,
}

/// Opaque checkpoint returned by [`Session::mark`] and restored by [`Session::rewind`].
#[derive(Debug, Clone)]
pub struct SessionMark {
    events: usize,
    matched: usize,
    nodes: usize,
    states: Vec<u32>,
    generated: u64,
    most: usize,
}

/// Whether the surviving candidate states after the last matched event satisfy the model's
/// `terminal` predicate (issue #50).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TerminalStatus {
    /// Every surviving final candidate state satisfies `terminal` (established completion).
    All { total: u32 },
    /// Some surviving final candidate states satisfy `terminal` and others do not (ambiguous).
    Some { terminal: u32, total: u32 },
    /// No surviving final candidate state satisfies `terminal` (prefix only).
    None { total: u32 },
}

/// What checking a trace found.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Report {
    /// How many of the trace's events, from the first, a behavior matches.
    pub matched: usize,
    /// The most states the run could have been in at one event, hidden steps included: how
    /// much the trace left open.
    pub most: usize,
    /// The successors generated.
    pub generated: u64,
    pub elapsed: Duration,
    pub outcome: Outcome,
    /// Terminal-state completion status across all surviving final candidate states when the
    /// trace matches and the model declares a `terminal` predicate (issue #50).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub terminal: Option<TerminalStatus>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Outcome {
    /// A behavior of the model matches every event: `behavior`, from its initial state to the
    /// state after the last event, hidden steps included.
    Matches { behavior: Vec<Matched> },
    /// A state a behavior matching the trace up to `at` can reach violates the invariant
    /// `name`. `behavior` ends in that state, whose `event` is `Some(at)` or, for a hidden
    /// step before `at`, `None`.
    InvariantViolated { name: String, at: usize, behavior: Vec<Matched> },
    /// An initial state or step along a behavior matching the trace up to `at` violates the
    /// step or initial property `name`. `behavior` ends in that state.
    PropertyViolated { name: String, at: usize, behavior: Vec<Matched> },
    /// No behavior matches the events up to `at`, an index into the trace's events, while
    /// `behavior` matches those before it. `misses` says why the event's step fails from a
    /// few of the states the run could be in before it.
    Diverges { at: usize, behavior: Vec<Matched>, misses: Vec<Miss> },
    /// The check couldn't finish: at the event `at`, if it got to one, after `behavior`.
    Error { message: String, span: Option<Span>, at: Option<usize>, behavior: Vec<Matched> },
}

/// A state of a behavior that matches a trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Matched {
    /// The event the state matches, an index into the trace's events. None after a hidden
    /// step.
    pub event: Option<usize>,
    /// The state, with the step to it. Its action is None for an initial state and for a
    /// stutter.
    pub state: State,
}

/// Why an event's step fails from one of the states the run could be in before it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Miss {
    /// The state: None for the first event, which has none before it.
    pub from: Option<State>,
    pub why: Why,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Why {
    /// The event's action isn't enabled in the state. For the first event: the model has no
    /// initial state.
    NotEnabled,
    /// The action is enabled only with other arguments: a few of those the spec takes.
    Arguments(Vec<Vec<Value>>),
    /// No step the event allows reaches a state that matches it. `step` is the closest, the
    /// one with the fewest differences, or the stutter when it is None. `differences` are
    /// where it differs from what the event saw. When multiple candidate outcomes were compared
    /// (`candidates > 1`), `allowed` lists the distinct legal values at the single differing path
    /// if every candidate differs only there and there are at most `ARGUMENTS` distinct values.
    Differs {
        step: Option<State>,
        differences: Vec<Difference>,
        candidates: usize,
        allowed: Vec<Value>,
    },
}

/// A place where a state differs from what an event saw of it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Difference {
    /// Where, from a field of the state.
    pub path: Vec<Select>,
    /// What the event saw there: None when it saw only parts of it.
    pub seen: Option<Value>,
    /// What the spec's state has there: None when its map or sequence has nothing there.
    pub spec: Option<Value>,
}

/// A step along a path into a value.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Select {
    /// A field of a struct, the state's too, or a component of a tuple, by index.
    Field(u32),
    Key(Value),
    /// A position in a sequence, from 0.
    Item(u32),
}

/// How many of the states before an event a divergence says why the event fails from.
const MISSES: usize = 3;
/// How many lists of arguments [`Why::Arguments`] gives (and distinct allowed values in
/// [`Why::Differs::allowed`]).
const ARGUMENTS: usize = 8;

/// When multiple candidates were evaluated and every candidate differs from the observation only
/// at the same single path, collects up to `ARGUMENTS` distinct legal values allowed there
/// (issue #44). Returns empty when there is only one candidate, when candidates differ on
/// different paths, or when there are more than `ARGUMENTS` distinct values.
fn collect_allowed<T>(evaluated: &[(T, Vec<Difference>)], best: &[Difference]) -> Vec<Value> {
    if evaluated.len() <= 1 {
        return Vec::new();
    }
    let [Difference { path, seen: Some(_), spec: Some(_) }] = best else {
        return Vec::new();
    };
    let mut allowed = Vec::new();
    for (_, diffs) in evaluated {
        let [Difference { path: p, spec: Some(spec), .. }] = diffs.as_slice() else {
            return Vec::new();
        };
        if p != path {
            return Vec::new();
        }
        if !allowed.contains(spec) {
            if allowed.len() == ARGUMENTS {
                return Vec::new();
            }
            allowed.push(spec.clone());
        }
    }
    if allowed.len() <= 1 {
        return Vec::new();
    }
    allowed
}
/// How many steps a miss compares with the event, to find the closest.
const CANDIDATES: usize = 10_000;
/// The parent of an initial state.
const ROOT: u32 = u32::MAX;
/// Why an action can't be one of a trace's steps.
const NAMES_NO_STEP: &str = "names no step of next: spock names a step by the innermost \
                             action it calls on `self` in tail position";

/// Returns the sorted, deduplicated names of every action that can name a step of
/// `program.model.next` — matching the exact tail-call step sites (`compiled.code.sites`)
/// that `spock trace` uses to label transitions and validate `hidden` / trace labels.
pub fn step_actions(program: &Program) -> Vec<String> {
    step_action_ids(program)
        .into_iter()
        .map(|id| program.actions[id.index()].name.clone())
        .collect()
}

fn step_action_ids(program: &Program) -> Vec<ActionId> {
    use spock_ir::{Expr, ExprKind, LocalId, Step};

    #[allow(clippy::too_many_arguments)]
    fn walk(
        program: &Program,
        step: &Step,
        namer: ActionId,
        cur_names: bool,
        self_locals: &[LocalId],
        visiting: &mut Vec<(ActionId, ActionId, bool)>,
        out: &mut Vec<ActionId>,
    ) {
        // The steps still to walk, each with the locals that hold `self` there, on a stack: a
        // step's lets, `require`s and `else if`s nest each in the last, as deep as a spec writes
        // them. The walk recurses only into the actions a step calls, which don't recurse.
        let mut todo = vec![(step, self_locals.to_vec())];
        while let Some((step, mut self_locals)) = todo.pop() {
            match step {
                Step::Yield(_) | Step::Random { .. } => {
                    if !out.contains(&namer) {
                        out.push(namer);
                    }
                }
                Step::Stop => {}
                Step::Let { local, value, then } => {
                    if matches!(value.kind, ExprKind::Local(l) if self_locals.contains(&l)) {
                        self_locals.push(*local);
                    } else {
                        self_locals.retain(|l| l != local);
                    }
                    todo.push((then, self_locals));
                }
                Step::OneOf { local, then, .. } => {
                    self_locals.retain(|l| l != local);
                    todo.push((then, self_locals));
                }
                Step::Any(branches) => {
                    todo.extend(branches.iter().map(|b| (b, self_locals.clone())));
                }
                Step::If { then, otherwise, .. } => {
                    todo.push((otherwise, self_locals.clone()));
                    todo.push((then, self_locals));
                }
                Step::Match { arms, .. } => {
                    todo.extend(arms.iter().map(|(_, body)| (body, self_locals.clone())));
                }
                Step::Bind { local, action, args, then } => {
                    let tail = matches!(
                        then.as_ref(),
                        Step::Yield(Expr { kind: ExprKind::Local(l), .. }) if *l == *local
                    );
                    if !tail {
                        self_locals.retain(|l| l != local);
                        todo.push((then, self_locals));
                        continue;
                    }
                    let callee = &program.actions[action.index()];
                    let has_self = callee.locals.first().is_some_and(|l| l.name == "self");
                    let on_self = if has_self {
                        args.first().is_some_and(
                            |e| matches!(e.kind, ExprKind::Local(l) if self_locals.contains(&l)),
                        )
                    } else {
                        true
                    };
                    let callee_names = on_self && cur_names;
                    let next_namer = if callee_names { *action } else { namer };
                    let key = (*action, next_namer, callee_names);
                    if !visiting.contains(&key) {
                        visiting.push(key);
                        let callee_self: Vec<LocalId> =
                            if has_self && on_self { vec![LocalId(0)] } else { Vec::new() };
                        walk(
                            program,
                            &callee.body,
                            next_namer,
                            callee_names,
                            &callee_self,
                            visiting,
                            out,
                        );
                        visiting.pop();
                    }
                }
            }
        }
    }

    let next_id = program.model.next;
    let next_action = &program.actions[next_id.index()];
    let init_self: Vec<LocalId> = if next_action.locals.first().is_some_and(|l| l.name == "self") {
        vec![LocalId(0)]
    } else {
        Vec::new()
    };
    let mut ids = Vec::new();
    let mut visiting = vec![(next_id, next_id, true)];
    walk(program, &next_action.body, next_id, true, &init_self, &mut visiting, &mut ids);
    ids.sort_unstable_by_key(|id| id.0);
    ids.dedup();
    ids
}

/// Checks `trace` against `program`'s model: whether some behavior of the model matches it.
pub(crate) fn validate(
    program: &Program,
    trace: &Trace,
    options: &Options,
    backend: Backend,
) -> Report {
    let started = Instant::now();
    // As the search does: deep recursion in a spec needs a big stack, and a panic is a bug
    // in the engine, reported as an error.
    let joined = crate::threads::on_big_stack(|| run(program, trace, options, started, backend));
    joined.unwrap_or_else(|panic| {
        let message = panic_message(&*panic);
        failure(started, Outcome::Error { message, span: None, at: None, behavior: Vec::new() })
    })
}

fn failure(started: Instant, outcome: Outcome) -> Report {
    Report {
        matched: 0,
        most: 0,
        generated: 0,
        elapsed: started.elapsed(),
        outcome,
        terminal: None,
    }
}

fn run(
    program: &Program,
    trace: &Trace,
    options: &Options,
    started: Instant,
    backend: Backend,
) -> Report {
    let error = |message: String, at: Option<usize>| {
        failure(started, Outcome::Error { message, span: None, at, behavior: Vec::new() })
    };
    if trace.events.is_empty() {
        return error("the trace has no events".into(), None);
    }
    // `validate` runs this on a big stack already.
    let (model, progress) = &mut match Session::open_here(program, options, backend) {
        Ok(opened) => opened,
        Err(outcome) => return failure(started, outcome),
    };
    // One heap and one pair of machines for the whole trace.
    let mut machines = Machines::new(model);
    // Every event is read before any is matched: an event the check can't read is reported
    // whatever comes before it.
    for (i, event) in trace.events.iter().enumerate() {
        if let Err(message) = progress.read(model, &mut machines.heap, event) {
            return error(message, Some(i));
        }
    }
    for _ in 0..trace.events.len() {
        if let Err(outcome) = progress.advance(model, &mut machines) {
            return progress.report(started, outcome, None);
        }
    }
    let terminal = match progress.terminal_status(model, &mut machines) {
        Ok(status) => status,
        Err((error, at_node)) => {
            let behavior = progress.behavior_to(model, at_node);
            let outcome = Outcome::Error {
                message: error.message,
                span: error.span,
                at: Some(progress.matched.saturating_sub(1)),
                behavior,
            };
            return progress.report(started, outcome, None);
        }
    };
    let outcome = Outcome::Matches { behavior: progress.behavior(model) };
    progress.report(started, outcome, terminal)
}

/// Enumerates bounded reachability witnesses (`--goal`, issue #37) or collects one shortest
/// replayable behavior per reachable value of a finite projection (`--project`, issue #39).
pub fn collect_witnesses(
    program: &Program,
    opts: &WitnessOptions,
) -> Result<WitnessReport, Outcome> {
    collect_witnesses_on(program, opts, Backend::default())
}

/// Like [`collect_witnesses`], running on the given [`Backend`].
pub fn collect_witnesses_on(
    program: &Program,
    opts: &WitnessOptions,
    backend: Backend,
) -> Result<WitnessReport, Outcome> {
    let started = Instant::now();
    threads::on_session_stack(|| collect_witnesses_here(program, opts, started, backend))
        .unwrap_or_else(|no| Err(no_stack(no, None)))
}

fn resolve_state_fn(
    program: &Program,
    query: &str,
    flag: &str,
    require_bool: bool,
) -> Result<(FnId, Ty), Outcome> {
    let error = |message: String, span: Option<Span>| Outcome::Error {
        message,
        span,
        at: None,
        behavior: Vec::new(),
    };
    let state_name = &program.types[program.state.index()].name;
    let qualified = format!("{state_name}::{query}");
    let found =
        program.fns.iter().enumerate().find(|(_, f)| f.name == query || f.name == qualified);
    let Some((idx, f)) = found else {
        let candidates: Vec<&str> = program
            .fns
            .iter()
            .filter(|f| {
                f.params == 1
                    && f.locals
                        .first()
                        .is_some_and(|l| *program.ty(l.ty) == Type::Def(program.state))
                    && (!require_bool || *program.ty(f.ret) == Type::Bool)
            })
            .map(|f| f.name.strip_prefix(&format!("{state_name}::")).unwrap_or(f.name.as_str()))
            .take(8)
            .collect();
        let hint = if candidates.is_empty() {
            String::new()
        } else {
            format!(" (available: {})", candidates.join(", "))
        };
        return Err(error(format!("{flag} `{query}` not found in model{hint}"), None));
    };
    if f.params != 1
        || !f.locals.first().is_some_and(|l| *program.ty(l.ty) == Type::Def(program.state))
    {
        return Err(error(
            format!(
                "{flag} `{query}` must take only `self: {state_name}` (got {} parameters)",
                f.params
            ),
            Some(f.span),
        ));
    }
    if require_bool && *program.ty(f.ret) != Type::Bool {
        return Err(error(format!("{flag} `{query}` must return `bool`"), Some(f.span)));
    }
    Ok((FnId(idx as u32), f.ret))
}

fn collect_witnesses_here(
    program: &Program,
    opts: &WitnessOptions,
    started: Instant,
    backend: Backend,
) -> Result<WitnessReport, Outcome> {
    let error = |message: String, span: Option<Span>| Outcome::Error {
        message,
        span,
        at: None,
        behavior: Vec::new(),
    };
    if opts.goal.is_none() && opts.project.is_none() {
        return Err(error("witness collection requires --goal and/or --project".into(), None));
    }
    if program.probability_model().map_err(|message| error(message, Some(program.model.span)))? {
        return Err(error(
            "witness collection does not support random models; run `spock check` instead".into(),
            Some(program.model.span),
        ));
    }
    let lowered = properties::lower(program).map_err(|err| error(err.message, err.span))?;
    let (program, initial) = (lowered.program.into_owned(), lowered.initial);

    let goal_spec = opts
        .goal
        .as_deref()
        .map(|name| resolve_state_fn(&program, name, "--goal", true))
        .transpose()?;
    let proj_spec = opts
        .project
        .as_deref()
        .map(|name| resolve_state_fn(&program, name, "--project", false))
        .transpose()?;

    let mut extra_fns = Vec::new();
    let goal_extra_idx = goal_spec.map(|(fid, _)| {
        let i = extra_fns.len();
        extra_fns.push(fid);
        i
    });
    let proj_extra_idx = proj_spec.map(|(fid, _)| {
        let i = extra_fns.len();
        extra_fns.push(fid);
        i
    });

    let store = Store::try_new_with_chunk(SESSION_LOG2, 1, SESSION_FIRST_CHUNK)
        .map_err(|no| error(no.to_string(), None))?;
    let mut heap = Heap::new(store.writer(0));
    let compiled = match compile_with_extra(&program, &initial, &extra_fns, &mut heap, backend) {
        Ok(compiled) => compiled,
        Err(err) => return Err(error(err.message, err.span)),
    };
    let mut steps = vec![false; program.actions.len()];
    for site in &compiled.code.sites {
        steps[site.action as usize] = true;
    }
    let mut hidden = vec![false; program.actions.len()];
    for action in &program.model.hidden {
        if !steps[action.index()] {
            let name = &program.actions[action.index()].name;
            let message = format!("hidden lists {name}, which {NAMES_NO_STEP}");
            return Err(error(message, Some(program.model.span)));
        }
        hidden[action.index()] = true;
    }
    let mut vm = Vm::new(&compiled.code, compiled.vars);
    for assumption in &compiled.assumptions {
        match vm.holds(&mut heap, &assumption.entry, &[], None) {
            Ok(true) => {}
            Ok(false) => {
                let message = format!("the assumption {} doesn't hold", assumption.name);
                return Err(error(message, None));
            }
            Err(err) => {
                let message = format!("evaluating {}: {}", assumption.name, err.message);
                return Err(error(message, err.span));
            }
        }
    }
    drop(vm);
    drop(heap);

    let any_hidden = hidden.iter().any(|&h| h);
    let model = Model {
        program,
        store,
        compiled,
        steps,
        hidden,
        any_hidden,
        max_states: opts.max_states.max(1),
        max_hidden: None,
    };
    let mut machines = Machines::new(&model);

    struct Node {
        slots: Vec<Word>,
        parent: Option<usize>,
        /// `(site, action, args)` that led from `parent` to this node.
        step: Option<(u32, u32, Vec<Word>)>,
        depth: usize,
    }

    let build_witness =
        |arena: &[Node], leaf_idx: usize, projection: Option<Value>| -> WitnessCase {
            let mut chain = Vec::new();
            let mut cur = Some(leaf_idx);
            while let Some(id) = cur {
                chain.push(id);
                cur = arena[id].parent;
            }
            chain.reverse();
            let mut states = Vec::with_capacity(chain.len());
            let mut inputs = Vec::with_capacity(chain.len().saturating_sub(1));
            for &id in &chain {
                let node = &arena[id];
                let via = node.step.as_ref().map(|(site, _, args)| {
                    (*site, args.as_slice(), arena[node.parent.unwrap()].slots.as_slice())
                });
                let st = model.decode_state(&node.slots, via);
                if let Some((_, action_raw, _)) = &node.step
                    && !model.hidden[*action_raw as usize]
                {
                    let action_name = model
                        .program
                        .actions
                        .get(*action_raw as usize)
                        .map(|a| a.name.clone())
                        .unwrap_or_else(|| format!("action_{action_raw}"));
                    inputs.push(WitnessInput {
                        action: ActionId(*action_raw),
                        action_name,
                        args: st.args.clone(),
                    });
                }
                states.push(st);
            }
            let depth = states.len().saturating_sub(1);
            WitnessCase { projection, depth, states, inputs }
        };

    let build_input_key = |arena: &[Node], leaf_idx: usize| -> Vec<(u32, Vec<Word>)> {
        let mut key = Vec::new();
        let mut cur = Some(leaf_idx);
        while let Some(id) = cur {
            if let Some((_, action_raw, ref args)) = arena[id].step
                && !model.hidden[action_raw as usize]
            {
                key.push((action_raw, args.clone()));
            }
            cur = arena[id].parent;
        }
        key.reverse();
        key
    };

    let eval_goal = |machines: &mut Machines<'_>, slots: &[Word]| -> Result<bool, Outcome> {
        let Some(idx) = goal_extra_idx else {
            return Ok(true);
        };
        let pred = &model.compiled.extra[idx];
        machines
            .checks
            .holds(&mut machines.heap, &pred.entry, slots, None)
            .map_err(|e| error(format!("evaluating {}: {}", pred.name, e.message), e.span))
    };

    let eval_project = |machines: &mut Machines<'_>, slots: &[Word]| -> Result<Word, Outcome> {
        let idx = proj_extra_idx.expect("project index");
        let pred = &model.compiled.extra[idx];
        machines
            .checks
            .eval(&mut machines.heap, &pred.entry, slots)
            .map_err(|e| error(format!("evaluating {}: {}", pred.name, e.message), e.span))
    };

    let limit = opts.limit.max(1);
    let max_states = opts.max_states.max(1);
    // initial_slots already deduplicates. The extra state detects truncation;
    // it must not enter the explored-state count unless admitted to the arena.
    let inits = model.initial_slots(&mut machines, max_states.saturating_add(1))?;

    let mut arena: Vec<Node> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut witnesses: Vec<WitnessCase> = Vec::new();
    let mut truncated_by: Option<TruncatedBy> = None;
    let mut hit_max_depth = false;
    let mut distinct_states: FxHashSet<Box<[Word]>> = FxHashSet::default();

    if let Some((_, proj_ret_ty)) = proj_spec {
        // Projection mode (#39): state-deduplicated shortest-path BFS collecting one shortest
        // replayable behavior per distinct reachable value of `project(state)` (filtered by
        // `goal(state)` when `--goal` is also given).
        let mut seen_projections: FxHashSet<Word> = FxHashSet::default();

        for init in inits {
            if arena.len() >= max_states {
                truncated_by = Some(TruncatedBy::MaxStates);
                break;
            }
            distinct_states.insert(Box::from(init.as_slice()));
            let id = arena.len();
            arena.push(Node { slots: init, parent: None, step: None, depth: 0 });
            if eval_goal(&mut machines, &arena[id].slots)? {
                let pval = eval_project(&mut machines, &arena[id].slots)?;
                if !seen_projections.contains(&pval) {
                    if witnesses.len() >= limit {
                        truncated_by = Some(TruncatedBy::Limit);
                        break;
                    }
                    seen_projections.insert(pval);
                    let decoded = decode(&model.program, &model.store, pval, proj_ret_ty);
                    witnesses.push(build_witness(&arena, id, Some(decoded)));
                }
            }
            queue.push_back(id);
        }

        'bfs_proj: while truncated_by.is_none()
            && let Some(id) = queue.pop_front()
        {
            let depth = arena[id].depth;
            let cur = arena[id].slots.clone();
            let succs = model.next_succs(&mut machines, &cur, usize::MAX, true)?;
            for s in succs {
                if distinct_states.contains(s.slots.as_slice()) {
                    continue;
                }
                if depth >= opts.max_depth {
                    hit_max_depth = true;
                    continue;
                }
                if arena.len() >= max_states {
                    truncated_by = Some(TruncatedBy::MaxStates);
                    break 'bfs_proj;
                }
                distinct_states.insert(Box::from(s.slots.as_slice()));
                let child_id = arena.len();
                arena.push(Node {
                    slots: s.slots,
                    parent: Some(id),
                    step: Some((s.site, s.action, s.args)),
                    depth: depth + 1,
                });
                if eval_goal(&mut machines, &arena[child_id].slots)? {
                    let pval = eval_project(&mut machines, &arena[child_id].slots)?;
                    if !seen_projections.contains(&pval) {
                        if witnesses.len() >= limit {
                            truncated_by = Some(TruncatedBy::Limit);
                            break 'bfs_proj;
                        }
                        seen_projections.insert(pval);
                        let decoded = decode(&model.program, &model.store, pval, proj_ret_ty);
                        witnesses.push(build_witness(&arena, child_id, Some(decoded)));
                    }
                }
                queue.push_back(child_id);
            }
        }
    } else {
        // Goal witness enumeration mode (#37): path-sensitive BFS enumerating all distinct
        // ordered `(action, args)` input sequences reaching `goal(state)` within `max_depth`.
        let mut seen_programs: FxHashSet<Vec<(u32, Vec<Word>)>> = FxHashSet::default();

        for init in inits {
            if arena.len() >= max_states {
                truncated_by = Some(TruncatedBy::MaxStates);
                break;
            }
            distinct_states.insert(Box::from(init.as_slice()));
            let id = arena.len();
            arena.push(Node { slots: init, parent: None, step: None, depth: 0 });
            if eval_goal(&mut machines, &arena[id].slots)? {
                let key = build_input_key(&arena, id);
                if !seen_programs.contains(&key) {
                    if witnesses.len() >= limit {
                        truncated_by = Some(TruncatedBy::Limit);
                        break;
                    }
                    seen_programs.insert(key);
                    witnesses.push(build_witness(&arena, id, None));
                }
                // Stop expanding a path once it hits the goal (minimal prefix).
            } else {
                queue.push_back(id);
            }
        }

        'bfs_goal: while truncated_by.is_none()
            && let Some(id) = queue.pop_front()
        {
            let depth = arena[id].depth;
            let cur = arena[id].slots.clone();
            if depth >= opts.max_depth {
                // Probe whether any step exists beyond `max_depth` so Exhausted vs Truncated(MaxDepth) is exact.
                let probe = model.next_succs(&mut machines, &cur, 1, true)?;
                if !probe.is_empty() {
                    hit_max_depth = true;
                }
                continue;
            }
            let succs = model.next_succs(&mut machines, &cur, usize::MAX, true)?;
            let mut local_dedup: FxHashSet<(u32, Vec<Word>, Vec<Word>)> = FxHashSet::default();
            for s in succs {
                if !local_dedup.insert((s.action, s.args.clone(), s.slots.clone())) {
                    continue;
                }
                if arena.len() >= max_states {
                    truncated_by = Some(TruncatedBy::MaxStates);
                    break 'bfs_goal;
                }
                distinct_states.insert(Box::from(s.slots.as_slice()));
                let child_id = arena.len();
                arena.push(Node {
                    slots: s.slots,
                    parent: Some(id),
                    step: Some((s.site, s.action, s.args)),
                    depth: depth + 1,
                });
                if eval_goal(&mut machines, &arena[child_id].slots)? {
                    let key = build_input_key(&arena, child_id);
                    if !seen_programs.contains(&key) {
                        if witnesses.len() >= limit {
                            truncated_by = Some(TruncatedBy::Limit);
                            break 'bfs_goal;
                        }
                        seen_programs.insert(key);
                        witnesses.push(build_witness(&arena, child_id, None));
                    }
                } else {
                    queue.push_back(child_id);
                }
            }
        }
    }

    let (status, truncated_by) = if let Some(why) = truncated_by {
        (WitnessStatus::Truncated, Some(why))
    } else if hit_max_depth {
        (WitnessStatus::Truncated, Some(TruncatedBy::MaxDepth))
    } else if witnesses.is_empty() {
        (WitnessStatus::Unreachable, None)
    } else {
        (WitnessStatus::Exhausted, None)
    };

    Ok(WitnessReport {
        status,
        truncated_by,
        goal: opts.goal.clone(),
        project: opts.project.clone(),
        witnesses,
        explored_states: distinct_states.len(),
        explored_paths: arena.len(),
        elapsed: started.elapsed(),
    })
}

/// A trace checked as it grows (RFD0011). A system pushes each event as it happens, its first
/// the initial state, and the session says whether a behavior of the model still matches the
/// events so far. An event it refuses leaves it as it was, so the system can refuse the step
/// too. [`validate`] checks a whole trace on one.
///
/// Its calls run on a big stack, as [`validate`] runs on a thread with one: matching an event
/// recurses once per level of the spec (P1-AA, P1-AB). A session holds none between its
/// calls: one is kept for the next call of any session, and a call while another runs maps
/// one of its own (P3). A call that finds no stack and can't map one is an error, which
/// leaves the session as it was. In wasm the calls run on the caller's stack. A panic, a bug
/// in the engine, is resumed on the caller, where [`validate`] reports it as an error, and
/// leaves the session of no use.
pub struct Session {
    /// Kept alive across pushes so each event reuses its heap, `SmallL1` cache, and VMs instead
    /// of reallocating per push (issue #34).
    ///
    /// **Drop order invariant**: `machines` MUST be declared before `model` so it is always
    /// dropped while the heap-allocated `Model` is still alive. `Arc<Model>` is used rather than
    /// `Box<Model>` so moving `Session` never retags the pointed-to `Model` as `Unique`.
    machines: Machines<'static>,
    progress: Progress,
    model: Arc<Model>,
}

/// What a session checks events against: the model, compiled.
struct Model {
    /// The program, its properties lowered.
    program: Program,
    store: Store,
    compiled: Compiled,
    /// Whether each action names a step, by index.
    steps: Vec<bool>,
    /// Whether the system logs each action, by index: a hidden one it doesn't.
    hidden: Vec<bool>,
    any_hidden: bool,
    max_states: usize,
    max_hidden: Option<usize>,
}

/// How far a session has got.
struct Progress {
    /// The line of the trace each event read starts at, and the line it reads as. The first
    /// `matched` are matched.
    events: Vec<u32>,
    lines: Vec<Line>,
    /// Number of events already matched before this session was reopened from a saved frontier
    /// (0 for a fresh session, >0 after [`Session::open_from_frontier`], issue #28).
    base_matched: usize,
    matched: usize,
    nodes: Nodes,
    /// The states the run could be in after the events matched.
    states: Vec<u32>,
    generated: u64,
    most: usize,
}

/// What events are matched with: a heap on the model's store, and machines for the steps and
/// for the checks on the states they reach.
struct Machines<'m> {
    heap: Heap<'m>,
    vm: Vm<'m, 'm>,
    checks: Vm<'m, 'm>,
}

impl<'m> Machines<'m> {
    fn new(model: &'m Model) -> Machines<'m> {
        let (code, vars) = (&model.compiled.code, model.compiled.vars);
        Machines {
            heap: Heap::new(model.store.writer(0)),
            vm: Vm::new(code, vars),
            checks: Vm::new(code, vars),
        }
    }
}

impl Model {
    /// The check of `lines`, read from the events starting at `events`, from the states in
    /// `nodes`.
    fn check<'a, 's: 'a>(
        &'s self,
        events: &'a [u32],
        lines: &'a [Line],
        nodes: &'a mut Nodes,
        generated: u64,
        most: usize,
    ) -> Check<'a, 's> {
        let m = Matcher {
            program: &self.program,
            compiled: &self.compiled,
            store: &self.store,
            events,
            lines,
            hidden: &self.hidden,
            any_hidden: self.any_hidden,
            max_states: self.max_states,
            max_hidden: self.max_hidden,
        };
        Check { m, nodes, generated, most }
    }
}

impl Session {
    /// A session for `program`'s model, with no events yet, or why there can't be one: the
    /// model doesn't compile, its `hidden` lists an action that names no step, or an
    /// assumption doesn't hold.
    pub fn open(program: &Program, options: &Options) -> Result<Session, Outcome> {
        Session::open_on(program, options, Backend::default())
    }

    /// [`Session::open`], with the code run by `backend`.
    pub fn open_on(
        program: &Program,
        options: &Options,
        backend: Backend,
    ) -> Result<Session, Outcome> {
        let opened = threads::on_session_stack(|| Session::open_here(program, options, backend));
        let (model, progress) = opened.unwrap_or_else(|no| Err(no_stack(no, None)))?;
        let model = Arc::new(model);
        // SAFETY: `model` lives at a stable address behind `Arc<Model>` (no `Unique` retag on
        // move), is never mutated through `&mut Model`, and `machines` is declared before `model`
        // so Rust always drops `machines` before dropping the `Arc<Model>`.
        let model_ref: &'static Model = unsafe { &*Arc::as_ptr(&model) };
        let machines = Machines::new(model_ref);
        Ok(Session { machines, progress, model })
    }

    /// [`Session::open_on`]'s model and progress, on the caller's stack.
    fn open_here(
        program: &Program,
        options: &Options,
        backend: Backend,
    ) -> Result<(Model, Progress), Outcome> {
        let error = |message: String, span: Option<Span>| Outcome::Error {
            message,
            span,
            at: None,
            behavior: Vec::new(),
        };
        if program
            .probability_model()
            .map_err(|message| error(message, Some(program.model.span)))?
        {
            return Err(error(
                "trace checking does not support random models; run `spock check` instead".into(),
                Some(program.model.span),
            ));
        }
        // A system that keeps many sessions may have no memory left for a new one's store:
        // that is an error, as no stack is. Start small (2^14 slots, 32 KiB first chunk) and
        // grow on demand (issue #32).
        let store = Store::try_new_with_chunk(SESSION_LOG2, 1, SESSION_FIRST_CHUNK)
            .map_err(|no| error(no.to_string(), None))?;
        let lowered = properties::lower(program).map_err(|err| error(err.message, err.span))?;
        if !lowered.branch.formulas.is_empty() {
            return Err(error(
                "trace checking does not check branching properties; run `spock check` instead"
                    .into(),
                Some(program.model.span),
            ));
        }
        if lowered.past.plan.is_some() {
            return Err(error(
                "trace checking does not check past properties; run `spock check` instead".into(),
                Some(program.model.span),
            ));
        }
        if !lowered.temporal_ext.is_empty() {
            return Err(error(
                "trace checking does not check `guarantees`, `exists_var`, or `forall_var` properties; run `spock check` instead".into(),
                Some(program.model.span),
            ));
        }
        let (program, initial) = (lowered.program.into_owned(), lowered.initial);
        let mut heap = Heap::new(store.writer(0));
        let compiled = match compile(&program, &initial, &[], &mut heap, backend) {
            Ok(compiled) => compiled,
            Err(err) => return Err(error(err.message, err.span)),
        };
        // The actions that name a step: the innermost ones `next` reaches through calls on
        // `self` in tail position. An event, or `hidden`, naming another would match no step.
        let mut steps = vec![false; program.actions.len()];
        for site in &compiled.code.sites {
            steps[site.action as usize] = true;
        }
        let mut hidden = vec![false; program.actions.len()];
        for action in &program.model.hidden {
            if !steps[action.index()] {
                let name = &program.actions[action.index()].name;
                let message = format!("hidden lists {name}, which {NAMES_NO_STEP}");
                return Err(error(message, Some(program.model.span)));
            }
            hidden[action.index()] = true;
        }
        let mut vm = Vm::new(&compiled.code, compiled.vars);
        for assumption in &compiled.assumptions {
            // An assumption reads no state, so it runs in none.
            match vm.holds(&mut heap, &assumption.entry, &[], None) {
                Ok(true) => {}
                Ok(false) => {
                    let message = format!("the assumption {} doesn't hold", assumption.name);
                    return Err(error(message, None));
                }
                Err(err) => {
                    let message = format!("evaluating {}: {}", assumption.name, err.message);
                    return Err(error(message, err.span));
                }
            }
        }
        drop((vm, heap));
        let nodes =
            Nodes { vars: compiled.vars, slots: Vec::new(), args: Vec::new(), nodes: Vec::new() };
        let any_hidden = hidden.contains(&true);
        let max_states = options.max_states;
        let max_hidden = options.max_hidden;
        let progress = Progress {
            events: Vec::new(),
            lines: Vec::new(),
            base_matched: 0,
            matched: 0,
            nodes,
            states: Vec::new(),
            generated: 0,
            most: 0,
        };
        let model =
            Model { program, store, compiled, steps, hidden, any_hidden, max_states, max_hidden };
        Ok((model, progress))
    }

    /// Borrows the pinned model, warm machines, and progress for a single session operation.
    /// The returned `&'static Model` is only used inside private `Session` methods and never
    /// escapes `&mut self`.
    fn parts(&mut self) -> (&'static Model, &mut Machines<'static>, &mut Progress) {
        // SAFETY: `self.model` stays alive behind `Arc<Model>` for the entire lifetime of `self`,
        // is never mutably borrowed, and the returned reference never escapes `&mut self`.
        let model = unsafe { &*Arc::as_ptr(&self.model) };
        (model, &mut self.machines, &mut self.progress)
    }

    /// Takes `event`, the trace's next, if some behavior of the model matches the events so
    /// far and it: then the number of states the run could be in after it. Otherwise the
    /// report of why not, its `at` the event's index, and the session is as it was before.
    #[allow(clippy::result_large_err)]
    pub fn push(&mut self, event: &Event) -> Result<usize, Report> {
        self.push_observation(event, false)
    }

    /// Refine the current frontier with an observation of an unchanged state.
    /// Unlike an unnamed trace event, a driver's refusal cannot take a step of
    /// `next`. A failed observation leaves the session unchanged, as in [Self::push].
    #[allow(clippy::result_large_err)]
    pub fn push_stutter(&mut self, event: &Event) -> Result<usize, Report> {
        self.push_observation(event, true)
    }

    #[allow(clippy::result_large_err)]
    fn push_observation(&mut self, event: &Event, stutter_only: bool) -> Result<usize, Report> {
        let (model, machines, progress) = self.parts();
        let started = Instant::now();
        let pushed =
            threads::on_session_stack(|| progress.push(model, machines, event, stutter_only));
        pushed.unwrap_or_else(|no| {
            let outcome = no_stack(no, Some(progress.events.len()));
            Err(progress.report(started, outcome, None))
        })
    }

    /// How many events a behavior matches: every one pushed (including events matched before
    /// [`Session::open_from_frontier`]).
    pub fn matched(&self) -> usize {
        self.progress.base_matched + self.progress.matched
    }

    /// Returns the concrete candidate states currently in the session's frontier, so a Durable
    /// Object or stateless worker can persist the frontier across eviction and resume via
    /// [`Session::open_from_frontier`] (issue #28).
    pub fn frontier(&self) -> Vec<State> {
        self.progress
            .states
            .iter()
            .map(|&id| self.model.decode_state(self.progress.nodes.slots(id), None))
            .collect()
    }

    /// Reopens a compiled session directly from a previously saved `frontier` (obtained from
    /// [`Session::frontier`]) and `matched` event count, resuming incremental [`Session::push`]
    /// validation in O(|frontier|) time without replaying the prior history (issue #28).
    pub fn open_from_frontier(
        program: &Program,
        options: &Options,
        frontier: &[State],
        matched: usize,
    ) -> Result<Session, Outcome> {
        Self::open_from_frontier_on(program, options, frontier, matched, Backend::default())
    }

    /// Like [`Session::open_from_frontier`], running on the given [`Backend`].
    pub fn open_from_frontier_on(
        program: &Program,
        options: &Options,
        frontier: &[State],
        matched: usize,
        backend: Backend,
    ) -> Result<Session, Outcome> {
        let mut session = Self::open_on(program, options, backend)?;
        if frontier.is_empty() {
            return Ok(session);
        }
        let err_outcome = |message: String| Outcome::Error {
            message,
            span: None,
            at: None,
            behavior: Vec::new(),
        };
        let (model, machines, progress) = session.parts();
        let fields = model.program.state_fields();
        let layout = &model.compiled.code.layout;
        let vars = model.compiled.vars;
        let mut reader = Reader {
            program: &model.program,
            compiled: &model.compiled,
            heap: &mut machines.heap,
            steps: &model.steps,
        };
        let mut slots = vec![Word::ABSENT; vars];
        for (idx, state) in frontier.iter().enumerate() {
            if state.fields.len() != fields.len() {
                return Err(err_outcome(format!(
                    "frontier state {idx} has {} fields, expected {}",
                    state.fields.len(),
                    fields.len()
                )));
            }
            slots.fill(Word::ABSENT);
            for (i, (val, field)) in state.fields.iter().zip(fields).enumerate() {
                let word = reader.word(val, field.ty).map_err(|m| {
                    err_outcome(format!("frontier state {idx}.{}: {m}", field.name))
                })?;
                let at = layout.fields[i];
                match at.keys {
                    None => slots[at.slot as usize] = word,
                    Some(d) => {
                        let domain = &layout.domains[d as usize];
                        let SlotPat::Whole(want) =
                            slot_pat(domain, reader.heap.store, &Pat::Is(word))
                        else {
                            return Err(err_outcome(format!(
                                "frontier state {idx}.{} is not a valid map for its domain",
                                field.name
                            )));
                        };
                        slots[at.slot as usize..at.slot as usize + want.len()]
                            .copy_from_slice(&want);
                    }
                }
            }
            let node_id = progress.nodes.push(&slots, ROOT, Step::Frontier, &[]);
            progress.states.push(node_id);
        }
        progress.base_matched = matched.max(1);
        progress.most = progress.states.len();
        Ok(session)
    }

    /// Whether the model declares any `hidden` actions.
    pub fn has_hidden(&self) -> bool {
        self.model.any_hidden
    }

    /// Captures an O(frontier) checkpoint of the session so speculative checks (such as
    /// verifying mid-call `saw` observations) can be rolled back via [`Session::rewind`].
    pub fn mark(&self) -> SessionMark {
        SessionMark {
            events: self.progress.events.len(),
            matched: self.progress.matched,
            nodes: self.progress.nodes.len(),
            states: self.progress.states.clone(),
            generated: self.progress.generated,
            most: self.progress.most,
        }
    }

    /// Restores the session to a checkpoint previously captured with [`Session::mark`].
    pub fn rewind(&mut self, mark: SessionMark) {
        self.progress.events.truncate(mark.events);
        self.progress.lines.truncate(mark.events);
        self.progress.matched = mark.matched;
        self.progress.nodes.truncate(mark.nodes);
        self.progress.states = mark.states;
        self.progress.generated = mark.generated;
        self.progress.most = mark.most;
    }

    /// A behavior that matches the events so far, from its initial state to the state after
    /// the last, hidden steps included. Empty before the first event. An error only where
    /// there was no stack to find it on.
    pub fn behavior(&mut self) -> Result<Vec<Matched>, Outcome> {
        let Session { progress, model, .. } = self;
        let model: &Model = model;
        threads::on_session_stack(|| progress.behavior(model)).map_err(|no| no_stack(no, None))
    }

    /// Distinct actions of the same witness as [`Session::behavior`], including
    /// hidden steps. Walk the parent links without decoding states or arguments.
    pub fn covered_actions(&self) -> BTreeSet<ActionId> {
        let mut actions = BTreeSet::new();
        let mut id = self.progress.states.first().copied().unwrap_or(ROOT);
        while id != ROOT {
            let node = &self.progress.nodes.nodes[id as usize];
            if let Step::Event { site, .. } | Step::Hidden { site } = node.step {
                actions.insert(ActionId(self.model.compiled.code.sites[site as usize].action));
            }
            id = node.parent;
        }
        actions
    }

    /// Clears matched events and candidate states so this compiled session can check another
    /// trace without recompiling the model or reallocating its store.
    pub fn reset(&mut self) {
        self.progress.reset();
    }

    /// Resets this session and checks an entire `trace` against the already-compiled model,
    /// producing the same verdict as [`crate::validate`] while reusing compiled code across
    /// runs.
    pub fn validate(&mut self, trace: &Trace) -> Report {
        self.progress.reset();
        let started = Instant::now();
        if trace.events.is_empty() {
            return failure(
                started,
                Outcome::Error {
                    message: "the trace has no events".into(),
                    span: None,
                    at: None,
                    behavior: Vec::new(),
                },
            );
        }
        let (model, machines, progress) = self.parts();
        match threads::on_session_stack(|| progress.validate_all(model, machines, trace, started)) {
            Ok(report) => report,
            Err(no) => failure(started, no_stack(no, None)),
        }
    }

    /// Enumerates up to `limit` valid initial states of the compiled model.
    pub fn initial_states(&mut self, limit: usize) -> Result<Vec<State>, Outcome> {
        let (model, machines, _) = self.parts();
        let limit = limit.max(1);
        threads::on_session_stack(|| model.initial_states_inner(machines, limit))
            .map_err(|no| no_stack(no, None))?
    }

    /// Enumerates up to `limit` distinct enabled non-hidden steps from the session's current
    /// candidate frontier (or from the initial states when no events have been pushed yet).
    pub fn enabled_steps(&mut self, limit: usize) -> Result<Vec<EnabledStep>, Outcome> {
        let (model, machines, progress) = self.parts();
        let limit = limit.max(1);
        threads::on_session_stack(|| progress.enabled_steps(model, machines, limit))
            .map_err(|no| no_stack(no, None))?
    }

    /// Like [`Session::enabled_steps`], but classifies each `(action, args)` as [`Enablement::All`]
    /// (enabled in EVERY current frontier state) or [`Enablement::Some`] (enabled in at least one
    /// frontier state). When `has_hidden()` is false and a driver refuses an `All`-enabled input,
    /// the driver has falsely rejected a legal operation (`RefusedEnabled`).
    pub fn enabled_steps_classified(
        &mut self,
        limit: usize,
    ) -> Result<Vec<ClassifiedStep>, Outcome> {
        let (model, machines, progress) = self.parts();
        let limit = limit.max(1);
        threads::on_session_stack(|| progress.enabled_steps_classified(model, machines, limit))
            .map_err(|no| no_stack(no, None))?
    }

    /// Performs a fast bounded BFS (up to `max_states`) on the compiled model to catalog concrete
    /// `(action, args)` inputs from the model's domain. Used by `mode = drive` (`disabled_every`)
    /// to pick genuine model-disabled (`Enablement::None`) refusal probes.
    pub fn input_catalog(&mut self, max_states: usize) -> Result<Vec<InputSpec>, Outcome> {
        let (model, machines, _) = self.parts();
        let max_states = max_states.clamp(1, 4096);
        threads::on_session_stack(|| model.input_catalog_inner(machines, max_states))
            .map_err(|no| no_stack(no, None))?
    }

    /// Generates concrete, valid execution traces directly from this warm compiled model.
    pub fn generate_traces(&mut self, opts: &GenerateOptions) -> Result<GenerateReport, Outcome> {
        let (model, machines, _) = self.parts();
        threads::on_session_stack(|| model.generate_traces_inner(machines, opts))
            .map_err(|no| no_stack(no, None))?
    }
}

/// Deterministic SplitMix64 PRNG for reproducible trace generation and driving.
struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn index(&mut self, len: usize) -> usize {
        if len <= 1 { 0 } else { (self.next_u64() as usize) % len }
    }
}

struct RawSucc {
    site: u32,
    action: u32,
    args: Vec<Word>,
    slots: Vec<Word>,
}

impl Model {
    fn constraints_ok<'m>(
        &'m self,
        checks: &mut Vm<'m, 'm>,
        heap: &mut Heap<'m>,
        cur: Option<&[Word]>,
        next: &[Word],
    ) -> Result<bool, Error> {
        for c in &self.compiled.constraints {
            if !checks.holds(heap, &c.entry, next, None)? {
                return Ok(false);
            }
        }
        if let Some(prev) = cur {
            for c in &self.compiled.step_constraints {
                if !checks.holds(heap, &c.entry, prev, Some(next))? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn initial_slots<'a>(
        &'a self,
        machines: &mut Machines<'a>,
        limit: usize,
    ) -> Result<Vec<Vec<Word>>, Outcome> {
        let mut seen = FxHashSet::<Box<[Word]>>::default();
        let mut out = Vec::new();
        let mut stop_err: Option<Error> = None;
        let m = Matcher {
            program: &self.program,
            store: &self.store,
            compiled: &self.compiled,
            events: &[],
            lines: &[],
            hidden: &self.hidden,
            any_hidden: self.any_hidden,
            max_states: self.max_states,
            max_hidden: self.max_hidden,
        };
        if let Err(err) = grow(&self.store) {
            return Err(Outcome::Error {
                message: err.message,
                span: err.span,
                at: None,
                behavior: Vec::new(),
            });
        }
        let run = machines.vm.run(
            &mut machines.heap,
            &self.compiled.init,
            &[],
            &mut |heap, state, emitted| {
                if emitted.overflow.is_some() {
                    return Ok(true);
                }
                if outside(&m, heap.store, state, None, None).is_some() {
                    return Ok(true);
                }
                match self.constraints_ok(&mut machines.checks, heap, None, state) {
                    Ok(true) => {}
                    Ok(false) => return Ok(true),
                    Err(e) => {
                        stop_err = Some(e);
                        return Ok(false);
                    }
                }
                if seen.insert(Box::from(state)) {
                    out.push(state.to_vec());
                    if out.len() >= limit {
                        return Ok(false);
                    }
                }
                Ok(true)
            },
        );
        if let Err(err) = run {
            return Err(Outcome::Error {
                message: err.message,
                span: err.span,
                at: None,
                behavior: Vec::new(),
            });
        }
        if let Some(err) = stop_err {
            return Err(Outcome::Error {
                message: err.message,
                span: err.span,
                at: None,
                behavior: Vec::new(),
            });
        }
        Ok(out)
    }

    fn next_succs<'a>(
        &'a self,
        machines: &mut Machines<'a>,
        cur: &[Word],
        limit: usize,
        include_hidden: bool,
    ) -> Result<Vec<RawSucc>, Outcome> {
        let m = Matcher {
            program: &self.program,
            store: &self.store,
            compiled: &self.compiled,
            events: &[],
            lines: &[],
            hidden: &self.hidden,
            any_hidden: self.any_hidden,
            max_states: self.max_states,
            max_hidden: self.max_hidden,
        };
        let mut out = Vec::new();
        let mut args = Vec::new();
        let mut stop_err: Option<Error> = None;
        if let Err(err) = grow(&self.store) {
            return Err(Outcome::Error {
                message: err.message,
                span: err.span,
                at: None,
                behavior: Vec::new(),
            });
        }
        let run = machines.vm.run(
            &mut machines.heap,
            &self.compiled.next,
            cur,
            &mut |heap, succ, emitted| {
                if emitted.overflow.is_some() {
                    return Ok(true);
                }
                let site = m.site(emitted.site);
                if !include_hidden && self.hidden[site.action as usize] {
                    return Ok(true);
                }
                if outside(&m, heap.store, succ, Some(cur), None).is_some() {
                    return Ok(true);
                }
                match self.constraints_ok(&mut machines.checks, heap, Some(cur), succ) {
                    Ok(true) => {}
                    Ok(false) => return Ok(true),
                    Err(e) => {
                        stop_err = Some(e);
                        return Ok(false);
                    }
                }
                args_of(site, emitted.regs, &mut args);
                out.push(RawSucc {
                    site: emitted.site,
                    action: site.action,
                    args: args.clone(),
                    slots: succ.to_vec(),
                });
                Ok(out.len() < limit)
            },
        );
        if let Err(err) = run {
            return Err(Outcome::Error {
                message: err.message,
                span: err.span,
                at: None,
                behavior: Vec::new(),
            });
        }
        if let Some(err) = stop_err {
            return Err(Outcome::Error {
                message: err.message,
                span: err.span,
                at: None,
                behavior: Vec::new(),
            });
        }
        Ok(out)
    }

    fn decode_state(&self, slots: &[Word], step: Option<(u32, &[Word], &[Word])>) -> State {
        let m = Matcher {
            program: &self.program,
            store: &self.store,
            compiled: &self.compiled,
            events: &[],
            lines: &[],
            hidden: &self.hidden,
            any_hidden: self.any_hidden,
            max_states: self.max_states,
            max_hidden: self.max_hidden,
        };
        let (action, args) = match step {
            None => (None, Vec::new()),
            Some((site, raw_args, prev)) => {
                let action_id = ActionId(m.site(site).action);
                (Some(action_id), m.args(site, raw_args, prev, slots))
            }
        };
        State { action, args, fields: m.fields(slots) }
    }

    fn initial_states_inner<'m>(
        &'m self,
        machines: &mut Machines<'m>,
        limit: usize,
    ) -> Result<Vec<State>, Outcome> {
        let inits = self.initial_slots(machines, limit)?;
        Ok(inits.iter().map(|s| self.decode_state(s, None)).collect())
    }

    fn generate_traces_inner<'m>(
        &'m self,
        machines: &mut Machines<'m>,
        opts: &GenerateOptions,
    ) -> Result<GenerateReport, Outcome> {
        let started = Instant::now();
        let inits = self.initial_slots(machines, opts.max_states.clamp(1, 1024))?;
        // The compiled sites include init, which cannot count toward next-step coverage.
        let leaf_total = step_action_ids(&self.program)
            .into_iter()
            .filter(|id| !self.hidden[id.index()])
            .count();
        if inits.is_empty() {
            return Ok(GenerateReport {
                traces: Vec::new(),
                covered_actions: Vec::new(),
                total_leaf_actions: leaf_total,
                distinct_states: 0,
                elapsed: started.elapsed(),
            });
        }
        let mut rng = SplitMix64::new(opts.seed);
        let mut covered_actions = BTreeSet::<u32>::new();
        let mut seen_states = FxHashSet::<Box<[Word]>>::default();
        let mut traces = Vec::new();

        match opts.strategy {
            GenerateStrategy::Bfs => {
                // Bounded BFS: find shortest valid traces reaching every distinct leaf action
                // (up to `opts.count` traces, max depth `opts.steps`, max `opts.max_states`).
                struct BfsNode {
                    slots: Vec<Word>,
                    parent: Option<usize>,
                    step: Option<(u32, Vec<Word>)>, // (site, raw_args)
                    depth: usize,
                }
                let mut arena: Vec<BfsNode> = Vec::new();
                let mut queue: VecDeque<usize> = VecDeque::new();
                let mut witnesses = Vec::new();
                let target = opts.count.max(1).min(leaf_total);
                for init in &inits {
                    if seen_states.insert(Box::from(init.as_slice())) {
                        let id = arena.len();
                        arena.push(BfsNode {
                            slots: init.clone(),
                            parent: None,
                            step: None,
                            depth: 0,
                        });
                        queue.push_back(id);
                    }
                }
                // Discovery order is already BFS order. Keep exactly the first witness for
                // each emitted action, and stop before exploring an unrequested suffix.
                'search: while let Some(id) = queue.pop_front() {
                    if arena.len() >= opts.max_states || witnesses.len() >= target {
                        break;
                    }
                    if arena[id].depth >= opts.steps {
                        continue;
                    }
                    let succs = self.next_succs(machines, &arena[id].slots, 256, false)?;
                    for s in succs {
                        let is_new_action = covered_actions.insert(s.action);
                        let is_new_state = seen_states.insert(Box::from(s.slots.as_slice()));
                        if !is_new_state && !is_new_action {
                            continue;
                        }
                        let child_id = arena.len();
                        arena.push(BfsNode {
                            slots: s.slots,
                            parent: Some(id),
                            step: Some((s.site, s.args)),
                            depth: arena[id].depth + 1,
                        });
                        if is_new_action {
                            witnesses.push(child_id);
                        }
                        if arena.len() >= opts.max_states || witnesses.len() >= target {
                            break 'search;
                        }
                        if is_new_state {
                            queue.push_back(child_id);
                        }
                    }
                }
                if witnesses.is_empty() {
                    witnesses.push(0);
                }
                for wid in witnesses {
                    let mut chain = Vec::new();
                    let mut cur = wid;
                    loop {
                        chain.push(cur);
                        match arena[cur].parent {
                            Some(p) => cur = p,
                            None => break,
                        }
                    }
                    chain.reverse();
                    let mut states = Vec::with_capacity(chain.len());
                    for &nid in &chain {
                        let node = &arena[nid];
                        let st = match (&node.parent, &node.step) {
                            (Some(p), Some((site, raw_args))) => self.decode_state(
                                &node.slots,
                                Some((*site, raw_args, &arena[*p].slots)),
                            ),
                            _ => self.decode_state(&node.slots, None),
                        };
                        states.push(st);
                    }
                    traces.push(GeneratedTrace { states });
                }
            }
            GenerateStrategy::Coverage | GenerateStrategy::Random => {
                let mut action_hits: FxHashMap<u32, usize> = FxHashMap::default();
                let mut pair_hits: FxHashMap<(u32, Vec<Word>), usize> = FxHashMap::default();
                let count = opts.count.max(1);
                for _ in 0..count {
                    let init_idx = rng.index(inits.len());
                    let mut cur = inits[init_idx].clone();
                    seen_states.insert(Box::from(cur.as_slice()));
                    let mut states = vec![self.decode_state(&cur, None)];
                    for _ in 0..opts.steps {
                        let succs = self.next_succs(machines, &cur, 256, false)?;
                        if succs.is_empty() {
                            break;
                        }
                        let chosen = match opts.strategy {
                            GenerateStrategy::Random => rng.index(succs.len()),
                            GenerateStrategy::Coverage => {
                                // Score each candidate: strongly prefer unseen actions, then
                                // unseen (action, args), then unseen states, then least-hit actions.
                                let mut best_score = usize::MAX;
                                let mut best_indices = Vec::new();
                                for (i, s) in succs.iter().enumerate() {
                                    let a_hits = action_hits.get(&s.action).copied().unwrap_or(0);
                                    let p_hits = pair_hits
                                        .get(&(s.action, s.args.clone()))
                                        .copied()
                                        .unwrap_or(0);
                                    let state_pen = if seen_states.contains(s.slots.as_slice()) {
                                        1
                                    } else {
                                        0
                                    };
                                    let score = a_hits.saturating_mul(10_000)
                                        + p_hits.saturating_mul(100)
                                        + state_pen * 10
                                        + usize::from(s.slots == cur);
                                    if score < best_score {
                                        best_score = score;
                                        best_indices.clear();
                                        best_indices.push(i);
                                    } else if score == best_score {
                                        best_indices.push(i);
                                    }
                                }
                                best_indices[rng.index(best_indices.len())]
                            }
                            GenerateStrategy::Bfs => unreachable!(),
                        };
                        let s = &succs[chosen];
                        *action_hits.entry(s.action).or_insert(0) += 1;
                        *pair_hits.entry((s.action, s.args.clone())).or_insert(0) += 1;
                        covered_actions.insert(s.action);
                        seen_states.insert(Box::from(s.slots.as_slice()));
                        states.push(self.decode_state(&s.slots, Some((s.site, &s.args, &cur))));
                        cur = s.slots.clone();
                    }
                    traces.push(GeneratedTrace { states });
                }
            }
        }

        let covered_names = covered_actions
            .into_iter()
            .filter_map(|id| self.program.actions.get(id as usize).map(|a| a.name.clone()))
            .collect();
        Ok(GenerateReport {
            traces,
            covered_actions: covered_names,
            total_leaf_actions: leaf_total,
            distinct_states: seen_states.len(),
            elapsed: started.elapsed(),
        })
    }

    fn input_catalog_inner<'m>(
        &'m self,
        machines: &mut Machines<'m>,
        max_states: usize,
    ) -> Result<Vec<InputSpec>, Outcome> {
        let inits = self.initial_slots(machines, 64)?;
        let mut seen_states: FxHashSet<Box<[Word]>> = FxHashSet::default();
        let mut queue: VecDeque<Vec<Word>> = VecDeque::new();
        for init in inits {
            if seen_states.insert(Box::from(init.as_slice())) {
                queue.push_back(init);
            }
        }
        let mut seen_inputs: FxHashSet<(u32, Vec<Word>)> = FxHashSet::default();
        let mut out = Vec::new();
        while let Some(cur) = queue.pop_front() {
            let succs = self.next_succs(machines, &cur, 256, false)?;
            for s in succs {
                if seen_inputs.insert((s.action, s.args.clone())) {
                    let decoded = self.decode_state(&s.slots, Some((s.site, &s.args, &cur)));
                    let action_name = self
                        .program
                        .actions
                        .get(s.action as usize)
                        .map(|a| a.name.clone())
                        .unwrap_or_else(|| format!("action_{}", s.action));
                    out.push(InputSpec {
                        action: ActionId(s.action),
                        action_name,
                        args: decoded.args,
                    });
                    if out.len() >= 256 {
                        return Ok(out);
                    }
                }
                if seen_states.len() < max_states
                    && seen_states.insert(Box::from(s.slots.as_slice()))
                {
                    queue.push_back(s.slots);
                }
            }
        }
        Ok(out)
    }
}

/// The error of a session's call that found no stack to run on, at the event `at` for a push.
fn no_stack(no: NoStack, at: Option<usize>) -> Outcome {
    Outcome::Error { message: no.to_string(), span: None, at, behavior: Vec::new() }
}

impl Progress {
    fn reset(&mut self) {
        self.events.clear();
        self.lines.clear();
        self.base_matched = 0;
        self.matched = 0;
        self.nodes.truncate(0);
        self.states.clear();
        self.generated = 0;
        self.most = 0;
    }

    fn validate_all<'m>(
        &mut self,
        model: &'m Model,
        machines: &mut Machines<'m>,
        trace: &Trace,
        started: Instant,
    ) -> Report {
        for (i, event) in trace.events.iter().enumerate() {
            if let Err(message) = self.read(model, &mut machines.heap, event) {
                return failure(
                    started,
                    Outcome::Error { message, span: None, at: Some(i), behavior: Vec::new() },
                );
            }
        }
        for _ in 0..trace.events.len() {
            if let Err(outcome) = self.advance(model, machines) {
                return self.report(started, outcome, None);
            }
        }
        let terminal = match self.terminal_status(model, machines) {
            Ok(status) => status,
            Err((error, at_node)) => {
                let behavior = self.behavior_to(model, at_node);
                let outcome = Outcome::Error {
                    message: error.message,
                    span: error.span,
                    at: Some(self.matched.saturating_sub(1)),
                    behavior,
                };
                return self.report(started, outcome, None);
            }
        };
        let outcome = Outcome::Matches { behavior: self.behavior(model) };
        self.report(started, outcome, terminal)
    }

    fn enabled_steps<'m>(
        &self,
        model: &'m Model,
        machines: &mut Machines<'m>,
        limit: usize,
    ) -> Result<Vec<EnabledStep>, Outcome> {
        let frontier: Vec<Vec<Word>> = if self.states.is_empty() {
            model.initial_slots(machines, limit.min(64))?
        } else {
            self.states.iter().take(64).map(|&id| self.nodes.slots(id).to_vec()).collect()
        };
        let mut out = Vec::new();
        let mut dedup = FxHashSet::<(u32, Vec<Word>, Vec<Word>)>::default();
        for cur in &frontier {
            let rem = limit.saturating_sub(out.len());
            if rem == 0 {
                break;
            }
            let succs = model.next_succs(machines, cur, rem.max(64), false)?;
            for s in succs {
                if !dedup.insert((s.action, s.args.clone(), s.slots.clone())) {
                    continue;
                }
                let next_state = model.decode_state(&s.slots, Some((s.site, &s.args, cur)));
                let action_name = model
                    .program
                    .actions
                    .get(s.action as usize)
                    .map(|a| a.name.clone())
                    .unwrap_or_else(|| format!("action_{}", s.action));
                out.push(EnabledStep {
                    action: ActionId(s.action),
                    action_name,
                    args: next_state.args.clone(),
                    next_state,
                });
                if out.len() >= limit {
                    return Ok(out);
                }
            }
        }
        Ok(out)
    }

    fn enabled_steps_classified<'m>(
        &self,
        model: &'m Model,
        machines: &mut Machines<'m>,
        limit: usize,
    ) -> Result<Vec<ClassifiedStep>, Outcome> {
        // The output limit bounds inputs, not the states needed to classify one.
        // Look one state past the frontier cap before claiming universal enablement.
        const CAP: usize = u64::BITS as usize;
        let (frontier, complete_frontier) = if self.states.is_empty() {
            let mut initial = model.initial_slots(machines, CAP + 1)?;
            let complete = initial.len() <= CAP;
            initial.truncate(CAP);
            (initial, complete)
        } else {
            let states = self.states.iter().take(CAP).map(|&id| self.nodes.slots(id).to_vec());
            (states.collect(), self.states.len() <= CAP)
        };
        if frontier.is_empty() {
            return Ok(Vec::new());
        }
        let frontier_len = frontier.len();
        // Each bit records a frontier state enabling this input. A nondeterministic
        // action may emit the same input several times from a single state.
        let mut inputs: FxHashMap<(u32, Vec<Word>), (usize, u64)> = FxHashMap::default();
        let mut out = Vec::new();
        for (index, cur) in frontier.iter().enumerate() {
            let bit = 1u64 << index;
            for s in model.next_succs(machines, cur, limit.max(CAP), false)? {
                use std::collections::hash_map::Entry;
                match inputs.entry((s.action, s.args)) {
                    Entry::Occupied(mut entry) => entry.get_mut().1 |= bit,
                    Entry::Vacant(entry) if out.len() < limit => {
                        let next_state =
                            model.decode_state(&s.slots, Some((s.site, &entry.key().1, cur)));
                        let action_name = model
                            .program
                            .actions
                            .get(s.action as usize)
                            .map(|a| a.name.clone())
                            .unwrap_or_else(|| format!("action_{}", s.action));
                        entry.insert((out.len(), bit));
                        out.push(ClassifiedStep {
                            action: ActionId(s.action),
                            action_name,
                            args: next_state.args.clone(),
                            next_state,
                            enablement: Enablement::Some,
                        });
                    }
                    Entry::Vacant(_) => {}
                }
            }
        }
        if complete_frontier {
            for (index, states) in inputs.into_values() {
                if states.count_ones() as usize == frontier_len {
                    out[index].enablement = Enablement::All;
                }
            }
        }
        Ok(out)
    }

    /// [`Session::push`].
    #[allow(clippy::result_large_err)]
    fn push<'m>(
        &mut self,
        model: &'m Model,
        machines: &mut Machines<'m>,
        event: &Event,
        stutter_only: bool,
    ) -> Result<usize, Report> {
        let before = (self.events.len(), self.nodes.len(), self.generated, self.most);
        let at = before.0;
        if stutter_only && (event.action.is_some() || self.states.is_empty()) {
            let outcome = Outcome::Error {
                message: "a stutter needs a prior state and cannot name an action".to_owned(),
                span: None,
                at: Some(at),
                behavior: Vec::new(),
            };
            return Err(self.report(Instant::now(), outcome, None));
        }
        if let Err(message) = self.read(model, &mut machines.heap, event) {
            let outcome =
                Outcome::Error { message, span: None, at: Some(at), behavior: Vec::new() };
            return Err(self.report(Instant::now(), outcome, None));
        }
        self.lines[at].stutter_only = stutter_only;
        match self.advance(model, machines) {
            Ok(()) => Ok(self.states.len()),
            Err(outcome) => {
                let report = self.report(Instant::now(), outcome, None);
                let (events, nodes, generated, most) = before;
                self.events.truncate(events);
                self.lines.truncate(events);
                self.nodes.truncate(nodes);
                (self.generated, self.most) = (generated, most);
                Err(report)
            }
        }
    }

    /// Reads `event`, the next of the trace, interning the values it saw, or says why it
    /// can't.
    fn read(&mut self, model: &Model, heap: &mut Heap<'_>, event: &Event) -> Result<(), String> {
        // The values the events saw are interned, and may be many.
        grow(&model.store).map_err(|err| err.message)?;
        let first = self.events.is_empty() && self.base_matched == 0;
        let (program, compiled, steps) = (&model.program, &model.compiled, &model.steps[..]);
        let mut reader = Reader { program, compiled, heap, steps };
        let line = reader
            .line(event, first)
            .map_err(|message| format!("line {}: {message}", event.line))?;
        self.lines.push(line);
        self.events.push(event.line);
        Ok(())
    }

    /// Matches the first event read and not matched yet: the states the run could be in
    /// after it, or why no behavior matches it.
    fn advance<'m>(
        &mut self,
        model: &'m Model,
        machines: &mut Machines<'m>,
    ) -> Result<(), Outcome> {
        let i = self.matched;
        let Machines { heap, vm, checks } = machines;
        let states = std::mem::take(&mut self.states);
        let (events, lines) = (&self.events[..], &self.lines[..]);
        let mut check = model.check(events, lines, &mut self.nodes, self.generated, self.most);
        let stepped = if i == 0 && self.base_matched == 0 {
            match check.initial(heap, vm, checks) {
                Ok(states) if states.is_empty() => Err(check.diverges_initially(heap, vm)),
                Ok(states) => Ok(states),
                Err(stop) => Err(check.stopped(0, stop)),
            }
        } else {
            match check.step(heap, vm, checks, i, &states) {
                Ok(Stepped::Matched(after)) => Ok(after),
                Ok(Stepped::Missed(before)) => Err(check.diverges(heap, vm, i, &before)),
                Err(stop) => Err(check.stopped(i, stop)),
            }
        };
        (self.generated, self.most) = (check.generated, check.most);
        match stepped {
            Ok(after) => {
                self.states = after;
                self.matched = i + 1;
                Ok(())
            }
            Err(outcome) => {
                self.states = states;
                Err(outcome)
            }
        }
    }

    /// [`Session::behavior`].
    fn behavior(&mut self, model: &Model) -> Vec<Matched> {
        let Some(&last) = self.states.first() else { return Vec::new() };
        let (events, lines) = (&self.events[..], &self.lines[..]);
        model.check(events, lines, &mut self.nodes, self.generated, self.most).behavior(last)
    }

    /// Evaluates the model's `terminal` predicate across every surviving final candidate state
    /// (`self.states`), distinguishing established completion (`All`) from partial/ambiguous
    /// (`Some`) and prefix-only (`None`) runs (issue #50).
    fn terminal_status(
        &self,
        model: &Model,
        machines: &mut Machines<'_>,
    ) -> Result<Option<TerminalStatus>, (Error, u32)> {
        let Some(terminal) = &model.compiled.terminal else {
            return Ok(None);
        };
        let total = u32::try_from(self.states.len()).unwrap_or(u32::MAX);
        let mut count = 0u32;
        for &id in &self.states {
            let slots = self.nodes.slots(id);
            match machines
                .checks
                .holds(&mut machines.heap, &terminal.entry, slots, None)
                .map_err(|e| e.context(&terminal.name))
            {
                Ok(true) => count = count.saturating_add(1),
                Ok(false) => {}
                Err(err) => return Err((err, id)),
            }
        }
        let status = if count == 0 {
            TerminalStatus::None { total }
        } else if count == total {
            TerminalStatus::All { total }
        } else {
            TerminalStatus::Some { terminal: count, total }
        };
        Ok(Some(status))
    }

    fn behavior_to(&mut self, model: &Model, id: u32) -> Vec<Matched> {
        let check =
            model.check(&self.events, &self.lines, &mut self.nodes, self.generated, self.most);
        check.behavior(id)
    }

    fn report(
        &self,
        started: Instant,
        outcome: Outcome,
        terminal: Option<TerminalStatus>,
    ) -> Report {
        Report {
            matched: self.matched,
            most: self.most,
            generated: self.generated,
            elapsed: started.elapsed(),
            outcome,
            terminal,
        }
    }
}

/// What an event saw of a value, with the values it saw interned, to compare words with.
#[derive(Clone, Debug)]
enum Pat {
    Any,
    Is(Word),
    /// The parts of a struct or a tuple.
    Fields(Vec<Pat>),
    /// Keys the map has, with what their values match.
    Keys(Vec<(Word, Pat)>),
    /// Positions the sequence has, with what their elements match.
    Items(Vec<(u32, Pat)>),
}

/// What an event saw of a map field with a slot per key, by slot.
#[derive(Clone, Debug)]
enum SlotPat {
    /// The whole map: every slot, `Word::ABSENT` where the map lacks the key.
    Whole(Vec<Word>),
    /// Some keys, by the key's slot among the field's.
    Keys(Vec<(u32, Pat)>),
    /// A key outside the key type, which no state within its types has.
    Never,
}

/// What an event saw of a field of the state.
struct FieldPat {
    field: usize,
    /// What the field's value matches as one word: in the field's slot, or held whole by a
    /// state outside its types.
    value: Pat,
    /// For a map field with a slot per key: what its slots match.
    slots: Option<SlotPat>,
}

/// What an event saw of a state: the fields it saw something of.
#[derive(Default)]
struct StatePat {
    fields: Vec<FieldPat>,
}

/// What an event saw of an argument: what its value matches, and for an argument of the
/// state's type, what the state's slots match, for the current or the next state.
struct ArgPat {
    value: Pat,
    state: Option<StatePat>,
}

/// An event, ready to match.
struct Line {
    /// Driver refusals constrain the pre-state without running any transition.
    stutter_only: bool,
    /// The action the event names, by index, and what it saw of the arguments after `self`.
    action: Option<(u32, Vec<ArgPat>)>,
    state: StatePat,
}

/// Reads events into lines, interning the values they saw.
struct Reader<'a, 'h, 's> {
    program: &'a Program,
    compiled: &'a Compiled,
    heap: &'h mut Heap<'s>,
    /// Whether each action names a step, by index.
    steps: &'a [bool],
}

impl Reader<'_, '_, '_> {
    fn line(&mut self, event: &Event, first: bool) -> Result<Line, String> {
        let state = self.state(&event.state)?;
        // The first event's action is the model's `init`, if it names one: every initial
        // state is a step of it.
        let action = match &event.action {
            Some((id, args)) if !first => {
                let program = self.program;
                let action = program.actions.get(id.index()).ok_or("an action the spec lacks")?;
                if !self.steps[id.index()] {
                    return Err(format!("{} {NAMES_NO_STEP}", action.name));
                }
                let params = params(action);
                if params.len() != args.len() {
                    let (want, got) = (params.len(), args.len());
                    return Err(format!("{} takes {want} arguments, not {got}", action.name));
                }
                let args = args.iter().zip(params).map(|(seen, param)| self.arg(seen, param.ty));
                Some((id.0, args.collect::<Result<_, _>>()?))
            }
            _ => None,
        };
        Ok(Line { action, state, stutter_only: false })
    }

    fn arg(&mut self, seen: &Seen, ty: Ty) -> Result<ArgPat, String> {
        let value = self.pat(seen, ty)?;
        let state = match self.program.ty(ty) {
            Type::Def(id) if *id == self.program.state => Some(self.state(seen)?),
            _ => None,
        };
        Ok(ArgPat { value, state })
    }

    fn state(&mut self, seen: &Seen) -> Result<StatePat, String> {
        let (program, compiled) = (self.program, self.compiled);
        let fields = program.state_fields();
        let whole: Vec<Seen>;
        let parts = match seen {
            Seen::Unknown => return Ok(StatePat::default()),
            Seen::Fields(parts) => parts,
            Seen::Is(Value::Struct(_, values)) => {
                whole = values.iter().cloned().map(Seen::Is).collect();
                &whole
            }
            Seen::Is(_) | Seen::Keys(_) | Seen::Items(_) => {
                return Err("a state is a struct".into());
            }
        };
        if parts.len() != fields.len() {
            let (want, got) = (fields.len(), parts.len());
            return Err(format!("a state has {want} fields, not {got}"));
        }
        let mut state = StatePat::default();
        for (i, (part, field)) in parts.iter().zip(fields).enumerate() {
            let value = self.pat(part, field.ty)?;
            if matches!(value, Pat::Any) {
                continue;
            }
            let layout = &compiled.code.layout;
            let store = self.heap.store;
            let slots =
                layout.fields[i].keys.map(|d| slot_pat(&layout.domains[d as usize], store, &value));
            state.fields.push(FieldPat { field: i, value, slots });
        }
        Ok(state)
    }

    fn pat(&mut self, seen: &Seen, ty: Ty) -> Result<Pat, String> {
        let program = self.program;
        let pat = match seen {
            Seen::Unknown => Pat::Any,
            Seen::Is(value) => Pat::Is(self.word(value, ty)?),
            Seen::Fields(parts) => {
                let tys = parts_of(program, ty)
                    .ok_or_else(|| format!("a {} has no fields", program.show(ty)))?;
                if tys.len() != parts.len() {
                    let (want, got) = (tys.len(), parts.len());
                    return Err(format!("a {} has {want} parts, not {got}", program.show(ty)));
                }
                let parts = parts.iter().zip(tys).map(|(part, ty)| self.pat(part, ty));
                Pat::Fields(parts.collect::<Result<_, _>>()?)
            }
            Seen::Keys(keys) => {
                let &Type::Map(k, v) = program.ty(ty) else {
                    return Err(format!("a {} has no keys", program.show(ty)));
                };
                let mut out = Vec::with_capacity(keys.len());
                for (key, seen) in keys {
                    out.push((self.word(key, k)?, self.pat(seen, v)?));
                }
                Pat::Keys(out)
            }
            Seen::Items(items) => {
                let &Type::Seq(t) = program.ty(ty) else {
                    return Err(format!("a {} has no positions", program.show(ty)));
                };
                let mut out = Vec::with_capacity(items.len());
                for (i, seen) in items {
                    out.push((*i, self.pat(seen, t)?));
                }
                Pat::Items(out)
            }
        };
        Ok(match pat {
            Pat::Fields(parts) if parts.iter().all(|p| matches!(p, Pat::Any)) => Pat::Any,
            Pat::Keys(keys) if keys.is_empty() => Pat::Any,
            Pat::Items(items) if items.is_empty() => Pat::Any,
            pat => pat,
        })
    }
}

impl Reader<'_, '_, '_> {
    /// The word of `value`, which an event says is a value of type `ty`, if it is one.
    ///
    /// The engine reads a word by the type of the place it is in: it takes a field's word for
    /// an integer, a set or a variant because the field's type says so, and looks it up in
    /// the store accordingly. The front end only makes values of the type it reads them at,
    /// but an event is a public type that anyone can build, so the kind is checked here: a
    /// Bool where the state has a set would be read as whatever entry of the store its bits
    /// name (the audit's P1-AG).
    fn word(&mut self, value: &Value, ty: Ty) -> Result<Word, String> {
        if !fits(self.program, value, ty) {
            let (ty, found) = (self.program.show(ty), kind(value));
            return Err(format!("expected a value of {ty}, found {found}"));
        }
        encode(self.heap, value)
    }
}

/// Whether `value` is a value of type `ty` as the engine holds one: of the type's kind, and
/// its parts of theirs, all the way down, with every atom and constructor one the type has.
///
/// Not whether an integer is within its range, or a map's key within its key type: a state
/// with one that isn't is outside its types, which is the model's to say, and its word is
/// still an integer's. A `Nat` is different: no `Nat` is ever negative, which the engine relies
/// on (RFD0018), so a negative one doesn't fit.
fn fits(program: &Program, value: &Value, ty: Ty) -> bool {
    let all = |values: &[Value], fields: &[spock_ir::Field]| {
        values.len() == fields.len()
            && values.iter().zip(fields).all(|(v, f)| fits(program, v, f.ty))
    };
    match (value, program.ty(ty)) {
        (Value::Bool(_), Type::Bool) => true,
        (Value::Int(_), Type::Int | Type::Range { .. }) => true,
        (Value::Int(n), Type::Nat) => *n >= 0,
        (Value::BitVec(v), Type::BitVec(ty)) => v.ty() == *ty,
        (Value::Float(v), Type::Float(ty)) => v.ty == *ty,
        (Value::Rational(_), Type::Rational) => true,
        (Value::Char(_), Type::Char) => true,
        (Value::String(_), Type::String) => true,
        (Value::Atom(of, i), Type::Def(id)) => {
            of == id
                && match &program.def(*id).kind {
                    TypeDefKind::Atoms(atoms) => (*i as usize) < atoms.len(),
                    TypeDefKind::Abstract => true,
                    TypeDefKind::Struct(_) | TypeDefKind::Variant(_) => false,
                }
        }
        (Value::Struct(of, values), Type::Def(id)) => {
            of == id
                && matches!(&program.def(*id).kind, TypeDefKind::Struct(fields) if all(values, fields))
        }
        (Value::Ctor(of, c, values), Type::Def(id)) => {
            of == id
                && matches!(
                    &program.def(*id).kind,
                    TypeDefKind::Variant(ctors)
                        if ctors.get(*c as usize).is_some_and(|ctor| all(values, &ctor.fields))
                )
        }
        (Value::Tuple(values), Type::Tuple(tys)) => {
            values.len() == tys.len() && values.iter().zip(tys).all(|(v, t)| fits(program, v, *t))
        }
        (Value::Set(items), Type::Set(t)) | (Value::Seq(items), Type::Seq(t)) => {
            items.iter().all(|v| fits(program, v, *t))
        }
        (Value::Map(pairs), Type::Map(k, v)) => {
            pairs.iter().all(|(key, value)| fits(program, key, *k) && fits(program, value, *v))
        }
        _ => false,
    }
}

/// What kind of value `value` is, for an error: itself if it is a Bool or an integer. A
/// value that fits no type can't be shown as one.
fn kind(value: &Value) -> String {
    match value {
        Value::Bool(b) => b.to_string(),
        Value::Int(n) => n.to_string(),
        Value::BitVec(v) => v.to_string(),
        Value::Float(v) => v.to_string(),
        Value::Rational(r) => r.to_string(),
        Value::Char(c) => format!("{c:?}"),
        Value::String(s) => format!("{s:?}"),
        Value::Atom(..) => "an atom".into(),
        Value::Struct(..) => "a struct".into(),
        Value::Ctor(..) => "a constructor".into(),
        Value::Tuple(_) => "a tuple".into(),
        Value::Set(_) => "a set".into(),
        Value::Seq(_) => "a sequence".into(),
        Value::Map(_) => "a map".into(),
    }
}

/// What the slots of a map field match, for a field whose value matches `value`.
fn slot_pat(domain: &Domain, store: &Store, value: &Pat) -> SlotPat {
    match value {
        Pat::Is(map) => {
            let mut slots = vec![Word::ABSENT; domain.keys.len()];
            if domain.spread(store, *map, &mut slots) {
                SlotPat::Whole(slots)
            } else {
                SlotPat::Never
            }
        }
        Pat::Keys(keys) => {
            let slot =
                |(key, pat): &(Word, Pat)| Some((domain.index(store, *key)? as u32, pat.clone()));
            keys.iter().map(slot).collect::<Option<Vec<_>>>().map_or(SlotPat::Never, SlotPat::Keys)
        }
        Pat::Any | Pat::Fields(_) | Pat::Items(_) => {
            unreachable!("a trace sees all of a map or some of its keys")
        }
    }
}

/// The word of `value`, interned in `heap`'s store as the engine makes it.
fn encode(heap: &mut Heap, value: &Value) -> Result<Word, String> {
    fn all(heap: &mut Heap, values: &[Value]) -> Result<Vec<Word>, String> {
        values.iter().map(|v| encode(heap, v)).collect()
    }
    Ok(match value {
        Value::Bool(b) => Word::bool(*b),
        Value::Int(n) => heap.int(*n),
        Value::BitVec(v) => heap.bitvec(*v),
        Value::Float(v) => heap.float(*v),
        Value::Rational(r) => heap.rational(*r),
        Value::Char(c) => Word::char(*c),
        Value::String(s) => heap.string(s),
        Value::Atom(ty, i) => Word::atom(ty.0, *i),
        Value::Ctor(ty, i, fields) if fields.is_empty() => Word::ctor(ty.0, *i),
        Value::Ctor(ty, i, fields) => {
            let fields = all(heap, fields)?;
            heap.data(Word::ctor(ty.0, *i), &fields)
        }
        Value::Struct(_, fields) | Value::Tuple(fields) => {
            let fields = all(heap, fields)?;
            heap.tuple(&fields)
        }
        Value::Set(items) => {
            let mut items = all(heap, items)?;
            heap.set(&mut items)
        }
        Value::Seq(items) => {
            let items = all(heap, items)?;
            heap.seq(&items)
        }
        Value::Map(pairs) => {
            let mut words = Vec::with_capacity(pairs.len());
            for (k, v) in pairs {
                words.push((encode(heap, k)?, encode(heap, v)?));
            }
            heap.map(&mut words).map_err(|err| err.message)?
        }
    })
}

/// The types of the parts of a struct or a tuple of type `ty`.
fn parts_of(program: &Program, ty: Ty) -> Option<Vec<Ty>> {
    match program.ty(ty) {
        Type::Tuple(tys) => Some(tys.clone()),
        Type::Def(id) => match &program.def(*id).kind {
            TypeDefKind::Struct(fields) => Some(fields.iter().map(|f| f.ty).collect()),
            TypeDefKind::Atoms(_) | TypeDefKind::Abstract | TypeDefKind::Variant(_) => None,
        },
        _ => None,
    }
}

/// An action's parameters after `self`.
fn params(action: &Action) -> &[Local] {
    let skip = usize::from(action.locals.first().is_some_and(|l| l.name == "self"));
    &action.locals[skip..action.params as usize]
}

/// The value at `key` in the map `map`.
fn lookup(store: &Store, map: Word, key: Word) -> Option<Word> {
    let pairs = store.words(map).as_chunks::<2>().0;
    pairs.binary_search_by(|[k, _]| cmp(store, *k, key)).ok().map(|i| pairs[i][1])
}

/// The words of the arguments at `site`: a register's, or `Word::ABSENT` for the current or
/// the next state.
fn args_of(site: &Site, regs: &[Word], out: &mut Vec<Word>) {
    out.clear();
    out.extend(site.args.iter().map(|arg| match arg {
        Arg::Reg(reg) => regs[*reg as usize],
        Arg::Cur | Arg::Next => Word::ABSENT,
    }));
}

/// Grows the store's table while it is more than half full, as the search does.
fn grow(store: &Store) -> Result<(), Error> {
    while store.len() * 2 > store.capacity() {
        let log2 = store.capacity().trailing_zeros() + 1;
        // SAFETY: the check runs on one thread, which isn't using the store.
        unsafe { store.try_grow(log2, 1) }.map_err(|no| Error::new(no.to_string()))?;
    }
    Ok(())
}

/// The lines, and how to match states with them.
struct Matcher<'a, 's> {
    program: &'a Program,
    compiled: &'a Compiled,
    store: &'s Store,
    /// The line of the trace each event starts at.
    events: &'a [u32],
    lines: &'a [Line],
    /// Whether the system logs each action, by index: a hidden one it doesn't.
    hidden: &'a [bool],
    any_hidden: bool,
    max_states: usize,
    max_hidden: Option<usize>,
}

impl Matcher<'_, '_> {
    fn site(&self, site: u32) -> &Site {
        &self.compiled.code.sites[site as usize]
    }

    /// Whether the state in `slots` matches `pat`. `overflow` holds the whole maps of a state
    /// outside its types.
    fn state_matches(
        &self,
        slots: &[Word],
        overflow: Option<&[Option<Word>]>,
        pat: &StatePat,
    ) -> bool {
        let layout = &self.compiled.code.layout;
        pat.fields.iter().all(|f| {
            if let Some(map) = overflow.and_then(|o| o[f.field]) {
                return word_matches(self.store, map, &f.value);
            }
            let at = layout.fields[f.field].slot as usize;
            match &f.slots {
                None => word_matches(self.store, slots[at], &f.value),
                Some(SlotPat::Whole(want)) => slots[at..at + want.len()] == want[..],
                Some(SlotPat::Keys(keys)) => keys.iter().all(|(i, pat)| {
                    let w = slots[at + *i as usize];
                    w != Word::ABSENT && word_matches(self.store, w, pat)
                }),
                Some(SlotPat::Never) => false,
            }
        })
    }

    /// Whether the arguments at `site`, `args` as [`args_of`] gives them, match `pats`, for
    /// the step from `cur` to `next`.
    fn args_match(
        &self,
        site: &Site,
        args: &[Word],
        cur: &[Word],
        next: &[Word],
        overflow: Option<&[Option<Word>]>,
        pats: &[ArgPat],
    ) -> bool {
        let state = |pat: &ArgPat, slots: &[Word], overflow: Option<&[Option<Word>]>| {
            pat.state.as_ref().is_none_or(|s| self.state_matches(slots, overflow, s))
        };
        site.args.iter().zip(args).zip(pats).all(|((arg, w), pat)| match arg {
            Arg::Reg(_) => word_matches(self.store, *w, &pat.value),
            Arg::Cur => state(pat, cur, None),
            Arg::Next => state(pat, next, overflow),
        })
    }

    fn fields(&self, slots: &[Word]) -> Vec<Value> {
        decode_fields(self.program, &self.compiled.code.layout, self.store, slots)
    }

    /// The arguments at `site`, from their words, of the step from `cur` to `next`.
    fn args(&self, site: u32, words: &[Word], cur: &[Word], next: &[Word]) -> Vec<Value> {
        let site = self.site(site);
        let params = params(&self.program.actions[site.action as usize]);
        let args = site.args.iter().zip(words).zip(params);
        args.map(|((arg, w), param)| match arg {
            Arg::Reg(_) => decode(self.program, self.store, *w, param.ty),
            Arg::Cur => Value::Struct(self.program.state, self.fields(cur)),
            Arg::Next => Value::Struct(self.program.state, self.fields(next)),
        })
        .collect()
    }

    /// Where the state in `slots` differs from `pat`.
    fn differences(&self, heap: &mut Heap, slots: &[Word], pat: &StatePat) -> Vec<Difference> {
        let layout = &self.compiled.code.layout;
        let fields = self.program.state_fields();
        let (mut out, mut path) = (Vec::new(), Vec::new());
        for f in &pat.fields {
            let at = layout.fields[f.field];
            let word = match at.keys {
                Some(d) => layout.domains[d as usize].map(heap, layout.slots(f.field, slots)),
                None => slots[at.slot as usize],
            };
            path.push(Select::Field(f.field as u32));
            self.diff(word, &f.value, fields[f.field].ty, &mut path, &mut out);
            path.pop();
        }
        out
    }

    /// Where the value `w`, of type `ty`, at `path`, differs from `pat`.
    fn diff(&self, w: Word, pat: &Pat, ty: Ty, path: &mut Vec<Select>, out: &mut Vec<Difference>) {
        let (program, store) = (self.program, self.store);
        let value = |w: Word, ty: Ty| decode(program, store, w, ty);
        // What the spec's value lacks: the event saw all of it there, or parts.
        let missing = |path: &[Select], pat: &Pat, ty: Ty| {
            let seen = match pat {
                Pat::Is(w) => Some(value(*w, ty)),
                _ => None,
            };
            Difference { path: path.to_vec(), seen, spec: None }
        };
        match pat {
            Pat::Any => {}
            Pat::Is(v) if w == *v => {}
            Pat::Is(v) => {
                let (seen, spec) = (Some(value(*v, ty)), Some(value(w, ty)));
                out.push(Difference { path: path.clone(), seen, spec });
            }
            Pat::Fields(parts) => {
                let tys = parts_of(program, ty).expect("parts of a struct or a tuple");
                for (i, ((w, pat), ty)) in store.words(w).iter().zip(parts).zip(tys).enumerate() {
                    path.push(Select::Field(i as u32));
                    self.diff(*w, pat, ty, path, out);
                    path.pop();
                }
            }
            Pat::Keys(keys) => {
                let &Type::Map(k, v) = program.ty(ty) else { unreachable!("keys of a map") };
                for (key, pat) in keys {
                    path.push(Select::Key(value(*key, k)));
                    match lookup(store, w, *key) {
                        Some(w) => self.diff(w, pat, v, path, out),
                        None => out.push(missing(path, pat, v)),
                    }
                    path.pop();
                }
            }
            Pat::Items(items) => {
                let &Type::Seq(t) = program.ty(ty) else { unreachable!("items of a sequence") };
                let elements = store.words(w);
                for (i, pat) in items {
                    path.push(Select::Item(*i));
                    match elements.get(*i as usize) {
                        Some(w) => self.diff(*w, pat, t, path, out),
                        None => out.push(missing(path, pat, t)),
                    }
                    path.pop();
                }
            }
        }
    }
}

/// Whether the value `w` matches `pat`.
fn word_matches(store: &Store, w: Word, pat: &Pat) -> bool {
    match pat {
        Pat::Any => true,
        Pat::Is(v) => w == *v,
        Pat::Fields(parts) => {
            store.words(w).iter().zip(parts).all(|(w, pat)| word_matches(store, *w, pat))
        }
        Pat::Keys(keys) => keys
            .iter()
            .all(|(k, pat)| lookup(store, w, *k).is_some_and(|v| word_matches(store, v, pat))),
        Pat::Items(items) => {
            let elements = store.words(w);
            items.iter().all(|(i, pat)| {
                elements.get(*i as usize).is_some_and(|v| word_matches(store, *v, pat))
            })
        }
    }
}

/// How a state the run could be in was reached.
#[derive(Clone, Copy)]
enum Step {
    /// It is initial, and matches the first event.
    Init,
    /// Restored directly from a persisted session frontier (issue #28).
    Frontier,
    /// By a step taken at `site`, matching the event.
    Event { event: u32, site: u32 },
    /// By a step of an action the system doesn't log.
    Hidden { site: u32 },
    /// By a stutter matching the event.
    Stutter { event: u32 },
}

struct Node {
    parent: u32,
    step: Step,
    /// Where its step's arguments start in [`Nodes::args`].
    args: u32,
}

/// Every state a behavior that matches the trace was found to reach, with how.
struct Nodes {
    vars: usize,
    /// Each node's slots, `vars` words each.
    slots: Vec<Word>,
    /// The words of each node's step's arguments, as [`args_of`] gives them.
    args: Vec<Word>,
    nodes: Vec<Node>,
}

impl Nodes {
    fn push(&mut self, slots: &[Word], parent: u32, step: Step, args: &[Word]) -> u32 {
        let id = self.nodes.len() as u32;
        self.slots.extend_from_slice(slots);
        self.nodes.push(Node { parent, step, args: self.args.len() as u32 });
        self.args.extend_from_slice(args);
        id
    }

    fn slots(&self, id: u32) -> &[Word] {
        &self.slots[id as usize * self.vars..][..self.vars]
    }

    fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Forgets the nodes from `n` on.
    fn truncate(&mut self, n: usize) {
        if let Some(node) = self.nodes.get(n) {
            self.args.truncate(node.args as usize);
            self.slots.truncate(n * self.vars);
            self.nodes.truncate(n);
        }
    }
}

/// Why the check stopped before it had an answer.
enum Stop {
    /// A state the run could be in violates an invariant: the node of that state.
    Invariant { name: String, at: u32 },
    /// An initial state or step the run could take violates a property: the node of that state.
    Property { name: String, at: u32 },
    /// A state the run could be in is outside its types: the type named.
    Outside { name: String, from: Option<u32> },
    /// The run could be in more states than the options allow.
    TooMany { from: Option<u32> },
    /// The spec failed, running from `from`.
    Spec { error: Error, from: Option<u32> },
}

/// Where an event leaves the run.
enum Stepped {
    /// In these states.
    Matched(Vec<u32>),
    /// Nowhere: no state matches it. These are the states the run could be in before it.
    Missed(Vec<u32>),
}

/// A successor, kept to say why an event's step fails.
struct Succ {
    site: u32,
    args: Vec<Word>,
    slots: Vec<Word>,
}

struct Check<'a, 's> {
    m: Matcher<'a, 's>,
    nodes: &'a mut Nodes,
    generated: u64,
    most: usize,
}

impl<'s> Check<'_, 's> {
    /// The initial states that match the first event.
    fn initial(
        &mut self,
        heap: &mut Heap<'s>,
        vm: &mut Vm<'_, 's>,
        checks: &mut Vm<'_, 's>,
    ) -> Result<Vec<u32>, Stop> {
        let m = &self.m;
        let (line, nodes, generated) = (&m.lines[0], &mut self.nodes, &mut self.generated);
        let (mut states, mut stop) = (Vec::new(), None);
        let mut seen = FxHashSet::<Box<[Word]>>::default();
        if let Err(error) = grow(m.store) {
            return Err(Stop::Spec { error, from: None });
        }
        let run = vm.run(heap, &m.compiled.init, &[], &mut |heap, state, emitted| {
            *generated += 1;
            if !m.state_matches(state, emitted.overflow, &line.state) {
                return Ok(true);
            }
            if let Some(name) = outside(m, heap.store, state, None, emitted.overflow) {
                stop = Some(Stop::Outside { name, from: None });
                return Ok(false);
            }
            if !seen.contains(state) {
                let id = nodes.push(state, ROOT, Step::Init, &[]);
                match failing(checks, heap, &m.compiled.invariants, state, None, Fields::ALL) {
                    Ok(Some(name)) => {
                        stop = Some(Stop::Invariant { name, at: id });
                        return Ok(false);
                    }
                    Err(error) => {
                        stop = Some(Stop::Spec { error, from: Some(id) });
                        return Ok(false);
                    }
                    Ok(None) => {}
                }
                match failing(checks, heap, &m.compiled.initial, state, None, Fields::ALL) {
                    Ok(Some(name)) => {
                        stop = Some(Stop::Property { name, at: id });
                        return Ok(false);
                    }
                    Err(error) => {
                        stop = Some(Stop::Spec { error, from: Some(id) });
                        return Ok(false);
                    }
                    Ok(None) => {}
                }
                seen.insert(Box::<[Word]>::from(state));
                states.push(id);
            }
            if states.len() > m.max_states {
                stop = Some(Stop::TooMany { from: None });
                return Ok(false);
            }
            Ok(true)
        });
        if let Err(error) = run {
            return Err(Stop::Spec { error, from: None });
        }
        if let Some(stop) = stop {
            return Err(stop);
        }
        self.most = self.most.max(states.len());
        Ok(states)
    }

    /// The states the run could be in after event `i`, from the states `before` it could be
    /// in after the event before it.
    fn step(
        &mut self,
        heap: &mut Heap<'s>,
        vm: &mut Vm<'_, 's>,
        checks: &mut Vm<'_, 's>,
        i: usize,
        before: &[u32],
    ) -> Result<Stepped, Stop> {
        let m = &self.m;
        let line = &m.lines[i];
        let event = i as u32;
        // Every state the run could be in before the event's step: those before it, and those
        // hidden steps reach from them (up to `max_hidden` hidden steps when bounded).
        let mut closure: Vec<(u32, usize)> = before.iter().map(|&id| (id, 0)).collect();
        let mut in_closure = FxHashSet::<Box<[Word]>>::default();
        let allow_hidden = !line.stutter_only && m.any_hidden && m.max_hidden != Some(0);
        if allow_hidden {
            in_closure.extend(before.iter().map(|&id| Box::from(self.nodes.slots(id))));
        }
        let (mut after, mut in_after) = (Vec::new(), FxHashSet::<Box<[Word]>>::default());
        let (mut cur, mut args) = (vec![Word::FALSE; m.compiled.vars], Vec::new());
        let mut next = 0;
        while next < closure.len() {
            let (from, hidden_depth) = closure[next];
            next += 1;
            let can_hide = allow_hidden && m.max_hidden.is_none_or(|limit| hidden_depth < limit);
            cur.copy_from_slice(self.nodes.slots(from));
            if line.action.is_none()
                && m.state_matches(&cur, None, &line.state)
                && !in_after.contains(&cur[..])
            {
                in_after.insert(Box::from(&cur[..]));
                after.push(self.nodes.push(&cur, from, Step::Stutter { event }, &[]));
            }
            if line.stutter_only {
                continue;
            }
            let (nodes, generated) = (&mut self.nodes, &mut self.generated);
            let mut stop = None;
            if let Err(error) = grow(m.store) {
                return Err(Stop::Spec { error, from: Some(from) });
            }
            let run = vm.run(heap, &m.compiled.next, &cur, &mut |heap, succ, emitted| {
                *generated += 1;
                let site = m.site(emitted.site);
                let hidden = can_hide && m.hidden[site.action as usize];
                let named = line.action.as_ref();
                if !hidden && named.is_some_and(|(action, _)| *action != site.action) {
                    return Ok(true);
                }
                args_of(site, emitted.regs, &mut args);
                let overflow = emitted.overflow;
                let matches = named.is_none_or(|(action, pats)| {
                    *action == site.action && m.args_match(site, &args, &cur, succ, overflow, pats)
                }) && m.state_matches(succ, overflow, &line.state);
                if !hidden && !matches {
                    return Ok(true);
                }
                if let Some(name) = outside(m, heap.store, succ, Some(&cur[..]), overflow) {
                    stop = Some(Stop::Outside { name, from: Some(from) });
                    return Ok(false);
                }
                let seen_state = in_closure.contains(succ) || in_after.contains(succ);
                let violating_step = if matches {
                    Step::Event { event, site: emitted.site }
                } else {
                    Step::Hidden { site: emitted.site }
                };
                // Every state already in `closure` or `after` passed the invariants. For a
                // new state, `cur` already passed them too, so only invariants reading a
                // changed field can fail.
                if !seen_state && !m.compiled.invariants.is_empty() {
                    let changed = m.compiled.code.layout.changed(&cur, succ);
                    match failing(checks, heap, &m.compiled.invariants, succ, None, changed) {
                        Ok(Some(name)) => {
                            let id = nodes.push(succ, from, violating_step, &args);
                            stop = Some(Stop::Invariant { name, at: id });
                            return Ok(false);
                        }
                        Err(error) => {
                            let id = nodes.push(succ, from, violating_step, &args);
                            stop = Some(Stop::Spec { error, from: Some(id) });
                            return Ok(false);
                        }
                        Ok(None) => {}
                    }
                }
                // A step that doesn't change the state satisfies every step property (RFD0001).
                if !m.compiled.step_properties.is_empty() && succ != &cur[..] {
                    match failing(
                        checks,
                        heap,
                        &m.compiled.step_properties,
                        &cur,
                        Some(succ),
                        Fields::ALL,
                    ) {
                        Ok(Some(name)) => {
                            let id = nodes.push(succ, from, violating_step, &args);
                            stop = Some(Stop::Property { name, at: id });
                            return Ok(false);
                        }
                        Err(error) => {
                            let id = nodes.push(succ, from, violating_step, &args);
                            stop = Some(Stop::Spec { error, from: Some(id) });
                            return Ok(false);
                        }
                        Ok(None) => {}
                    }
                }
                if hidden && !in_closure.contains(succ) {
                    in_closure.insert(Box::from(succ));
                    closure.push((
                        nodes.push(succ, from, Step::Hidden { site: emitted.site }, &args),
                        hidden_depth + 1,
                    ));
                }
                if matches && !in_after.contains(succ) {
                    in_after.insert(Box::from(succ));
                    let step = Step::Event { event, site: emitted.site };
                    after.push(nodes.push(succ, from, step, &args));
                }
                if closure.len() > m.max_states || after.len() > m.max_states {
                    stop = Some(Stop::TooMany { from: Some(from) });
                    return Ok(false);
                }
                Ok(true)
            });
            if let Err(error) = run {
                return Err(Stop::Spec { error, from: Some(from) });
            }
            if let Some(stop) = stop {
                return Err(stop);
            }
        }
        self.most = self.most.max(closure.len()).max(after.len());
        Ok(if after.is_empty() {
            Stepped::Missed(closure.into_iter().map(|(id, _)| id).collect())
        } else {
            Stepped::Matched(after)
        })
    }

    /// The divergence at the first event: no initial state matches it.
    fn diverges_initially(&mut self, heap: &mut Heap<'s>, vm: &mut Vm<'_, 's>) -> Outcome {
        let m = &self.m;
        let mut states = Vec::new();
        if let Err(error) = grow(m.store) {
            return self.stopped(0, Stop::Spec { error, from: None });
        }
        let run = vm.run(heap, &m.compiled.init, &[], &mut |_, state, emitted| {
            if emitted.overflow.is_none() {
                states.push(state.to_vec());
            }
            Ok(states.len() < CANDIDATES)
        });
        if let Err(error) = run {
            return self.stopped(0, Stop::Spec { error, from: None });
        }
        let line = &m.lines[0];
        let mut evaluated: Vec<(&[Word], Vec<Difference>)> = states
            .iter()
            .map(|state| (state.as_slice(), m.differences(heap, state, &line.state)))
            .collect();
        let candidates = evaluated.len();
        let best_idx = evaluated
            .iter()
            .enumerate()
            .min_by_key(|(_, (_, differences))| differences.len())
            .map(|(idx, _)| idx);
        let why = match best_idx {
            None => Why::NotEnabled,
            Some(idx) => {
                let allowed = collect_allowed(&evaluated, &evaluated[idx].1);
                let (state, differences) = evaluated.swap_remove(idx);
                let step = State { action: None, args: Vec::new(), fields: m.fields(state) };
                Why::Differs { step: Some(step), differences, candidates, allowed }
            }
        };
        Outcome::Diverges { at: 0, behavior: Vec::new(), misses: vec![Miss { from: None, why }] }
    }

    /// The divergence at event `i`, with the states `before` the run could be in before it.
    fn diverges(
        &mut self,
        heap: &mut Heap<'s>,
        vm: &mut Vm<'_, 's>,
        i: usize,
        before: &[u32],
    ) -> Outcome {
        let behavior = self.behavior(before[0]);
        let mut misses = Vec::new();
        for &from in before.iter().take(MISSES) {
            match self.why(heap, vm, i, from) {
                Ok(why) => misses.push(Miss { from: Some(self.matched_at(from).state), why }),
                Err(stop) => return self.stopped(i, stop),
            }
        }
        Outcome::Diverges { at: i, behavior, misses }
    }

    /// Why event `i`'s step fails from the state `from`.
    fn why(
        &mut self,
        heap: &mut Heap<'s>,
        vm: &mut Vm<'_, 's>,
        i: usize,
        from: u32,
    ) -> Result<Why, Stop> {
        let m = &self.m;
        let cur = self.nodes.slots(from).to_vec();
        if m.lines[i].stutter_only {
            return Ok(Why::Differs {
                step: None,
                differences: m.differences(heap, &cur, &m.lines[i].state),
                candidates: 1,
                allowed: Vec::new(),
            });
        }
        let mut succs = Vec::new();
        if let Err(error) = grow(m.store) {
            return Err(Stop::Spec { error, from: Some(from) });
        }
        let run = vm.run(heap, &m.compiled.next, &cur, &mut |_, succ, emitted| {
            if emitted.overflow.is_none() {
                let mut args = Vec::new();
                args_of(m.site(emitted.site), emitted.regs, &mut args);
                succs.push(Succ { site: emitted.site, args, slots: succ.to_vec() });
            }
            Ok(succs.len() < CANDIDATES)
        });
        if let Err(error) = run {
            return Err(Stop::Spec { error, from: Some(from) });
        }
        let line = &m.lines[i];
        let step = |succ: &Succ| State {
            action: Some(ActionId(m.site(succ.site).action)),
            args: m.args(succ.site, &succ.args, &cur, &succ.slots),
            fields: m.fields(&succ.slots),
        };
        let Some((action, pats)) = &line.action else {
            // Any step, or the stutter, which comes last among the candidates.
            let candidates = succs.len() + 1;
            let mut closest: Option<(Option<&Succ>, Vec<Difference>)> = None;
            for candidate in succs.iter().map(Some).chain([None]) {
                let slots = candidate.map_or(&cur[..], |s| &s.slots[..]);
                let differences = m.differences(heap, slots, &line.state);
                if closest.as_ref().is_none_or(|(_, best)| differences.len() < best.len()) {
                    closest = Some((candidate, differences));
                }
            }
            let (candidate, differences) = closest.expect("the stutter is a candidate");
            return Ok(Why::Differs {
                step: candidate.map(step),
                differences,
                candidates,
                allowed: Vec::new(),
            });
        };
        let of_action: Vec<&Succ> =
            succs.iter().filter(|s| m.site(s.site).action == *action).collect();
        if of_action.is_empty() {
            return Ok(Why::NotEnabled);
        }
        let with_args: Vec<&Succ> = of_action
            .iter()
            .copied()
            .filter(|s| m.args_match(m.site(s.site), &s.args, &cur, &s.slots, None, pats))
            .collect();
        if with_args.is_empty() {
            let mut args: Vec<Vec<Value>> = Vec::new();
            for s in &of_action {
                let these = m.args(s.site, &s.args, &cur, &s.slots);
                if !args.contains(&these) {
                    args.push(these);
                }
                if args.len() == ARGUMENTS {
                    break;
                }
            }
            return Ok(Why::Arguments(args));
        }
        let mut evaluated: Vec<(&Succ, Vec<Difference>)> = with_args
            .into_iter()
            .map(|s| (s, m.differences(heap, &s.slots, &line.state)))
            .collect();
        let candidates = evaluated.len();
        let best_idx = evaluated
            .iter()
            .enumerate()
            .min_by_key(|(_, (_, differences))| differences.len())
            .map(|(idx, _)| idx)
            .expect("a step with the event's arguments");
        let allowed = collect_allowed(&evaluated, &evaluated[best_idx].1);
        let (succ, differences) = evaluated.swap_remove(best_idx);
        Ok(Why::Differs { step: Some(step(succ)), differences, candidates, allowed })
    }

    fn stopped(&self, i: usize, stop: Stop) -> Outcome {
        let line = self.m.events[i];
        let (message, span, from) = match stop {
            Stop::Invariant { name, at } => {
                return Outcome::InvariantViolated { name, at: i, behavior: self.behavior(at) };
            }
            Stop::Property { name, at } => {
                return Outcome::PropertyViolated { name, at: i, behavior: self.behavior(at) };
            }
            Stop::Outside { name, from } => {
                let message = format!(
                    "a state the run could be in at line {line} is outside its type {name}"
                );
                (message, None, from)
            }
            Stop::TooMany { from } => {
                let message = format!(
                    "the run could be in more than {} states at line {line}: log more of the \
                     state, or the step's action and its arguments",
                    self.m.max_states
                );
                (message, None, from)
            }
            Stop::Spec { error, from } => (error.message, error.span, from),
        };
        let behavior = from.map(|id| self.behavior(id)).unwrap_or_default();
        Outcome::Error { message, span, at: Some(i), behavior }
    }

    /// The behavior that reaches the state `id`, from an initial state.
    fn behavior(&self, mut id: u32) -> Vec<Matched> {
        let mut behavior = vec![self.matched_at(id)];
        while self.nodes.nodes[id as usize].parent != ROOT {
            id = self.nodes.nodes[id as usize].parent;
            behavior.push(self.matched_at(id));
        }
        behavior.reverse();
        behavior
    }

    /// The state `id`, with the step to it.
    fn matched_at(&self, id: u32) -> Matched {
        let (m, node) = (&self.m, &self.nodes.nodes[id as usize]);
        let slots = self.nodes.slots(id);
        let (event, site) = match node.step {
            Step::Init => (Some(0), None),
            Step::Frontier => (None, None),
            Step::Stutter { event } => (Some(event as usize), None),
            Step::Event { event, site } => (Some(event as usize), Some(site)),
            Step::Hidden { site } => (None, Some(site)),
        };
        let (action, args) = match site {
            None => (None, Vec::new()),
            Some(site) => {
                let n = m.site(site).args.len();
                let words = &self.nodes.args[node.args as usize..][..n];
                let parent = self.nodes.slots(node.parent);
                (Some(ActionId(m.site(site).action)), m.args(site, words, parent, slots))
            }
        };
        Matched { event, state: State { action, args, fields: m.fields(slots) } }
    }
}

/// The type named, if the state in `slots` is outside its types. `parent` is the state it
/// is a step from, within its types.
fn outside(
    m: &Matcher,
    store: &Store,
    slots: &[Word],
    parent: Option<&[Word]>,
    overflow: Option<&[Option<Word>]>,
) -> Option<String> {
    let types = &m.compiled.types;
    match overflow {
        // A map field holds a key outside its key type.
        Some(overflow) => Some(types.overflowing(store, slots, overflow).unwrap_or("").to_owned()),
        None => types.failing(store, slots, parent).map(str::to_owned),
    }
}

#[cfg(test)]
mod tests {
    use super::{Options, Outcome, Session};
    use crate::store::{SESSION_LOG2, tests::NO_MEMORY};
    use crate::threads::tests::{KEPT_STACK, MAPPED, NO_STACK};
    use spock_ir::{ActionId, Event, Program, Seen, Value};
    use std::sync::{PoisonError, atomic::Ordering::Relaxed};

    /// A counter, with its tick.
    fn counter() -> (Program, ActionId) {
        let source = "struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action tick(self) -> State { Self { x: self.x + 1 } }
}
model m { init = State::init; next = State::tick; deadlock = false; }
";
        let program = spock_types::load("counter.spock", source, Some("m")).expect("the spec");
        let found = program.actions.iter().position(|a| a.name == "State::tick");
        (program, ActionId(found.expect("State::tick") as u32))
    }

    /// The counter's `i`th event: its initial state, or a tick to `i`.
    fn event(tick: ActionId, i: u32) -> Event {
        Event {
            action: (i > 0).then(|| (tick, Vec::new())),
            state: Seen::Fields(vec![Seen::Is(Value::Int(i64::from(i)))]),
            line: i + 1,
        }
    }

    fn says_no_stack(outcome: &Outcome, at: Option<usize>) -> bool {
        let prefix = "can't map the 256 MiB stack a trace session's calls run on: ";
        matches!(outcome, Outcome::Error { message, at: a, .. } if message.starts_with(prefix) && *a == at)
    }

    #[test]
    fn sessions_open_at_once_take_one_stack_between_them() {
        let _kept = KEPT_STACK.lock().unwrap_or_else(PoisonError::into_inner);
        let (program, tick) = counter();
        let mapped = MAPPED.load(Relaxed);
        let mut sessions: Vec<Session> = (0..100)
            .map(|_| Session::open(&program, &Options::default()).expect("a session"))
            .collect();
        for i in 0..3 {
            for session in &mut sessions {
                assert_eq!(session.push(&event(tick, i)), Ok(1));
            }
        }
        // The first call maps one, if none was kept.
        assert!(MAPPED.load(Relaxed) - mapped <= 1, "the sessions mapped more than a stack");
    }

    #[test]
    fn a_call_without_a_stack_is_an_error_that_leaves_the_session_as_it_was() {
        let _kept = KEPT_STACK.lock().unwrap_or_else(PoisonError::into_inner);
        let (program, tick) = counter();
        let options = Options::default();
        NO_STACK.set(true);
        let opened = Session::open(&program, &options);
        NO_STACK.set(false);
        assert!(says_no_stack(&opened.err().expect("no session"), None));

        let mut session = Session::open(&program, &options).expect("a session");
        assert_eq!(session.push(&event(tick, 0)), Ok(1));
        NO_STACK.set(true);
        let (pushed, behavior) = (session.push(&event(tick, 1)), session.behavior());
        NO_STACK.set(false);
        let report = pushed.expect_err("no stack for the push");
        assert!(says_no_stack(&report.outcome, Some(1)));
        assert_eq!(report.matched, 1);
        assert!(says_no_stack(&behavior.expect_err("no stack for the behavior"), None));

        // As it was before the push: it takes the same event now.
        assert_eq!(session.matched(), 1);
        assert_eq!(session.push(&event(tick, 1)), Ok(1));
        assert_eq!(session.behavior().expect("a stack").len(), 2);
    }

    #[test]
    fn an_open_with_no_memory_for_the_store_is_an_error() {
        let (program, tick) = counter();
        let options = Options::default();
        NO_MEMORY.set(Some("slots"));
        let opened = Session::open(&program, &options);
        NO_MEMORY.set(None);
        let slots = format!("out of memory for a table of {} slots", 1u64 << SESSION_LOG2);
        let Some(Outcome::Error { message, at: None, .. }) = opened.err() else {
            panic!("the open isn't an error");
        };
        assert_eq!(message, slots);
        let mut session = Session::open(&program, &options).expect("a session");
        assert_eq!(session.model.store.capacity(), 1usize << SESSION_LOG2);
        assert_eq!(session.push(&event(tick, 0)), Ok(1));
    }

    #[test]
    fn a_push_with_no_memory_for_store_growth_is_an_error_that_rolls_back_issue_31() {
        let _kept = KEPT_STACK.lock().unwrap_or_else(PoisonError::into_inner);
        let (program, tick) = counter();
        let options = Options::default();
        let mut session = Session::open(&program, &options).expect("a session");
        assert_eq!(session.push(&event(tick, 0)), Ok(1));

        // Fill the session's store past half capacity so the next push must grow its slot table.
        let need = session.model.store.capacity() / 2 + 1;
        for i in 0..need {
            session.machines.heap.seq(&[crate::word::Word::int(i as i32)]);
        }
        NO_MEMORY.set(Some("slots"));
        let pushed = session.push(&event(tick, 1));
        NO_MEMORY.set(None);

        let report = pushed.expect_err("OOM during store growth must return Error, not panic");
        let Outcome::Error { message, at: Some(1), .. } = report.outcome else {
            panic!("expected Outcome::Error at 1, got {:?}", report.outcome);
        };
        assert!(message.contains("out of memory for a table of"), "{message}");
        assert_eq!(session.matched(), 1, "session must roll back cleanly on OOM");

        // Once memory is available again, the same push succeeds.
        assert_eq!(session.push(&event(tick, 1)), Ok(1));
        assert_eq!(session.matched(), 2);
        assert!(session.model.store.capacity() > (1usize << SESSION_LOG2));
    }

    #[test]
    fn session_starts_with_small_store_and_chunks_and_grows_across_pushes_issues_32_34() {
        let _kept = KEPT_STACK.lock().unwrap_or_else(PoisonError::into_inner);
        let (program, tick) = counter();
        let mut session = Session::open(&program, &Options::default()).expect("a session");
        assert_eq!(session.model.store.capacity(), 1usize << SESSION_LOG2);
        // Intern enough distinct sequences to span several doubling chunks and trigger slot growth
        // while keeping the same reused `Machines` alive across pushes.
        for i in 0..(1usize << (SESSION_LOG2 - 1)) + 32 {
            session
                .machines
                .heap
                .seq(&[crate::word::Word::int(i as i32), crate::word::Word::int((i * 3) as i32)]);
        }
        assert_eq!(session.push(&event(tick, 0)), Ok(1));
        assert!(
            session.model.store.capacity() > (1usize << SESSION_LOG2),
            "session store should grow past initial SESSION_LOG2 capacity"
        );
        for n in 1..20 {
            assert_eq!(session.push(&event(tick, n)), Ok(1));
        }
        assert_eq!(session.matched(), 20);
        assert_eq!(session.behavior().expect("behavior").len(), 20);
    }
}
