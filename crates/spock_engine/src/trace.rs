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

use std::time::Duration;

use rustc_hash::FxHashSet;
use serde::{Deserialize, Serialize};
use spock_ir::{Action, ActionId, Event, Local, Program, Seen, Span, Trace, Ty, Type, TypeDefKind};

use crate::{
    Backend,
    clock::Instant,
    code::{Arg, Compiled, Fields, Site},
    compile::compile,
    layout::Domain,
    order::cmp,
    properties,
    report::{State, Value, decode, decode_fields},
    rt::{Error, Heap},
    search::{failing, panic_message},
    store::{FIRST_LOG2, Store},
    threads::{self, NoStack},
    vm::Vm,
    word::Word,
};

/// How to check a trace. The actions the system doesn't log are the model's `hidden`: any
/// number of their steps may come between two events.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Options {
    /// The most states the run may be in at an event. Past it the check stops with an error:
    /// the trace says too little to tell the states apart.
    pub max_states: usize,
}

impl Default for Options {
    fn default() -> Options {
        Options { max_states: 1_000_000 }
    }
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
    /// where it differs from what the event saw.
    Differs { step: Option<State>, differences: Vec<Difference> },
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
/// How many lists of arguments [`Why::Arguments`] gives.
const ARGUMENTS: usize = 8;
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
    use spock_ir::{ActionId, Expr, ExprKind, LocalId, Step};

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
    ids.into_iter().map(|id| program.actions[id.index()].name.clone()).collect()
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
    Report { matched: 0, most: 0, generated: 0, elapsed: started.elapsed(), outcome }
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
    // One heap and one pair of machines for the whole trace, where a session's `push` makes
    // them for each event.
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
            return progress.report(started, outcome);
        }
    }
    let outcome = Outcome::Matches { behavior: progress.behavior(model) };
    progress.report(started, outcome)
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
    model: Model,
    progress: Progress,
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
}

/// How far a session has got.
struct Progress {
    /// The line of the trace each event read starts at, and the line it reads as. The first
    /// `matched` are matched.
    events: Vec<u32>,
    lines: Vec<Line>,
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
        Ok(Session { model, progress })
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
        // that is an error, as no stack is.
        let store = Store::try_new(FIRST_LOG2, 1).map_err(|no| error(no.to_string(), None))?;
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
        let progress = Progress {
            events: Vec::new(),
            lines: Vec::new(),
            matched: 0,
            nodes,
            states: Vec::new(),
            generated: 0,
            most: 0,
        };
        let model = Model { program, store, compiled, steps, hidden, any_hidden, max_states };
        Ok((model, progress))
    }

    /// Takes `event`, the trace's next, if some behavior of the model matches the events so
    /// far and it: then the number of states the run could be in after it. Otherwise the
    /// report of why not, its `at` the event's index, and the session is as it was before.
    pub fn push(&mut self, event: &Event) -> Result<usize, Report> {
        let Session { model, progress } = self;
        let started = Instant::now();
        let pushed =
            threads::on_session_stack(|| progress.push(model, &mut Machines::new(model), event));
        pushed.unwrap_or_else(|no| {
            let outcome = no_stack(no, Some(progress.events.len()));
            Err(progress.report(started, outcome))
        })
    }

    /// How many events a behavior matches: every one pushed.
    pub fn matched(&self) -> usize {
        self.progress.matched
    }

    /// A behavior that matches the events so far, from its initial state to the state after
    /// the last, hidden steps included. Empty before the first event. An error only where
    /// there was no stack to find it on.
    pub fn behavior(&mut self) -> Result<Vec<Matched>, Outcome> {
        let Session { model, progress } = self;
        threads::on_session_stack(|| progress.behavior(model)).map_err(|no| no_stack(no, None))
    }
}

/// The error of a session's call that found no stack to run on, at the event `at` for a push.
fn no_stack(no: NoStack, at: Option<usize>) -> Outcome {
    Outcome::Error { message: no.to_string(), span: None, at, behavior: Vec::new() }
}

impl Progress {
    /// [`Session::push`].
    fn push<'m>(
        &mut self,
        model: &'m Model,
        machines: &mut Machines<'m>,
        event: &Event,
    ) -> Result<usize, Report> {
        let before = (self.events.len(), self.nodes.len(), self.generated, self.most);
        let at = before.0;
        if let Err(message) = self.read(model, &mut machines.heap, event) {
            let outcome =
                Outcome::Error { message, span: None, at: Some(at), behavior: Vec::new() };
            return Err(self.report(Instant::now(), outcome));
        }
        match self.advance(model, machines) {
            Ok(()) => Ok(self.states.len()),
            Err(outcome) => {
                let report = self.report(Instant::now(), outcome);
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
        grow(&model.store);
        let first = self.events.is_empty();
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
        let stepped = if i == 0 {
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

    fn report(&self, started: Instant, outcome: Outcome) -> Report {
        Report {
            matched: self.matched,
            most: self.most,
            generated: self.generated,
            elapsed: started.elapsed(),
            outcome,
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
        Ok(Line { action, state })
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
fn grow(store: &Store) {
    while store.len() * 2 > store.capacity() {
        let log2 = store.capacity().trailing_zeros() + 1;
        // SAFETY: the check runs on one thread, which isn't using the store.
        unsafe { store.grow(log2, 1) };
    }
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
        grow(m.store);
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
        // hidden steps reach from them.
        let mut closure = before.to_vec();
        let mut in_closure = FxHashSet::<Box<[Word]>>::default();
        if m.any_hidden {
            in_closure.extend(before.iter().map(|&id| Box::from(self.nodes.slots(id))));
        }
        let (mut after, mut in_after) = (Vec::new(), FxHashSet::<Box<[Word]>>::default());
        let (mut cur, mut args) = (vec![Word::FALSE; m.compiled.vars], Vec::new());
        let mut next = 0;
        while next < closure.len() {
            let from = closure[next];
            next += 1;
            cur.copy_from_slice(self.nodes.slots(from));
            if line.action.is_none()
                && m.state_matches(&cur, None, &line.state)
                && !in_after.contains(&cur[..])
            {
                in_after.insert(Box::from(&cur[..]));
                after.push(self.nodes.push(&cur, from, Step::Stutter { event }, &[]));
            }
            let (nodes, generated) = (&mut self.nodes, &mut self.generated);
            let mut stop = None;
            grow(m.store);
            let run = vm.run(heap, &m.compiled.next, &cur, &mut |heap, succ, emitted| {
                *generated += 1;
                let site = m.site(emitted.site);
                let hidden = m.hidden[site.action as usize];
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
                    closure.push(nodes.push(
                        succ,
                        from,
                        Step::Hidden { site: emitted.site },
                        &args,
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
        Ok(if after.is_empty() { Stepped::Missed(closure) } else { Stepped::Matched(after) })
    }

    /// The divergence at the first event: no initial state matches it.
    fn diverges_initially(&mut self, heap: &mut Heap<'s>, vm: &mut Vm<'_, 's>) -> Outcome {
        let m = &self.m;
        let mut states = Vec::new();
        grow(m.store);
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
        let closest = states
            .iter()
            .map(|state| (state, m.differences(heap, state, &line.state)))
            .min_by_key(|(_, differences)| differences.len());
        let why = match closest {
            None => Why::NotEnabled,
            Some((state, differences)) => {
                let step = State { action: None, args: Vec::new(), fields: m.fields(state) };
                Why::Differs { step: Some(step), differences }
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
        let mut succs = Vec::new();
        grow(m.store);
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
            let mut closest: Option<(Option<&Succ>, Vec<Difference>)> = None;
            for candidate in succs.iter().map(Some).chain([None]) {
                let slots = candidate.map_or(&cur[..], |s| &s.slots[..]);
                let differences = m.differences(heap, slots, &line.state);
                if closest.as_ref().is_none_or(|(_, best)| differences.len() < best.len()) {
                    closest = Some((candidate, differences));
                }
            }
            let (candidate, differences) = closest.expect("the stutter is a candidate");
            return Ok(Why::Differs { step: candidate.map(step), differences });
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
        let (succ, differences) = with_args
            .into_iter()
            .map(|s| (s, m.differences(heap, &s.slots, &line.state)))
            .min_by_key(|(_, differences)| differences.len())
            .expect("a step with the event's arguments");
        Ok(Why::Differs { step: Some(step(succ)), differences })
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
    use crate::store::{FIRST_LOG2, tests::NO_MEMORY};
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
        let slots = format!("out of memory for a table of {} slots", 1u64 << FIRST_LOG2);
        let Some(Outcome::Error { message, at: None, .. }) = opened.err() else {
            panic!("the open isn't an error");
        };
        assert_eq!(message, slots);
        let mut session = Session::open(&program, &options).expect("a session");
        assert_eq!(session.push(&event(tick, 0)), Ok(1));
    }
}
