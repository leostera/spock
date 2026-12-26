//! Trace validation (RFD0008): a trace matches when some behavior of the model does, and
//! otherwise diverges at the first event no behavior explains. The expected answers are
//! worked out by hand, from the specs' text, or by a brute-force search over a model written
//! in Rust, which shares no code with the engine.

mod common;

use common::*;
use spock_engine::{
    Backend, State, Value,
    trace::{Difference, Matched, Miss, Options, Outcome, Report, Select, Session, Why},
    validate, validate_on,
};
use spock_ir::{ActionId, Event, Program, Seen, Trace};

/// The RFD's guide: two processes increment a counter, each once, atomically.
const COUNTER: &str = r#"
type Proc;

struct State {
    x: Int,
    done: Set<Proc>,
}

impl State {
    action init() -> State {
        State { x: 0, done: {} }
    }

    action incr(self, p: Proc) -> State {
        require !(p in self.done);
        Self { ..self, x: self.x + 1, done: self.done | {p} }
    }

    action next(self) -> State {
        any p: Proc { self.incr(p) }
    }
}

model two {
    type Proc = {a, b};
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;

/// A channel that may lose a message: the system logs sends and receipts, not losses.
const CHANNEL: &str = r#"
struct State {
    inbox: Set<Int>,
    got: Set<Int>,
    log: Seq<Int>,
}

impl State {
    action init() -> State {
        State { inbox: {}, got: {}, log: [] }
    }

    action send(self, m: Int) -> State {
        require !(m in self.inbox) && !(m in self.got);
        Self { ..self, inbox: self.inbox | {m}, log: self.log.push(m) }
    }

    action recv(self, m: Int) -> State {
        require m in self.inbox;
        Self { ..self, inbox: self.inbox - {m}, got: self.got | {m} }
    }

    action lose(self, m: Int) -> State {
        require m in self.inbox;
        Self { ..self, inbox: self.inbox - {m} }
    }

    action next(self) -> State {
        any m in 0..3 { any { self.send(m), self.recv(m), self.lose(m) } }
    }
}

model lossy {
    init = State::init;
    next = State::next;
    deadlock = false;
}

model lossy_log {
    init = State::init;
    next = State::next;
    deadlock = false;
    hidden = [State::lose];
}
"#;

fn read(program: &Program, text: &str) -> Trace {
    spock_types::trace(program, "run.jsonl", text).unwrap_or_else(|d| panic!("{d:?}"))
}

fn check(program: &Program, text: &str) -> Report {
    validate(program, &read(program, text), &Options::default())
}

fn action(program: &Program, name: &str) -> ActionId {
    let found = program.actions.iter().position(|a| a.name == name);
    ActionId(found.unwrap_or_else(|| panic!("no action {name}")) as u32)
}

fn atom(program: &Program, ty: &str, index: u32) -> Value {
    let found = program.types.iter().position(|t| t.name == ty).expect("the type");
    Value::Atom(spock_ir::TypeId(found as u32), index)
}

fn set(items: Vec<Value>) -> Value {
    Value::Set(items)
}

fn int(n: i64) -> Value {
    Value::Int(n)
}

fn step(action: Option<ActionId>, args: Vec<Value>, fields: Vec<Value>) -> State {
    State { action, args, fields }
}

/// The events of a behavior, with its actions and arguments.
fn steps(behavior: &[Matched]) -> Vec<(Option<usize>, Option<ActionId>, Vec<Value>)> {
    behavior.iter().map(|m| (m.event, m.state.action, m.state.args.clone())).collect()
}

#[test]
fn a_run_the_spec_allows_matches() {
    let program = load(COUNTER, "two");
    let report = check(
        &program,
        r#"{"state": {"x": 0, "done": []}}
{"action": "incr", "args": ["a"], "state": {"x": 1}}
{"action": "incr", "args": ["b"], "state": {"x": 2}}
"#,
    );
    let Outcome::Matches { behavior } = &report.outcome else { panic!("{report:?}") };
    let (a, b) = (atom(&program, "Proc", 0), atom(&program, "Proc", 1));
    let incr = Some(action(&program, "State::incr"));
    assert_eq!(
        steps(behavior),
        [
            (Some(0), None, vec![]),
            (Some(1), incr, vec![a.clone()]),
            (Some(2), incr, vec![b.clone()])
        ]
    );
    assert_eq!(behavior[2].state.fields, [int(2), set(vec![a, b])]);
    assert_eq!((report.matched, report.most), (3, 1));
}

#[test]
fn a_lost_update_diverges_at_the_line_no_behavior_explains() {
    // Both processes read 0 before either writes 1: the RFD's guide.
    let program = load(COUNTER, "two");
    let report = check(
        &program,
        r#"{"state": {"x": 0, "done": []}}
{"action": "incr", "args": ["a"], "state": {"x": 1}}
{"action": "incr", "args": ["b"], "state": {"x": 1}}
"#,
    );
    let (a, b) = (atom(&program, "Proc", 0), atom(&program, "Proc", 1));
    let incr = Some(action(&program, "State::incr"));
    let Outcome::Diverges { at, behavior, misses } = &report.outcome else { panic!("{report:?}") };
    assert_eq!(*at, 2);
    assert_eq!(steps(behavior), [(Some(0), None, vec![]), (Some(1), incr, vec![a.clone()])]);
    let after_a = step(incr, vec![a.clone()], vec![int(1), set(vec![a.clone()])]);
    let x = Difference { path: vec![Select::Field(0)], seen: Some(int(1)), spec: Some(int(2)) };
    let why = Why::Differs {
        step: Some(step(incr, vec![b.clone()], vec![int(2), set(vec![a, b])])),
        differences: vec![x],
        candidates: 1,
        allowed: vec![],
    };
    assert_eq!(misses, &[Miss { from: Some(after_a), why }]);
    assert_eq!(report.matched, 2);
}

#[test]
fn a_step_with_other_arguments_or_none_says_so() {
    let program = load(COUNTER, "two");
    let b = atom(&program, "Proc", 1);
    // a can't increment twice, while b could.
    let report = check(
        &program,
        r#"{"state": {"x": 0}}
{"action": "incr", "args": ["a"]}
{"action": "incr", "args": ["a"]}
"#,
    );
    let Outcome::Diverges { at: 2, misses, .. } = &report.outcome else { panic!("{report:?}") };
    assert_eq!(misses.len(), 1);
    assert_eq!(misses[0].why, Why::Arguments(vec![vec![b]]));
    // Neither can once both have.
    let report = check(
        &program,
        r#"{"state": {"x": 0}}
{"action": "incr", "args": ["a"]}
{"action": "incr", "args": ["b"]}
{"action": "incr", "args": [null]}
"#,
    );
    let Outcome::Diverges { at: 3, misses, .. } = &report.outcome else { panic!("{report:?}") };
    assert_eq!(misses[0].why, Why::NotEnabled);
}

#[test]
fn a_first_line_no_initial_state_matches_diverges_there() {
    let program = load(COUNTER, "two");
    let report = check(&program, "{\"state\": {\"x\": 1}}\n");
    let x = Difference { path: vec![Select::Field(0)], seen: Some(int(1)), spec: Some(int(0)) };
    let initial = step(None, vec![], vec![int(0), set(vec![])]);
    let why =
        Why::Differs { step: Some(initial), differences: vec![x], candidates: 1, allowed: vec![] };
    assert_eq!(
        report.outcome,
        Outcome::Diverges { at: 0, behavior: vec![], misses: vec![Miss { from: None, why }] }
    );
    assert_eq!(report.matched, 0);
}

#[test]
fn a_line_without_an_action_is_any_step_or_a_stutter() {
    let program = load(COUNTER, "two");
    let a = atom(&program, "Proc", 0);
    let incr = Some(action(&program, "State::incr"));
    // The second line is a stutter, the third a step of either process.
    let report = check(
        &program,
        r#"{"state": {"x": 0}}
{"state": {"x": 0}}
{"state": {"x": 1}}
"#,
    );
    let Outcome::Matches { behavior } = &report.outcome else { panic!("{report:?}") };
    assert_eq!(
        steps(behavior),
        [(Some(0), None, vec![]), (Some(1), None, vec![]), (Some(2), incr, vec![a.clone()])]
    );
    assert_eq!(report.most, 2, "x = 1 with a done, or with b");
    // No step reaches x = 5: the closest is the first step, ahead of the stutter.
    let report = check(&program, "{\"state\": {\"x\": 0}}\n{\"state\": {\"x\": 5}}\n");
    let Outcome::Diverges { at: 1, misses, .. } = &report.outcome else { panic!("{report:?}") };
    let x = Difference { path: vec![Select::Field(0)], seen: Some(int(5)), spec: Some(int(1)) };
    let first = step(incr, vec![a.clone()], vec![int(1), set(vec![a])]);
    assert_eq!(
        misses[0].why,
        Why::Differs { step: Some(first), differences: vec![x], candidates: 3, allowed: vec![] }
    );
    // A stutter that differs is the closest when no step comes closer.
    let report = check(
        &program,
        "{\"state\": {\"x\": 0}}\n{\"state\": {\"x\": 0, \"done\": [\"b\", \"a\"]}}\n",
    );
    let Outcome::Diverges { at: 1, misses, .. } = &report.outcome else { panic!("{report:?}") };
    let Why::Differs { step: None, differences, .. } = &misses[0].why else { panic!("{misses:?}") };
    assert_eq!(differences.len(), 1);
}

#[test]
fn hidden_steps_may_come_between_lines() {
    let program = load(CHANNEL, "lossy");
    // 1 is lost, as the inbox is empty after 2 is received.
    let text = r#"{"state": {"inbox": [], "got": [], "log": []}}
{"action": "send", "args": [1]}
{"action": "send", "args": [2]}
{"action": "recv", "args": [2], "state": {"inbox": []}}
"#;
    let trace = read(&program, text);
    let report = validate(&program, &trace, &Options::default());
    let Outcome::Diverges { at: 3, misses, .. } = &report.outcome else { panic!("{report:?}") };
    let inbox = Difference {
        path: vec![Select::Field(0)],
        seen: Some(set(vec![])),
        spec: Some(set(vec![int(1)])),
    };
    assert!(matches!(&misses[0].why, Why::Differs { differences, .. } if *differences == [inbox]));
    // With the model whose `hidden` lists the losses.
    let program = load(CHANNEL, "lossy_log");
    let lose = action(&program, "State::lose");
    let report = validate(&program, &read(&program, text), &Options::default());
    let Outcome::Matches { behavior } = &report.outcome else { panic!("{report:?}") };
    let (send, recv) = (action(&program, "State::send"), action(&program, "State::recv"));
    // The trace doesn't say when 1 was lost. The behavior found loses it before 2 is sent:
    // that is how the check first reaches the state with only 2 in flight, and it keeps each
    // state once.
    assert_eq!(
        steps(behavior),
        [
            (Some(0), None, vec![]),
            (Some(1), Some(send), vec![int(1)]),
            (None, Some(lose), vec![int(1)]),
            (Some(2), Some(send), vec![int(2)]),
            (Some(3), Some(recv), vec![int(2)]),
        ]
    );
    // Before the receipt the run could be in four states: none lost, 1, 2, or both.
    assert_eq!(report.most, 4);
    // A hidden step is never the step of a line that names another action: losing 2 leaves
    // it out of `got`, as the line says, but the line says 2 was received.
    let text = r#"{"state": {}}
{"action": "send", "args": [2]}
{"action": "recv", "args": [2], "state": {"got": []}}
"#;
    let report = validate(&program, &read(&program, text), &Options::default());
    assert!(matches!(report.outcome, Outcome::Diverges { at: 2, .. }), "{report:?}");
}

#[test]
fn hidden_steps_that_go_round_end() {
    let program = load(
        r#"
struct State { x: Int, on: Bool }
impl State {
    action init() -> State { State { x: 0, on: false } }
    action incr(self) -> State { Self { ..self, x: self.x + 1 } }
    action flip(self) -> State { Self { ..self, on: !self.on } }
    action next(self) -> State { any { self.incr(), self.flip() } }
}
model m { init = State::init; next = State::next; deadlock = false; hidden = [State::flip]; }
"#,
        "m",
    );
    let (incr, flip) = (action(&program, "State::incr"), action(&program, "State::flip"));
    let text = "{\"state\": {\"x\": 0, \"on\": false}}\n{\"action\": \"incr\", \"state\": {\"on\": true}}\n";
    let report = check(&program, text);
    let Outcome::Matches { behavior } = &report.outcome else { panic!("{report:?}") };
    assert_eq!(
        steps(behavior),
        [(Some(0), None, vec![]), (None, Some(flip), vec![]), (Some(1), Some(incr), vec![])]
    );
    // Flipping twice comes back: the states before the step are the two, once each.
    assert_eq!(report.most, 2);
}

#[test]
fn a_key_a_line_sees_is_one_the_map_has() {
    let program = load(
        r#"
type Proc;
struct State { votes: Map<Proc, Int> }
impl State {
    action init() -> State { State { votes: {} } }
    action vote(self, p: Proc) -> State { Self { ..self, votes: self.votes.update(p, 1) } }
    action next(self) -> State { any p: Proc { self.vote(p) } }
}
model m { type Proc = {a, b}; init = State::init; next = State::next; deadlock = false; }
"#,
        "m",
    );
    let (a, b) = (atom(&program, "Proc", 0), atom(&program, "Proc", 1));
    let vote = action(&program, "State::vote");
    // After a votes, the map has a key a, of any value, and no key b.
    let event = |key: &Value, line| Event {
        action: Some((vote, vec![Seen::Is(a.clone())])),
        state: Seen::Fields(vec![Seen::Keys(vec![(key.clone(), Seen::Unknown)])]),
        line,
    };
    let start = Event { action: None, state: Seen::Unknown, line: 1 };
    let trace = Trace { events: vec![start.clone(), event(&a, 2)] };
    let report = validate(&program, &trace, &Options::default());
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
    let trace = Trace { events: vec![start, event(&b, 2)] };
    let report = validate(&program, &trace, &Options::default());
    let Outcome::Diverges { at: 1, misses, .. } = &report.outcome else { panic!("{report:?}") };
    let votes_b =
        Difference { path: vec![Select::Field(0), Select::Key(b)], seen: None, spec: None };
    assert!(
        matches!(&misses[0].why, Why::Differs { differences, .. } if *differences == [votes_b])
    );
    // The same with integer keys, which don't get a slot each: the map is one word.
    let program = load(
        r#"
struct State { votes: Map<Int, Int> }
impl State {
    action init() -> State { State { votes: {} } }
    action vote(self, p: Int) -> State { Self { ..self, votes: self.votes.update(p, 1) } }
    action next(self) -> State { any p in 0..2 { self.vote(p) } }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
        "m",
    );
    let vote = action(&program, "State::vote");
    let event = |key: i64| Event {
        action: Some((vote, vec![Seen::Is(int(0))])),
        state: Seen::Fields(vec![Seen::Keys(vec![(int(key), Seen::Unknown)])]),
        line: 2,
    };
    let start = Event { action: None, state: Seen::Unknown, line: 1 };
    let report =
        validate(&program, &Trace { events: vec![start.clone(), event(0)] }, &Options::default());
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
    let report = validate(&program, &Trace { events: vec![start, event(1)] }, &Options::default());
    assert!(matches!(report.outcome, Outcome::Diverges { at: 1, .. }), "{report:?}");
}

#[test]
fn a_long_trace_grows_the_store() {
    // Each step makes three values no step made before: more than the store first holds.
    let program = load(
        r#"
struct State { x: Int, set: Set<Int>, seq: Seq<Int>, pair: (Int, Int) }
impl State {
    action init() -> State { State { x: 0, set: {}, seq: [], pair: (0, 0) } }
    action tick(self) -> State {
        Self { ..self, x: self.x + 1, set: {self.x}, seq: [self.x], pair: (self.x, 1) }
    }
    action next(self) -> State { self.tick() }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
        "m",
    );
    let tick = action(&program, "State::tick");
    let events = (0..400_000u32).map(|i| Event {
        action: (i > 0).then(|| (tick, vec![])),
        state: Seen::Unknown,
        line: i + 1,
    });
    let trace = Trace { events: events.collect() };
    let report = validate(&program, &trace, &Options::default());
    let Outcome::Matches { behavior } = &report.outcome else { panic!("{:?}", report.outcome) };
    assert_eq!(behavior.last().map(|m| &m.state.fields[0]), Some(&int(399_999)));
}

#[test]
fn an_action_that_names_no_step_is_an_error() {
    // next's steps are relay's: it calls lose, but not in tail position.
    let source = r#"
struct State { inbox: Set<Int>, got: Set<Int> }
impl State {
    action init() -> State { State { inbox: {0}, got: {} } }
    action lose(self, m: Int) -> State {
        require m in self.inbox;
        Self { ..self, inbox: self.inbox - {m} }
    }
    action relay(self) -> State {
        let s: State = self.lose(0);
        Self { ..s, got: {0} }
    }
    action next(self) -> State { self.relay() }
}
model plain { init = State::init; next = State::next; deadlock = false; }
model hiding { init = State::init; next = State::next; deadlock = false; hidden = [State::lose]; }
"#;
    let program = load(source, "hiding");
    let report = check(&program, "{\"state\": {}}\n");
    let Outcome::Error { message, at: None, .. } = &report.outcome else { panic!("{report:?}") };
    assert!(
        message.starts_with("hidden lists State::lose, which names no step of next"),
        "{message}"
    );
    let program = load(source, "plain");
    let report = check(&program, "{\"state\": {}}\n{\"action\": \"State::lose\", \"args\": [0]}\n");
    let Outcome::Error { message, at: Some(1), .. } = &report.outcome else { panic!("{report:?}") };
    assert!(message.starts_with("line 2: State::lose names no step of next"), "{message}");
    let report = check(&program, "{\"state\": {}}\n{\"action\": \"State::relay\"}\n");
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
}

#[test]
fn a_line_may_see_parts_of_maps_sequences_and_structs() {
    let program = load(CHANNEL, "lossy");
    let report = check(
        &program,
        r#"{"state": {}}
{"action": "send", "args": [2], "state": {"log[0]": 2}}
{"action": "send", "args": [0], "state": {"log[1]": 0, "inbox": [0, 2]}}
"#,
    );
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
    // A position past the sequence's end is one it lacks.
    let report = check(
        &program,
        r#"{"state": {}}
{"action": "send", "args": [2], "state": {"log[1]": 2}}
"#,
    );
    let Outcome::Diverges { at: 1, misses, .. } = &report.outcome else { panic!("{report:?}") };
    let log = Difference {
        path: vec![Select::Field(2), Select::Item(1)],
        seen: Some(int(2)),
        spec: None,
    };
    assert!(matches!(&misses[0].why, Why::Differs { differences, .. } if *differences == [log]));
}

#[test]
fn a_map_with_a_slot_per_key_matches_by_key_or_whole() {
    let program = lost_update();
    let (a, b) = (Value::Atom(PROC, 0), Value::Atom(PROC, 1));
    let pc = |p: u32| Value::Ctor(PC, p, vec![]);
    let map = |x: Value, y: Value| Value::Map(vec![(b.clone(), y), (a.clone(), x)]);
    let fields = |x: Seen, pcs: Seen, regs: Seen| Seen::Fields(vec![x, pcs, regs]);
    let event = |i: u32, action: Option<(u32, Vec<Seen>)>, state: Seen| Event {
        action: action.map(|(a, args)| (ActionId(a), args)),
        state,
        line: i + 1,
    };
    let is = Seen::Is;
    let trace = Trace {
        events: vec![
            event(0, None, fields(is(int(0)), is(map(pc(READ), pc(READ))), Seen::Unknown)),
            event(
                1,
                Some((1, vec![is(b.clone())])),
                fields(Seen::Unknown, Seen::Keys(vec![(b.clone(), is(pc(WRITE)))]), Seen::Unknown),
            ),
            event(
                2,
                Some((1, vec![Seen::Unknown])),
                fields(
                    Seen::Unknown,
                    is(map(pc(WRITE), pc(WRITE))),
                    Seen::Keys(vec![(a.clone(), is(int(0)))]),
                ),
            ),
        ],
    };
    let report = validate(&program, &trace, &Options::default());
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
    // pc[a] is Write after b reads, not Done.
    let mut wrong = trace.clone();
    wrong.events[1].state =
        fields(Seen::Unknown, Seen::Keys(vec![(a.clone(), is(pc(DONE)))]), Seen::Unknown);
    let report = validate(&program, &wrong, &Options::default());
    let Outcome::Diverges { at: 1, misses, .. } = &report.outcome else { panic!("{report:?}") };
    let pc_a = Difference {
        path: vec![Select::Field(1), Select::Key(a)],
        seen: Some(pc(DONE)),
        spec: Some(pc(READ)),
    };
    assert!(matches!(&misses[0].why, Why::Differs { differences, .. } if *differences == [pc_a]));
}

#[test]
fn a_trace_that_says_too_little_stops_with_an_error() {
    let program = load(CHANNEL, "lossy");
    let options = Options { max_states: 3, ..Options::default() };
    let trace = read(&program, "{\"state\": {}}\n{\"state\": {}}\n");
    let report = validate(&program, &trace, &options);
    let Outcome::Error { message, at: Some(1), .. } = &report.outcome else { panic!("{report:?}") };
    assert!(message.contains("more than 3 states at line 2"), "{message}");
}

#[test]
fn a_spec_that_fails_is_an_error_at_its_line() {
    let program = load(
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 1 } }
    action halve(self) -> State { Self { ..self, x: 10 / (self.x - 1) } }
    action next(self) -> State { self.halve() }
}
model m { init = State::init; next = State::next; }
"#,
        "m",
    );
    let report = check(&program, "{\"state\": {\"x\": 1}}\n{\"state\": {}}\n");
    let Outcome::Error { message, at: Some(1), behavior, .. } = &report.outcome else {
        panic!("{report:?}")
    };
    assert!(message.contains("zero"), "{message}");
    assert_eq!(behavior.len(), 1, "the initial state the step failed from");
}

#[test]
fn a_state_outside_its_types_is_an_error() {
    let program = load(
        r#"
struct State { x: 0..=1, m: Map<0..=1, Int> }
impl State {
    action init() -> State { State { x: 0, m: {} } }
    action up(self) -> State { Self { ..self, x: self.x + 1 } }
    action put(self, k: Int) -> State { Self { ..self, m: self.m.update(k, 1) } }
    action next(self) -> State { any { self.up(), any k in 0..3 { self.put(k) } } }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
        "m",
    );
    // x = 2 is outside 0..=1.
    let report =
        check(&program, "{\"state\": {\"x\": 0}}\n{\"action\": \"up\"}\n{\"action\": \"up\"}\n");
    let Outcome::Error { message, at: Some(2), behavior, .. } = &report.outcome else {
        panic!("{report:?}")
    };
    assert!(message.contains("line 3 is outside its type State.x: 0..=1"), "{message}");
    assert_eq!(behavior.len(), 2);
    // A key outside the map's key type.
    let report = check(&program, "{\"state\": {}}\n{\"action\": \"put\", \"args\": [2]}\n");
    let Outcome::Error { message, at: Some(1), .. } = &report.outcome else { panic!("{report:?}") };
    assert!(message.contains("outside its type State.m"), "{message}");
    // A map with a key outside the key type is no state's.
    let outside = Value::Map(vec![(int(5), int(1))]);
    let start = Event {
        action: None,
        state: Seen::Fields(vec![Seen::Unknown, Seen::Is(outside)]),
        line: 1,
    };
    let report = validate(&program, &Trace { events: vec![start] }, &Options::default());
    assert!(matches!(report.outcome, Outcome::Diverges { at: 0, .. }), "{report:?}");
    // A step outside its types that the line doesn't match is no behavior's.
    let report = check(&program, "{\"state\": {}}\n{\"action\": \"put\", \"args\": [1]}\n");
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
}

/// A spec with a field of each kind of type, for events whose values are of another kind.
const KINDS: &str = r#"
type Proc;
type Light = | Off | On(Int)
struct Pt { a: Int, b: Bool }
struct State {
    x: 0..=1000000,
    s: Set<0..=3>,
    o: Option<Int>,
    l: Light,
    p: Pt,
    m: Map<Proc, Int>,
    q: Seq<Int>,
    t: (Int, Bool),
    w: Proc,
}
impl State {
    action init() -> State {
        State {
            x: 0, s: {1}, o: None, l: Off, p: Pt { a: 0, b: false },
            m: { p -> 0 for p: Proc }, q: [], t: (0, false), w: choose p: Proc { true },
        }
    }
    action bump(self, p: Proc) -> State {
        Self { ..self, x: self.x + 1, m: self.m.update(p, self.m[p] + 1) }
    }
    action next(self) -> State { any p: Proc { self.bump(p) } }
}
model m { type Proc = {a, b}; init = State::init; next = State::next; deadlock = false; }
"#;

/// An event is a public type: anyone can put a value of any kind in any field. The engine
/// reads a field's word by the field's type, so a Bool where the state has an integer was
/// looked up in the store as an entry (the audit's P1-AG: a crash, or another value's words).
/// Such an event is refused when it is read, with what was expected, by `validate` and by a
/// session, which is left as it was. The front end never makes one.
#[test]
fn a_value_of_another_kind_than_its_place_is_refused_not_read() {
    let program = load(KINDS, "m");
    let ty = |name: &str| {
        let found = program.types.iter().position(|t| t.name == name);
        spock_ir::TypeId(found.unwrap_or_else(|| panic!("no type {name}")) as u32)
    };
    let (light, pt) = (ty("Light"), ty("Pt"));
    let other = Value::Bool(true);
    // The fields, in order, each with values that aren't of its type and what the error says
    // it found.
    let wrong: [(&str, Vec<(Value, &str)>); 9] = [
        ("0..=1000000", vec![(other.clone(), "true"), (set(vec![int(1)]), "a set")]),
        ("Set<0..=3>", vec![(other.clone(), "true"), (set(vec![other.clone()]), "a set")]),
        ("Option<Int>", vec![(int(3), "3"), (Value::Ctor(light, 0, vec![]), "a constructor")]),
        (
            "Light",
            vec![
                (int(3), "3"),
                // A constructor the type lacks, and one with a payload of another kind.
                (Value::Ctor(light, 7, vec![]), "a constructor"),
                (Value::Ctor(light, 1, vec![other.clone()]), "a constructor"),
                (Value::Ctor(light, 1, vec![]), "a constructor"),
            ],
        ),
        (
            "Pt",
            vec![
                (Value::Tuple(vec![int(0), other.clone()]), "a tuple"),
                (Value::Struct(pt, vec![int(0)]), "a struct"),
                (Value::Struct(pt, vec![other.clone(), other.clone()]), "a struct"),
            ],
        ),
        (
            "Map<Proc, Int>",
            vec![
                (set(vec![]), "a set"),
                (Value::Map(vec![(int(0), int(0))]), "a map"),
                (Value::Map(vec![(atom(&program, "Proc", 0), other.clone())]), "a map"),
            ],
        ),
        ("Seq<Int>", vec![(set(vec![]), "a set"), (Value::Seq(vec![other.clone()]), "a sequence")]),
        (
            "(Int, Bool)",
            vec![
                (Value::Tuple(vec![int(0)]), "a tuple"),
                (Value::Tuple(vec![int(0), int(1)]), "a tuple"),
            ],
        ),
        (
            "Proc",
            vec![
                (int(0), "0"),
                // An atom the type lacks, and one of another type.
                (atom(&program, "Proc", 2), "an atom"),
                (Value::Atom(pt, 0), "an atom"),
            ],
        ),
    ];
    let fields = wrong.len();
    let start = Event { action: None, state: Seen::Unknown, line: 1 };
    let saw = |field: usize, seen: Seen| {
        let mut parts = vec![Seen::Unknown; fields];
        parts[field] = seen;
        Event { action: None, state: Seen::Fields(parts), line: 2 }
    };
    let refusal =
        |ty: &str, found: &str| format!("line 2: expected a value of {ty}, found {found}");
    let mut events = Vec::new();
    for (field, (ty, values)) in wrong.iter().enumerate() {
        for (value, found) in values {
            events.push((saw(field, Seen::Is(value.clone())), refusal(ty, found)));
        }
    }
    // A key of another kind than the map's keys, and parts of another kind inside a struct,
    // a tuple and a sequence the event saw only some of.
    let keys = Seen::Keys(vec![(int(0), Seen::Unknown)]);
    events.push((saw(5, keys), refusal("Proc", "0")));
    let part = Seen::Fields(vec![Seen::Unknown, Seen::Is(int(1))]);
    events.push((saw(4, part.clone()), refusal("Bool", "1")));
    events.push((saw(7, part), refusal("Bool", "1")));
    events.push((saw(6, Seen::Items(vec![(0, Seen::Is(other.clone()))])), refusal("Int", "true")));
    // An argument of another kind than its parameter.
    let bump = action(&program, "State::bump");
    let call =
        Event { action: Some((bump, vec![Seen::Is(int(0))])), state: Seen::Unknown, line: 2 };
    events.push((call, refusal("Proc", "0")));

    let options = Options::default();
    let mut session = Session::open(&program, &options).expect("it compiles");
    assert_eq!(session.push(&start), Ok(1));
    for (event, refused) in &events {
        let trace = Trace { events: vec![start.clone(), event.clone()] };
        let report = validate(&program, &trace, &options);
        let Outcome::Error { message, at: Some(1), .. } = &report.outcome else {
            panic!("{event:?}: {report:?}")
        };
        assert_eq!(message, refused, "{event:?}");
        // A session refuses it alike, and goes on as if it hadn't come.
        let report = session.push(event).expect_err("a value of another kind");
        let Outcome::Error { message, .. } = &report.outcome else { panic!("{report:?}") };
        assert_eq!(message, refused, "{event:?}");
        assert_eq!(session.matched(), 1);
    }
    // Values of the right kinds are read as before: the state after one step, whole.
    let spock_ir::Type::Def(option) = program.ty(program.state_fields()[2].ty) else {
        panic!("Option<Int> is a variant")
    };
    let a = atom(&program, "Proc", 0);
    let b = atom(&program, "Proc", 1);
    let whole = vec![
        int(1),
        set(vec![int(1)]),
        Value::Ctor(*option, 0, vec![]),
        Value::Ctor(light, 0, vec![]),
        Value::Struct(pt, vec![int(0), Value::Bool(false)]),
        Value::Map(vec![(a.clone(), int(1)), (b, int(0))]),
        Value::Seq(vec![]),
        Value::Tuple(vec![int(0), Value::Bool(false)]),
        a.clone(),
    ];
    let step = Event {
        action: Some((bump, vec![Seen::Is(a)])),
        state: Seen::Fields(whole.into_iter().map(Seen::Is).collect()),
        line: 2,
    };
    assert_eq!(session.push(&step), Ok(1));
    assert_eq!(session.matched(), 2);
}

#[test]
fn a_state_two_steps_reach_is_kept_once() {
    // Two actions take the same step.
    let program = load(
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action up(self) -> State { Self { ..self, x: self.x + 1 } }
    action inc(self) -> State { Self { ..self, x: self.x + 1 } }
    action next(self) -> State { any { self.up(), self.inc() } }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
        "m",
    );
    let report = check(&program, "{\"state\": {}}\n{\"state\": {\"x\": 1}}\n");
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
    assert_eq!(report.most, 1);
    // A step that changes nothing reaches the state a stutter does.
    let program = load(
        r#"
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action stay(self) -> State { Self { ..self, x: self.x } }
    action next(self) -> State { self.stay() }
}
model m { init = State::init; next = State::next; deadlock = false; }
"#,
        "m",
    );
    let report = check(&program, "{\"state\": {}}\n{\"state\": {}}\n");
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
    assert_eq!(report.most, 1);
    // From init, a then b and b then a both reach x = 2 with both done.
    let program = load(COUNTER, "two");
    let report = check(&program, "{\"state\": {}}\n{\"state\": {}}\n{\"state\": {\"x\": 2}}\n");
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
    // The second event leaves 3 states: the initial one, a done, or b done. The third, only
    // the state with both done.
    assert_eq!(report.most, 3);
    let program = load(CHANNEL, "lossy_log");
    let options = Options { max_states: 6, ..Options::default() };
    // Losing 1 then 2, or 2 then 1, reaches the same state: the states before the last
    // event hold it once.
    let text = "{\"state\": {}}\n{\"action\": \"send\", \"args\": [1]}\n{\"action\": \"send\", \"args\": [2]}\n{\"state\": {\"inbox\": []}}\n";
    let report = validate(&program, &read(&program, text), &options);
    assert!(matches!(report.outcome, Outcome::Matches { .. }), "{report:?}");
    assert_eq!(report.most, 4, "none lost, 1 lost, 2 lost, both lost");
    // Hidden steps alone can pass the limit.
    let options = Options { max_states: 3, ..Options::default() };
    let report = validate(&program, &read(&program, text), &options);
    let Outcome::Error { message, at: Some(3), .. } = &report.outcome else { panic!("{report:?}") };
    assert!(message.contains("more than 3 states"), "{message}");
}

/// A brute-force model of `common::lost_update`, in Rust: states, steps, and whether a trace
/// matches, searched over every path without sets of states.
mod brute {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct S {
        pub x: i64,
        pub pc: [u32; 2],
        pub reg: [i64; 2],
    }

    pub const INIT: S = S { x: 0, pc: [READ, READ], reg: [0, 0] };

    /// Each step from `s`: its action (1 read, 2 write), its process, and where it goes.
    pub fn steps(s: S) -> Vec<(u32, u32, S)> {
        let mut out = Vec::new();
        for p in 0..2 {
            let i = p as usize;
            if s.pc[i] == READ {
                let mut t = s;
                t.pc[i] = WRITE;
                t.reg[i] = s.x;
                out.push((1, p, t));
            }
            if s.pc[i] == WRITE {
                let mut t = s;
                t.x = s.reg[i] + 1;
                t.pc[i] = DONE;
                out.push((2, p, t));
            }
        }
        out
    }

    pub fn fields(s: S) -> Vec<Value> {
        let map = |f: &dyn Fn(usize) -> Value| {
            Value::Map(vec![(Value::Atom(PROC, 0), f(0)), (Value::Atom(PROC, 1), f(1))])
        };
        vec![
            Value::Int(s.x),
            map(&|i| Value::Ctor(PC, s.pc[i], vec![])),
            map(&|i| Value::Int(s.reg[i])),
        ]
    }

    /// Whether two values are equal, in any order of their sets and maps.
    fn same(a: &Value, b: &Value) -> bool {
        match (a, b) {
            (Value::Map(x), Value::Map(y)) => {
                x.len() == y.len()
                    && x.iter().all(|(k, v)| y.iter().any(|(l, w)| same(k, l) && same(v, w)))
            }
            (Value::Set(x), Value::Set(y)) => {
                x.len() == y.len() && x.iter().all(|v| y.iter().any(|w| same(v, w)))
            }
            _ => a == b,
        }
    }

    pub fn sees(seen: &Seen, v: &Value) -> bool {
        match (seen, v) {
            (Seen::Unknown, _) => true,
            (Seen::Is(w), v) => same(w, v),
            (Seen::Fields(parts), Value::Struct(_, vs) | Value::Tuple(vs)) => {
                parts.len() == vs.len() && parts.iter().zip(vs).all(|(p, v)| sees(p, v))
            }
            (Seen::Keys(keys), Value::Map(pairs)) => keys.iter().all(|(k, s)| {
                pairs.iter().find(|(l, _)| same(k, l)).is_some_and(|(_, v)| sees(s, v))
            }),
            _ => false,
        }
    }

    fn state_sees(event: &Event, s: S) -> bool {
        sees(&event.state, &Value::Struct(STATE, fields(s)))
    }

    /// Whether the step `(action, p)` from `s` to `t` matches `event`.
    pub fn step_sees(event: &Event, step: Option<(u32, u32)>, t: S) -> bool {
        let named = match (&event.action, step) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some((id, args)), Some((action, p))) => {
                id.0 == action && sees(&args[0], &Value::Atom(PROC, p))
            }
        };
        named && state_sees(event, t)
    }

    /// Whether `s` satisfies `common::lost_update`'s invariant.
    pub fn invariant(s: S) -> bool {
        !(s.pc[0] == DONE && s.pc[1] == DONE) || s.x == 2
    }

    #[derive(Debug, PartialEq, Eq)]
    pub enum Expected {
        Matches,
        Invariant(usize),
        Diverges(usize),
    }

    /// What checking `events` against `common::lost_update` must find.
    pub fn expected(events: &[Event], hidden: Option<u32>, max_hidden: Option<usize>) -> Expected {
        if !state_sees(&events[0], INIT) {
            return Expected::Diverges(0);
        }
        if !invariant(INIT) {
            return Expected::Invariant(0);
        }
        let mut states = vec![INIT];
        for (i, event) in events.iter().enumerate().skip(1) {
            let mut closure: Vec<(S, usize)> = states.iter().map(|&s| (s, 0)).collect();
            let mut seen: Vec<S> = states.clone();
            let mut after = Vec::new();
            let mut idx = 0;
            while idx < closure.len() {
                let (s, depth) = closure[idx];
                idx += 1;
                let can_hide = hidden.is_some() && max_hidden.is_none_or(|limit| depth < limit);
                if event.action.is_none() && state_sees(event, s) && !after.contains(&s) {
                    after.push(s);
                }
                for (action, p, t) in steps(s) {
                    let is_hidden = can_hide && Some(action) == hidden;
                    let matches = step_sees(event, Some((action, p)), t);
                    if !is_hidden && !matches {
                        continue;
                    }
                    if !invariant(t) {
                        return Expected::Invariant(i);
                    }
                    if is_hidden && !seen.contains(&t) {
                        seen.push(t);
                        closure.push((t, depth + 1));
                    }
                    if matches && !after.contains(&t) {
                        after.push(t);
                    }
                }
            }
            if after.is_empty() {
                return Expected::Diverges(i);
            }
            states = after;
        }
        Expected::Matches
    }
}

/// A small, deterministic random number generator: the tests don't depend on a crate.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }
}

/// What an event sees of `v`: all of it, nothing, or for a map, some keys, in any order.
fn seen_of(rng: &mut Rng, v: &Value) -> Seen {
    match v {
        _ if rng.chance(30) => Seen::Unknown,
        Value::Map(pairs) if rng.chance(50) => {
            let mut keys: Vec<_> = pairs
                .iter()
                .filter(|_| rng.chance(60))
                .map(|(k, v)| (k.clone(), Seen::Is(v.clone())))
                .collect();
            if rng.chance(50) {
                keys.reverse();
            }
            Seen::Keys(keys)
        }
        Value::Map(pairs) if rng.chance(50) => {
            Seen::Is(Value::Map(pairs.iter().rev().cloned().collect()))
        }
        v => Seen::Is(v.clone()),
    }
}

/// A random trace of `brute`'s model: a walk, seen in part, maybe with one event changed.
fn random_trace(rng: &mut Rng) -> Vec<Event> {
    let fields_seen = |rng: &mut Rng, s: brute::S| {
        Seen::Fields(brute::fields(s).iter().map(|v| seen_of(rng, v)).collect())
    };
    let mut s = brute::INIT;
    let mut events = vec![Event { action: None, state: fields_seen(rng, s), line: 1 }];
    for line in 2..2 + rng.below(6) as u32 {
        let steps = brute::steps(s);
        let action = if steps.is_empty() || rng.chance(10) {
            None
        } else {
            let (action, p, t) = steps[rng.below(steps.len() as u64) as usize];
            s = t;
            if rng.chance(70) {
                let arg =
                    if rng.chance(70) { Seen::Is(Value::Atom(PROC, p)) } else { Seen::Unknown };
                Some((ActionId(action), vec![arg]))
            } else {
                None
            }
        };
        events.push(Event { action, state: fields_seen(rng, s), line });
    }
    if rng.chance(50) {
        let i = rng.below(events.len() as u64) as usize;
        let event = &mut events[i];
        match rng.below(3) {
            0 if i > 0 => {
                event.action = Some((
                    ActionId(1 + rng.below(2) as u32),
                    vec![Seen::Is(Value::Atom(PROC, rng.below(2) as u32))],
                ));
            }
            _ => {
                let Seen::Fields(parts) = &mut event.state else { unreachable!() };
                parts[0] = Seen::Is(Value::Int(rng.below(3) as i64));
            }
        }
    }
    events
}

/// Checks that `behavior` is one of `brute`'s model that matches `events`: each state is a
/// step or a stutter from the one before, hidden or matching its event.
fn assert_witness(events: &[Event], behavior: &[Matched], hidden: Option<u32>) {
    let state = |m: &Matched| {
        let [Value::Int(x), Value::Map(pcs), Value::Map(regs)] = &m.state.fields[..] else {
            panic!("{m:?}")
        };
        let pc = |i: usize| match &pcs[i].1 {
            Value::Ctor(_, c, _) => *c,
            v => panic!("{v:?}"),
        };
        let reg = |i: usize| match &regs[i].1 {
            Value::Int(n) => *n,
            v => panic!("{v:?}"),
        };
        brute::S { x: *x, pc: [pc(0), pc(1)], reg: [reg(0), reg(1)] }
    };
    assert_eq!(behavior[0].event, Some(0));
    assert_eq!(state(&behavior[0]), brute::INIT);
    let mut next = 1;
    for pair in behavior.windows(2) {
        let (s, t) = (state(&pair[0]), state(&pair[1]));
        let step = pair[1].state.action.map(|a| {
            let [Value::Atom(_, p)] = &pair[1].state.args[..] else { panic!("{pair:?}") };
            (a.0, *p)
        });
        match step {
            None => assert_eq!(s, t, "a stutter"),
            Some((a, p)) => assert!(brute::steps(s).contains(&(a, p, t)), "a step: {pair:?}"),
        }
        match pair[1].event {
            None => assert_eq!(step.map(|(a, _)| a), hidden, "a hidden step"),
            Some(e) => {
                assert_eq!(e, next);
                assert!(brute::step_sees(&events[e], step, t), "it matches event {e}");
                next += 1;
            }
        }
    }
    assert_eq!(next, events.len());
}

#[test]
fn the_answer_is_the_brute_force_one_on_random_traces() {
    let program = lost_update();
    // The same model, with its reads hidden: any number of them may come between events.
    let mut reads_hidden = lost_update();
    reads_hidden.model.hidden = vec![ActionId(1)];
    let mut rng = Rng(0x5eed_f00d);
    let (mut matches, mut diverges, mut violated) = (0, 0, 0);
    for case in 0..1000 {
        let events = random_trace(&mut rng);
        // Every third case hides the reads.
        let hidden = (case % 3 == 2).then_some(1);
        let program = if hidden.is_some() { &reads_hidden } else { &program };
        let trace = Trace { events: events.clone() };
        let report = validate(program, &trace, &Options::default());
        let expected = brute::expected(&events, hidden, None);
        match (&report.outcome, expected) {
            (Outcome::Matches { behavior }, brute::Expected::Matches) => {
                assert_eq!(report.matched, events.len(), "case {case}");
                assert_witness(&events, behavior, hidden);
                matches += 1;
            }
            (Outcome::Diverges { at, behavior, misses }, brute::Expected::Diverges(exp)) => {
                assert_eq!(*at, exp, "case {case}");
                assert_eq!(report.matched, exp, "case {case}");
                assert!(!misses.is_empty());
                if *at > 0 {
                    assert_witness(&events[..*at], behavior, hidden);
                }
                diverges += 1;
            }
            (
                Outcome::InvariantViolated { name, at, behavior },
                brute::Expected::Invariant(exp),
            ) => {
                assert_eq!(name, "no_lost_update", "case {case}");
                assert_eq!(*at, exp, "case {case}");
                assert_eq!(report.matched, exp, "case {case}");
                let last = behavior.last().expect("violating state");
                if last.event.is_some() {
                    assert_witness(&events[..=*at], behavior, hidden);
                } else {
                    assert_witness(&events[..*at], &behavior[..behavior.len() - 1], hidden);
                }
                assert!(
                    !brute::invariant(decode_s(&last.state.fields)),
                    "case {case}: last state satisfies invariant"
                );
                violated += 1;
            }
            (other, exp) => panic!("case {case}: expected {exp:?}, got {other:?}"),
        }
    }
    // Every outcome comes up often enough to mean something.
    assert!(
        matches > 100 && diverges > 100 && violated > 20,
        "{matches} matches, {diverges} diverges, {violated} violated"
    );
}

/// What a report says, but for the time it took.
fn answer(report: Report) -> (usize, usize, u64, Outcome) {
    (report.matched, report.most, report.generated, report.outcome)
}

/// An event that sees nothing: any initial state, or any step or a stutter.
fn open(line: u32) -> Event {
    Event { action: None, state: Seen::Unknown, line }
}

#[test]
fn a_session_answers_an_event_at_a_time_as_validate_does_the_trace() {
    let program = lost_update();
    let mut reads_hidden = lost_update();
    reads_hidden.model.hidden = vec![ActionId(1)];
    let mut rng = Rng(0xfeed_5e55);
    let (mut matched, mut refused) = (0, 0);
    for case in 0..300 {
        let events = random_trace(&mut rng);
        let program = if case % 3 == 2 { &reads_hidden } else { &program };
        let whole = validate(program, &Trace { events: events.clone() }, &Options::default());
        let mut session = Session::open(program, &Options::default()).expect("it compiles");
        let stopped = events.iter().enumerate().find_map(|(i, event)| match session.push(event) {
            Ok(states) => {
                assert!(states > 0, "case {case}: event {i} leaves no states");
                None
            }
            Err(report) => Some((i, report)),
        });
        let Some((i, report)) = stopped else {
            let Outcome::Matches { behavior } = &whole.outcome else { panic!("case {case}") };
            assert_eq!(session.matched(), events.len(), "case {case}");
            assert_eq!(&session.behavior().expect("a stack"), behavior, "case {case}");
            assert_eq!(
                session.covered_actions(),
                behavior.iter().filter_map(|step| step.state.action).collect(),
                "case {case}"
            );
            matched += 1;
            continue;
        };
        // The event refused is the one the whole trace stops at, for the same reason.
        assert_eq!(answer(report), answer(whole), "case {case}");
        assert_eq!(session.matched(), i, "case {case}");
        // And the session is as it was before it: it takes the next event as a session that
        // never saw the refused one does.
        let mut fresh = Session::open(program, &Options::default()).expect("it compiles");
        for event in &events[..i] {
            fresh.push(event).expect("it took them before");
        }
        let next = open(events[i].line);
        assert_eq!(session.push(&next).map_err(answer), fresh.push(&next).map_err(answer));
        let (ours, theirs) = (session.behavior(), fresh.behavior());
        assert_eq!(ours.expect("a stack"), theirs.expect("a stack"), "case {case}");
        refused += 1;
    }
    assert!(matched > 30 && refused > 30, "{matched} matched, {refused} refused");
}

#[test]
fn a_refusal_can_only_narrow_the_existing_frontier() {
    let program = load(COUNTER, "two");
    let events = read(
        &program,
        r#"{"state": {"x": 0, "done": []}}
{"state": {"x": 0}}
{"state": {"x": 1}}
"#,
    )
    .events;
    let mut session = Session::open(&program, &Options::default()).unwrap();
    assert!(session.push_stutter(&events[0]).is_err());
    assert_eq!(session.push(&events[0]), Ok(1));
    assert_eq!(session.push_stutter(&events[1]), Ok(1));
    let refused = session.push_stutter(&events[2]).expect_err("a refusal cannot increment");
    assert!(matches!(refused.outcome, Outcome::Diverges { at: 2, .. }));
    assert_eq!(session.matched(), 2);
    assert!(session.covered_actions().is_empty());
    // An ordinary unnamed observation of the same state can take either increment.
    assert_eq!(session.push(&events[2]), Ok(2));
}

#[test]
fn an_event_a_session_refuses_leaves_it_as_it_was() {
    let program = load(COUNTER, "two");
    let events = read(
        &program,
        r#"{"state": {"x": 0, "done": []}}
{"action": "incr", "args": ["a"], "state": {"x": 1}}
{"action": "incr", "args": ["b"], "state": {"x": 1}}
{"action": "incr", "args": ["b"], "state": {"x": 2}}
"#,
    )
    .events;
    let mut session = Session::open(&program, &Options::default()).expect("it compiles");
    assert_eq!(session.behavior().expect("a stack"), []);
    assert_eq!(session.push(&events[0]), Ok(1));
    assert_eq!(session.push(&events[1]), Ok(1));
    // The lost update: b's increment can't leave x at 1.
    let refused = session.push(&events[2]).expect_err("x can't stay at 1");
    let Outcome::Diverges { at: 2, .. } = refused.outcome else { panic!("{refused:?}") };
    assert_eq!(session.matched(), 2);
    // The step the system takes instead is one the spec allows.
    assert_eq!(session.push(&events[3]), Ok(1));
    let whole = check(
        &program,
        r#"{"state": {"x": 0, "done": []}}
{"action": "incr", "args": ["a"], "state": {"x": 1}}
{"action": "incr", "args": ["b"], "state": {"x": 2}}
"#,
    );
    let Outcome::Matches { behavior } = whole.outcome else { panic!("{whole:?}") };
    assert_eq!(session.behavior().expect("a stack"), behavior);
    assert_eq!(session.matched(), 3);
}

/// A model whose invariant is nested 5,000 deep: compiling it, and checking a state against
/// it, recurse deeper than a test's thread has stack for.
fn nested_deep() -> Program {
    let inv: Vec<String> = (0..5_000).map(|i| format!("self.x == {}", i % 2)).collect();
    let source = format!(
        "struct State {{ x: 0..=1, k: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0, k: 0 }} }}
    action b(self) -> State {{ require self.k < 1; Self {{ ..self, k: 1 }} }}
    fn inv(self) -> Bool {{ {} }}
}}
model m {{ init = State::init; next = State::b; invariants = [State::inv]; deadlock = false; }}",
        inv.join(" || ")
    );
    load(&source, "m")
}

#[test]
fn a_session_on_a_spec_nested_deep_runs_on_a_big_stack() {
    let mut session = Session::open(&nested_deep(), &Options::default()).expect("it compiles");
    assert_eq!(session.push(&open(1)), Ok(1));
    // A stutter, or the step to k = 1.
    assert_eq!(session.push(&open(2)), Ok(2));
    assert_eq!(session.behavior().expect("a stack").len(), 2);
}

#[test]
fn a_session_runs_on_a_big_stack_whatever_stack_its_caller_has() {
    // A caller with 64 KiB of stack, which the spec's recursion would overflow at once: the
    // session's calls run on a big stack, not the caller's.
    let program = nested_deep();
    std::thread::Builder::new()
        .stack_size(64 << 10)
        .spawn(move || {
            let mut session = Session::open(&program, &Options::default()).expect("it compiles");
            assert_eq!(session.push(&open(1)), Ok(1));
            assert_eq!(session.push(&open(2)), Ok(2));
            assert_eq!(session.behavior().expect("a stack").len(), 2);
        })
        .expect("a thread")
        .join()
        .expect("the session's calls ran on a big stack");
}

#[test]
fn a_session_runs_on_a_big_stack_on_any_thread() {
    // Opened on one thread, pushed on another, and asked for its behavior on the first: each
    // call runs on a big stack, whichever thread makes it.
    let mut session = Session::open(&nested_deep(), &Options::default()).expect("it compiles");
    assert_eq!(session.push(&open(1)), Ok(1));
    let mut session = std::thread::spawn(move || {
        assert_eq!(session.push(&open(2)), Ok(2));
        session
    })
    .join()
    .expect("a push on another thread");
    assert_eq!(session.behavior().expect("a stack").len(), 2);
}

fn decode_s(fields: &[Value]) -> brute::S {
    let Value::Int(x) = fields[0] else { panic!("x") };
    let Value::Map(pc_map) = &fields[1] else { panic!("pc") };
    let Value::Map(reg_map) = &fields[2] else { panic!("reg") };
    let mut pc = [0; 2];
    for (k, v) in pc_map {
        let (Value::Atom(_, p), Value::Ctor(_, c, _)) = (k, v) else { panic!("pc entry") };
        pc[*p as usize] = *c;
    }
    let mut reg = [0; 2];
    for (k, v) in reg_map {
        let (Value::Atom(_, p), Value::Int(n)) = (k, v) else { panic!("reg entry") };
        reg[*p as usize] = *n;
    }
    brute::S { x, pc, reg }
}

#[test]
fn an_invariant_violated_on_an_initial_state_reports_line_1() {
    let program = load(
        r#"
        struct State { x: Int }
        impl State {
            action init() -> State { any x in 0..=1 { State { x } } }
            action next(self) -> State { self }
            fn positive(self) -> Bool { self.x > 0 }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::positive];
        }
        "#,
        "m",
    );
    // Line 1 pins x = 1: the violating initial state x = 0 does not match, so the trace passes.
    let ok = check(&program, r#"{"state":{"x":1}}"#);
    assert!(matches!(ok.outcome, Outcome::Matches { .. }), "{ok:?}");

    // Line 1 sees x = 0: violates `State::positive` at event 0.
    let bad = check(&program, r#"{"state":{"x":0}}"#);
    assert_eq!(bad.matched, 0);
    let Outcome::InvariantViolated { name, at, behavior } = bad.outcome else {
        panic!("expected InvariantViolated, got {:?}", bad.outcome);
    };
    assert_eq!(name, "State::positive");
    assert_eq!(at, 0);
    assert_eq!(behavior.len(), 1);
    assert_eq!(behavior[0].event, Some(0));
    assert_eq!(behavior[0].state.fields, vec![int(0)]);
}

#[test]
fn an_invariant_violated_on_an_event_or_hidden_step_stops_there() {
    let program = load(
        r#"
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action step(self) -> State { State { x: self.x + 1 } }
            action bump(self) -> State { State { x: self.x + 2 } }
            action next(self) -> State { any { self.step(), self.bump() } }
            fn small(self) -> Bool { self.x <= 1 }
        }
        model m {
            init = State::init;
            next = State::next;
            hidden = [State::bump];
            invariants = [State::small];
        }
        "#,
        "m",
    );
    // Hidden `bump` from x = 0 reaches x = 2, violating `State::small` before line 2.
    let report = check(
        &program,
        r#"{"state":{"x":0}}
{"action":"step","state":{"x":1}}"#,
    );
    assert_eq!(report.matched, 1);
    let Outcome::InvariantViolated { name, at, behavior } = report.outcome else {
        panic!("expected InvariantViolated, got {:?}", report.outcome);
    };
    assert_eq!(name, "State::small");
    assert_eq!(at, 1);
    assert_eq!(behavior.len(), 2);
    assert_eq!(behavior[0].event, Some(0));
    assert_eq!(behavior[1].event, None);
    assert_eq!(behavior[1].state.action, Some(action(&program, "State::bump")));
    assert_eq!(behavior[1].state.fields, vec![int(2)]);
}

#[test]
fn a_step_property_is_checked_on_changing_steps_and_skipped_on_stutters() {
    let program = load(
        r#"
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action inc(self) -> State { State { x: self.x + 1 } }
            action dec(self) -> State { State { x: self.x - 1 } }
            action stay(self) -> State { self }
            action next(self) -> State { any { self.inc(), self.dec(), self.stay() } }
            fn monotone(self, next: State) -> Bool { next.x > self.x }
        }
        model m {
            init = State::init;
            next = State::next;
            step_properties = [State::monotone];
        }
        "#,
        "m",
    );
    // Both an implicit stutter (unnamed line) and an explicit stutter (`stay`) satisfy
    // `monotone` because TLA+'s `[][P]_vars` allows stuttering.
    let ok = check(
        &program,
        r#"{"state":{"x":0}}
{"state":{"x":0}}
{"action":"stay","state":{"x":0}}
{"action":"inc","state":{"x":1}}"#,
    );
    assert!(matches!(ok.outcome, Outcome::Matches { .. }), "{ok:?}");

    // `dec` changes x from 1 to 0, violating `monotone`.
    let bad = check(
        &program,
        r#"{"state":{"x":0}}
{"action":"inc","state":{"x":1}}
{"action":"dec","state":{"x":0}}"#,
    );
    assert_eq!(bad.matched, 2);
    let Outcome::PropertyViolated { name, at, behavior } = bad.outcome else {
        panic!("expected PropertyViolated, got {:?}", bad.outcome);
    };
    assert_eq!(name, "State::monotone");
    assert_eq!(at, 2);
    assert_eq!(behavior.len(), 3);
    assert_eq!(behavior[2].event, Some(2));
    assert_eq!(behavior[2].state.fields, vec![int(0)]);
}

#[test]
fn a_step_property_runs_on_every_parent_even_to_a_seen_successor() {
    let program = load(
        r#"
        struct State { a: Int, b: Int }
        impl State {
            action init() -> State { any a in 0..=1 { State { a, b: 0 } } }
            action merge(self) -> State { State { a: 0, b: 1 } }
            action next(self) -> State { self.merge() }
            fn from_zero(self, next: State) -> Bool { self.a == 0 }
        }
        model m {
            init = State::init;
            next = State::next;
            step_properties = [State::from_zero];
        }
        "#,
        "m",
    );
    // Line 1 leaves `a` open ({0, 1}). From a = 0, merge reaches (0, 1) and passes `from_zero`.
    // From a = 1, merge reaches the same already-seen state (0, 1) but violates `from_zero`.
    let bad = check(
        &program,
        r#"{"state":{"b":0}}
{"action":"merge","state":{"a":0,"b":1}}"#,
    );
    let Outcome::PropertyViolated { name, at, behavior } = bad.outcome else {
        panic!("expected PropertyViolated, got {:?}", bad.outcome);
    };
    assert_eq!(name, "State::from_zero");
    assert_eq!(at, 1);
    assert_eq!(behavior[0].state.fields, vec![int(1), int(0)]);
    assert_eq!(behavior[1].state.fields, vec![int(0), int(1)]);
}

#[test]
fn safety_parts_of_properties_and_check_order_match_model_checking() {
    let program = load(
        r#"
struct State {
    x: 0..=2,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action step(self) -> State {
        State { x: self.x + 1 }
    }

    action next(self) -> State {
        self.step()
    }

    fn le_one(self) -> Bool {
        self.x <= 1
    }

    fn no_jump(self, next: State) -> Bool {
        next.x <= 1
    }

    fn starts_positive() -> Temporal {
        fn(s: State) { s.x > 0 }
    }

    fn always_small() -> Temporal {
        always(fn(s: State) { s.x <= 1 })
    }
}

model init_prop {
    init = State::init;
    next = State::next;
    properties = [State::starts_positive];
}

model always_prop {
    init = State::init;
    next = State::next;
    properties = [State::always_small];
}

model inv_before_step {
    init = State::init;
    next = State::next;
    invariants = [State::le_one];
    step_properties = [State::no_jump];
}

model type_before_inv {
    init = State::init;
    next = State::next;
    invariants = [State::le_one];
}
"#,
        "init_prop",
    );
    let r = check(&program, r#"{"state":{"x":0}}"#);
    assert!(
        matches!(r.outcome, Outcome::PropertyViolated { ref name, at: 0, .. } if name == "State::starts_positive"),
        "{r:?}"
    );

    let always_prog = load(
        r#"
struct State {
    x: 0..=2,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action step(self) -> State {
        State { x: self.x + 1 }
    }

    action next(self) -> State {
        self.step()
    }

    fn always_small() -> Temporal {
        always(fn(s: State) { s.x <= 1 })
    }
}

model m {
    init = State::init;
    next = State::next;
    properties = [State::always_small];
}
"#,
        "m",
    );
    let r = check(
        &always_prog,
        r#"{"state":{"x":0}}
{"action":"step","state":{"x":1}}
{"action":"step","state":{"x":2}}"#,
    );
    assert!(
        matches!(r.outcome, Outcome::InvariantViolated { ref name, at: 2, .. } if name == "State::always_small"),
        "{r:?}"
    );

    let order_prog = load(
        r#"
        struct State { x: 0..=2 }
        impl State {
            action init() -> State { State { x: 0 } }
            action step(self) -> State { State { x: self.x + 1 } }
            action next(self) -> State { self.step() }
            fn le_one(self) -> Bool { self.x <= 1 }
            fn no_jump(self, next: State) -> Bool { next.x <= 1 }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::le_one];
            step_properties = [State::no_jump];
        }
        "#,
        "m",
    );
    // At x = 2, both `le_one` and `no_jump` fail: invariant wins.
    let r = check(
        &order_prog,
        r#"{"state":{"x":0}}
{"action":"step","state":{"x":1}}
{"action":"step","state":{"x":2}}"#,
    );
    assert!(
        matches!(r.outcome, Outcome::InvariantViolated { ref name, at: 2, .. } if name == "State::le_one"),
        "{r:?}"
    );

    // At x = 3 (outside 0..=2), type error wins over invariant.
    let type_prog = load(
        r#"
        struct State { x: 0..=1 }
        impl State {
            action init() -> State { State { x: 0 } }
            action step(self) -> State { State { x: self.x + 2 } }
            action next(self) -> State { self.step() }
            fn le_one(self) -> Bool { self.x <= 1 }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::le_one];
        }
        "#,
        "m",
    );
    let r = check(
        &type_prog,
        r#"{"state":{"x":0}}
{"action":"step","state":{}}"#,
    );
    assert!(
        matches!(r.outcome, Outcome::Error { ref message, at: Some(1), .. } if message.contains("outside its type")),
        "{r:?}"
    );
}

#[test]
fn a_runtime_error_in_an_invariant_is_an_error_with_its_state() {
    let program = load(
        r#"
        struct State { xs: Seq<Int> }
        impl State {
            action init() -> State { State { xs: [] } }
            action next(self) -> State { self }
            fn bad(self) -> Bool { self.xs[0] == 0 }
        }
        model m {
            init = State::init;
            next = State::next;
            invariants = [State::bad];
        }
        "#,
        "m",
    );
    let r = check(&program, r#"{"state":{"xs":[]}}"#);
    let Outcome::Error { message, at, behavior, .. } = r.outcome else {
        panic!("expected Error, got {:?}", r.outcome);
    };
    assert_eq!(at, Some(0));
    assert_eq!(behavior.len(), 1);
    assert!(message.contains("State::bad"), "{message}");
}

#[test]
fn max_hidden_bounds_hidden_steps_between_events() {
    let program = load(CHANNEL, "lossy_log");
    let two_losses = read(
        &program,
        r#"{"state": {"inbox": [], "got": []}}
{"action": "send", "args": [0]}
{"action": "send", "args": [1]}
{"action": "send", "args": [2], "state": {"inbox": [0, 1, 2]}}
{"action": "recv", "args": [2], "state": {"inbox": [], "got": [2]}}
"#,
    );
    for backend in [Backend::MachineCode, Backend::Vm] {
        let zero = validate_on(
            &program,
            &two_losses,
            &Options { max_hidden: Some(0), ..Options::default() },
            backend,
        );
        assert!(matches!(zero.outcome, Outcome::Diverges { at: 4, .. }), "{backend:?}: {zero:?}");

        let one = validate_on(
            &program,
            &two_losses,
            &Options { max_hidden: Some(1), ..Options::default() },
            backend,
        );
        assert!(matches!(one.outcome, Outcome::Diverges { at: 4, .. }), "{backend:?}: {one:?}");

        let two = validate_on(
            &program,
            &two_losses,
            &Options { max_hidden: Some(2), ..Options::default() },
            backend,
        );
        let Outcome::Matches { behavior } = &two.outcome else {
            panic!("{backend:?}: {two:?}");
        };
        let hidden_steps = behavior.iter().filter(|m| m.event.is_none()).count();
        assert_eq!(hidden_steps, 2, "{backend:?}");

        let explicit_loss = read(
            &program,
            r#"{"state": {"inbox": [], "got": []}}
{"action": "send", "args": [1]}
{"action": "lose", "args": [1], "state": {"inbox": []}}
"#,
        );
        let logged = validate_on(
            &program,
            &explicit_loss,
            &Options { max_hidden: Some(0), ..Options::default() },
            backend,
        );
        assert!(matches!(logged.outcome, Outcome::Matches { .. }), "{backend:?}: {logged:?}");
    }
}

#[test]
fn max_hidden_prevents_unbounded_hidden_explosion_and_scopes_invariants() {
    let spec = r#"
struct State { x: Int, committed: Bool }
impl State {
    action init() -> State { State { x: 0, committed: false } }
    action tick(self) -> State { Self { ..self, x: self.x + 1 } }
    action commit(self) -> State { Self { ..self, committed: true } }
    action next(self) -> State { any { self.tick(), self.commit() } }
    fn small(self) -> Bool { self.x <= 3 }
}
model m {
    init = State::init;
    next = State::next;
    hidden = [State::tick];
    invariants = [State::small];
    deadlock = false;
}
"#;
    let program = load(spec, "m");
    let trace = read(
        &program,
        r#"{"state": {"x": 0, "committed": false}}
{"action": "commit", "state": {"x": 2, "committed": true}}
"#,
    );
    let unbounded = validate(&program, &trace, &Options { max_states: 20, max_hidden: None });
    assert!(
        matches!(unbounded.outcome, Outcome::InvariantViolated { ref name, at: 1, .. } if name == "State::small"),
        "{unbounded:?}"
    );
    let too_tight = validate(&program, &trace, &Options { max_states: 20, max_hidden: Some(1) });
    assert!(matches!(too_tight.outcome, Outcome::Diverges { at: 1, .. }), "{too_tight:?}");
    for limit in [2, 3] {
        let ok = validate(&program, &trace, &Options { max_states: 20, max_hidden: Some(limit) });
        assert!(matches!(ok.outcome, Outcome::Matches { .. }), "limit {limit}: {ok:?}");
    }
    let violates = validate(&program, &trace, &Options { max_states: 20, max_hidden: Some(4) });
    assert!(
        matches!(violates.outcome, Outcome::InvariantViolated { ref name, at: 1, .. } if name == "State::small"),
        "{violates:?}"
    );
}

#[test]
fn max_hidden_matches_brute_force_oracle_and_session_rollback() {
    let mut reads_hidden = lost_update();
    reads_hidden.model.hidden = vec![ActionId(1)];
    let mut rng = Rng(0xbadc_0ffe);
    for max_hidden in [Some(0), Some(1), Some(2), None] {
        let options = Options { max_hidden, ..Options::default() };
        for case in 0..200 {
            let events = random_trace(&mut rng);
            let trace = Trace { events: events.clone() };
            let report = validate(&reads_hidden, &trace, &options);
            let expected = brute::expected(&events, Some(1), max_hidden);
            match (&report.outcome, expected) {
                (Outcome::Matches { behavior }, brute::Expected::Matches) => {
                    assert_witness(&events, behavior, Some(1));
                    if let Some(limit) = max_hidden {
                        let mut run = 0usize;
                        for step in behavior {
                            if step.event.is_none() {
                                run += 1;
                                assert!(run <= limit, "case {case} exceeded max_hidden {limit}");
                            } else {
                                run = 0;
                            }
                        }
                    }
                }
                (Outcome::Diverges { at, .. }, brute::Expected::Diverges(exp)) => {
                    assert_eq!(*at, exp, "max_hidden={max_hidden:?} case {case}");
                }
                (Outcome::InvariantViolated { at, .. }, brute::Expected::Invariant(exp)) => {
                    assert_eq!(*at, exp, "max_hidden={max_hidden:?} case {case}");
                }
                (got, want) => {
                    panic!("max_hidden={max_hidden:?} case {case}: got {got:?}, want {want:?}")
                }
            }
        }
    }

    let program = load(CHANNEL, "lossy_log");
    let mut session =
        Session::open(&program, &Options { max_hidden: Some(1), ..Options::default() })
            .expect("session opens");
    let trace = read(
        &program,
        r#"{"state": {"inbox": [], "got": []}}
{"action": "send", "args": [0], "state": {"inbox": [0]}}
{"action": "send", "args": [1], "state": {"inbox": [0, 1]}}
{"action": "recv", "args": [1], "state": {"inbox": [], "got": [1]}}
"#,
    );
    assert_eq!(session.push(&trace.events[0]), Ok(1));
    assert_eq!(session.push(&trace.events[1]), Ok(1));
    assert_eq!(session.push(&trace.events[2]), Ok(1));
    let bad = read(
        &program,
        "{\"state\": {}}\n{\"action\": \"send\", \"args\": [2], \"state\": {\"inbox\": [2]}}\n",
    );
    assert!(session.push(&bad.events[1]).is_err());
    assert_eq!(session.matched(), 3);
    assert_eq!(session.push(&trace.events[3]), Ok(1));
    assert_eq!(session.matched(), 4);
}

#[test]
fn witness_counts_exclude_unadmitted_initial_and_successor_states() {
    use spock_engine::trace::{TruncatedBy, WitnessOptions, WitnessStatus, collect_witnesses_on};

    let src = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { let x = one_of(0..3); State { x } }
            action next(self) -> State { State { x: self.x + 1 } }
            fn goal(self) -> Bool { self.x == 2 }
            fn project(self) -> Int { self.x }
        }
        model m { init = State::init; next = State::next; }
    "#;
    for n in [1, 3] {
        let program = load(&src.replace("0..3", &format!("0..{n}")), "m");
        for project in [None, Some("project".into())] {
            let opts = WitnessOptions {
                goal: Some("goal".into()),
                project,
                max_states: 1,
                ..WitnessOptions::default()
            };
            for backend in [Backend::MachineCode, Backend::Vm] {
                let report = collect_witnesses_on(&program, &opts, backend).unwrap();
                assert_eq!(report.status, WitnessStatus::Truncated);
                assert_eq!(report.truncated_by, Some(TruncatedBy::MaxStates));
                assert_eq!((report.explored_paths, report.explored_states), (1, 1));
                assert!(report.witnesses.is_empty());
            }
        }
    }
}

#[test]
fn witnesses_enumerate_all_24_delivery_orders_and_budgets_issue_37() {
    use spock_engine::trace::{TruncatedBy, WitnessOptions, WitnessStatus, collect_witnesses_on};

    const DELIVERIES: &str = r#"
struct State {
    delivered: Set<Int>,
}

impl State {
    action init() -> State {
        State { delivered: {} }
    }

    action deliver(self, item: Int) -> State {
        require !(item in self.delivered);
        Self { delivered: self.delivered | {item} }
    }

    action next(self) -> State {
        any item in 0..4 {
            self.deliver(item)
        }
    }

    fn done(self) -> Bool {
        self.delivered.len() == 4
    }

    fn impossible(self) -> Bool {
        self.delivered.len() > 4
    }
}

model deliveries {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;
    let program = load(DELIVERIES, "deliveries");

    for backend in [spock_engine::Backend::MachineCode, spock_engine::Backend::Vm] {
        // All 4! = 24 delivery orders share the exact same terminal state `{0,1,2,3}` yet must
        // all be returned as distinct `(action, args)` witnesses and marked `Exhausted`.
        let rep = collect_witnesses_on(
            &program,
            &WitnessOptions {
                goal: Some("done".into()),
                project: None,
                max_depth: 4,
                limit: 24,
                max_states: 1000,
            },
            backend,
        )
        .expect("witnesses collect");
        assert_eq!(rep.status, WitnessStatus::Exhausted, "backend={backend:?}");
        assert_eq!(rep.truncated_by, None);
        assert_eq!(rep.witnesses.len(), 24);
        let mut orders = std::collections::BTreeSet::new();
        for w in &rep.witnesses {
            assert_eq!(w.depth, 4);
            assert_eq!(w.inputs.len(), 4);
            let order: Vec<i64> = w
                .inputs
                .iter()
                .map(|inp| match inp.args.as_slice() {
                    [spock_engine::Value::Int(n)] => *n,
                    other => panic!("unexpected args: {other:?}"),
                })
                .collect();
            assert!(orders.insert(order), "duplicate input order returned");
        }
        assert_eq!(orders.len(), 24);

        // Capped by `limit`: returns 10 witnesses and explicitly reports `Truncated(Limit)`.
        let capped = collect_witnesses_on(
            &program,
            &WitnessOptions {
                goal: Some("done".into()),
                project: None,
                max_depth: 4,
                limit: 10,
                max_states: 1000,
            },
            backend,
        )
        .expect("capped witnesses collect");
        assert_eq!(capped.status, WitnessStatus::Truncated);
        assert_eq!(capped.truncated_by, Some(TruncatedBy::Limit));
        assert_eq!(capped.witnesses.len(), 10);

        // Capped by `max_depth = 3`: depth-3 non-goal nodes still have successors -> Truncated(MaxDepth).
        let shallow = collect_witnesses_on(
            &program,
            &WitnessOptions {
                goal: Some("done".into()),
                project: None,
                max_depth: 3,
                limit: 100,
                max_states: 1000,
            },
            backend,
        )
        .expect("shallow witnesses collect");
        assert_eq!(shallow.status, WitnessStatus::Truncated);
        assert_eq!(shallow.truncated_by, Some(TruncatedBy::MaxDepth));
        assert!(shallow.witnesses.is_empty());

        // Impossible goal with full depth 4: all depth-4 paths terminate -> Unreachable.
        let unreach = collect_witnesses_on(
            &program,
            &WitnessOptions {
                goal: Some("impossible".into()),
                project: None,
                max_depth: 4,
                limit: 100,
                max_states: 1000,
            },
            backend,
        )
        .expect("unreachable goal collects");
        assert_eq!(unreach.status, WitnessStatus::Unreachable);
        assert_eq!(unreach.truncated_by, None);
        assert!(unreach.witnesses.is_empty());
    }
}

#[test]
fn witnesses_collect_one_shortest_behavior_per_projection_value_issue_39() {
    use spock_engine::trace::{TruncatedBy, WitnessOptions, WitnessStatus, collect_witnesses_on};

    const WINDOW: &str = r#"
struct State {
    step: Int,
    val: Int,
    saw_drop: Bool,
    saw_repeat: Bool,
}

impl State {
    action init() -> State {
        State { step: 0, val: 0, saw_drop: false, saw_repeat: false }
    }

    action set(self, next_val: Int) -> State {
        require self.step < 3;
        State {
            step: self.step + 1,
            val: next_val,
            saw_drop: self.saw_drop || next_val < self.val,
            saw_repeat: self.saw_repeat || next_val == self.val,
        }
    }

    action next(self) -> State {
        any v in 0..3 {
            self.set(v)
        }
    }

    fn finished(self) -> Bool {
        self.step == 3
    }

    fn bucket(self) -> Int {
        self.val * 4 + (if self.saw_drop { 2 } else { 0 }) + (if self.saw_repeat { 1 } else { 0 })
    }

    fn never(self) -> Bool {
        self.step > 3
    }
}

model window {
    init = State::init;
    next = State::next;
    deadlock = false;
}
"#;
    let program = load(WINDOW, "window");

    for backend in [spock_engine::Backend::MachineCode, spock_engine::Backend::Vm] {
        // Exhaustive projection over finished states: every reachable bucket gets exactly one
        // shortest replayable behavior and status is `Exhausted`.
        let rep = collect_witnesses_on(
            &program,
            &WitnessOptions {
                goal: Some("finished".into()),
                project: Some("bucket".into()),
                max_depth: 3,
                limit: 32,
                max_states: 5000,
            },
            backend,
        )
        .expect("projection witnesses collect");
        assert_eq!(rep.status, WitnessStatus::Exhausted, "backend={backend:?}");
        assert_eq!(rep.truncated_by, None);
        assert!(
            rep.witnesses.len() >= 8,
            "expected multiple reachable buckets, got {}",
            rep.witnesses.len()
        );

        let mut buckets = std::collections::BTreeSet::new();
        for w in &rep.witnesses {
            let Some(spock_engine::Value::Int(b)) = w.projection else {
                panic!("expected int projection, got {:?}", w.projection);
            };
            assert!(buckets.insert(b), "duplicate projection value {b}");
            assert_eq!(w.depth, 3);
            assert_eq!(w.inputs.len(), 3);
        }

        // Budget truncation by `limit`:
        let lim = collect_witnesses_on(
            &program,
            &WitnessOptions {
                goal: Some("finished".into()),
                project: Some("bucket".into()),
                max_depth: 3,
                limit: 2,
                max_states: 5000,
            },
            backend,
        )
        .expect("limit projection");
        assert_eq!(lim.status, WitnessStatus::Truncated);
        assert_eq!(lim.truncated_by, Some(TruncatedBy::Limit));
        assert_eq!(lim.witnesses.len(), 2);

        // Budget truncation by `max_states`:
        let ms = collect_witnesses_on(
            &program,
            &WitnessOptions {
                goal: None,
                project: Some("bucket".into()),
                max_depth: 3,
                limit: 32,
                max_states: 2,
            },
            backend,
        )
        .expect("max_states projection");
        assert_eq!(ms.status, WitnessStatus::Truncated);
        assert_eq!(ms.truncated_by, Some(TruncatedBy::MaxStates));

        // Unreachable goal with projection:
        let unreach = collect_witnesses_on(
            &program,
            &WitnessOptions {
                goal: Some("never".into()),
                project: Some("bucket".into()),
                max_depth: 3,
                limit: 32,
                max_states: 5000,
            },
            backend,
        )
        .expect("unreachable projection");
        assert_eq!(unreach.status, WitnessStatus::Unreachable);
        assert!(unreach.witnesses.is_empty());
    }
}

#[test]
fn classifying_before_the_first_event_needs_the_whole_initial_frontier() {
    use spock_engine::trace::Enablement;
    let source = r#"
        struct State { x: Int }
        impl State {
            action init() -> State {
                let x = one_of(0..2);
                State { x }
            }
            action tick(self) -> State {
                require self.x == 0;
                State { x: 1 }
            }
        }
        model m { init = State::init; next = State::tick; }
    "#;
    for (n, guard, expected) in [
        (2, "self.x == 0", Enablement::Some),
        (2, "true", Enablement::All),
        (64, "true", Enablement::All),
        (65, "self.x < 64", Enablement::Some),
    ] {
        let src = source.replace("0..2", &format!("0..{n}")).replace("self.x == 0", guard);
        let program = load(&src, "m");
        let mut session = Session::open(&program, &Options::default()).unwrap();
        for limit in [1, 128] {
            let steps = session.enabled_steps_classified(limit).unwrap();
            assert_eq!(steps.len(), 1);
            assert_eq!(steps[0].enablement, expected, "{n} states, {guard}, limit {limit}");
        }
    }
}

#[test]
fn duplicate_transitions_count_once_per_state_and_preserve_input_order() {
    use spock_engine::trace::Enablement;
    let program = load(
        r#"
        struct State { x: Int }
        impl State {
            action init() -> State { let x = one_of(0..2); Self { x } }
            action first(self) -> State {
                require self.x == 0;
                let x = one_of(2..4);
                Self { x }
            }
            action second(self) -> State { self }
            action next(self) -> State { any { self.first(), self.second() } }
        }
        model m { init = State::init; next = State::next; }
    "#,
        "m",
    );
    let mut session = Session::open(&program, &Options::default()).unwrap();
    let steps = session.enabled_steps_classified(2).unwrap();
    assert_eq!(steps.len(), 2);
    assert_eq!(steps[0].action_name, "State::first");
    assert_eq!(steps[0].enablement, Enablement::Some);
    assert_eq!(steps[0].next_state.fields, [spock_engine::Value::Int(2)]);
    assert_eq!(steps[1].action_name, "State::second");
    assert_eq!(steps[1].enablement, Enablement::All);
}

#[test]
fn bfs_counts_only_emitted_actions_and_respects_the_state_budget() {
    use spock_engine::trace::{GenerateOptions, GenerateStrategy};
    let program = load(
        r#"
        struct State { x: Int }
        impl State {
            action init() -> State { Self { x: 0 } }
            action left(self) -> State { Self { x: self.x + 1 } }
            action right(self) -> State { Self { x: self.x + 2 } }
            action silent(self) -> State { self }
            action next(self) -> State { any { self.left(), self.right(), self.silent() } }
        }
        model m { init = State::init; next = State::next; hidden = [State::silent]; }
    "#,
        "m",
    );
    let mut session = Session::open(&program, &Options::default()).unwrap();
    for (count, max_states, distinct, names) in [
        (1, 100, 2, vec!["State::left"]),
        (3, 100, 3, vec!["State::left", "State::right"]),
        (2, 1, 1, vec![]),
        (2, 2, 2, vec!["State::left"]),
    ] {
        let report = session
            .generate_traces(&GenerateOptions {
                strategy: GenerateStrategy::Bfs,
                count,
                max_states,
                ..GenerateOptions::default()
            })
            .unwrap();
        assert_eq!(report.total_leaf_actions, 2);
        assert_eq!(report.covered_actions, names);
        assert_eq!(report.distinct_states, distinct);
        assert_eq!(report.traces.len(), names.len().max(1));
        let emitted: Vec<_> = report
            .traces
            .iter()
            .flat_map(|trace| trace.states.iter().skip(1))
            .map(|s| program.actions[s.action.unwrap().index()].name.as_str())
            .collect();
        assert_eq!(emitted, names);
    }
    for strategy in [GenerateStrategy::Random, GenerateStrategy::Coverage] {
        let opts = GenerateOptions { strategy, count: 1, steps: 1, ..GenerateOptions::default() };
        let report = session.generate_traces(&opts).unwrap();
        assert_eq!(report.total_leaf_actions, 2);
        assert_eq!(report.covered_actions.len(), 1);
    }
}
