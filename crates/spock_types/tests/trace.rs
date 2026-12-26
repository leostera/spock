//! Reading traces (RFD0008): what `spock check` prints, and its JSON, read back; partial
//! states; and the errors a bad trace gets.

use spock_ir::{ActionId, Program, Seen, Trace, TypeId, Value};

fn lost_update() -> Program {
    let path = "../../specs/lost_update.spock";
    let source = std::fs::read_to_string(path).expect("the spec is in specs/");
    spock_types::load(path, &source, Some("two_procs")).expect("it loads")
}

#[test]
fn reusing_paths_preserves_event_context_and_diagnostics_after_rewind() {
    let program = lost_update();
    let reader = spock_types::TraceReader::new(&program);
    for (file, number, initial, text, valid) in [
        ("run", 1, true, r#"{"state":{"pc[a]":"Read"}}"#, true),
        ("run", 2, false, r#"{"action":"read","args":["a"],"state":{"pc[a]":"Write"}}"#, true),
        ("probe", 3, false, r#"{"state":{"pc[a]":"Oops"}}"#, false),
        ("run", 2, false, r#"{"state":{"pc[a]":"Read"}}"#, true),
        ("next", 1, true, r#"{"action":"State::init","state":{"pc[a]":"Read"}}"#, true),
    ] {
        let result = reader.json_event(file, text, number, initial);
        assert_eq!(result.is_ok(), valid, "{result:?}");
        assert_eq!(result, spock_types::trace_json_event(&program, file, text, number, initial));
    }
}

fn read(program: &Program, text: &str) -> Trace {
    match spock_types::trace(program, "trace.txt", text) {
        Ok(trace) => trace,
        Err(errors) => {
            panic!("{}", errors.iter().map(|e| e.message.as_str()).collect::<Vec<_>>().join("\n"))
        }
    }
}

/// The first error's message.
fn error(program: &Program, text: &str) -> String {
    match spock_types::trace(program, "trace.txt", text) {
        Ok(trace) => panic!("expected an error, read {trace:?}"),
        Err(errors) => errors[0].message.clone(),
    }
}

fn type_id(program: &Program, name: &str) -> TypeId {
    TypeId(program.types.iter().position(|t| t.name == name).expect("the type exists") as u32)
}

fn action(program: &Program, name: &str) -> ActionId {
    ActionId(program.actions.iter().position(|a| a.name == name).expect("the action exists") as u32)
}

struct Names {
    proc: TypeId,
    pc: TypeId,
}

impl Names {
    fn of(program: &Program) -> Names {
        Names { proc: type_id(program, "Proc"), pc: type_id(program, "Pc") }
    }

    fn proc(&self, i: u32) -> Value {
        Value::Atom(self.proc, i)
    }

    /// Read, Write or Done.
    fn pc(&self, i: u32) -> Value {
        Value::Ctor(self.pc, i, Vec::new())
    }
}

const PRINTED: &str = "  1  State::init
       x = 0
       pc = {a -> Read, b -> Read}
       reg = {a -> 0, b -> 0}
  2  State::read(a)
       pc[a] = Write
  3  State::read(b)
       pc[b] = Write
  4  State::write(a)
       x = 1
       pc[a] = Done
  5  State::write(b)
       pc[b] = Done
";

#[test]
fn a_trace_spock_printed_reads_back() {
    let program = lost_update();
    let n = Names::of(&program);
    let trace = read(&program, PRINTED);
    assert_eq!(trace.events.len(), 5);
    let first = &trace.events[0];
    assert_eq!(first.action, Some((program.model.init, Vec::new())));
    let both = |a: Value, b: Value| Value::Map(vec![(n.proc(0), a), (n.proc(1), b)]);
    assert_eq!(
        first.state,
        Seen::Fields(vec![
            Seen::Is(Value::Int(0)),
            Seen::Is(both(n.pc(0), n.pc(0))),
            Seen::Is(both(Value::Int(0), Value::Int(0))),
        ])
    );
    let second = &trace.events[1];
    assert_eq!(second.line, 5);
    assert_eq!(second.action, Some((action(&program, "State::read"), vec![Seen::Is(n.proc(0))])));
    // What the line doesn't print is unknown: x, reg, and pc[b].
    assert_eq!(
        second.state,
        Seen::Fields(vec![
            Seen::Unknown,
            Seen::Keys(vec![(n.proc(0), Seen::Is(n.pc(1)))]),
            Seen::Unknown,
        ])
    );
    let fourth = &trace.events[3];
    assert_eq!(
        fourth.state,
        Seen::Fields(vec![
            Seen::Is(Value::Int(1)),
            Seen::Keys(vec![(n.proc(0), Seen::Is(n.pc(2)))]),
            Seen::Unknown,
        ])
    );
}

#[test]
fn the_json_of_a_check_reads_back() {
    let program = lost_update();
    let n = Names::of(&program);
    let text = r#"{"action": null, "args": [], "state": {"x": 0, "pc": [["a", "Read"], ["b", "Read"]], "reg": [["a", 0], ["b", 0]]}}
{"action": "State::read", "args": ["a"], "state": {"x": 0, "pc": [["a", "Write"], ["b", "Read"]], "reg": [["a", 0], ["b", 0]]}}
{"action": "read", "args": ["b"], "state": {"pc": {"a": "Write", "b": "Write"}}}
{"action": "write", "state": {"pc[a]": "Done"}}
{"state": {"x": 2}}
"#;
    let trace = read(&program, text);
    assert_eq!(trace.events.len(), 5);
    assert_eq!(trace.events[0].action, None);
    let both = |a: Value, b: Value| Value::Map(vec![(n.proc(0), a), (n.proc(1), b)]);
    assert_eq!(
        trace.events[1].state,
        Seen::Fields(vec![
            Seen::Is(Value::Int(0)),
            Seen::Is(both(n.pc(1), n.pc(0))),
            Seen::Is(both(Value::Int(0), Value::Int(0))),
        ])
    );
    // A last part of an action's name names it, and an object is a whole map.
    assert_eq!(
        trace.events[2].action,
        Some((action(&program, "State::read"), vec![Seen::Is(n.proc(1))]))
    );
    assert_eq!(
        trace.events[2].state,
        Seen::Fields(vec![Seen::Unknown, Seen::Is(both(n.pc(1), n.pc(1))), Seen::Unknown])
    );
    // Without `args`, they're unknown; a path is one key.
    assert_eq!(
        trace.events[3].action,
        Some((action(&program, "State::write"), vec![Seen::Unknown]))
    );
    assert_eq!(
        trace.events[3].state,
        Seen::Fields(vec![
            Seen::Unknown,
            Seen::Keys(vec![(n.proc(0), Seen::Is(n.pc(2)))]),
            Seen::Unknown
        ])
    );
    // Without an action, the step is any step of next, or a stutter.
    assert_eq!(trace.events[4].action, None);
}

#[test]
fn a_trace_may_leave_arguments_and_states_unknown() {
    let program = lost_update();
    let n = Names::of(&program);
    let text = "// the system logs only its steps
State::init
State::read(_)
_
    pc[b] = Write, reg[b] = 0
State::write(b) // done
";
    let trace = read(&program, text);
    assert_eq!(trace.events.len(), 4);
    assert_eq!(trace.events[0].state, Seen::Fields(vec![Seen::Unknown; 3]));
    assert_eq!(
        trace.events[1].action,
        Some((action(&program, "State::read"), vec![Seen::Unknown]))
    );
    assert_eq!(trace.events[2].action, None);
    assert_eq!(
        trace.events[2].state,
        Seen::Fields(vec![
            Seen::Unknown,
            Seen::Keys(vec![(n.proc(1), Seen::Is(n.pc(1)))]),
            Seen::Keys(vec![(n.proc(1), Seen::Is(Value::Int(0)))]),
        ])
    );
}

#[test]
fn a_bad_trace_says_where_and_why() {
    let program = lost_update();
    let cases = [
        ("State::init\nState::jump(a)\n", "the model has no action State::jump"),
        ("State::init\nState::read(c)\n", "expected a Proc (a or b), found `c`"),
        (
            "State::init\nState::read(a, b)\n",
            "takes 1 argument after `self`, but the trace gives 2",
        ),
        ("State::init\n  y = 1\n", "State has no field `y`; its fields are x, pc and reg"),
        ("State::init\n  x = 0, x = 1\n", "says this twice in one state, differently"),
        ("State::init\n  pc = {a -> Read}, pc[a] = Done\n", "gives this whole in the same state"),
        ("State::init\n  pc[a] = Dne\n", "expected a Pc (Read, Write or Done), found `Dne`"),
        ("State::read(a)\n", "the first state is an initial state, which State::init makes"),
        ("State::init\nState::init\n", "State::init makes initial states"),
        ("  1  State::init\n  back to 1: State::read(a)\n", "a trace is a finite run"),
        ("// nothing\n\n", "the trace has no states"),
        ("{\"action\": \"read\", \"args\": [\"a\"]}\n", "the first state is an initial state"),
        ("{}\n{\"state\": {\"x\": true}}\n", "state.x: expected a value of Int, found true"),
        ("{}\n{\"when\": 1}\n", "a line has `action`, `args` and `state`, not `when`"),
    ];
    for (text, expected) in cases {
        let message = error(&program, text);
        assert!(message.contains(expected), "for {text:?}: {message}");
    }
}

#[test]
fn an_error_points_into_the_trace() {
    let program = lost_update();
    let text = "State::init\n  pc[a] = Dne\n";
    let errors = spock_types::trace(&program, "t.trace", text).expect_err("Dne isn't a Pc");
    let span = errors[0].span;
    assert_eq!(&text[span.lo as usize..span.hi as usize], "Dne");
    assert_eq!(errors[0].file.as_deref(), Some("t.trace"));
}

#[test]
fn a_spec_has_no_use_for_holes() {
    let source = "struct State { x: Int }
impl State {
    action init() -> State { State { x: _ } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }
";
    let err = spock_types::load("hole.spock", source, None).expect_err("`_` isn't a value");
    assert!(err.message.contains("`_` isn't a value"), "{}", err.message);
}

const LOG: &str = "type Proc;
struct Entry { term: Int, who: Proc }
struct State { log: Seq<Entry>, leader: Option<Proc>, last: (Int, Bool), votes: Set<Proc> }
impl State {
    action init() -> State { State { log: [], leader: None, last: (0, false), votes: {} } }
    action append(self, p: Proc) -> State {
        Self { ..self, log: self.log ++ [Entry { term: 1, who: p }] }
    }
    action next(self) -> State { any p: Proc { self.append(p) } }
}
model m { type Proc = {a, b}; init = State::init; next = State::next; }
";

#[test]
fn sequences_options_tuples_and_structs_may_be_seen_in_part() {
    let program = spock_types::load("log.spock", LOG, None).expect("it loads");
    let proc = type_id(&program, "Proc");
    let entry = type_id(&program, "Entry");
    let option = type_id(&program, "Option<Proc>");
    let some = |p: u32| Value::Ctor(option, 1, vec![Value::Atom(proc, p)]);
    let text = "State::init
  log = [], leader = None, last = (0, false), votes = {}
State::append(a)
  log[0] = Entry { term: 1, who: _ }
_
  log[1].who = b, last.1 = true, leader = Some(a), votes = {b, a, b}
";
    let trace = read(&program, text);
    assert_eq!(
        trace.events[0].state,
        Seen::Fields(vec![
            Seen::Is(Value::Seq(Vec::new())),
            Seen::Is(Value::Ctor(option, 0, Vec::new())),
            Seen::Is(Value::Tuple(vec![Value::Int(0), Value::Bool(false)])),
            Seen::Is(Value::Set(Vec::new())),
        ])
    );
    assert_eq!(
        trace.events[1].state,
        Seen::Fields(vec![
            Seen::Items(vec![(0, Seen::Fields(vec![Seen::Is(Value::Int(1)), Seen::Unknown]))]),
            Seen::Unknown,
            Seen::Unknown,
            Seen::Unknown,
        ])
    );
    assert_eq!(
        trace.events[2].state,
        Seen::Fields(vec![
            Seen::Items(vec![(
                1,
                Seen::Fields(vec![Seen::Unknown, Seen::Is(Value::Atom(proc, 1))])
            )]),
            Seen::Is(some(0)),
            Seen::Fields(vec![Seen::Unknown, Seen::Is(Value::Bool(true))]),
            Seen::Is(Value::Set(vec![Value::Atom(proc, 1), Value::Atom(proc, 0)])),
        ])
    );
    // JSON: an Option as serde writes it, or as --json does, and a tuple with a part observed
    // via a path (`last.0`).
    let json = r#"{"state": {"leader": null, "log": [{"term": 1, "who": "a"}]}}
{"state": {"leader": "a", "last.0": 1}}
{"state": {"leader": {"Some": "b"}}}
"#;
    let trace = read(&program, json);
    let leader = |i: usize| match &trace.events[i].state {
        Seen::Fields(parts) => parts[1].clone(),
        other => panic!("{other:?}"),
    };
    assert_eq!(leader(0), Seen::Is(Value::Ctor(option, 0, Vec::new())));
    assert_eq!(leader(1), Seen::Is(some(0)));
    assert_eq!(leader(2), Seen::Is(some(1)));
    let Seen::Fields(parts) = &trace.events[0].state else { panic!() };
    assert_eq!(
        parts[0],
        Seen::Is(Value::Seq(vec![Value::Struct(entry, vec![Value::Int(1), Value::Atom(proc, 0)])]))
    );
    let Seen::Fields(parts) = &trace.events[1].state else { panic!() };
    assert_eq!(parts[2], Seen::Fields(vec![Seen::Is(Value::Int(1)), Seen::Unknown]));
}

const NETWORK: &str = "type Msg;
struct State { sent: Set<Msg>, got: Set<Msg> }
impl State {
    action init() -> State { State { sent: {}, got: {} } }
    action send(self, m: Msg) -> State { Self { ..self, sent: self.sent | {m} } }
    action lose(self, m: Msg) -> State {
        require m in self.sent;
        Self { ..self, sent: self.sent - {m} }
    }
    action deliver(self, m: Msg) -> State {
        require m in self.sent;
        Self { ..self, sent: self.sent - {m}, got: self.got | {m} }
    }
    action fail(self) -> State { any m in self.sent { self.lose(m) } }
    action unused(self) -> State { self }
    action next(self) -> State {
        any { any m: Msg { self.send(m) }, self.fail(), any m in self.sent { self.deliver(m) } }
    }
}
model m { type Msg = {a, b}; init = State::init; next = State::next; HIDDEN }
";

fn network(hidden: &str) -> Result<Program, String> {
    let source = NETWORK.replace("HIDDEN", hidden);
    spock_types::load("network.spock", &source, None).map_err(|e| e.message)
}

#[test]
fn a_model_names_the_actions_a_system_does_not_log() {
    let program = network("hidden = [State::fail, State::lose];").expect("it loads");
    let fail = action(&program, "State::fail");
    assert_eq!(program.model.hidden, vec![fail, action(&program, "State::lose")]);
    assert_eq!(program.validate(), Ok(()));
    assert!(network("").expect("it loads").model.hidden.is_empty());
    let cases = [
        ("hidden = [State::init];", "makes initial states"),
        ("hidden = [State::next];", "State::next is next"),
        ("hidden = [State::unused];", "next never takes a step of State::unused"),
        ("hidden = [State::lose, State::lose];", "State::lose is hidden twice"),
        ("hidden = [State::gone];", "there's no function State::gone"),
        ("hidden = [1];", "hidden lists actions"),
    ];
    for (setting, expected) in cases {
        let message = network(setting).expect_err(setting);
        assert!(message.contains(expected), "for {setting}: {message}");
    }
}

#[test]
fn trace_rejects_duplicate_json_keys_and_reads_i64_min() {
    let source = "struct State { x: Int }
impl State {
    action init() -> State { State { x: -9223372036854775808 } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }";
    let program = spock_types::load("min.spock", source, None).expect("loads");

    // Text trace with i64::MIN reads back cleanly.
    let text = "  1  State::init\n       x = -9223372036854775808\n";
    let t = spock_types::trace(&program, "run.trace", text).expect("i64::MIN text trace");
    assert_eq!(t.events.len(), 1);
    assert_eq!(t.events[0].state, Seen::Fields(vec![Seen::Is(Value::Int(i64::MIN))]));

    // Duplicate JSON keys at top level or inside state are rejected.
    for dup in [
        r#"{"state": {"x": 1, "x": 5}}"#,
        r#"{"state": {"x": 1}, "state": {"x": 2}}"#,
        r#"{"state": {"x": 1, "\u0078": 5}}"#,
    ] {
        let errs = spock_types::trace(&program, "run.jsonl", dup).expect_err(dup);
        assert!(errs[0].message.contains("duplicate JSON key"), "{dup}: {}", errs[0].message);
    }
}

#[test]
fn json_rejects_null_for_non_option_state_fields() {
    let source = r#"
struct State { x: 0..=3, leader: Option<Int>, pair: (Int, Bool) }
impl State {
    action init() -> State { State { x: 0, leader: None, pair: (0, false) } }
    action set(self, n: 0..=3) -> State { State { ..self, x: n } }
    action next(self) -> State { any n in 0..=3 { self.set(n) } }
}
model m { init = State::init; next = State::next; }
"#;
    let program = spock_types::load("p0o.spock", source, None).expect("loads");

    // Non-Option state field with JSON `null` (e.g. from JS `NaN`/`Infinity`) must be rejected.
    let err = spock_types::trace(
        &program,
        "run.jsonl",
        "{\"action\":\"State::init\",\"state\":{\"x\":0}}\n\
         {\"action\":\"State::set\",\"state\":{\"x\":null}}\n",
    )
    .expect_err("null in non-Option state field must error");
    assert!(
        err[0].message.contains("state.x: expected a value of 0..=3, found null"),
        "{}",
        err[0].message
    );
    assert!(err[0].message.contains("leave the field out"), "{}", err[0].message);

    // Non-Option tuple element with JSON `null` must also be rejected.
    let err = spock_types::trace(&program, "run.jsonl", "{\"state\":{\"pair\":[1, null]}}\n")
        .expect_err("null in non-Option tuple element must error");
    assert!(
        err[0].message.contains("state.pair[1]: expected a value of Bool, found null"),
        "{}",
        err[0].message
    );

    // Option field `null` is still `None`, and positional `args` `null` is still unknown (`_`).
    let ok = spock_types::trace(
        &program,
        "run.jsonl",
        "{\"action\":\"State::init\",\"state\":{\"x\":0,\"leader\":null}}\n\
         {\"action\":\"State::set\",\"args\":[null],\"state\":{\"pair.0\":0}}\n",
    )
    .expect("Option::None and positional arg null still work");
    assert_eq!(ok.events.len(), 2);
    assert_eq!(ok.events[1].action.as_ref().unwrap().1, vec![Seen::Unknown]);
}

#[test]
fn json_rejects_empty_object_for_non_empty_struct() {
    let source = r#"
struct P { a: 0..=3, b: 0..=3 }
struct State { x: 0..=3, p: P, m: Map<Int, Int> }
impl State {
    action init() -> State { State { x: 0, p: P { a: 0, b: 0 }, m: {} } }
    action stay(self) -> State { self }
}
model m { init = State::init; next = State::stay; }
"#;
    let program = spock_types::load("p2ac.spock", source, None).expect("loads");

    // Empty `{}` for non-empty struct `P` (e.g. JS class with private fields / Map / Set) errors.
    let err = spock_types::trace(&program, "run.jsonl", "{\"state\":{\"x\":0,\"p\":{}}}\n")
        .expect_err("empty object for non-empty struct must error");
    assert!(
        err[0].message.contains("state.p: empty object `{}` gives no fields of P"),
        "{}",
        err[0].message
    );
    assert!(err[0].message.contains("leave the field out"), "{}", err[0].message);

    // Empty `{}` for `Map<Int, Int>` is still a valid empty map.
    let ok = spock_types::trace(&program, "run.jsonl", "{\"state\":{\"x\":0,\"m\":{}}}\n")
        .expect("empty object for Map is valid");
    assert_eq!(ok.events.len(), 1);
}

#[test]
fn json_duplicate_key_check_handles_escaped_and_unescaped_keys_and_memoized_paths() {
    let program = lost_update();
    // Unescaped duplicate key must fail.
    let err = spock_types::trace(&program, "dup.jsonl", "{\"state\":{\"x\":0,\"x\":1}}\n")
        .expect_err("duplicate unescaped key must fail");
    assert!(err[0].message.contains("duplicate JSON key `x`"), "{}", err[0].message);

    // Escaped duplicate key (`\u0078` == `x`) must still decode and fail.
    let err =
        spock_types::trace(&program, "dup_esc.jsonl", "{\"state\":{\"x\":0,\"\\u0078\":1}}\n")
            .expect_err("duplicate escaped key must fail");
    assert!(err[0].message.contains("duplicate JSON key `x`"), "{}", err[0].message);

    // Repeated dotted/indexed keys across multiple events reuse memoized paths cleanly.
    let ok = spock_types::trace(
        &program,
        "multi.jsonl",
        "{\"state\":{\"x\":0,\"pc[a]\":\"Read\",\"reg[a]\":0}}\n\
         {\"action\":\"State::read\",\"args\":[\"a\"],\"state\":{\"x\":0,\"pc[a]\":\"Write\",\"reg[a]\":0}}\n\
         {\"action\":\"State::write\",\"args\":[\"a\"],\"state\":{\"x\":1,\"pc[a]\":\"Done\",\"reg[a]\":0}}\n",
    )
    .expect("multi-event trace with repeated indexed paths must parse");
    assert_eq!(ok.events.len(), 3);
}

#[test]
fn json_trace_float_literals_single_round_like_source_literals() {
    use spock_ir::float::{FloatType, FloatVal};
    let source = r#"
struct State { a: f16, b: f8, c: f32 }
impl State {
    action init() -> State { State { a: 0.0, b: 0.0, c: 0.0 } }
    action step(self) -> State { self }
}
model m { init = State::init; next = State::step; }
"#;
    let program = spock_types::load("floats.spock", source, Some("m")).expect("loads");
    let trace = read(
        &program,
        r#"{"state":{"a":1.0004882812500000001,"b":1.0625000000000000001,"c":1.000000059604644775390625}}"#,
    );
    let float = |ty, bits| Seen::Is(Value::Float(FloatVal::from_bits(ty, bits)));
    assert_eq!(
        trace.events[0].state,
        Seen::Fields(vec![
            float(FloatType::F16, 0x3C01),
            float(FloatType::F8, 0x39),
            float(FloatType::F32, 0x3F80_0000),
        ])
    );
}

#[test]
fn json_trace_accepts_signed_zero_for_float_and_int_and_exact_rational() {
    use spock_ir::float::{FloatType, FloatVal};
    let source = r#"
struct State { f: f64, i: Int, n: Nat, q: Rational }
impl State {
    action init() -> State { State { f: -0.0, i: 0, n: 0, q: Rational::new(0, 1) } }
    action step(self) -> State { self }
}
model m { init = State::init; next = State::step; }
"#;
    let program = spock_types::load("negzero.spock", source, Some("m")).expect("loads");
    let trace = read(&program, r#"{"state":{"f":-0,"i":-0,"n":-0,"q":1.000000000000000001}}"#);
    assert_eq!(
        trace.events[0].state,
        Seen::Fields(vec![
            Seen::Is(Value::Float(FloatVal::from_bits(FloatType::F64, 0x8000_0000_0000_0000))),
            Seen::Is(Value::Int(0)),
            Seen::Is(Value::Int(0)),
            Seen::Is(Value::Rational(
                spock_ir::Rational::new(1_000_000_000_000_000_001, 1_000_000_000_000_000_000)
                    .unwrap()
            )),
        ])
    );
    // `-0.0` (fractional) is still rejected for `Int`.
    let err = spock_types::trace(&program, "bad.jsonl", "{\"state\":{\"i\":-0.0}}\n")
        .expect_err("fractional -0.0 must not parse as Int");
    assert!(err[0].message.contains("expected a value of Int"), "{}", err[0].message);
}

#[test]
fn json_trace_reads_values_nested_past_128_levels_issue_18() {
    let depth = 150usize;
    let mut source = String::new();
    for i in 0..depth {
        source.push_str(&format!("struct S{i} {{ inner: S{} }}\n", i + 1));
    }
    source.push_str(&format!("struct S{depth} {{ v: Int }}\n"));
    source.push_str(
        "struct State { root: S0 }\nimpl State {\n    action init() -> State { State { root: ",
    );
    for i in 0..depth {
        source.push_str(&format!("S{i} {{ inner: "));
    }
    source.push_str(&format!("S{depth} {{ v: 7 }}"));
    for _ in 0..depth {
        source.push_str(" }");
    }
    source.push_str(" } }\n    action step(self) -> State { self }\n}\nmodel m { init = State::init; next = State::step; }\n");
    let program = spock_types::load("deep.spock", &source, Some("m")).expect("loads");

    let mut json = String::from("{\"state\":{\"root\":");
    for _ in 0..depth {
        json.push_str("{\"inner\":");
    }
    json.push_str("{\"v\":7}");
    for _ in 0..depth {
        json.push('}');
    }
    json.push_str("}}\n");

    let trace = spock_types::trace(&program, "deep.jsonl", &json)
        .expect("150-deep nested JSON trace must parse without hitting serde_json recursion limit");
    assert_eq!(trace.events.len(), 1);
}
