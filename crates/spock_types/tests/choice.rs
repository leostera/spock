//! `any` chooses steps and `exists` is a Boolean quantifier (RFD0019). A bound `any` with arms
//! lowers to the step tree of its nested spelling, and formatting, which flattens that
//! spelling, changes no program.

use spock_ir::{Program, Step};
use spock_types::load;

/// A spec whose `next` is `NEXT`, with `exists` in an invariant and a temporal property, and
/// a bound `any` with arms in a fairness's action.
const SPEC: &str = "
type Proc;
type Pc = | Idle | Busy | Done

struct State { pc: Map<Proc, Pc>, n: Int }

impl State {
    action init() -> State { State { pc: { p -> Idle for p: Proc }, n: 0 } }

    action start(self, p: Proc) -> State {
        require self.pc[p] == Idle;
        Self { ..self, pc: self.pc.update(p, Busy) }
    }

    action finish(self, p: Proc) -> State {
        require self.pc[p] == Busy;
        Self { ..self, pc: self.pc.update(p, Done), n: self.n + 1 }
    }

    action next(self) -> State {
        NEXT
    }

    fn nobody_stuck(self) -> Bool { !(exists p: Proc { self.pc[p] == Busy && self.n > 2 }) }

    fn someone_ends() -> Temporal { exists p: Proc { eventually(fn(s: State) { s.pc[p] == Done }) } }
}

model m {
    type Proc = {a, b};
    init = State::init;
    next = State::next;
    invariants = [State::nobody_stuck];
    properties = [State::someone_ends];
    fairness = [weakly_fair(fn(s: State) { any p: Proc { s.start(p), s.finish(p) } })];
}
";

fn spec(next: &str) -> String {
    SPEC.replace("NEXT", next)
}

fn lower(source: &str) -> Program {
    load("choice.spock", source, None)
        .unwrap_or_else(|e| panic!("{}", e.render("choice.spock", source)))
}

/// The program as JSON with every source span zeroed: spellings of different lengths lower
/// to the same program when only their spans differ.
fn without_spans(program: &Program) -> serde_json::Value {
    fn zero(value: &mut serde_json::Value) {
        match value {
            serde_json::Value::Object(map) => {
                if map.len() == 3 && ["file", "lo", "hi"].iter().all(|k| map.contains_key(*k)) {
                    map.insert("lo".into(), 0.into());
                    map.insert("hi".into(), 0.into());
                }
                map.values_mut().for_each(zero);
            }
            serde_json::Value::Array(items) => items.iter_mut().for_each(zero),
            _ => {}
        }
    }
    let mut value = serde_json::to_value(program).expect("a program is JSON");
    zero(&mut value);
    value
}

fn next_body(program: &Program) -> &Step {
    &program.actions[program.model.next.index()].body
}

#[test]
fn bound_arms_lower_to_the_step_tree_of_the_nested_spelling() {
    let flat = lower(&spec("any p: Proc { self.start(p), self.finish(p) }"));
    let nested = lower(&spec("any p: Proc { any { self.start(p), self.finish(p) } }"));
    assert_eq!(without_spans(&flat), without_spans(&nested));
    let Step::OneOf { then, .. } = next_body(&flat) else { panic!("{:?}", next_body(&flat)) };
    let Step::Any(arms) = then.as_ref() else { panic!("{then:?}") };
    assert_eq!(arms.len(), 2);
    assert!(arms.iter().all(|arm| matches!(arm, Step::Bind { .. })), "{arms:?}");
}

#[test]
fn an_arm_s_guard_guards_only_that_arm() {
    let program =
        lower(&spec("any p: Proc { { require self.n > 0; self.start(p) }, self.finish(p) }"));
    let Step::OneOf { then, .. } = next_body(&program) else { panic!() };
    let Step::Any(arms) = then.as_ref() else { panic!("{then:?}") };
    assert!(matches!(&arms[0], Step::If { otherwise, .. } if **otherwise == Step::Stop));
    assert!(matches!(&arms[1], Step::Bind { .. }), "{:?}", arms[1]);
}

#[test]
fn several_binders_bind_every_arm() {
    let flat = lower(&spec("any p: Proc, q: Proc { self.start(p), self.finish(q) }"));
    let nested =
        lower(&spec("any p: Proc { any q: Proc { any { self.start(p), self.finish(q) } } }"));
    assert_eq!(without_spans(&flat), without_spans(&nested));
}

#[test]
fn formatting_flattens_a_redundant_choice_and_changes_no_program() {
    let nested =
        spec("any p: Proc {\n            any { self.start(p), self.finish(p) }\n        }");
    let formatted = spock_syntax::format(&nested).expect("formats");
    assert!(formatted.contains("any p: Proc { self.start(p), self.finish(p) }"), "{formatted}");
    assert_eq!(without_spans(&lower(&formatted)), without_spans(&lower(&nested)));
}

/// The first error lowering `SPEC` with `next`, and `extra` in `impl State`.
fn error(next: &str, extra: &str) -> String {
    let source = spec(next).replace("impl State {", &format!("impl State {{\n{extra}\n"));
    match load("choice.spock", &source, None) {
        Ok(_) => panic!("lowered:\n{source}"),
        Err(e) => e.message,
    }
}

#[test]
fn any_and_exists_are_not_interchangeable() {
    let any =
        "`any` chooses steps, in an action; for a Boolean quantifier write `exists x: T { .. }`";
    let step = "self";
    assert_eq!(error(step, "fn f(self) -> Bool { any p: Proc { self.pc[p] == Idle } }"), any);
    assert_eq!(error("require any p: Proc { self.pc[p] == Idle }; self", ""), any);
    let temporal = spec(step).replace("Temporal { exists p", "Temporal { any p");
    assert_eq!(load("choice.spock", &temporal, None).map(|_| ()).unwrap_err().message, any);
    assert_eq!(
        error(step, "fn f(self) -> Bool { any { true, false } }"),
        "`any { .. }` chooses between steps, in an action; for booleans write `||`"
    );
    assert_eq!(
        error("exists p: Proc { self.pc[p] == Idle }", ""),
        "`exists` is a Boolean quantifier, not a step; to take a step for each binding write \
         `any x: T { .. }`"
    );
    assert_eq!(
        error("all p: Proc { self.pc[p] == Idle }", ""),
        "`all` is a Boolean quantifier, not a step; to take a step for each binding write \
         `any x: T { .. }`"
    );
}
