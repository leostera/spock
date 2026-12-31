//! Lowering every spec in `specs/`, and what the checker rejects.

use spock_ir::{Step, Temporal, TypeDefKind};
use spock_types::{load, load_abstract, models};

fn specs() -> Vec<(String, String)> {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../../specs");
    let mut out = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|e| e == "spock") {
            out.push((path.display().to_string(), std::fs::read_to_string(&path).unwrap()));
        }
    }
    out.sort();
    out
}

#[test]
fn every_model_of_every_spec_lowers() {
    for (path, source) in specs() {
        let file = spock_syntax::parse(&source).unwrap();
        for model in models(&file) {
            if let Err(e) = load(&path, &source, Some(&model)) {
                let rendered = e.render(&path, &source);
                // Proof/symbolic models may leave abstract `type T;` and
                // `const C: Ty;` declarations unbound (RFD0009).
                let unbound = rendered.contains(" unbound:")
                    && (rendered.contains("leaves type ") || rendered.contains("leaves constant "));
                if unbound {
                    if let Err(abs_err) = load_abstract(&path, &source, Some(&model)) {
                        let msgs: Vec<String> =
                            abs_err.iter().map(|d| d.render(&path, &source)).collect();
                        panic!("{}", msgs.join("\n"));
                    }
                } else {
                    panic!("{rendered}");
                }
            }
        }
    }
}

#[test]
fn every_spec_line_fits_in_100_columns() {
    for (path, source) in specs() {
        for (i, line) in source.lines().enumerate() {
            let width = line.chars().count();
            assert!(width <= 100, "{path}:{}: {width} columns", i + 1);
        }
    }
}

#[test]
fn the_lost_update_lowers_to_its_parts() {
    let (path, source) =
        specs().into_iter().find(|(p, _)| p.ends_with("lost_update.spock")).unwrap();
    let program = load(&path, &source, Some("two_procs")).unwrap();
    let names: Vec<&str> = program.state_fields().iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["x", "pc", "reg"]);
    assert_eq!(program.show(program.state_fields()[1].ty), "Map<Proc, Pc>");
    let (path, source) = specs().into_iter().find(|(p, _)| p.ends_with("ewd840.spock")).unwrap();
    let ring = load(&path, &source, Some("ring_of_3")).unwrap();
    let types: Vec<String> = ring.state_fields().iter().map(|f| ring.show(f.ty)).collect();
    assert_eq!(types, ["Map<0..=N - 1, Bool>", "Map<0..=N - 1, Color>", "0..=N - 1", "Color"]);
    let proc = program.types.iter().find(|t| t.name == "Proc").unwrap();
    assert_eq!(proc.kind, TypeDefKind::Atoms(vec!["a".into(), "b".into()]));
    let next = &program.actions[program.model.next.index()];
    assert_eq!(next.name, "State::next");
    assert!(matches!(next.body, Step::OneOf { .. }));
    let read = program.actions.iter().find(|a| a.name == "State::read").unwrap();
    assert!(matches!(read.body, Step::If { .. }), "require is an if");
    assert_eq!(program.model.invariants.len(), 1);
    assert!(!program.model.deadlock);
}

const BASE: &str = "
type Proc;
type Pc = | Idle | Busy { job: Int }
struct State { pc: Map<Proc, Pc>, n: Int }
impl State {
    action init() -> State { State { pc: { p -> Idle for p: Proc }, n: 0 } }
    action next(self) -> State { self }
}
";

/// The first error lowering `BASE` plus `extra` with `model`.
fn error(extra: &str, model: &str) -> String {
    let source = format!(
        "{BASE}\n{extra}\nmodel m {{\n type Proc = {{a, b}};\n init = State::init;\n next = State::next;\n {model}\n}}"
    );
    match load("t.spock", &source, None) {
        Ok(_) => panic!("lowered:\n{source}"),
        Err(e) => e.message,
    }
}

fn ok(extra: &str, model: &str) {
    let source = format!(
        "{BASE}\n{extra}\nmodel m {{\n type Proc = {{a, b}};\n init = State::init;\n next = State::next;\n {model}\n}}"
    );
    if let Err(e) = load("t.spock", &source, None) {
        panic!("{}", e.render("t.spock", &source));
    }
}

#[test]
fn well_typed_constructs_lower() {
    // A match on a tuple covers every value when its arms do, together.
    ok(
        "impl State { fn f(self, p: Proc) -> Int {
            let a: Option<Int> = if self.n > 0 { Some(self.n) } else { None };
            match (a, Some(self.pc[p])) {
                (Some(_), Some(_)) => 0,
                (Some(_), None) => 1,
                (None, Some(Idle)) => 2,
                (None, Some(Busy { job })) => job,
                (None, None) => 3,
            }
        } }",
        "",
    );
    ok(
        "impl State { fn f(self) -> Int { match (self.n > 0, self.n > 1) {
            (true, true) | (false, false) => 0,
            (true, false) => 1,
            (false, true) => 2,
        } } }",
        "",
    );
    ok("impl State { fn busy(self) -> Int { { 0 for p: Proc } .len() } }", "");
    ok(
        "impl State {
            fn jobs(self) -> Set<Int> {
                { match self.pc[p] { Busy { job } => job, Idle => 0 } for p: Proc }
            }
            fn bounded(self) -> Bool { all j in self.jobs() { j < 10 } }
            action start(self, p: Proc) -> State {
                require self.pc[p] == Idle;
                let job = one_of(0..3);
                Self { ..self, pc: self.pc.update(p, Busy { job }), n: self.n + 1 }
            }
            action step(self) -> State {
                any p: Proc { any { self.start(p), { require self.n > 5; self } } }
            }
            fn progress() -> Temporal {
                all p: Proc {
                    leads_to(fn(s: State) { s.pc[p] != Idle }, fn(s: State) { s.pc[p] == Idle })
                }
            }
        }",
        "invariants = [State::bounded];
         properties = [State::progress];
         fairness = [all p: Proc { weakly_fair(fn(s: State) { s.start(p) }) }, strongly_fair(State::step)];
         symmetry = [Proc];",
    );
    ok(
        "impl State {
            fn sums(self) -> Set<Int> { { a + b for (a, b) in {(1, 2), (3, 4)} if a < b } }
            fn ordered(self) -> Bool { all (a, (b, c)) in {(1, (2, 3))} { a < b && b < c } }
            fn least(self) -> (Int, Int) { choose (a, b) in {(1, 2)} { a < b } }
            action assign(self) -> State {
                any (p, j) in { (p, 1) for p: Proc } { Self { ..self, pc: self.pc.update(p, Busy { job: j }) } }
            }
        }",
        "",
    );
    ok(
        "fn idle(pc: Map<Proc, Pc>, p: Proc) -> Map<Proc, Pc> { pc.update(p, Idle) }
         impl State { action stop(self, p: Proc) -> State { Self { ..self, pc: idle(self.pc, p) } } }",
        "",
    );
    ok(
        "const N: Int; type Small = 0..N; impl State { fn small(self) -> Bool { all i: Small { i < N } } }",
        "const N = 3;",
    );
    ok(
        "impl State { fn opt(self) -> Option<Int> { if self.n > 0 { Some(self.n) } else { None } } }",
        "",
    );
    ok("impl State { fn pair(self) -> Int { let (a, b) = (1, self.n); a + b } }", "");
    // An alias of a range is one type, inside an `Option` too.
    ok(
        "const N: Int; type Small = 0..N;
         fn last(m: Map<Proc, Option<Small>>, p: Proc) -> Option<Small> { m[p] }",
        "const N = 3;",
    );
    // A map keyed by tuples of its binders, with a domain that uses an earlier binder.
    ok(
        "impl State {
            fn pairs(self) -> Map<(Proc, Int), Bool> {
                { (p, i) -> i < self.n for p: Proc, i in 0..self.n }
            }
            fn swapped(self) -> Map<(Int, Int), Int> { { (a, b) -> a - b for (a, b) in {(1, 2)} } }
            fn busy(self, p: Proc) -> Bool { self.pairs()[(p, 0)] || self.swapped()[(1, 2)] < 0 }
        }",
        "",
    );
    // `None`, `{}` and `[]` take their type from another branch.
    ok(
        "impl State {
            fn job(self, p: Proc) -> Int {
                let a = if self.n > 0 { None } else { Some(self.n) };
                let b = match self.pc[p] { Idle => None, Busy { job } => Some(job) };
                let c = if self.n > 0 { {} } else { {self.n} };
                let d = match a { None => [], Some(x) => [x] };
                if a == b && c.len() == d.len() { 1 } else { 0 }
            }
        }",
        "",
    );
    // A closure's own binders aren't its parameters.
    ok(
        "impl State {
            fn somebody_busy() -> Temporal {
                always(eventually(fn(s: State) { exists p: Proc { s.pc[p] != Idle } }))
            }
        }",
        "properties = [State::somebody_busy];",
    );
}

#[test]
fn recursion_is_marked_on_functions_and_rejected_on_actions() {
    let source = format!(
        "{BASE}\nfn sum(n: Int) -> Int {{ if n == 0 {{ 0 }} else {{ n + sum(n - 1) }} }}\nfn twice(n: Int) -> Int {{ n + n }}\nmodel m {{ type Proc = {{a}}; init = State::init; next = State::next; }}"
    );
    let program = load("t.spock", &source, None).unwrap();
    let recursive: Vec<(&str, bool)> =
        program.fns.iter().map(|f| (f.name.as_str(), f.recursive)).collect();
    assert_eq!(recursive, [("sum", true), ("twice", false)]);
    assert_eq!(
        error("impl State { action again(self) -> State { any { self, self.again() } } }", ""),
        "action State::again reaches itself, through the actions it takes steps of or asks \
         `enabled` about; an action can't be recursive"
    );
    // Through enabled, and through a function that asks it.
    assert!(
        error(
            "impl State {
                fn stuck(self) -> Bool { !enabled(self.wait()) }
                action wait(self) -> State { require !self.stuck(); self }
            }",
            "",
        )
        .starts_with("action State::wait reaches itself")
    );
}

#[test]
fn constants_come_after_the_bounds_of_the_ranges_they_list() {
    let source = "const N: Int;
type Node = 0..N;
const NODES: Set<Node> = { n for n: Node };
struct State { x: Int }
impl State {
    action init() -> State { State { x: NODES.len() } }
    action next(self) -> State { self }
}
model m { const N = 2; init = State::init; next = State::next; }";
    let program =
        load("t.spock", source, None).unwrap_or_else(|e| panic!("{}", e.render("t.spock", source)));
    let names: Vec<&str> = program.consts.iter().map(|c| c.name.as_str()).collect();
    let at = |name: &str| names.iter().position(|n| *n == name).unwrap();
    assert!(at("N") < at("N - 1") && at("N - 1") < at("NODES"), "{names:?}");
    // A constant can't list a range bounded by itself.
    let cycle = "type Node = 0..N;
const N: Int = { n for n: Node }.len();
struct State { x: Int }
impl State {
    action init() -> State { State { x: N } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }";
    let message = load("t.spock", cycle, None).unwrap_err().message;
    assert_eq!(message, "constant N needs itself, through the bounds of a range");
}

#[test]
fn every_item_with_an_error_reports_it() {
    let source = format!(
        "{BASE}
const C: Int = true;
fn f() -> Int {{ false }}
fn g() -> Int {{ 1 }}
fn h() -> Bool {{ nope }}
model m {{ type Proc = {{a, b}}; init = State::init; next = State::next; }}"
    );
    let errors = spock_types::load_all("t.spock", &source, None).unwrap_err();
    let messages: Vec<&str> = errors.iter().map(|d| d.message.as_str()).collect();
    assert_eq!(
        messages,
        ["expected `Int`, found `Bool`", "expected `Int`, found `Bool`", "there's no nope here"]
    );
    assert!(errors.windows(2).all(|w| w[0].span.lo < w[1].span.lo), "in the file's order");
    assert_eq!(load("t.spock", &source, None).unwrap_err().message, messages[0]);
}

#[test]
fn constants_may_call_functions() {
    // QUORUMS calls a function that lists NODES, which comes later; MAX calls a recursive one.
    let source = "const N: Int;
type Node = 0..N;
const QUORUMS: Set<Set<Node>> = majorities();
const NODES: Set<Node> = { n for n: Node };
const MAX: Int = fact(N);
fn majorities() -> Set<Set<Node>> { { q for q in NODES.subsets() if 2 * q.len() > N } }
fn fact(n: Int) -> Int { if n == 0 { 1 } else { n * fact(n - 1) } }
struct State { x: Int }
impl State {
    action init() -> State { State { x: QUORUMS.len() + MAX } }
    action next(self) -> State { self }
}
model m { const N = 3; init = State::init; next = State::next; }";
    let program =
        load("t.spock", source, None).unwrap_or_else(|e| panic!("{}", e.render("t.spock", source)));
    let names: Vec<&str> = program.consts.iter().map(|c| c.name.as_str()).collect();
    let at = |name: &str| names.iter().position(|n| *n == name).unwrap();
    assert!(at("N") < at("NODES") && at("NODES") < at("QUORUMS"), "{names:?}");
    assert!(at("N") < at("MAX"), "{names:?}");
    // A constant can't call a function that needs the constant.
    let cycle = "const C: Int = next_c();
fn next_c() -> Int { C + 1 }
struct State { x: Int }
impl State {
    action init() -> State { State { x: C } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }";
    let message = load("t.spock", cycle, None).unwrap_err().message;
    assert_eq!(message, "constant C needs itself, through the function next_c");
}

#[test]
fn require_let_is_a_match_that_stops_otherwise() {
    let source = format!(
        "{BASE}\nimpl State {{\n action work(self, p: Proc) -> State {{\n require let Busy {{ job }} = self.pc[p];\n Self {{ ..self, n: job }}\n }}\n}}\nmodel m {{\n type Proc = {{a, b}};\n init = State::init;\n next = State::next;\n}}"
    );
    let program = load("t.spock", &source, None)
        .unwrap_or_else(|e| panic!("{}", e.render("t.spock", &source)));
    let work = program.actions.iter().find(|a| a.name == "State::work").unwrap();
    let Step::Match { arms, .. } = &work.body else { panic!("{:?}", work.body) };
    assert_eq!(arms.len(), 2);
    assert!(matches!(arms[0].1, Step::Yield(_)));
    assert_eq!(arms[1], (spock_ir::Pattern::Wild, Step::Stop));
}

#[test]
fn errors_say_what_is_wrong() {
    assert_eq!(
        error(
            "impl State { fn f(self) -> Bool { all (a, b) in {(1, 2)}, c in {a} { c < b } } }",
            ""
        ),
        "this binder's domain uses a part of a tuple an earlier binder takes apart; bind that tuple by name"
    );
    assert_eq!(
        error(
            "impl State { fn f() -> Temporal { all (p, q) in {(1, 2)} { always(fn(s: State) { s.n < p + q }) } } }",
            "properties = [State::f];"
        ),
        "a formula's binder is a name"
    );
    assert_eq!(
        error("impl State { fn f(self) -> Bool { all Some(x) in {Some(1)} { x > 0 } } }", ""),
        "a binder is a name or a tuple of names"
    );
    assert_eq!(
        error(
            "impl State { fn f(self) -> Bool { let a = if self.n > 0 { None } else { None }; true } }",
            ""
        ),
        "None needs a type here, such as a field's or a parameter's"
    );
    let key = "a map comprehension's key is its binder, `{ k -> v for k in s }`, or its \
               binders' names in a tuple, `{ (a, b) -> v for a: A, b: B }`";
    for map in [
        "{ p -> 0 for q: Proc }",
        "{ (q, p) -> 0 for p: Proc, q: Proc }",
        "{ (p, 1) -> 0 for p: Proc }",
    ] {
        assert_eq!(
            error(&format!("fn f() -> Map<(Proc, Int), Int> {{ {map} }}"), ""),
            key,
            "{map}"
        );
    }
    assert_eq!(
        error("impl State { fn f(self) -> Int { true } }", ""),
        "expected `Int`, found `Bool`"
    );
    assert_eq!(error("impl State { fn f(self) -> Int { self.m } }", ""), "`State` has no field m");
    assert_eq!(
        error("impl State { fn f(self) -> Bool { ({} | {}).is_empty() } }", ""),
        "an empty set needs a type here, such as a field's"
    );
    assert_eq!(
        error("impl State { fn f(self, p: Proc) -> Int { match self.pc[p] { Idle => 0 } } }", ""),
        "this `match` doesn't cover `Busy { .. }`; add an arm or `_`"
    );
    let pair = "let o: Option<Int> = if self.n > 0 { Some(self.n) } else { None };";
    assert_eq!(
        error(
            &format!(
                "impl State {{ fn f(self) -> Int {{ {pair} match (o, self.n > 1) {{
                    (Some(_), true) => 0,
                    (None, _) => 1,
                }} }} }}"
            ),
            ""
        ),
        "this `match` doesn't cover `(Some(_), false)`; add an arm or `_`"
    );
    assert_eq!(
        error(
            "impl State { fn f(self, p: Proc) -> Int { match Some(self.pc[p]) {
                Some(Idle) | None => 0,
            } } }",
            ""
        ),
        "this `match` doesn't cover `Some(Busy { .. })`; add an arm or `_`"
    );
    assert_eq!(
        error(
            "impl State { fn f(self) -> Int { match (self.n, self.n > 0) { (0, _) => 0, (_, true) => 1 } } }",
            ""
        ),
        "this `match` doesn't cover `(_, false)`; add an arm or `_`"
    );
    assert_eq!(
        error("impl State { fn f(self) -> Int { match self.n { 0 => 0, 1 => 1 } } }", ""),
        "this `match` doesn't cover every value; add an arm or `_`"
    );
    assert_eq!(
        error(
            "impl State { action a(self) -> State { require let (x, y) = (self.n, 1); self } }",
            ""
        ),
        "this pattern matches every value, so it guards nothing; write `let`"
    );
    assert_eq!(
        error("impl State { fn f(self) -> Bool { all n: Int { n > 0 } } }", ""),
        "`Int` has infinitely many values; bind `x in s` instead"
    );
    assert_eq!(error("const N: Int;", ""), "model m needs a value for N: `const N = ..;`");
    assert_eq!(
        error("", "invariants = [State::init];"),
        "State::init must be fn(self) -> Bool to be one of the invariants"
    );
    assert_eq!(
        error("impl State { fn f(self) -> Bool { self.next() == self } }", ""),
        "State::next is an action: it takes a step, in an action, `enabled(..)` or `steps_to(..)`"
    );
    assert_eq!(
        error("impl State { action a(self) -> State { if self.n > 0 { self } } }", ""),
        "an action's `if` needs an `else`; for a guard, write `require`"
    );
    assert_eq!(
        error("impl State { fn f(self) -> Bool { require true; true } }", ""),
        "`require` is a guard of an action; a function has no guards"
    );
    assert_eq!(
        error(
            "impl State { fn f(self, p: Proc) -> Bool { require let Idle = self.pc[p]; true } }",
            ""
        ),
        "`require` is a guard of an action; a function has no guards"
    );
    assert_eq!(
        error("impl State { action a(self) -> State { require let n = self.n; self } }", ""),
        "this pattern matches every value, so it guards nothing; write `let`"
    );
    assert_eq!(
        error(
            "impl State { fn f() -> Temporal { eventually(fn(s: State) { { s.n > 0 } }) } }",
            "properties = [State::f];"
        ),
        "expected `Bool`, found `Set<Bool>`: braces around one value make a set; group with parentheses"
    );
    assert_eq!(
        error(
            "impl State { fn f() -> Temporal { eventually(|s: State| s.n > 0) } }",
            "properties = [State::f];"
        ),
        "`|...|` closure syntax was replaced by `fn(...) { ... }`; run `spock fmt` to migrate automatically"
    );
    assert_eq!(error("", "check = 0;"), "check is `true` or `false`");
    assert_eq!(
        error("", "colour = 3;"),
        "a model has no setting colour; it has init, next, assumptions, invariants, inductive, step_properties, constraints, step_constraints, properties, fairness, symmetry, view, deadlock, terminal, hidden, check, expect, spec and refines"
    );
}

fn file(name: &str) -> (String, String) {
    let path = format!("{}/tests/files/{name}", env!("CARGO_MANIFEST_DIR"));
    let source = std::fs::read_to_string(&path).unwrap();
    (path, source)
}

#[test]
fn a_file_uses_another_with_what_it_leaves_to_a_model() {
    let (path, source) = file("pairs.spock");
    let program = load(&path, &source, Some("counted")).unwrap_or_else(|d| panic!("{d}"));
    let names: Vec<&str> = program.types.iter().map(|t| t.name.as_str()).collect();
    for name in ["Node", "State", "counter::Phase", "counter::State", "small::State"] {
        assert!(names.contains(&name), "{name} in {names:?}");
    }
    // counter's Proc is pairs' Node, not a type of its own.
    assert!(!names.iter().any(|n| n.ends_with("Proc")), "{names:?}");
    let consts: Vec<&str> = program.consts.iter().map(|c| c.name.as_str()).collect();
    assert!(consts.contains(&"counter::N") && consts.contains(&"small::N"), "{consts:?}");
    assert_eq!(program.files.len(), 2, "pairs.spock and counter.spock, once: {:?}", program.files);
    assert!(program.fns.iter().any(|f| f.name == "counter::State::phase"));
    assert!(program.actions.iter().any(|a| a.name == "small::State::step"));
}

#[test]
fn a_refinement_is_a_step_property_and_temporal_properties() {
    let (path, source) = file("pairs.spock");
    let program = load(&path, &source, Some("counted")).unwrap();
    let model = &program.model;
    let steps: Vec<&str> =
        model.step_properties.iter().map(|f| program.fns[f.index()].name.as_str()).collect();
    assert_eq!(steps, ["refines counter::main via State::as_counter"]);
    let properties: Vec<&str> = model.properties.iter().map(|p| p.name.as_str()).collect();
    assert_eq!(
        properties,
        [
            "refines counter::main via State::as_counter: initial states",
            "refines counter::main via State::as_counter: fairness",
        ]
    );
    let spec = load(&path, &source, Some("counter_itself")).unwrap();
    assert_eq!(spec.actions[spec.model.init.index()].name, "counter::State::init");
    assert_eq!(spec.model.fairness.len(), 1);
}

#[test]
fn steps_to_is_enabled_of_an_action_made_once_for_each_action() {
    let path = format!("{}/tests/files/inline.spock", env!("CARGO_MANIFEST_DIR"));
    let source = |property: &str| {
        format!(
            "struct State {{ x: Int }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action up(self, by: Int) -> State {{ State {{ x: self.x + by }} }}
    action next(self) -> State {{ self.up(1) }}
    fn p(self, next: State) -> Bool {{ {property} }}
}}
model m {{ init = State::init; next = State::next; step_properties = [State::p]; }}"
        )
    };
    let program =
        load(&path, &source("steps_to(self.up(1), next) || steps_to(self.up(2), next)"), None)
            .unwrap_or_else(|d| panic!("{d}"));
    let made: Vec<&str> = program
        .actions
        .iter()
        .map(|a| a.name.as_str())
        .filter(|name| name.ends_with("(to a state)"))
        .collect();
    assert_eq!(made, ["State::up (to a state)"]);
    let error = |property: &str| load(&path, &source(property), None).unwrap_err().message;
    assert_eq!(error("steps_to(self.up(1))"), "steps_to takes an action call and a state");
    assert_eq!(
        error("steps_to(self.x, next)"),
        "steps_to takes an action call: `steps_to(self.step(p), next)`"
    );
    assert_eq!(error("steps_to(self.up(1), 3)"), "expected `State`, found `Int`");
}

#[test]
fn a_step_predicate_needs_always_or_eventually_around_it() {
    let source = |formula: &str| {
        format!(
            "impl State {{
                fn moves(self, next: State) -> Bool {{ next.n != self.n }}
                fn small(self) -> Bool {{ self.n < 3 }}
                fn moving() -> Temporal {{ State::moves }}
                fn f() -> Temporal {{ {formula} }}
            }}"
        )
    };
    let message = "a step predicate in a temporal formula needs `always` or `eventually` around \
                   it, as TLA+'s `[][A]_v` and `<><<A>>_v`";
    for formula in [
        "State::moves",
        "!State::moves",
        "State::moves ==> always(State::small)",
        "all p: Proc { fn(s: State, t: State) { s.pc[p] != t.pc[p] } }",
        "State::moving() && eventually(State::small)",
    ] {
        assert_eq!(error(&source(formula), "properties = [State::f];"), message, "{formula}");
    }
    for formula in [
        "always(State::moves)",
        "eventually(State::moves)",
        "!eventually(State::moves)",
        "always(State::moves ==> eventually(State::small))",
        "leads_to(State::moves, State::small)",
        "always(eventually(State::moving()))",
        "all p: Proc { always(eventually(fn(s: State, t: State) { s.pc[p] != t.pc[p] })) }",
    ] {
        ok(&source(formula), "properties = [State::f];");
    }
}

#[test]
fn assumptions_are_functions_of_the_constants_and_may_be_all_a_model_checks() {
    let extra = "fn two() -> Int { 2 }
                 fn procs() -> Bool { { p for p: Proc }.len() == two() }
                 impl State { fn small() -> Bool { two() < 3 } fn ok(self) -> Bool { true } }";
    let source =
        |model: &str| format!("{BASE}\n{extra}\nmodel m {{ type Proc = {{a, b}}; {model} }}");
    let lowered = |model: &str| load("t.spock", &source(model), None);
    // Beside a behavior, in order.
    let behavior = "init = State::init; next = State::next;";
    let program = lowered(&format!("{behavior} assumptions = [State::small, procs];")).unwrap();
    let names: Vec<&str> =
        program.model.assumptions.iter().map(|f| program.fns[f.index()].name.as_str()).collect();
    assert_eq!(names, ["State::small", "procs"]);
    assert_eq!(program.actions[program.model.init.index()].name, "State::init");
    // Alone: init yields nothing, so there are no states, of the file's State.
    let program = lowered("assumptions = [procs];").unwrap();
    assert_eq!(program.model.assumptions.len(), 1);
    let init = &program.actions[program.model.init.index()];
    assert_eq!((init.name.as_str(), &init.body), ("init (no states)", &Step::Stop));
    let next = &program.actions[program.model.next.index()];
    assert_eq!((next.name.as_str(), next.params, &next.body), ("next (no states)", 1, &Step::Stop));
    assert_eq!(program.def(program.state).name, "State");
    assert_eq!(program.state_fields().len(), 2);
    // A file without a State gets an empty one.
    let alone = "const N: Int;\nfn positive() -> Bool { N > 0 }\n\
                 model m { const N = 1; assumptions = [positive]; }";
    let program = load("t.spock", alone, None).unwrap();
    assert_eq!(program.def(program.state).name, "State");
    assert!(program.state_fields().is_empty());
    assert_eq!(program.validate(), Ok(()));
    let message = |model: &str| lowered(model).map(|_| ()).unwrap_err().message;
    assert_eq!(
        message("assumptions = [two];"),
        "two must be fn() -> Bool to be one of the assumptions"
    );
    assert_eq!(
        message("assumptions = [State::ok];"),
        "State::ok must be fn() -> Bool to be one of the assumptions"
    );
    assert_eq!(
        message("assumptions = [procs]; invariants = [State::ok];"),
        "model m has no states without init and next, so its invariants would check nothing"
    );
    assert_eq!(
        message("assumptions = [procs]; init = State::init;"),
        "model m needs `next = State::next;`"
    );
    assert_eq!(message("assumptions = [];"), "model m needs `init = State::init;`");
}

#[test]
fn a_real_fairness_view_cannot_hide_a_ghost_target_comparison() {
    let source = "
struct State { x: Int, #g: Int }
impl State {
    action init() -> State { State { x: 0, #g: 0 } }
    action next(self) -> State { self }
    fn request() -> Fairness { [strongly_fair(State::next, changes: fn(s: State) { s.x })] }
}
model m { init = State::init; next = State::next; properties = [State::request]; }
";
    let error = load("ghost.spock", source, Some("m")).expect_err("unchecked ghost comparison");
    assert!(error.to_string().contains("action guard"), "{error}");
}

#[test]
fn a_property_may_be_a_fairness() {
    let path = format!("{}/tests/files/inline.spock", env!("CARGO_MANIFEST_DIR"));
    let source = |properties: &str| {
        format!(
            "struct State {{ x: Int }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action next(self) -> State {{ State {{ x: 1 - self.x }} }}
    fn fair() -> Fairness {{ [weakly_fair(State::next)] }}
    fn at_one(self) -> Bool {{ self.x == 1 }}
    fn fair_then_one() -> Temporal {{
        strongly_fair(State::next) ==> always(eventually(State::at_one))
    }}
}}
model m {{ init = State::init; next = State::next; properties = [{properties}]; }}"
        )
    };
    let formula = |properties: &str| {
        let program = load(&path, &source(properties), None).unwrap_or_else(|d| panic!("{d}"));
        let property = &program.model.properties[0];
        (property.name.clone(), property.formula.clone())
    };
    // weakly_fair(a) is always(eventually(!enabled <a>)) || always(eventually(<a>)).
    let (name, weak) = formula("State::fair");
    assert_eq!(name, "State::fair");
    let Temporal::Or(sides) = weak else { panic!("{weak:?}") };
    let [Temporal::Always(disabled), Temporal::Always(taken)] = sides.as_slice() else {
        panic!("{sides:?}")
    };
    assert!(
        matches!(**disabled, Temporal::Eventually(ref p) if matches!(**p, Temporal::State(..)))
    );
    assert!(matches!(**taken, Temporal::Eventually(ref p) if matches!(**p, Temporal::Step(..))));
    // strongly_fair(a) is eventually(always(!enabled <a>)) || always(eventually(<a>)), and
    // either may be part of a formula.
    let (_, strong) = formula("State::fair_then_one");
    let Temporal::Implies(fair, _) = strong else { panic!("{strong:?}") };
    let Temporal::Or(sides) = *fair else { panic!("{fair:?}") };
    assert!(matches!(sides[0], Temporal::Eventually(ref p) if matches!(**p, Temporal::Always(_))));
}

#[test]
fn a_use_gives_what_the_file_leaves_to_a_model_and_only_that() {
    let dir = format!("{}/tests/files", env!("CARGO_MANIFEST_DIR"));
    let path = format!("{dir}/inline.spock");
    let error = |source: &str| match load(&path, source, None) {
        Ok(_) => panic!("{source} lowers"),
        Err(d) => (d.message, d.file),
    };
    let tail = "struct State { x: Int }
impl State { action init() -> State { State { x: 0 } } action next(self) -> State { self } }
model m { type Node = {a}; init = State::init; next = State::next; }";
    assert_eq!(
        error(&format!("type Node;\nuse counter {{ const N = 1; }}\n{tail}")),
        (
            "use counter needs `type Proc = ..;`: counter.spock leaves the type to a model".into(),
            None
        )
    );
    assert_eq!(
        error(&format!(
            "type Node;\nuse counter {{ type Proc = Node; const N = 1; const M = 2; }}\n{tail}"
        ))
        .0,
        "counter.spock has no constant M without a value to give"
    );
    assert_eq!(
        error(&format!(
            "type Node;\nuse counter {{ type Proc = Node; type Proc = Node; const N = 1; }}\n{tail}"
        ))
        .0,
        "this use gives Proc twice"
    );
    assert_eq!(
        error(&format!("type Node;\nuse counter {{ type Proc = Node; const N = 1; }}\nuse counter {{ type Proc = Node; const N = 2; }}\n{tail}")).0,
        "this file uses a file as counter twice; name one `as` another"
    );
    let (message, file) = error(&format!("type Node;\nuse nowhere;\n{tail}"));
    assert!(message.starts_with("`use nowhere` names "), "{message}");
    assert!(message.contains("nowhere.spock, which can't be read: "), "{message}");
    assert_eq!(file, None);
    let (message, file) = error(&format!("type Node;\nuse loop_a;\n{tail}"));
    assert_eq!(message, "`use loop_a` closes a cycle: loop_a -> loop_b -> loop_a");
    assert!(file.unwrap().ends_with("loop_b.spock"));
    // An error in a used file says which file.
    let (message, file) = error(&format!("type Node;\nuse broken;\n{tail}"));
    assert_eq!(message, "expected `Bool`, found `Int`");
    assert!(file.unwrap().ends_with("broken.spock"));
}

#[test]
fn a_refinement_maps_states_to_the_spec_s() {
    let dir = format!("{}/tests/files", env!("CARGO_MANIFEST_DIR"));
    let path = format!("{dir}/inline.spock");
    let source = "type Node;
use counter { type Proc = Node; const N = 1; }
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { self }
    fn as_counter(self) -> Int { self.x }
}
model m {
    type Node = {a};
    init = State::init;
    next = State::next;
    refines = [counter::main via State::as_counter];
}
model n {
    type Node = {a};
    init = State::init;
    next = State::next;
    refines = [counter::other via State::as_counter];
}";
    let message = |model| load(&path, source, Some(model)).unwrap_err().message;
    assert_eq!(
        message("m"),
        "State::as_counter must be fn(self) -> `counter::State` to map the model's states to \
         counter::main's"
    );
    assert_eq!(message("n"), "there's no spec counter::other");
}

#[test]
fn a_used_file_s_constructor_takes_its_type_from_where_it_is() {
    let dir = format!("{}/tests/files", env!("CARGO_MANIFEST_DIR"));
    let path = format!("{dir}/inline.spock");
    let source = |phase: &str| {
        format!(
            "type Node;
use counter {{ type Proc = Node; const N = 1; }}
type Phase = counter::Phase;
struct State {{ phase: Phase }}
impl State {{
    action init() -> State {{ State {{ phase: Counting }} }}
    action next(self) -> State {{
        let phase = {phase};
        Self {{ ..self, phase }}
    }}
}}
model m {{ type Node = {{a}}; init = State::init; next = State::next; }}"
        )
    };
    // Another branch's type, or the alias's, names the constructor.
    for phase in [
        "if self.phase == Counting { Counted } else { self.phase }",
        "match self.phase { Counting => Counted, Counted => self.phase }",
        "if self.phase == Phase::Counting { Phase::Counted } else { Phase::Counting }",
    ] {
        load(&path, &source(phase), None).unwrap_or_else(|d| panic!("{phase}: {d}"));
    }
    let error = load(&path, &source("if true { Counted } else { Counting }"), None).unwrap_err();
    assert_eq!(
        error.message,
        "Counted needs a type here, such as a field's or a parameter's: it's counter::Phase::Counted"
    );
}

#[test]
fn a_model_inherits_and_overrides_another() {
    let source = "type Proc;
const FIX: Bool;
const N: Int;
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        require self.x < N;
        Self { ..self, x: self.x + if FIX { 1 } else { 2 } }
    }
    fn small(self) -> Bool { self.x <= N }
    fn tiny(self) -> Bool { self.x < N }
}
spec main {
    init = State::init;
    next = State::next;
}
model fixed {
    type Proc = {a, b};
    const FIX = true;
    const N = 2;
    init = State::init;
    next = State::next;
    invariants = [State::small];
    deadlock = false;
}
model bug {
    ..fixed;
    const FIX = false;
}
model tiny_bug {
    ..bug;
    type Proc = {a, b, c};
    const N = 3;
    invariants = [State::tiny];
    deadlock = true;
}
model via_spec {
    ..fixed;
    spec = main;
}";
    let bug = load("m.spock", source, Some("bug")).expect("bug lowers");
    assert_eq!(bug.model.name, "bug");
    assert!(!bug.model.deadlock);
    assert_eq!(bug.model.invariants.len(), 1);
    assert_eq!(bug.fns[bug.model.invariants[0].index()].name, "State::small");
    let fix_c = bug.consts.iter().find(|c| c.name == "FIX").expect("FIX");
    assert!(matches!(fix_c.value.as_ref().map(|e| &e.kind), Some(spock_ir::ExprKind::Bool(false))));
    let n_c = bug.consts.iter().find(|c| c.name == "N").expect("N");
    assert!(matches!(n_c.value.as_ref().map(|e| &e.kind), Some(spock_ir::ExprKind::Int(2))));

    let tiny = load("m.spock", source, Some("tiny_bug")).expect("tiny_bug lowers");
    assert!(tiny.model.deadlock);
    assert_eq!(tiny.fns[tiny.model.invariants[0].index()].name, "State::tiny");
    let proc = tiny.types.iter().find(|t| t.name == "Proc").expect("Proc");
    assert!(matches!(&proc.kind, spock_ir::TypeDefKind::Atoms(a) if a.len() == 3));
    let fix_c = tiny.consts.iter().find(|c| c.name == "FIX").expect("FIX");
    assert!(matches!(fix_c.value.as_ref().map(|e| &e.kind), Some(spock_ir::ExprKind::Bool(false))));

    let via = load("m.spock", source, Some("via_spec")).expect("via_spec lowers");
    assert_eq!(via.actions[via.model.init.index()].name, "State::init");

    // Errors: missing base, cycle, duplicate in the same model.
    let missing = load(
        "m.spock",
        "struct State { x: Int }
impl State { action init() -> State { State { x: 0 } } action next(self) -> State { self } }
model a { ..nope; }",
        Some("a"),
    )
    .unwrap_err();
    assert_eq!(missing.message, "there's no model named nope");

    let cycle = load(
        "m.spock",
        "struct State { x: Int }
impl State { action init() -> State { State { x: 0 } } action next(self) -> State { self } }
model a { ..b; }
model b { ..a; }",
        Some("a"),
    )
    .unwrap_err();
    assert_eq!(cycle.message, "models can't inherit in a cycle: a -> b -> a");

    let dup = load(
        "m.spock",
        "const N: Int;
struct State { x: Int }
impl State { action init() -> State { State { x: 0 } } action next(self) -> State { self } }
model a { const N = 1; init = State::init; next = State::next; }
model b { ..a; const N = 2; const N = 3; }",
        Some("b"),
    )
    .unwrap_err();
    assert_eq!(dup.message, "the model gives N twice");
}

#[test]
fn expect_validates_against_the_model() {
    let base = "const OK: Bool;
fn enough() -> Bool { OK }
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { Self { ..self, x: self.x + 1 } }
    fn small(self) -> Bool { self.x < 3 }
    fn grows(self, next: State) -> Bool { next.x >= self.x }
    fn done() -> Temporal { eventually(fn(s: State) { s.x == 5 }) }
}
model m {
    const OK = true;
    init = State::init;
    next = State::next;
    assumptions = [enough];
    invariants = [State::small];
    step_properties = [State::grows];
    properties = [State::done];
    EXPECT
}";
    let parse_expect = |expect: &str| {
        let src = base.replace("EXPECT", expect);
        spock_types::load_with_expect("e.spock", &src, None).map(|l| l.expect)
    };
    use spock_types::Expect;
    assert_eq!(parse_expect("").unwrap(), Expect::Ok);
    assert_eq!(parse_expect("expect = ok;").unwrap(), Expect::Ok);
    assert_eq!(parse_expect("expect = deadlock;").unwrap(), Expect::Deadlock);
    assert_eq!(parse_expect("expect = assumption;").unwrap(), Expect::Assumption(None));
    assert_eq!(
        parse_expect("expect = assumption(enough);").unwrap(),
        Expect::Assumption(Some("enough".into()))
    );
    assert_eq!(parse_expect("expect = invariant;").unwrap(), Expect::Invariant(None));
    assert_eq!(
        parse_expect("expect = invariant(State::small);").unwrap(),
        Expect::Invariant(Some("State::small".into()))
    );
    assert_eq!(parse_expect("expect = step_property;").unwrap(), Expect::StepProperty(None));
    assert_eq!(
        parse_expect("expect = step_property(State::grows);").unwrap(),
        Expect::StepProperty(Some("State::grows".into()))
    );
    assert_eq!(parse_expect("expect = property;").unwrap(), Expect::Property(None));
    assert_eq!(
        parse_expect("expect = property(State::done);").unwrap(),
        Expect::Property(Some("State::done".into()))
    );

    // Errors for mismatched expectations.
    assert_eq!(
        parse_expect("deadlock = false; expect = deadlock;").unwrap_err()[0].message,
        "the model has `deadlock = false`, so it can't deadlock"
    );
    assert_eq!(
        parse_expect("expect = invariant(State::grows);").unwrap_err()[0].message,
        "State::grows isn't one of the model's invariants"
    );
    assert_eq!(
        parse_expect("expect = property(State::small);").unwrap_err()[0].message,
        "State::small isn't one of the model's properties"
    );
    assert_eq!(
        parse_expect("expect = ok(State::small);").unwrap_err()[0].message,
        "`ok` takes no name"
    );
}

#[test]
fn terminal_requires_a_state_predicate_and_deadlock_checking() {
    let source = |setting: &str| {
        format!(
            "struct State {{ x: Int }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action next(self) -> State {{ require self.x < 3; Self {{ ..self, x: self.x + 1 }} }}
    fn is_done(self) -> Bool {{ self.x == 3 }}
    fn count(self) -> Int {{ self.x }}
}}
model m {{ init = State::init; next = State::next; {setting} }}"
        )
    };
    let ok = load("t.spock", &source("terminal = State::is_done;"), None).expect("lowers");
    let id = ok.model.terminal.expect("terminal set");
    assert_eq!(ok.fns[id.index()].name, "State::is_done");

    let bad_ret = load("t.spock", &source("terminal = State::count;"), None).unwrap_err();
    assert_eq!(bad_ret.message, "State::count must be fn(self) -> Bool to be terminal");

    let conflict =
        load("t.spock", &source("deadlock = false; terminal = State::is_done;"), None).unwrap_err();
    assert_eq!(conflict.message, "the model has `deadlock = false`, so `terminal` does nothing");
}

#[test]
fn inductive_lowers_and_inherits() {
    let source = "struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { Self { ..self, x: self.x + 1 } }
    fn nonneg(self) -> Bool { self.x >= 0 }
    fn even(self) -> Bool { self.x % 2 == 0 }
}
model base {
    init = State::init;
    next = State::next;
    invariants = [State::nonneg];
    inductive = [State::nonneg];
}
model stronger {
    ..base;
    inductive = [State::nonneg, State::even];
}";
    let base = load("i.spock", source, Some("base")).expect("base lowers");
    assert_eq!(base.model.inductive.len(), 1);
    assert_eq!(base.fns[base.model.inductive[0].index()].name, "State::nonneg");
    let stronger = load("i.spock", source, Some("stronger")).expect("stronger lowers");
    let names: Vec<&str> =
        stronger.model.inductive.iter().map(|id| stronger.fns[id.index()].name.as_str()).collect();
    assert_eq!(names, ["State::nonneg", "State::even"]);

    // `expect = invariant(f);` accepts predicates declared in `inductive = [..]`.
    let with_expect = format!(
        "{source}\nmodel bad_ind {{ ..base; inductive = [State::even]; expect = invariant(State::even); }}"
    );
    let loaded = spock_types::load_with_expect("i.spock", &with_expect, Some("bad_ind"))
        .expect("expect accepts inductive predicate");
    assert_eq!(loaded.expect, spock_types::Expect::Invariant(Some("State::even".into())));
}

#[test]
fn load_abstract_allows_unbound_types_and_consts() {
    let source = "type RM;
const N: Int;
struct State { x: Int, ready: Map<RM, Bool> }
impl State {
    action init() -> State { State { x: 0, ready: { r -> false for r: RM } } }
    action next(self) -> State {
        any r: RM {
            Self { ..self, x: self.x + 1, ready: self.ready.update(r, true) }
        }
    }
    fn ok(self) -> Bool { self.x >= 0 && all r: RM { self.ready[r] || !self.ready[r] } }
}
model proof {
    init = State::init;
    next = State::next;
    invariants = [State::ok];
    inductive = [State::ok];
}";
    let p = spock_types::load_abstract("p.spock", source, Some("proof")).expect("abstract lowers");
    assert_eq!(p.validate(), Ok(()));
    assert_eq!(p.types.iter().find(|t| t.name == "RM").unwrap().kind, TypeDefKind::Abstract);
    assert!(p.consts.iter().find(|c| c.name == "N").unwrap().value.is_none());

    // Concrete load on a model with `inductive` suggests both binding and `spock prove`.
    let err = load("p.spock", source, Some("proof")).unwrap_err();
    assert!(err.message.contains("spock prove"), "got: {}", err.message);
}

#[test]
fn inline_option_over_range_is_canonical() {
    let source = "const N: Int;
struct State {
    i: 0..=2,
    x: Option<0..=2>,
    y: Option<0..3>,
    z: Option<0..N>,
    w: Option<0..N>,
    s: Set<Option<0..=2>>,
    m: Map<Option<0..=2>, 0..=3>,
    m2: Map<Option<0..=2>, 0..=3>,
}
impl State {
    action init() -> State {
        State {
            i: 0,
            x: None,
            y: Some(1),
            z: None,
            w: None,
            s: {},
            m: { k -> 0 for k: Option<0..=2> },
            m2: { k -> 0 for k in {None, Some(1)} },
        }
    }
    action next(self) -> State {
        Self {
            ..self,
            i: if self.x == self.y && self.z == self.w { 1 } else { 2 },
            x: self.y,
            z: self.w,
            s: self.s | {self.x},
        }
    }
}
model m {
    const N = 3;
    init = State::init;
    next = State::next;
    deadlock = false;
}";
    let p = load("opt_range.spock", source, None).expect("inline Option<range> lowers cleanly");
    assert_eq!(p.validate(), Ok(()));
    // `x` (`Option<0..=2>`) and `y` (`Option<0..3>`) must share the exact same TypeId,
    // and `z`/`w` (`Option<0..N>`) must share the exact same TypeId.
    let fields = p.state_fields();
    let ty_of = |name: &str| fields.iter().find(|f| f.name == name).unwrap().ty;
    assert_eq!(ty_of("x"), ty_of("y"));
    assert_eq!(ty_of("z"), ty_of("w"));

    // Distinct ranges (`0..=2` vs `0..=3`) keep distinct Option TypeIds (so field range checks
    // remain exact), while values coerce across compatible Option<range> / Option<Int> types
    // just like `Int` and `0..=2`.
    let coerced = "fn wrap(v: Int) -> Option<Int> { Some(v) }
fn small(o: Option<0..=3>) -> Bool { o != None }
struct State {
    o: Option<0..=2>,
    p: Option<0..=3>,
    s: Seq<Option<0..=2>>,
    n: 0..=3,
}
impl State {
    action init() -> State { State { o: None, p: None, s: [], n: 0 } }
    action next(self) -> State {
        require self.n < 3;
        let y = Some(self.n + 1);
        require small(y);
        require self.p != y;
        any z in {None, Some(0), Some(2)} {
            Self {
                o: wrap(self.n),
                p: self.o,
                s: if self.s.len() < 2 { self.s.push(z) } else { self.s },
                n: self.n + 1,
            }
        }
    }
}
model m { init = State::init; next = State::next; deadlock = false; }";
    let p2 = load("coerced.spock", coerced, None).expect("Option<Int> coerces cleanly");
    assert_eq!(p2.validate(), Ok(()));
    let f2 = p2.state_fields();
    let ty2 = |name: &str| f2.iter().find(|f| f.name == name).unwrap().ty;
    assert_ne!(ty2("o"), ty2("p"));
}

#[test]
fn deeply_nested_expressions_do_not_overflow_stack() {
    // Regression test for P1-X: 3,000-level expressions across all shapes must parse, lower,
    // and validate cleanly even on a small 2 MiB thread stack.
    let n = 3_000usize;
    let shapes = [
        ("or", (0..n).map(|i| format!("self.x == {}", i % 2)).collect::<Vec<_>>().join(" || ")),
        ("add", format!("({}) == 0", vec!["0"; n].join(" + "))),
        (
            "elseif",
            format!(
                "{} {{ true }}",
                (0..n)
                    .map(|i| format!("if self.x == {} {{ false }} else", i + 2))
                    .collect::<Vec<_>>()
                    .join(" ")
            ),
        ),
        ("not", format!("{}(self.x >= 0)", "!".repeat(n))),
        ("rsub", format!("{}0{} == 0", "0 - (".repeat(n), ")".repeat(n))),
    ];
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || {
            for (name, expr) in shapes {
                let source = format!(
                    "struct State {{ x: 0..=1, k: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0, k: 0 }} }}
    action b(self) -> State {{ require self.k < 1; Self {{ ..self, k: 1 }} }}
    fn inv(self) -> Bool {{ {expr} }}
}}
model m {{ init = State::init; next = State::b; invariants = [State::inv]; deadlock = false; }}"
                );
                let p = load(&format!("{name}.spock"), &source, None)
                    .unwrap_or_else(|e| panic!("{name}: {}", e.message));
                assert_eq!(p.validate(), Ok(()), "{name}");
            }
        })
        .expect("spawn 2 MiB thread")
        .join()
        .expect("no stack overflow");
}

#[test]
fn stacked_chains_respect_depth_limit_and_if_widens_int_ranges() {
    // P1-AE: stacked `else if` chains and `(else-if) || ...` chains cannot bypass MAX_EXPR_DEPTH.
    let chain = |n: usize, tail: &str| {
        let mut s = String::new();
        for _ in 0..n {
            s.push_str("if self.x == 2 { false } else ");
        }
        s.push_str("{ ");
        s.push_str(tail);
        s.push_str(" }");
        s
    };
    let stacked = chain(6_500, &chain(6_500, "true"));
    let spec_stacked = format!(
        "struct State {{ x: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action step(self) -> State {{ self }}
    fn inv(self) -> Bool {{ {stacked} }}
}}
model m {{ init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }}"
    );
    let err = load("stacked.spock", &spec_stacked, None).expect_err("must hit depth limit");
    assert!(err.message.contains("nested deeper than"), "{}", err.message);

    let ifor = format!("({}) || {}", chain(6_500, "true"), vec!["self.x == 0"; 6_500].join(" || "));
    let spec_ifor = format!(
        "struct State {{ x: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action step(self) -> State {{ self }}
    fn inv(self) -> Bool {{ {ifor} }}
}}
model m {{ init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }}"
    );
    let err = load("ifor.spock", &spec_ifor, None).expect_err("must hit depth limit");
    assert!(err.message.contains("nested deeper than"), "{}", err.message);

    // Mixing a range branch (`0..=3`) and an `Int` branch widens the `if` expression's IR type
    // to `Int` regardless of branch order.
    let ifty = "struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { self }
    fn a(self) -> Set<Int> { { if self.x > 1 { self.x } else { 5 } } }
    fn b(self) -> Set<Int> { { if self.x > 1 { 5 } else { self.x } } }
    fn inv(self) -> Bool { 5 in self.a() && 5 in self.b() }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }";
    let p = load("ifty.spock", ifty, None).expect("ifty loads");
    assert_eq!(p.validate(), Ok(()));
    for f in &p.fns {
        if f.name == "State::a" || f.name == "State::b" {
            let spock_ir::ExprKind::Set(items) = &f.body.kind else { panic!("expected set") };
            assert_eq!(p.ty(items[0].ty), &spock_ir::Type::Int, "{} must widen to Int", f.name);
        }
    }
}

#[test]
fn deep_nested_lets_sets_options_and_ifs_lower_linearly() {
    // P1-AF(a): nested `let` blocks move bindings instead of cloning O(n^2).
    let n = 4_000;
    let nestlet = format!("{}{}{}", "{ let v = ".repeat(n), "self.x", "; v }".repeat(n));
    // P1-AF(b): nested set literals reuse the first lowered item instead of lowering twice.
    let sets = format!("{}{}{}", "{ ".repeat(n), "self.x", " }".repeat(n));
    // P3: nested `Some(...)` walks each `Ty` once in `order` and `validate`.
    let opts = format!("{}self.x{}", "Some(".repeat(n), ")".repeat(n));
    // P3: native nested `if` charges 1 level per `if`, not 2 (7,000 passes cleanly).
    let mut ifs = String::from("0");
    for _ in 0..7_000 {
        ifs = format!("if self.x == 0 {{ {ifs} }} else {{ 0 }}");
    }
    let spec = format!(
        "struct State {{ x: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action step(self) -> State {{ self }}
    fn inv_let(self) -> Bool {{ {nestlet} >= 0 }}
    fn inv_set(self) -> Bool {{ ({sets}).len() >= 0 }}
    fn inv_opt(self) -> Bool {{ match {opts} {{ Some(_) => true, None => false }} }}
    fn inv_if(self) -> Bool {{ ({ifs}) == 0 }}
}}
model m {{
    init = State::init;
    next = State::step;
    invariants = [State::inv_let, State::inv_set, State::inv_opt, State::inv_if];
    deadlock = false;
}}"
    );
    let p = load("p1af.spock", &spec, None).expect("deep lets/sets/opts/ifs lower cleanly");
    assert_eq!(p.validate(), Ok(()));
}

#[test]
fn typed_binary_chains_lower_iteratively() {
    // Long `|`, `&`, set `-`, int `-`, and `++` chains (both with `want = Some(Set/Seq)` and
    // inferred via `pair`, including a context-dependent `{}` / `[]` leftmost operand) lower
    // iteratively without blowing a small thread stack.
    let n = 450;
    let union = format!("{{}} | {}", vec!["{1}"; n].join(" | "));
    let inter = format!("{{}} & {}", vec!["{1}"; n].join(" & "));
    let sdiff = format!("{{}} - {}", vec!["{1}"; n].join(" - "));
    let idiff = vec!["self.x"; n + 1].join(" - ");
    let concat = format!("[] ++ {}", vec!["[1]"; n].join(" ++ "));
    let spec = format!(
        "struct State {{ x: 0..=1 }}
impl State {{
    action init() -> State {{ State {{ x: 0 }} }}
    action step(self) -> State {{ self }}
    fn f_union(self) -> Set<Int> {{ {union} }}
    fn f_inter(self) -> Set<Int> {{ {inter} }}
    fn f_sdiff(self) -> Set<Int> {{ {sdiff} }}
    fn f_concat(self) -> Seq<Int> {{ {concat} }}
    fn inv(self) -> Bool {{
        ({union}).len() >= 0
        && ({inter}).len() >= 0
        && ({sdiff}).len() >= 0
        && ({idiff}) <= 1
        && ({concat}).len() >= 0
    }}
}}
model m {{
    init = State::init;
    next = State::step;
    invariants = [State::inv];
    deadlock = false;
}}"
    );
    let p = load("typed_chains.spock", &spec, None).expect("typed binary chains lower cleanly");
    assert_eq!(p.validate(), Ok(()));
}

#[test]
fn deep_type_alias_chain_and_limit() {
    let make = |n: usize| {
        let mut s = String::new();
        for i in 0..n - 1 {
            s.push_str(&format!("type T{i} = T{};\n", i + 1));
        }
        s.push_str(&format!(
            "type T{} = 0..=1;\nstruct State {{ x: T0 }}\nimpl State {{\n    action init() -> State {{ State {{ x: 0 }} }}\n    action step(self) -> State {{ Self {{ x: 1 - self.x }} }}\n}}\nmodel m {{ init = State::init; next = State::step; }}\n",
            n - 1
        ));
        s
    };
    let ok_spec = make(9_000);
    let err_spec = make(12_500);
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(move || {
            let p = load("alias_ok.spock", &ok_spec, None)
                .expect("9,000-alias chain lowers on a 1 MiB stack");
            assert_eq!(p.validate(), Ok(()));
            let err = load("alias_too_deep.spock", &err_spec, None)
                .expect_err("12,500-alias chain hits type depth limit");
            assert!(
                err.message.contains("type is nested deeper than 12000 levels"),
                "unexpected diagnostic: {}",
                err.message
            );
        })
        .expect("spawn 1 MiB thread")
        .join()
        .expect("alias chain test completed without stack overflow");
}

#[test]
fn load_entry_reads_used_files_from_memory() {
    use std::collections::HashMap;
    struct MemFiles(HashMap<&'static str, &'static str>);
    impl spock_types::Files for MemFiles {
        fn read(&self, path: &str) -> Result<String, String> {
            self.0.get(path).map(|s| (*s).to_owned()).ok_or_else(|| "not given".into())
        }
        fn identity(
            &self,
            path: &str,
        ) -> Result<spock_types::FileIdentity, spock_types::FileIdentityError> {
            Ok(spock_types::FileIdentity::lexical(path))
        }
    }
    let load = |a: &str, files: &MemFiles| {
        let root = spock_types::SourceRoot::infer("mem/a.spock");
        let entry = spock_types::Entry { path: "mem/a.spock", source: a, root: &root, files };
        spock_types::load_entry(entry, None, spock_types::Constants::Bound)
            .map(|loaded| loaded.program)
    };

    let c = "const LIMIT: Int = 2;\n";
    let b = "use c;\nstruct State { x: 0..=c::LIMIT }\nimpl State {\n    action init() -> State { State { x: 0 } }\n    action next(self) -> State { if self.x < c::LIMIT { Self { x: self.x + 1 } } else { self } }\n}\n";
    let a = "use b;\nmodel m { init = b::State::init; next = b::State::next; }\n";
    let files = MemFiles(HashMap::from([("mem/b.spock", b), ("mem/c.spock", c)]));

    let program = load(a, &files).expect("transitive in-memory use loads cleanly");
    assert_eq!(program.validate(), Ok(()));
    assert!(program.files.iter().any(|f| f == "mem/b.spock"));
    assert!(program.files.iter().any(|f| f == "mem/c.spock"));

    // Missing file produces the expected diagnostic pointing at the using file.
    let empty = MemFiles(HashMap::new());
    let errs = load(a, &empty).expect_err("missing used file fails");
    assert_eq!(errs[0].message, "`use b` names mem/b.spock, which can't be read: not given");

    // Cycle detection still catches mutual use.
    let cyc = MemFiles(HashMap::from([("mem/b.spock", "use a;\n")]));
    let errs = load(a, &cyc).expect_err("cycle fails");
    assert_eq!(errs[0].message, "`use a` closes a cycle: a -> b -> a");
}

#[test]
fn actions_can_return_arbitrary_values_and_tuples() {
    let source = "
        type Sent = | Delivered | Lost;
        struct Net { count: 0..=2 }
        impl Net {
            action send(self) -> (Net, Sent) {
                require self.count < 2;
                any {
                    (Self { count: self.count + 1 }, Sent::Delivered),
                    (self, Sent::Lost),
                }
            }
        }
        action coin_flip() -> Bool { any { true, false } }
        struct State { heads: Bool, net: Net }
        impl State {
            action init() -> State { State { heads: false, net: Net { count: 0 } } }
            action next(self) -> State {
                let h: Bool = coin_flip();
                let (net2, res) = self.net.send();
                match res {
                    Delivered => Self { heads: h, net: net2 },
                    Lost => Self { ..self, heads: h },
                }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    ";
    let program = spock_types::load("coin.spock", source, Some("m")).expect("lowers");
    assert_eq!(program.validate(), Ok(()));

    // Model `init` must still return a struct.
    let bad_init = "
        action init() -> Bool { any { true, false } }
        action next(b: Bool) -> Bool { !b }
        model m { init = init; next = next; }
    ";
    let err = spock_types::load("bad.spock", bad_init, Some("m")).unwrap_err();
    assert_eq!(err.message, "init must return a struct to be init");

    // Non-state action cannot be passed directly to fairness.
    let bad_fair = "
        struct State { x: 0..=1 }
        impl State {
            action init() -> State { State { x: 0 } }
            action flip(self) -> Bool { any { true, false } }
            action next(self) -> State {
                let b = self.flip();
                Self { x: if b { 1 } else { 0 } }
            }
        }
        model m { init = State::init; next = State::next; fairness = [weakly_fair(State::flip)]; }
    ";
    let err = spock_types::load("bad_fair.spock", bad_fair, Some("m")).unwrap_err();
    assert!(err.message.contains("isn't an action"), "got: {}", err.message);
}

#[test]
fn quantifying_over_seq_suggests_index_binder() {
    let src = "
        struct State { answers: Seq<Int> }
        impl State {
            action init() -> State { State { answers: [] } }
            action next(self) -> State { self }
            fn has_one(self) -> Bool { exists a in self.answers { a == 1 } }
        }
        model m { init = State::init; next = State::next; invariants = [State::has_one]; }
    ";
    let err = spock_types::load("seq.spock", src, Some("m")).unwrap_err();
    assert!(err.message.contains("`in` takes a set"), "got: {}", err.message);
    assert!(err.message.contains("0..seq.len()"), "got: {}", err.message);
}

#[test]
fn deep_use_chain_and_diamond_use_issue_8() {
    use spock_syntax::{FileIdentity, FileIdentityError, Files};
    use std::collections::HashMap;

    struct MemFiles(HashMap<String, String>);
    impl Files for MemFiles {
        fn read(&self, path: &str) -> Result<String, String> {
            self.0.get(path).cloned().ok_or_else(|| format!("not found: {path}"))
        }
        fn identity(&self, path: &str) -> Result<FileIdentity, FileIdentityError> {
            if path == "root" || self.0.contains_key(path) {
                Ok(FileIdentity::lexical(path))
            } else {
                Err(FileIdentityError::Canonicalize {
                    path: std::path::PathBuf::from(path),
                    source: std::io::Error::new(std::io::ErrorKind::NotFound, "not found"),
                })
            }
        }
    }

    // 1) Diamond `use`: `main` uses `types` and `net`; `net` uses `types`.
    let mut diamond = HashMap::new();
    diamond.insert(
        "root/types.spock".to_owned(),
        "struct Msg { v: 0..=1 }\nfn flip(m: Msg) -> Msg { Msg { v: 1 - m.v } }\n".to_owned(),
    );
    diamond.insert(
        "root/net.spock".to_owned(),
        "use types;\nfn send(m: types::Msg) -> types::Msg { types::flip(m) }\n".to_owned(),
    );
    let main_src = "
        use types;
        use net;
        struct State { m: types::Msg }
        impl State {
            action init() -> State { State { m: types::Msg { v: 0 } } }
            action next(self) -> State { Self { m: net::send(self.m) } }
        }
        model m { init = State::init; next = State::next; }
    ";
    diamond.insert("root/main.spock".to_owned(), main_src.to_owned());
    spock_types::load_all_with("root/main.spock", main_src, Some("m"), &MemFiles(diamond))
        .expect("diamond use shares parameter-free types");

    // 2) Deep 300-module parameterized `use` chain on a tiny 256 KiB stack (iterative `read_graph`
    // + bounded prefix length).
    const DEPTH: usize = 300;
    let mut chain = HashMap::new();
    chain.insert(
        format!("root/m{DEPTH}.spock"),
        "const K: Int;\nfn val() -> Int { K }\n".to_owned(),
    );
    for i in (1..DEPTH).rev() {
        chain.insert(
            format!("root/m{i}.spock"),
            format!(
                "const K: Int;\nuse m{} {{ const K = K; }}\nfn val() -> Int {{ m{}::val() }}\n",
                i + 1,
                i + 1
            ),
        );
    }
    let entry_src = "
        use m1 { const K = 1; }
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: m1::val() } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    ";
    chain.insert("root/entry.spock".to_owned(), entry_src.to_owned());

    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let program = spock_types::load_all_with(
                "root/entry.spock",
                entry_src,
                Some("m"),
                &MemFiles(chain),
            )
            .expect("300-deep parameterized use chain lowers iteratively");
            // Prefix length stays bounded instead of growing O(depth^2).
            let max_const_name = program.consts.iter().map(|c| c.name.len()).max().unwrap_or(0);
            assert!(
                max_const_name < 200,
                "expected bounded prefix length, got max const name len {max_const_name}"
            );
        })
        .expect("spawn thread")
        .join()
        .expect("deep use chain succeeded without stack overflow");
}

#[test]
fn deep_const_dependency_chain_orders_iteratively_issue_9() {
    let mut src = String::from("const C0: Int = 0;\n");
    for i in 1..=600 {
        src.push_str(&format!("const C{i}: Int = C{} + 1;\n", i - 1));
    }
    src.push_str(
        "struct State { x: Int }\n\
         impl State {\n\
             action init() -> State { State { x: C600 } }\n\
             action next(self) -> State { self }\n\
         }\n\
         model m { init = State::init; next = State::next; }\n",
    );
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            spock_types::load("consts.spock", &src, Some("m"))
                .expect("600-deep const chain orders iteratively");
        })
        .expect("spawn thread")
        .join()
        .expect("deep const chain ordered without stack overflow");
}

#[test]
fn empty_domains_and_sequence_receivers_take_their_result_context() {
    ok(
        r#"
fn singleton() -> Bool { let xs = [].push(true); xs.head() }
fn head() -> Bool { [].head() }
fn index() -> String { [][0] }
fn branch(x: Bool) -> Seq<Bool> { if x { [] } else { [].push(true) } }
fn sets() -> Set<Map<Bool, Seq<Int>>> { maps({}, {}) }
fn pick() -> Bool { choose x in {} { x } }
fn compare(x: Bool) -> Bool {
    [].head() == x && x == [].head() && [][0] == x && x == [][0]
    && [] == [1.0].tail() && [] == [[1.0]][0]
    && {} == maps({1.0}, {true}) && None == [Some(1.0)].head()
    && {} == (choose x in {{1.0}} { true })
    && maps({}, {1}) == maps({true}, {1})
    && (choose q in {} { q }) == false
}
"#,
        "",
    );
    for expr in ["[].head() == [].head()", "maps({}, {}) == maps({}, {})"] {
        assert!(error(&format!("fn f() -> Bool {{ {expr} }}"), "").contains("needs a type"));
    }
    assert!(error("fn f() -> Bool { [][false] }", "").contains("expected `Int`"));
    assert!(error("fn f() -> Seq<Bool> { [].push(1) }", "").contains("expected `Bool`"));
}

#[test]
fn a_tuple_len_is_its_component_count() {
    ok("impl State { fn n(self, t: (Int, String, Bool)) -> Int { t.len() } }", "");
    assert!(
        error("impl State { fn n(self, t: Int) -> Int { t.len() } }", "")
            .contains("has no method len")
    );
}

#[test]
fn a_record_indexes_by_a_variant_naming_its_fields() {
    ok(
        "struct Rec { local: Bool, agent_network: Bool, stage: String }
         type Label = | Local | AgentNetwork
         impl State { fn bit(self, r: Rec, label: Label) -> Bool { r[label] } }",
        "",
    );
    assert!(
        error(
            "struct Rec { local: Bool, n: Int }
         type Label = | Local | N
         impl State { fn bit(self, r: Rec, label: Label) -> Int { r[label] } }",
            "",
        )
        .contains("can't be indexed")
    );
}
