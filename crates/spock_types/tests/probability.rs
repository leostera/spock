use spock_ir::{Domain, ProbabilityOp, Step, Temporal};

const MODEL: &str = r#"
const SIDES: Set<Int> = {1, 2, 3};

struct State {
    value: Int,
}

impl State {
    action init() -> State {
        State { value: 0 }
    }

    action same(self) -> State {
        self
    }

    action next(self) -> State {
        any {
            {
                require self.value < 2;
                let extra = self.value;
                random face in SIDES {
                    State { value: face + extra }
                }
            },
            {
                require self.value == 2;
                Self {
                    ..self,
                    value: 3,
                }
            },
        }
    }

    fn goal(self) -> Bool {
        self.value == 3
    }

    fn as_() -> Temporal {
        almost_surely(eventually(State::goal))
    }

    fn all_() -> Temporal {
        positively_all(eventually(fn(s: State) { s.value >= 2 }))
    }

    fn exists_() -> Temporal {
        positively_exists(eventually(State::goal))
    }
}

model sample {
    init = State::init;
    next = State::next;
    properties = [
        State::as_,
        State::all_,
        State::exists_,
    ];
}
"#;

fn rejected(source: &str, reason: &str) {
    let diagnostic = spock_types::load("probability.spock", source, None).unwrap_err();
    assert!(diagnostic.message.contains(reason), "{reason}: {diagnostic:?}");
}

#[test]
fn preserves_choice_groups_and_probability_quantifiers() {
    let p = spock_types::load("probability.spock", MODEL, None).unwrap();
    assert_eq!(p.probability_model(), Ok(true));
    let Step::Any(arms) = &p.actions[p.model.next.index()].body else {
        panic!("outer any must remain scheduler choice");
    };
    assert_eq!(arms.len(), 2);
    let Step::If { then, .. } = &arms[0] else { panic!("a guard precedes the random draw") };
    let Step::Let { then, .. } = &**then else { panic!("a let precedes the random draw") };
    assert!(matches!(&**then, Step::Random { domain: Domain::Set(_), .. }));
    for (prop, expected) in p.model.properties.iter().zip([
        ProbabilityOp::AlmostSurely,
        ProbabilityOp::PositivelyAll,
        ProbabilityOp::PositivelyExists,
    ]) {
        assert!(matches!(prop.formula, Temporal::Probability(op, f)
            if op == expected && p.fns[f.index()].params == 1));
    }
}

#[test]
fn rejects_non_sets_post_draw_guards_and_nested_draws() {
    rejected(&MODEL.replace("in SIDES", "in 7"), "takes a set");
    rejected(
        &MODEL.replace(
            "{ State { value: face + extra } }",
            "{ require face > 1; State { value: face + extra } }",
        ),
        "require",
    );
    rejected(
        &MODEL.replace(
            "{ State { value: face + extra } }",
            "{ random other in SIDES { State { value: other } } }",
        ),
        "random",
    );
}

#[test]
fn selected_model_validates_the_grouped_next_fragment() {
    let draw = "random face in SIDES { State { value: face + extra } }";
    rejected(&MODEL.replace(draw, "State { value: extra }"), "any alone is not random");
    rejected(
        &MODEL.replace("State { value: 0 }", "random x in SIDES { State { value: x } }"),
        "not init",
    );
    rejected(&MODEL.replace(draw, &format!("any {{ self, {draw} }}")), "one direct random draw");
    rejected(&MODEL.replace("Self { ..self, value: 3 }", "self.same()"), "one direct random draw");
    rejected(
        &MODEL.replace(
            "properties =",
            "fairness = [weakly_fair(fn(s: State) { s.next() })]; properties =",
        ),
        "do not support fairness",
    );
    rejected(
        &MODEL.replace(
            "Self { ..self, value: 3 }",
            "if self.value == 2 { self } else { State { value: 3 } }",
        ),
        "if/else",
    );
}

#[test]
fn probability_requires_eventually_of_one_closed_state_predicate_at_the_root() {
    let adapt =
        |replacement: &str| MODEL.replace("almost_surely(eventually(State::goal))", replacement);
    rejected(&adapt("almost_surely(State::goal)"), "eventually(P)");
    rejected(
        &adapt("almost_surely(eventually(fn(s: State, t: State) { s != t }))"),
        "predicate of one state",
    );
    rejected(&adapt("always(almost_surely(eventually(State::goal)))"), "whole property");
    rejected(
        &adapt("eventually(State::goal) || positively_exists(eventually(State::goal))"),
        "whole property",
    );
    rejected(
        &adapt("all x in SIDES { almost_surely(eventually(fn(s: State) { s.value == x })) }"),
        "closed predicate",
    );
}

#[test]
fn ordinary_identifiers_and_a_nondeterministic_model_are_unchanged() {
    let source = r#"
        struct State { x: Int }
        fn random(x: Int) -> Int { x }
        fn almost_surely(x: Int) -> Bool { random(x) > 0 }
        impl State {
            action init() -> State { State { x: 1 } }
            action next(self) -> State { any { self, State { x: random(self.x) } } }
            fn ok(self) -> Bool { almost_surely(self.x) }
        }
        fn positively_all() -> Temporal { always(State::ok) }
        fn still_plain() -> Temporal { positively_all() }
        model plain {
            init = State::init;
            next = State::next;
            invariants = [State::ok];
            properties = [still_plain];
        }
    "#;
    let p = spock_types::load("contextual.spock", source, None).unwrap();
    assert_eq!(p.probability_model(), Ok(false));
    assert!(matches!(p.model.properties[0].formula, Temporal::Always(_)));
}

#[test]
fn accepts_pure_conditionals_inside_one_choice_arm() {
    let source = MODEL
        .replace(
            "State { value: face + extra }",
            "if face < 2 { self } else { State { value: face + extra } }",
        )
        .replace(
            "Self { ..self, value: 3 }",
            "let target = if self.value == 2 { 3 } else { 4 }; State { value: target }",
        );
    let p = spock_types::load("pure-outcomes.spock", &source, None).unwrap();
    assert_eq!(p.probability_model(), Ok(true));
}
