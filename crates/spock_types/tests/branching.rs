use spock_ir::{BranchFormula as B, BranchOp as Op, Temporal};
use spock_types::load;

fn spec(property: &str) -> String {
    format!(
        r#"
        struct State {{ done: Bool }}
        impl State {{
            action init() -> State {{ State {{ done: false }} }}
            action next(self) -> State {{ Self {{ done: true }} }}
            fn ready(self) -> Bool {{ self.done }}
            fn changes(self, other: State) -> Bool {{ self.done != other.done }}
        }}
        fn goal() -> Temporal {{ possibly(State::ready) }}
        fn p() -> Temporal {{ {property} }}
        model m {{ init = State::init; next = State::next; properties = [p]; }}
    "#
    )
}

fn lowered(source: &str) -> Temporal {
    load("m.spock", &spec(source), None).unwrap().model.properties[0].formula.clone()
}

#[test]
fn always_is_linear_without_a_branch_and_branching_around_one() {
    assert!(matches!(lowered("always(State::ready)"), Temporal::Always(_)));
    let Temporal::Branch(p) = lowered("always(!State::ready ==> goal)") else { panic!() };
    let B::Paths(Op::Always(None), imp) = *p else { panic!() };
    let B::Implies(_, rhs) = *imp else { panic!() };
    assert!(matches!(*rhs, B::Paths(Op::Possibly(None), _)));
}

#[test]
fn bounds_shadow_and_named_formulas_expand_in_scope() {
    let Temporal::Branch(p) = lowered("within(4) { always(goal && within(0) { goal }) }") else {
        panic!()
    };
    let B::Paths(Op::Always(Some(4)), args) = *p else { panic!() };
    let B::And(a, b) = *args else { panic!() };
    assert!(matches!(*a, B::Paths(Op::Possibly(Some(4)), _)));
    assert!(matches!(*b, B::Paths(Op::Possibly(Some(0)), _)));
}

#[test]
fn fair_reachability_keeps_its_quantifier_and_prefix_bound() {
    for (source, bound) in [
        ("possibly_fair(State::ready)", None),
        ("within(0) { possibly_fair(State::ready) }", Some(0)),
    ] {
        let Temporal::Branch(p) = lowered(source) else { panic!() };
        assert!(matches!(*p, B::Paths(Op::PossiblyFair(k), _) if k == bound));
    }
}

#[test]
fn bounded_response_checks_triggers_at_arbitrary_depth() {
    let Temporal::Branch(p) = lowered("within(1) { leads_to(State::ready, State::ready) }") else {
        panic!()
    };
    let B::Paths(Op::Always(None), imp) = *p else { panic!() };
    let B::Implies(_, resp) = *imp else { panic!() };
    assert!(matches!(*resp, B::Paths(Op::Inevitably(Some(1)), _)));
}

#[test]
fn reject_unsupported_clock_and_logic_combinations() {
    for (source, why) in [
        ("within(-1) { goal }", "integer literal"),
        ("within(4294967296) { goal }", "integer literal"),
        ("within(true) { goal }", "integer literal"),
        ("within(0, 1) { goal }", "one step bound"),
        ("within(2) { let x = 1; goal }", "not statements"),
        ("within(3) { possibly_next(State::ready) }", "does not bound"),
        ("within(1) { eventually(State::ready) }", "linear-time"),
        ("eventually(goal)", "linear-time"),
        ("possibly(eventually(State::ready))", "state predicate"),
        ("possibly(always(State::changes))", "one state"),
        ("possibly(State::ready, State::ready)", "one formula"),
        ("all i in 0..=1 { goal }", "domain quantifier"),
    ] {
        let e = load("m.spock", &spec(source), None).unwrap_err();
        assert!(e.message.contains(why), "{source}: {}", e.message);
    }
}

#[test]
fn within_is_still_a_function_name_in_value_expressions() {
    let src = spec("possibly(fn(s: State) { if within(s.done) { true } else { false } })");
    let src = format!("fn within(b: Bool) -> Bool {{ b }}\n{src}");
    assert!(load("m.spock", &src, None).is_ok());
}
