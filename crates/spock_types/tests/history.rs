use spock_ir::{PastFormula as H, Temporal};
use spock_types::load;

const SHIPPING: &str = include_str!("../../../specs/shipping_history.spock");
const RULE: &str = "always(State::shipped ==> once(State::signed))";

#[test]
fn pure_past_operands_lower_to_a_history_predicate_not_a_state_function() {
    let p = load("orders.spock", SHIPPING, Some("signed_orders")).unwrap();
    let f = &p.model.properties[0].formula;
    let Some(H::Implies(left, right)) = f.past_safety() else {
        panic!("{f:?}");
    };
    assert!(matches!(**left, H::State(_)));
    assert!(matches!(**right, H::Once(_)));
    assert!(matches!(f, Temporal::Always(_)));
}

#[test]
fn past_operators_do_not_silently_enter_other_logics_or_ignore_a_deadline() {
    for (source, reason) in [
        ("once(State::signed)", "whole property"),
        ("eventually(once(State::signed))", "whole property"),
        ("always(once(eventually(State::signed)))", "history predicate"),
        ("always(once(possibly(State::shipped)))", "history predicate"),
        ("always(once(fn(s: State, t: State) { t.stage == s.stage }))", "history predicate"),
        ("within(1) { always(once(State::signed)) }", "bounded past"),
        ("always(since(State::signed))", "two history predicates"),
        ("always(previously(State::signed, State::shipped))", "one history predicate"),
        ("always(once(State::signed)) || always(State::shipped)", "whole property"),
        ("always(once(all x in {1} { fn(s: State) { x > 0 } }))", "history predicate"),
    ] {
        let input = SHIPPING.replace(RULE, source);
        let error = load("orders.spock", &input, Some("signed_orders")).unwrap_err();
        assert!(error.message.contains(reason), "{source}: {}", error.message);
        assert!(!error.message.contains("internal error"));
    }
}
