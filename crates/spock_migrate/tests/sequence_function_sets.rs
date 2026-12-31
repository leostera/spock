use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn verify(source: &str, inv: &str, expected: fn(&Outcome) -> bool, count: u64) {
    for optimize in [true, false] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\n");
        let m = migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
            .unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        assert!(m.diagnostics.is_empty(), "{:?}", m.diagnostics);
        let p = spock_types::load("domain.spock", &m.code, None).unwrap();
        let r = check(&p, &Options { workers: 1, max_distinct: Some(10), ..Options::exact() });
        assert!(r.unchecked.is_empty());
        assert!(expected(&r.outcome), "{r:?}\n{}", m.code);
        assert_eq!(r.distinct, count);
    }
}

#[test]
fn a_sequence_can_be_constrained_by_its_own_domain() {
    let source = r"---- MODULE Inbox ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = <<>>
Next == x' = IF Len(x) = 0 THEN Append(x, 1)
             ELSE IF Len(x) = 1 THEN Append(x, -1) ELSE x
TypeOK == x \in [DOMAIN x -> Nat]
Keys == x \in [DOMAIN x -> Int]
====";
    verify(source, "Keys", |o| matches!(o, Outcome::Ok), 3);
    verify(
        source,
        "TypeOK",
        |o| matches!(o, Outcome::InvariantViolated { trace, .. } if trace.len() == 3),
        3,
    );
}

#[test]
fn matching_cardinality_does_not_imply_matching_keys() {
    let source = r"---- MODULE DomainShape ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = <<1>>
Next == x' = IF Len(x) = 1 THEN Append(x, 2) ELSE x
TypeOK == x \in [DOMAIN x -> Nat]
Different == x \notin [{0, 1} -> Nat]
Wrong == x \in [DOMAIN <<1>> -> Nat]
====";
    verify(source, "Different", |o| matches!(o, Outcome::Ok), 2);
    verify(
        source,
        "Wrong",
        |o| matches!(o, Outcome::InvariantViolated { trace, .. } if trace.len() == 2),
        2,
    );
}

#[test]
fn a_non_sequence_function_keeps_its_actual_domain() {
    let source = r"---- MODULE Table ----
EXTENDS Integers
VARIABLE x
Init == x = [i \in {-1, 0} |-> 0]
Next == x' = [x EXCEPT ![0] = -1]
TypeOK == x \in [DOMAIN x -> Nat]
Keys == DOMAIN x = {-1, 0}
====";
    verify(source, "Keys", |o| matches!(o, Outcome::Ok), 2);
    verify(
        source,
        "TypeOK",
        |o| matches!(o, Outcome::InvariantViolated { trace, .. } if trace.len() == 2),
        2,
    );
}

#[test]
fn an_action_can_assign_a_selected_map_in_index_order() {
    let source = r"---- MODULE Selected ----
EXTENDS Integers, Sequences
VARIABLE s
Init == s = <<0, 0>>
Tables(D) == {[i \in D |-> i + 1]}
Next == \E t \in Tables({2, 1}) : s' = t
Good == Len(s) = 2 /\ (s[1] = 0 \/ (s[1] = 2 /\ s[2] = 3))
Bad == s[2] = 0
====";
    verify(source, "Good", |o| matches!(o, Outcome::Ok), 2);
    verify(source, "Bad", |o| matches!(o, Outcome::InvariantViolated { .. }), 2);
    verify(&source.replace("{2, 1}", "{2, 3}"), "Good", |o| matches!(o, Outcome::Error { .. }), 1);
}

#[test]
fn literal_tuples_check_every_function_key_and_demand_both_operands() {
    let source = r#"---- MODULE Finite ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1-x
Bounded(S, n) == UNION { [1..i -> S] : i \in 0..n }
Empty == /\ DOMAIN <<>> = {}
         /\ <<>> \in Bounded({"a","b"}, x)
         /\ \A s \in Bounded({"a","b"}, 1) : Len(s) <= 1
Exact == /\ <<1,2>> \in Bounded(1..2, 2)
         /\ <<1,2>> \notin Bounded(1..3, 1)
         /\ <<-1,2>> \notin Bounded(1..3, 2)
         /\ <<1,2>> \notin [{1,3} -> 1..2]
Bad == <<1,2>> \in [1..2-x -> 1..2]
Fails == <<>> \in [1..1 -> {1 \div x}]
Demand == <<1,1 \div x>> \in [1..1 -> 1..2]
===="#;
    for name in ["Empty", "Exact"] {
        verify(source, name, |o| matches!(o, Outcome::Ok), 2);
    }
    verify(
        source,
        "Bad",
        |o| matches!(o, Outcome::InvariantViolated { trace, .. } if trace.len() == 2),
        2,
    );
    for name in ["Fails", "Demand"] {
        verify(
            source,
            name,
            |o| matches!(o, Outcome::Error {message,..} if message.contains("division by zero")),
            1,
        );
    }
}

#[test]
fn infinite_functions_check_keys_without_forcing_their_bodies() {
    let source = r#"---- MODULE Functions ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1-x
F[i \in Int] == 1 \div x
Space == [1..2 -> Nat]
Exact == /\ 5 \in DOMAIN F
         /\ <<0,-1>> \in [1..2 -> Int]
         /\ {1,2,3} \in DOMAIN [T \in SUBSET Int |-> T \union {1}]
         /\ <<1,2>> \in Space
         /\ <<1,-1>> \notin Space
         /\ <<1,2,3>> \notin Space
         /\ [k \in {"a"} |-> k] \notin Space
         /\ [k |-> 1] \notin Space
Bad == <<1,0-x>> \in Space
Keys == 3 \notin DOMAIN [j \in Int |-> 1 \div x] \/ x > 0
Fails == <<1,1 \div x,3>> \notin Space
Demand == (1 \div x) \in DOMAIN F
NumbersFail == <<1,1 \div x>> \in [1..2 -> Int]
===="#;
    verify(source, "Exact", |o| matches!(o, Outcome::Ok), 2);
    verify(
        source,
        "Bad",
        |o| matches!(o, Outcome::InvariantViolated {trace,..} if trace.len()==2),
        2,
    );
    verify(
        source,
        "Keys",
        |o| matches!(o, Outcome::InvariantViolated {trace,..} if trace.len()==1),
        1,
    );
    for name in ["Fails", "Demand", "NumbersFail"] {
        verify(
            source,
            name,
            |o| matches!(o,Outcome::Error{message,..} if message.contains("division by zero")),
            1,
        );
    }
}
