use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};
#[test]
fn union_domain_constrains_sequence_generator() {
    let src = r#"---- MODULE Ordered ----
EXTENDS Sequences, Naturals, FiniteSets
VARIABLE x
FiniteSeq(S) == UNION {[1..n -> S] : n \in 1..Cardinality(S)}
Init == x = 0
Next == UNCHANGED x
Good == \E s \in {<<>>} \cup FiniteSeq({"blue", "red"}) : s = <<"red">>
Bad == \A s \in {<<>>} \cup FiniteSeq({"blue", "red"}) : Len(s) < 2
===="#;
    for optimize in [true, false] {
        for inv in ["Good", "Bad"] {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}");
            let out =
                migrate_str(src, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}\n{}", out.diagnostics, out.code);
            let p = spock_types::load("probe.spock", &out.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            match r.outcome {
                Outcome::Ok if inv == "Good" => assert_eq!(r.distinct, 1),
                Outcome::InvariantViolated { trace, .. } if inv == "Bad" => {
                    assert_eq!(trace.len(), 1)
                }
                other => panic!("{other:?}"),
            }
        }
    }
}

#[test]
fn integer_products_and_filtered_sequences_test_components_without_enumeration() {
    let src = r#"---- MODULE Products ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1-x
Exact ==
    LET S == Int \X [{1,2} -> {7,8}] \X Seq(Int)
    IN  /\ <<-1, <<7,8>>, <<0,-1>>>> \in S
        /\ <<-1, <<7,9>>, <<-1>>>> \notin S
        /\ <<-2,-1>> \in Int \X Int
        /\ <<1,2>> \in Seq({n \in Int : n >= 1})
        /\ <<1,2>> \notin Seq({n \in Int : n > 1})
        /\ [j \in {2,1} |-> IF j = 1 THEN "a" ELSE 2] = <<"a",2>>
        /\ <<"a",2>> # [j \in {1,2} |-> IF j = 1 THEN "a" ELSE 3]
Bad == <<1,2>> \in Seq({n \in Int : n > x})
Tuple == [i \in {1,2} |-> IF i=1 THEN "a" ELSE 2] = <<"a",2+x>>
Reject == x > 0 \/ <<1, <<2,3>>>> \in Int \X [1..2 -> {1,2}]
Fails == <<1,2>> \in Seq({n \in Int : 1 \div x = n})
===="#;
    for optimize in [true, false] {
        for inv in ["Exact", "Bad", "Tuple", "Reject", "Fails"] {
            let cfg = format!("INIT Init NEXT Next INVARIANT {inv}");
            let m =
                migrate_str(src, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(
                m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
                "{:?}\n{:?}\n{}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("product.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match (inv, &r.outcome) {
                ("Exact", Outcome::Ok) => assert_eq!((r.distinct, r.generated), (2, 3)),
                ("Bad" | "Tuple", Outcome::InvariantViolated { trace, .. }) => {
                    assert_eq!(trace.len(), 2)
                }
                ("Reject", Outcome::InvariantViolated { trace, .. }) => assert_eq!(trace.len(), 1),
                ("Fails", Outcome::Error { message, .. }) => {
                    assert!(message.contains("division by zero"), "{message}")
                }
                _ => panic!("{inv}: {:?}\n{}", r.outcome, m.code),
            }
        }
    }
}
