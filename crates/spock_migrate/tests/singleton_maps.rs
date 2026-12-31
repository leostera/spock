use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn singleton_function_sets_distinguish_domain_payload_and_missing_reads() {
    let src = r#"---- MODULE Boxes ----
VARIABLE x
Init == x = "A"
Next == x' = "B"
Box(k,v) == [t \in {k} |-> v]
Contents(k,s) == {m[k] : m \in {v \in s : k \in DOMAIN v}}
Read(k,m) == m[k]
Get(k,m,d) == IF k \in DOMAIN m THEN m[k] ELSE d
Key(m) == CHOOSE k \in DOMAIN m : TRUE
Num == Box("A",1)
Txt == Box("B",[body |-> "hi"])
Other == Box("C",2)
Diff == Box("A",3)
Exact ==
    /\ Num \in {Txt,Num}
    /\ Num \notin {Txt,Other}
    /\ Num \notin {Txt,Diff}
    /\ \E z \in Contents("B",{Num,Txt}) : z.body = "hi"
    /\ Key(Txt) = "B"
    /\ Get("A",Txt,7) = 7
    /\ Get("A",Num,7) = 1
    /\ Read("A",Num) = 1
Bad == Exact /\ Key(Num) = x
Initial == Exact /\ Key(Txt) = x
Absent == Exact /\ Read("B",Num) = 1
Wrong == Exact /\ Num \in {Txt,Diff}
Extra == Exact /\ \E z \in Contents("B",{Num,Txt}) : z.body = "bad"
AbsentBad == Exact /\ Get("A",Txt,7) = 3
===="#;
    for optimize in [true, false] {
        for inv in ["Exact", "Bad", "Initial", "Absent", "Wrong", "Extra", "AbsentBad"] {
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
            let p = spock_types::load("boxes.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match (inv, &r.outcome) {
                ("Exact", Outcome::Ok) => assert_eq!((r.distinct, r.generated), (2, 3)),
                ("Bad", Outcome::InvariantViolated { trace, .. }) => assert_eq!(trace.len(), 2),
                (
                    "Initial" | "Wrong" | "Extra" | "AbsentBad",
                    Outcome::InvariantViolated { trace, .. },
                ) => assert_eq!(trace.len(), 1),
                ("Absent", Outcome::Error { message, .. }) => {
                    assert!(message.contains("key"), "{message}")
                }
                _ => panic!("{inv}: {:?}\n{}", r.outcome, m.code),
            }
        }
    }
}
