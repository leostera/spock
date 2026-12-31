use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn witnesses_after_initial_bindings_are_short_circuiting_predicates() {
    let source = r"---- MODULE Witnesses ----
EXTENDS Integers
VARIABLE x
Init == x = 1 /\ (\E i \in {x, x+1}: PRED)
Next == UNCHANGED x
====";
    for optimize in [true, false] {
        for (body, states) in [("TRUE", 1), ("FALSE", 0), (r"1 \div (2-i) = 1", 1)] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let m = migrate_str(&source.replace("PRED", body), Some("INIT Init NEXT Next"), &opts)
                .unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            let p = spock_types::load("witness.spock", &m.code, None).unwrap();
            let r = check(&p, &Options::exact());
            assert_eq!(r.outcome, Outcome::Ok, "{}", m.code);
            assert_eq!(r.distinct, states);
            assert_eq!(r.generated, states * 2);
        }
    }
}

#[test]
fn disjuncts_follow_named_existential_initializers_until_the_state_is_complete() {
    let source = r"---- MODULE Initializers ----
EXTENDS Integers
VARIABLE x
First == \E n \in 0..2 : x = 2 * n
Second == \E n \in 1..2 : x = 2 * n - 1
Alias == First
Init == INITIAL
Next == UNCHANGED x
====";
    for (init, count) in [
        (r"Alias \/ Second", 5),
        (r"(\E n \in 0..1 : x = n) \/ Second", 3),
        (r"x = 0 /\ (Alias \/ Second)", 1),
    ] {
        for optimize in [true, false] {
            let out = migrate_str(
                &source.replace("INITIAL", init),
                Some("INIT Init NEXT Next"),
                &MigrateOptions { optimize, ..Default::default() },
            )
            .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("initializers.spock", &out.code, None).unwrap();
            let report =
                check(&p, &Options { workers: 1, max_distinct: Some(7), ..Options::exact() });
            assert!(report.unchecked.is_empty());
            assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
            assert_eq!(report.distinct, count, "{}", out.code);
        }
    }
}
