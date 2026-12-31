use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn primed_formals_in_conditions_and_enabled_use_the_callers_state_variable() {
    let src = r"---- MODULE Calls ----
EXTENDS Integers
VARIABLES x,y
AtTwo(z) == z' = 2
CanChange(z) == ENABLED (x' = x /\ z' = x + 1)
Init == x = 1 /\ y = 0
Next == x' = 2 /\ y' = y /\ IF AtTwo(x) THEN TRUE ELSE FALSE
Good == ~CanChange(x) /\ CanChange(y) /\ (LET A == x IN ~CanChange(A))
====";
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (arg, states) in [("x", 2), ("y", 1)] {
            let out = migrate_str(
                &src.replace("AtTwo(x)", &format!("AtTwo({arg})")),
                Some("INIT Init NEXT Next INVARIANT Good CHECK_DEADLOCK FALSE"),
                &opts,
            )
            .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("calls.spock", &out.code, None).unwrap();
            let r = check(&p, &Options::exact());
            assert_eq!(r.outcome, Outcome::Ok, "{}", out.code);
            assert_eq!(r.distinct, states, "{}", out.code);
        }
    }
}

#[test]
fn recursive_calls_consume_the_next_value_without_unrolling() {
    let src = r"---- MODULE Walk ----
EXTENDS Naturals
VARIABLES x, y
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
Init == x = 0 /\ y = 0
Next == x' \in 1..3 /\ y' = Sum(x')
Good == y = (x * (x + 1)) \div 2
====";
    for optimize in [true, false] {
        let out = migrate_str(
            src,
            Some("INIT Init NEXT Next INVARIANT Good"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
        let p = spock_types::load("walk.spock", &out.code, None).unwrap();
        let r = check(&p, &Options::exact());
        assert_eq!(r.outcome, Outcome::Ok, "{}", out.code);
        assert_eq!(r.distinct, 4, "{}", out.code);
        assert!(r.unchecked.is_empty());
    }
}

#[test]
fn repeated_tuple_equality_is_checked_without_materializing_the_tuple_type() {
    let mut src = String::from(
        r"---- MODULE Repeat ----
EXTENDS Naturals
VARIABLE x
Same0(a) == a' = a
",
    );
    for n in 1..=22 {
        src.push_str(&format!("Same{n}(a) == Same{}(<<a, a>>)\n", n - 1));
    }
    src.push_str(
        r"Init == x = 2
Next == x' \in 0..3 /\ (Same22(x) \/ x < 2)
====",
    );
    for optimize in [true, false] {
        let out = migrate_str(
            &src,
            Some("INIT Init NEXT Next"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
        let p = spock_types::load("repeat.spock", &out.code, None).unwrap();
        let r = check(&p, &Options::exact());
        assert_eq!(r.outcome, Outcome::Ok, "{}", out.code);
        assert_eq!(r.distinct, 1, "{}", out.code);
        assert!(r.unchecked.is_empty());
    }
}

#[test]
fn recursive_enabled_rebinds_forwarded_primes_at_any_depth() {
    let src = r"---- MODULE Deep ----
EXTENDS Naturals
VARIABLES a,b
RECURSIVE Search(_,_)
Search(v,k) == IF k = 0 THEN ENABLED (a' = 7 /\ b' = v /\ b' = 7)
               ELSE v < 5 /\ Search(v,k-1)
Checks(v) == Search(v,12)
Init == a = 0 /\ b = 0
Next == a < 3 /\ a' = a + 1 /\ b' = a
Allowed == Checks(a') /\ (a = 2 => Checks(b'))
====";
    let cfg = "INIT Init NEXT Next ACTION_CONSTRAINT Allowed CHECK_DEADLOCK FALSE";
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (trigger, states) in [(2, 3), (9, 4)] {
            let src = src.replace("a = 2 =>", &format!("a = {trigger} =>"));
            let out = migrate_str(&src, Some(cfg), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("deep.spock", &out.code, None).unwrap();
            let result = check(&p, &Options::exact());
            // v reads the outer successor in the recursive guard. Inside
            // ENABLED, a' is 7 but a reference to b' is not bound yet.
            if trigger == 2 {
                assert!(
                    matches!(&result.outcome, Outcome::Error {message,..} if message.contains("choose found no element")),
                    "{:?}",
                    result.outcome
                );
            } else {
                assert_eq!(result.outcome, Outcome::Ok);
            }
            assert_eq!(result.distinct, states);
            assert_eq!(result.generated, 4);
            assert!(result.unchecked.is_empty());
        }
    }
}

#[test]
fn nested_function_constructor_reads_the_shared_successor() {
    let src = r"---- MODULE Handoff ----
EXTENDS Naturals
CONSTANT Threads
VARIABLES granted, phase, count
Marked(ph) == [c \in Threads |-> IF c \in granted' THEN 1 ELSE ph[c]]
Mark(c) == phase' = Marked([phase EXCEPT ![c] = 2]) /\ UNCHANGED count
Grant(c) == granted' = {c}
Init == granted = {} /\ phase = [c \in Threads |-> 0] /\ count = 0
Next == \E c \in Threads : Grant(c) /\ Mark(c)
Good == \A c \in Threads : phase[c] \in {0,1} /\ (c \in granted => phase[c] = 1)
====";
    for optimize in [true, false] {
        let out = migrate_str(
            src,
            Some("CONSTANTS Threads = {t1,t2}\nINIT Init\nNEXT Next\nINVARIANT Good\n"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let program = spock_types::load("handoff.spock", &out.code, None).unwrap();
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
        assert!(report.unchecked.is_empty());
        assert_eq!((report.distinct, report.generated), (5, 11), "{}", out.code);
    }
}

#[test]
fn direct_alias_under_prime_assigns_the_referenced_field() {
    let source = r"---- MODULE PrimedAlias ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 7
Next == x < 2 /\ (LET a == x b == a IN b)' \in {x + 1} /\ UNCHANGED y
Good == y = 7 /\ x <= 2
Bad == x < 2
====";
    for optimize in [true, false] {
        for inv in ["Good", "Bad"] {
            let cfg = format!("INIT Init NEXT Next INVARIANT {inv} CHECK_DEADLOCK FALSE");
            let out =
                migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("alias.spock", &out.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match r.outcome {
                Outcome::Ok if inv == "Good" => assert_eq!(r.distinct, 3),
                Outcome::InvariantViolated { trace, .. } if inv == "Bad" => {
                    assert_eq!(trace.len(), 3)
                }
                other => panic!("unexpected {other:?}"),
            }
        }
    }
}

fn check_successor_let(next: &str, invariant: &str, distinct: u64) {
    let src = format!(
        r"---- MODULE ReadNext ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == {next}
Good == {invariant}
===="
    );
    for optimize in [true, false] {
        let out = migrate_str(
            &src,
            Some("INIT Init NEXT Next INVARIANT Good"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
        let p = spock_types::load("read_next.spock", &out.code, None).unwrap();
        let r = check(&p, &Options { workers: 1, max_distinct: Some(8), ..Options::exact() });
        assert_eq!(r.outcome, Outcome::Ok, "{}", out.code);
        assert_eq!(r.distinct, distinct, "{}", out.code);
        assert!(r.unchecked.is_empty());
    }
}

#[test]
fn priming_a_local_state_alias_reads_its_successor() {
    check_successor_let(
        r"LET a == x b == a IN x' = 1 - a /\ y' = b' + a",
        "y = 1 \\/ (x = 0 /\\ y = 0)",
        3,
    );
}

#[test]
fn a_local_successor_read_follows_both_arms_of_an_action() {
    check_successor_let(
        r"/\ IF x = 0 THEN x' = 1 ELSE UNCHANGED <<x>>
        /\ LET n == x' IN y' = n + x",
        r"(x = 0 /\ y = 0) \/ (x = 1 /\ y \in 1..2)",
        3,
    );
}
