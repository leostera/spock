//! End-to-end soundness regression tests for `spock_migrate` (GitHub issues #87, #88, #89).

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn check_migrated(name: &str, code: &str) -> spock_engine::Report {
    let program = spock_types::load(name, code, None).unwrap_or_else(|err| {
        panic!("spock_types::load failed for {name}:\n{code}\nerror: {err:?}")
    });
    check(&program, &Options::exact())
}

#[test]
fn prime_reaches_free_state_variables_inside_a_function_constructor() {
    // FuzzTLA manyan-018. Reading the old x instead of x' creates a
    // third reachable state and reverses both invariant verdicts.
    let tla = r#"
---- MODULE PrimeProbe ----
EXTENDS Integers
VARIABLES x, y
G == [t \in {1} |-> x]
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = G'[1]
Spec == Init /\ [][Next]_<<x, y>>
Together == y = x
NeverBoth == x = 0 \/ y = 0
====
"#;
    for optimize in [true, false] {
        let check = |inv: &str| {
            let cfg = format!("SPECIFICATION Spec\nINVARIANT {inv}\n");
            let options = MigrateOptions { optimize, ..Default::default() };
            let migrated = migrate_str(tla, Some(&cfg), &options).unwrap();
            assert!(migrated.typecheck_errors.is_empty(), "{:?}", migrated.typecheck_errors);
            check_migrated("prime_probe.spock", &migrated.code)
        };
        let together = check("Together");
        assert_eq!(together.outcome, Outcome::Ok);
        assert_eq!(together.distinct, 2);
        assert!(matches!(
            check("NeverBoth").outcome,
            Outcome::InvariantViolated { trace, .. } if trace.len() == 2
        ));
    }
}

#[test]
fn finite_set_respects_symbolic_domains_and_empty_alphabets() {
    // FuzzTLA ttla-007. The state guard forces the checker to decide the
    // invariant on a successor, even for a constant argument.
    let tla = r#"
---- MODULE FiniteProbe ----
EXTENDS Integers, FiniteSets, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x = 0 \/ IsFiniteSet(ARG)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for optimize in [true, false] {
        let check = |arg: &str| {
            let options = MigrateOptions { optimize, ..Default::default() };
            let migrated = migrate_str(&tla.replace("ARG", arg), Some(cfg), &options).unwrap();
            assert!(migrated.typecheck_errors.is_empty(), "{arg}: {:?}", migrated.typecheck_errors);
            check_migrated("finite_probe.spock", &migrated.code).outcome
        };
        for infinite in [
            "Nat",
            "Int",
            "STRING",
            "SUBSET Nat",
            "Seq({1})",
            r"Nat \X {x}",
            r"BOOLEAN \X Nat \X (1..2)",
        ] {
            assert!(
                matches!(
                    check(infinite),
                    Outcome::InvariantViolated { trace, .. } if trace.len() == 2
                ),
                "{infinite}"
            );
        }
        assert!(matches!(check(r"{1 \div (1 - x)}"), Outcome::Error { .. }));
        assert!(matches!(check(r"{} \X {1 \div (1 - x)}"), Outcome::Error { .. }));
        for finite in [
            "1..3",
            "SUBSET BOOLEAN",
            "Seq({})",
            "Seq(2..1)",
            r"Nat \X {}",
            r"{} \X Nat",
            r"Nat \X (2..x)",
            r"{x} \X BOOLEAN",
        ] {
            assert_eq!(check(finite), Outcome::Ok, "{finite}");
        }
    }
}

#[test]
fn collection_operators_keep_their_tla_domains() {
    // sTLA+ KeptFunction, KeptParts02, KeptSeen and KeptOrder_M6.
    // Spock offers len() on all three containers. TLC distinguishes them.
    let tla = r#"
---- MODULE Domains ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLES x, f, s
Size(arg) == IF arg = {1,2} THEN 2 ELSE 0
Init == x = 0 /\ f = [i \in 1..2 |-> i] /\ s = {1,2}
Next == x' = 1 - x /\ f' = f /\ s' = s
Inv == x = 0 \/ (PRED)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for optimize in [true, false] {
        let options = MigrateOptions { optimize, ..Default::default() };
        let migrate = |pred: &str, cfg: &str| {
            migrate_str(&tla.replace("PRED", pred), Some(cfg), &options).unwrap()
        };
        for pred in [
            "IsFiniteSet(f)",
            r"LET g == [i \in 1..3 |-> i] IN g[1] = 1 /\ IsFiniteSet(g)",
            "Len(s) = 2",
            "Len(1..2) = 2",
            "Cardinality(f) = 2",
            "Cardinality(3 :> 3) = 1",
            "Cardinality((3 :> 3) @@ (1 :> 1)) = 2",
            r"Cardinality(<<1,2>> \o <<3>>) = 3",
            r"Cardinality([i \in 1..2 |-> i]) = 2",
        ] {
            let m = migrate(pred, cfg);
            assert!(!m.typecheck_errors.is_empty(), "{pred}: {}", m.code);
        }
        let check = |pred: &str, cfg: &str| {
            let m = migrate(pred, cfg);
            assert!(m.typecheck_errors.is_empty(), "{pred}: {:?}", m.typecheck_errors);
            check_migrated("domains.spock", &m.code).outcome
        };
        assert_eq!(check("IsFiniteSet(s) /\\ Cardinality(s) = 2", cfg), Outcome::Ok);
        assert_eq!(check(r"Len([i \in {1,2} |-> i]) = 2", cfg), Outcome::Ok);
        // sTLA+ KeptEmpty210 uses a state variable with an empty tuple domain.
        for (lo, ok) in [(2, true), (1, false)] {
            let src = format!(
                r"---- MODULE TupleDomain ----
EXTENDS Integers, Sequences
VARIABLES n, v
Init == n = 0 /\ v = <<>>
Next == n' = 1 - n /\ v' = [a \in {lo}..1, b \in 1..2 |-> n]
Inv == Len(v) = 0
===="
            );
            let m = migrate_str(&src, Some(cfg), &options).unwrap();
            assert!(m.typecheck_errors.is_empty(), "{}", m.code);
            let outcome = check_migrated("tuple_domain.spock", &m.code).outcome;
            if ok {
                assert_eq!(outcome, Outcome::Ok);
            } else {
                assert!(matches!(outcome, Outcome::Error { .. }));
            }
        }
        assert!(matches!(check(r"Len([i \in {1,3} |-> i]) = 2", cfg), Outcome::Error { .. }));
        assert!(matches!(check("Len(3 :> 3) = 1", cfg), Outcome::Error { .. }));
        assert!(matches!(check("Len((3 :> 3) @@ (1 :> 1)) = 2", cfg), Outcome::Error { .. }));
        assert_eq!(check("Len(1 :> 3) = 1", cfg), Outcome::Ok);
        assert_eq!(check(r"Len(<<>>) = 0 /\ Cardinality({}) = 0", cfg), Outcome::Ok);
        assert_eq!(check(r"Cardinality([Nat -> {}]) = 0", cfg), Outcome::Ok);
        let overridden = format!("{cfg}CONSTANT Len <- Size\n");
        assert_eq!(check("Len(s) = 2", &overridden), Outcome::Ok);
    }
}

#[test]
fn overlapping_action_bindings_must_all_hold() {
    let tla = r#"
---- MODULE Intersect ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == ACTION
Spec == Init /\ [][Next]_x
Safe == x = 0
====
"#;
    let cfg = "SPECIFICATION Spec\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        for action in [
            r"x' = 1 /\ UNCHANGED x",
            r"x' = x /\ x' = 1",
            r"x' = 1 /\ x' = x",
            r"x' \in {0, 1} /\ UNCHANGED x",
            r"x' \in {0} /\ x' \in {0, 1}",
        ] {
            let options = MigrateOptions { optimize, ..Default::default() };
            let m = migrate_str(&tla.replace("ACTION", action), Some(cfg), &options).unwrap();
            assert!(m.typecheck_errors.is_empty(), "{action}: {:?}", m.typecheck_errors);
            assert_eq!(check_migrated("intersect.spock", &m.code).outcome, Outcome::Ok, "{action}");
        }
    }
}

#[test]
fn a_guard_arm_of_a_fair_action_can_take_a_changing_edge() {
    let tla = r#"
---- MODULE Mixed ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
A == ACTION
Spec == Init /\ [][Next]_x /\ FAIR_(x)(A)
One == <>(x = 1)
Two == <>(x = 2)
====
"#;
    for optimize in [true, false] {
        for fairness in ["WF", "SF"] {
            let check = |action: &str, goal: &str| {
                let cfg = format!("SPECIFICATION Spec\nPROPERTY {goal}\n");
                let source = tla.replace("ACTION", action).replace("FAIR", fairness);
                let options = MigrateOptions { optimize, ..Default::default() };
                let m = migrate_str(&source, Some(&cfg), &options).unwrap();
                assert!(m.typecheck_errors.is_empty(), "{action}: {:?}", m.typecheck_errors);
                check_migrated("mixed.spock", &m.code).outcome
            };
            // The toggle is fair because 0 -> 1 satisfies the first arm.
            let action = r"x = 0 \/ x' = 2";
            assert!(matches!(check(action, "Two"), Outcome::TemporalViolated { .. }));
            assert_eq!(check(action, "One"), Outcome::Ok);
            // Neither a singleton self choice nor an empty choice can enable a move.
            assert_eq!(check(r"x = 0 \/ x' \in {x}", "One"), Outcome::Ok);
            assert!(matches!(
                check(r"x = 1 \/ x' \in {}", "One"),
                Outcome::TemporalViolated { .. }
            ));
        }
    }
}

#[test]
fn unprimed_fairness_is_an_assumption_only_in_the_spec() {
    // The explicit domain preserves all taken edges and supplies a
    // different value at every state. TLC needs this binding for ENABLED.
    let tla = r#"
---- MODULE FairGuard ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Guard == x = 0
K == 0
C == K
Plain == Init /\ [][Next]_x
Fair == FAIR
Live == Plain /\ Fair
One == <>(x = 1)
Two == <>(x = 2)
Three == <>(x = 3)
====
"#;
    for optimize in [true, false] {
        for fairness in ["WF_", "SF_"] {
            let check = |spec: &str, clause: &str, prop: &str| {
                let cfg = format!("SPECIFICATION {spec}\nPROPERTY {prop}\n");
                let source = tla.replace("FAIR", &format!("{fairness}{clause}"));
                let options = MigrateOptions { optimize, ..Default::default() };
                let m = migrate_str(&source, Some(&cfg), &options).unwrap();
                assert!(m.typecheck_errors.is_empty(), "{clause}: {:?}", m.typecheck_errors);
                check_migrated("fair_guard.spock", &m.code).outcome
            };
            for guard in ["TRUE", "x = 0", "Guard", r"TRUE /\ x' \in 0..2", r"x = 0 /\ x' \in 0..2"]
            {
                let clause = format!("(x)({guard})");
                assert!(matches!(
                    check("Plain", &clause, "Fair"),
                    Outcome::TemporalViolated { .. }
                ));
                assert_eq!(check("Live", &clause, "One"), Outcome::Ok, "{guard}");
                assert!(matches!(
                    check("Live", &clause, "Three"),
                    Outcome::TemporalViolated { .. }
                ));
            }
            // Guard can be disabled permanently by reaching x = 1.
            assert!(matches!(check("Live", "(x)(Guard)", "Two"), Outcome::TemporalViolated { .. }));
            for clause in ["(C)(TRUE)", "(<<>>)(TRUE)", "(<<0, 0>>)(TRUE)"] {
                assert_eq!(check("Plain", clause, "Fair"), Outcome::Ok);
                assert!(matches!(check("Live", clause, "One"), Outcome::TemporalViolated { .. }));
            }
        }
    }
}

#[test]
fn a_computed_guard_view_must_not_make_a_proof_vacuous() {
    let tla = r#"
---- MODULE GuardView ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
View == x % 1
Spec == Init /\ [][Next]_x /\ CLAUSE
Impossible == <>(x = 2)
====
"#;
    let cfg = "SPECIFICATION Spec\nPROPERTY Impossible\n";
    for optimize in [true, false] {
        for fairness in ["WF_", "SF_"] {
            let migrate = |clause: &str| {
                let options = MigrateOptions { optimize, ..Default::default() };
                migrate_str(&tla.replace("CLAUSE", clause), Some(cfg), &options).unwrap()
            };
            let m = migrate(&format!("{fairness}View(TRUE)"));
            assert!(
                m.typecheck_errors.iter().any(|err| err.contains("explicit successor bindings"))
            );
            assert!(spock_types::load("guard.spock", &m.code, None).is_err());
            for clause in [
                format!(r"{fairness}View(x' \in 0..1)"),
                format!(r"\A i \in 0..1 : {fairness}(i)(TRUE)"),
                format!(r"\A i \in 0..1 : {fairness}(i)(x' \in 0..1)"),
                format!(r"\A i \in 0..1 : {fairness}(i)(Next)"),
                format!(r"\A i \in 0..1 : {fairness}(x)(x = i)"),
            ] {
                let m = migrate(&clause);
                assert!(m.typecheck_errors.is_empty(), "{clause}: {:?}", m.typecheck_errors);
                assert!(matches!(
                    check_migrated("guard.spock", &m.code).outcome,
                    Outcome::TemporalViolated { .. }
                ));
            }
        }
    }
}

#[test]
fn intermittent_unprimed_guard_distinguishes_strong_and_weak_assumptions() {
    // On the y-only cycle the guard recurs but never stays true.
    let tla = r#"
---- MODULE Intermittent ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x = 0 /\ ((x' = 0 /\ y' = 1-y) \/ (y = 1 /\ x' = 1 /\ UNCHANGED y))
Spec == Init /\ [][Next]_<<x,y>> /\ WF_<<x,y>>(Next) /\ FAIR
Wake == <>(x=1)
====
"#;
    let cfg = "SPECIFICATION Spec\nPROPERTY Wake\nCHECK_DEADLOCK FALSE\n";
    for optimize in [true, false] {
        let check = |fairness: &str| {
            let source = tla.replace("FAIR", &format!(r"{fairness}_(x)(x=0 /\ y=1)"));
            let options = MigrateOptions { optimize, ..Default::default() };
            let m = migrate_str(&source, Some(cfg), &options).unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}", m.typecheck_errors);
            check_migrated("intermittent.spock", &m.code).outcome
        };
        assert!(matches!(check("WF"), Outcome::TemporalViolated { .. }));
        assert_eq!(check("SF"), Outcome::Ok);
    }
}

#[test]
fn fairness_needs_a_successor_that_changes_the_view() {
    let tla = r#"
---- MODULE FairMove ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ UNCHANGED y
Spec == Init /\ [][Next]_<<x, y>>
Flip(n) == x' = n - x /\ UNCHANGED y
Other == Flip(1)
View == x % 1
Prop == FAIR
====
"#;
    for optimize in [true, false] {
        for fairness in ["WF_", "SF_"] {
            for (expr, enabled) in [
                ("(y)(Other)", false),
                ("(View)(Other)", false),
                ("(y)(Flip(1))", false),
                (r"(y)(x' = 1 - x /\ UNCHANGED y)", false),
                (r"(y)(x' \in {x, 1 - x} /\ UNCHANGED y)", false),
                (r"(x)(x' \in {x} /\ UNCHANGED y)", false),
                (r"(x)(x' \in {} /\ UNCHANGED y)", false),
                (r"(x)(x' \in {x, 1 - x} /\ UNCHANGED y)", true),
                ("(x)(Other)", true),
                (r"(x)(y' = y /\ (x' = 1 - x \/ x' = x))", true),
                (r"(x)(y' = y /\ (IF x = 0 THEN x' = 1 ELSE x' = 0))", true),
                (r"(x)(y' = y /\ (\E n \in {1 - x} : x' = n))", true),
                (r"(x)(y' = y /\ x' = 1 - y')", true),
                (r"(x)(x' = 1 - x /\ x' > 4 /\ UNCHANGED y)", false),
                (r"(x)(x' = 1 - x /\ UNCHANGED <<x, y>>)", false),
                (r"(x)(x' = 1 - x /\ x' = x /\ UNCHANGED y)", false),
                // An unspecified y' can differ from y even when Next never changes it.
                ("(y)(x' = 1 - x)", true),
            ] {
                let prop = format!("{fairness}{expr}");
                let cfg = "SPECIFICATION Spec\nPROPERTY Prop\n";
                let options = MigrateOptions { optimize, ..Default::default() };
                let m = migrate_str(&tla.replace("FAIR", &prop), Some(cfg), &options).unwrap();
                assert!(m.typecheck_errors.is_empty(), "{prop}: {:?}", m.typecheck_errors);
                let result = check_migrated("fair_move.spock", &m.code).outcome;
                // An enabled move makes the initial infinite stutter unfair.
                if enabled {
                    assert!(
                        matches!(result, Outcome::TemporalViolated { .. }),
                        "{prop}: {result:?}"
                    );
                } else {
                    assert_eq!(result, Outcome::Ok, "{prop}");
                }
            }
        }
    }
}

#[test]
fn fairness_projects_both_enabled_and_taken_steps() {
    // Next flips x but cannot change y. Fairness on y alone cannot
    // exclude the infinite initial stutter. Compare FuzzTLA irontla-038-v10.
    let tla = r#"
---- MODULE Project ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ UNCHANGED y
Plain == Init /\ [][Next]_<<x, y>>
Hidden == Plain /\ WF_y(Next)
Visible == Plain /\ WF_x(Next)
Wake == <>(x = 1)
HiddenFair == WF_y(Next)
VisibleFair == WF_x(Next)
NoChange == WF_FALSE(x < 1)
Fault == WF_FALSE(1 \div x = 0)
====
"#;
    for optimize in [true, false] {
        for fairness in ["WF_", "SF_"] {
            let source = tla.replace("WF_", fairness);
            let check = |spec: &str, prop: &str| {
                let cfg = format!("SPECIFICATION {spec}\nPROPERTY {prop}\n");
                let options = MigrateOptions { optimize, ..Default::default() };
                let migrated = migrate_str(&source, Some(&cfg), &options).unwrap();
                assert!(migrated.typecheck_errors.is_empty(), "{:?}", migrated.typecheck_errors);
                check_migrated("project.spock", &migrated.code).outcome
            };
            assert!(matches!(check("Hidden", "Wake"), Outcome::TemporalViolated { .. }));
            assert_eq!(check("Visible", "Wake"), Outcome::Ok);
            assert_eq!(check("Plain", "HiddenFair"), Outcome::Ok);
            assert!(matches!(check("Plain", "VisibleFair"), Outcome::TemporalViolated { .. }));
            assert_eq!(check("Plain", "NoChange"), Outcome::Ok);
            assert!(matches!(check("Plain", "Fault"), Outcome::Error { .. }));
        }
    }
}

#[test]
fn issue_87_range_cup_singleton_does_not_drop_extra_value() {
    // Reproducer #87 (Fork.tla): `Seats == 0..(Count - 1)`, `owner \in Seats \cup {Count}`,
    // `Init == owner = Count`. Typing `owner: Seats` drops `{Count}` and triggers a spurious
    // `State.owner` range violation in the initial state.
    let tla = r#"
---- MODULE Fork ----
EXTENDS Integers
CONSTANT Count
VARIABLE owner

Seats == 0..(Count - 1)
TypeOK == owner \in Seats \cup {Count}
Init == owner = Count
Next == \E s \in Seats : owner' = s
Spec == Init /\ [][Next]_owner
====
"#;
    let cfg = r#"
CONSTANT Count = 3
SPECIFICATION Spec
INVARIANT TypeOK
"#;

    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        let res = migrate_str(tla, Some(cfg), &opts).expect("Fork.tla must migrate");
        assert!(
            res.typecheck_errors.is_empty(),
            "optimize={optimize}: typecheck errors: {:?}\n{}",
            res.typecheck_errors,
            res.code
        );
        assert!(
            !res.code.contains("owner: Seats"),
            "optimize={optimize}: `owner` must not be narrowed to `Seats`:\n{}",
            res.code
        );
        let report = check_migrated("fork.spock", &res.code);
        assert_eq!(
            report.outcome,
            Outcome::Ok,
            "optimize={optimize}: expected Outcome::Ok, got {:?}\n{}",
            report.outcome,
            res.code
        );
        assert_eq!(report.distinct, 4, "optimize={optimize}: expected 4 distinct states (0..=3)");
    }

    // Non-contiguous singleton extension (`Seats \cup {Count + 10}`) cannot form a single range
    // and must widen to `Int` while keeping `TypeOK` intact.
    let gapped_tla = tla
        .replace("Seats \\cup {Count}", "Seats \\cup {Count + 10}")
        .replace("Init == owner = Count", "Init == owner = Count + 10");
    let res = migrate_str(&gapped_tla, Some(cfg), &MigrateOptions::default())
        .expect("gapped Fork.tla must migrate");
    assert!(
        res.typecheck_errors.is_empty(),
        "gapped typecheck errors: {:?}\n{}",
        res.typecheck_errors,
        res.code
    );
    assert!(
        !res.code.contains("owner: Seats"),
        "gapped `owner` must not be narrowed to `Seats`:\n{}",
        res.code
    );
    let report = check_migrated("fork_gapped.spock", &res.code);
    assert_eq!(
        report.outcome,
        Outcome::Ok,
        "gapped expected Outcome::Ok, got {:?}\n{}",
        report.outcome,
        res.code
    );
    assert_eq!(report.distinct, 4, "gapped expected 4 distinct states (0, 1, 2, 13)");
}

#[test]
fn issue_88_init_also_listed_as_invariant_is_checked() {
    // Reproducer #88 (Inductive.tla): `ISpec == Inv /\ [][Next]_x` with `INVARIANT Inv`
    // and `Next == x' = x + 1` must emit `Inv` in `invariants = [...]` and fail with
    // `Outcome::InvariantViolated` on `Inv`.
    let tla = r#"
---- MODULE Inductive ----
EXTENDS Integers
VARIABLE x

Inv == x \in 0..2 /\ x <= 1
Next == x' = x + 1
ISpec == Inv /\ [][Next]_x
====
"#;
    let cfg = r#"
SPECIFICATION ISpec
INVARIANT Inv
"#;

    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        let res = migrate_str(tla, Some(cfg), &opts).expect("Inductive.tla must migrate");
        assert!(
            res.typecheck_errors.is_empty(),
            "optimize={optimize}: typecheck errors: {:?}\n{}",
            res.typecheck_errors,
            res.code
        );
        assert!(
            res.code.contains("invariants = [State::inv]"),
            "optimize={optimize}: `Inv` must be emitted in `invariants = [...]`:\n{}",
            res.code
        );
        let report = check_migrated("inductive.spock", &res.code);
        match &report.outcome {
            Outcome::InvariantViolated { name, .. } => {
                assert_eq!(
                    name, "State::inv",
                    "optimize={optimize}: expected violation of State::inv, got {name}\n{}",
                    res.code
                );
            }
            other => panic!(
                "optimize={optimize}: expected InvariantViolated on State::inv, got {other:?}\n{}",
                res.code
            ),
        }
    }

    // Even when `Inv` is a pure range membership (`Inv == x \in 0..2`) and also `Init`
    // (`ISpec == Inv /\ [][Next]_x`, `INVARIANT Inv`), `Inv` must still be emitted in
    // `invariants = [...]` and fail with `Outcome::InvariantViolated`.
    let pure_range_tla = r#"
---- MODULE InductiveRange ----
EXTENDS Integers
VARIABLE x

Inv == x \in 0..2
Next == x' = x + 1
ISpec == Inv /\ [][Next]_x
====
"#;
    let res = migrate_str(pure_range_tla, Some(cfg), &MigrateOptions::default())
        .expect("InductiveRange.tla must migrate");
    assert!(
        res.typecheck_errors.is_empty(),
        "InductiveRange typecheck errors: {:?}\n{}",
        res.typecheck_errors,
        res.code
    );
    assert!(
        res.code.contains("invariants = [State::inv]"),
        "InductiveRange: `Inv` must still be emitted in `invariants = [...]`:\n{}",
        res.code
    );
    let report = check_migrated("inductive_range.spock", &res.code);
    assert!(
        matches!(report.outcome, Outcome::InvariantViolated { .. }),
        "InductiveRange: expected InvariantViolated, got {:?}\n{}",
        report.outcome,
        res.code
    );
}

#[test]
fn issue_89_typeok_kept_when_state_types_are_wider() {
    // Reproducer #89 (Gap.tla): `CONSTANT Ballot = {0, 1}`, `TypeOK == bal \in Ballot \cup {-1}`,
    // `Init == bal = -5`. Because `bal` is typed as `Int` (strictly wider than `Ballot \cup {-1}`),
    // `TypeOK` must NOT be dropped and must catch `bal = -5` in the initial state.
    let tla = r#"
---- MODULE Gap ----
EXTENDS Integers
CONSTANT Ballot
VARIABLE bal

TypeOK == bal \in Ballot \cup {-1}
Init == bal = -5
Next == bal' = bal
Spec == Init /\ [][Next]_bal
====
"#;
    let cfg = r#"
CONSTANT Ballot = {0, 1}
SPECIFICATION Spec
INVARIANT TypeOK
"#;

    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        let res = migrate_str(tla, Some(cfg), &opts).expect("Gap.tla must migrate");
        assert!(
            res.typecheck_errors.is_empty(),
            "optimize={optimize}: typecheck errors: {:?}\n{}",
            res.typecheck_errors,
            res.code
        );
        assert!(
            res.code.contains("invariants = [State::type_ok]"),
            "optimize={optimize}: `TypeOK` must be kept in `invariants` when State types are wider:\n{}",
            res.code
        );
        let report = check_migrated("gap.spock", &res.code);
        match &report.outcome {
            Outcome::InvariantViolated { name, trace } => {
                assert_eq!(
                    name, "State::type_ok",
                    "optimize={optimize}: expected violation of State::type_ok, got {name}\n{}",
                    res.code
                );
                assert_eq!(
                    trace.len(),
                    1,
                    "optimize={optimize}: expected violation in initial state (trace len 1), got {}\n{}",
                    trace.len(),
                    res.code
                );
            }
            other => panic!(
                "optimize={optimize}: expected InvariantViolated in initial state, got {other:?}\n{}",
                res.code
            ),
        }
    }
}

#[test]
fn typeok_still_elided_when_state_types_strictly_enforce_every_conjunct() {
    // When `State`'s declared field types strictly enforce every conjunct of `TypeOK`
    // (e.g. `x \in 0..2` typed as `x: 0..=2`), `TypeOK` is still cleanly elided.
    let tla = r#"
---- MODULE ExactTypeOK ----
EXTENDS Integers
VARIABLE x

TypeOK == x \in 0..2
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
====
"#;
    let cfg = r#"
SPECIFICATION Spec
INVARIANT TypeOK
"#;
    let res = migrate_str(tla, Some(cfg), &MigrateOptions::default())
        .expect("ExactTypeOK.tla must migrate");
    assert!(
        res.typecheck_errors.is_empty(),
        "ExactTypeOK typecheck errors: {:?}\n{}",
        res.typecheck_errors,
        res.code
    );
    assert!(res.code.contains("x: 0..=2"), "expected `x: 0..=2`:\n{}", res.code);
    assert!(
        !res.code.contains("State::type_ok"),
        "TypeOK should be elided when strictly covered by State types:\n{}",
        res.code
    );
    let report = check_migrated("exact_typeok.spock", &res.code);
    assert_eq!(report.outcome, Outcome::Ok, "unexpected outcome: {:?}", report.outcome);
    assert_eq!(report.distinct, 3);
}

#[test]
fn leads_to_accepts_temporal_formulas_on_either_side() {
    // FuzzTLA irontla-005. Fair toggling always returns to zero,
    // but there is no suffix on which it stays zero.
    let tla = r#"
---- MODULE Leads ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Return == <>(x = 1) ~> (x = 0)
Settle == (x = 1) ~> [](x = 0)
====
"#;
    for optimize in [true, false] {
        let check = |property: &str| {
            let cfg = format!("SPECIFICATION Spec\nPROPERTY {property}\n");
            let options = MigrateOptions { optimize, ..Default::default() };
            let migrated = migrate_str(tla, Some(&cfg), &options).unwrap();
            assert!(migrated.typecheck_errors.is_empty(), "{:?}", migrated.typecheck_errors);
            check_migrated("leads.spock", &migrated.code).outcome
        };
        assert_eq!(check("Return"), Outcome::Ok);
        assert!(matches!(check("Settle"), Outcome::TemporalViolated { .. }));
    }
}

#[test]
fn while_plus_requires_progress_on_the_actual_behavior() {
    // Every finite false prefix can be extended to satisfy <>x, but Next
    // keeps x false. Specifying Systems §16.2.4 also requires E => M.
    let tla = r#"
---- MODULE NoProgress ----
VARIABLE x
TypeOK == x \in BOOLEAN
Init == x = FALSE
Next == x' = x
Spec == Init /\ [][Next]_x
Waiting == [](x = FALSE)
Progress == <>(x = TRUE)
Contract == Waiting -+-> Progress
====
"#;
    let cfg = "SPECIFICATION Spec\nPROPERTY Contract\n";
    for optimize in [true, false] {
        let options = MigrateOptions { optimize, ..Default::default() };
        let migrated = migrate_str(tla, Some(cfg), &options).unwrap();
        assert!(migrated.typecheck_errors.is_empty(), "{:?}", migrated.typecheck_errors);
        let report = check_migrated("no_progress.spock", &migrated.code);
        assert!(
            matches!(report.outcome, Outcome::TemporalViolated { .. }),
            "{:?}\n{}",
            report.outcome,
            migrated.code
        );
        let negated = tla.replace("Waiting -+-> Progress", "Waiting -+-> ~Waiting");
        let migrated = migrate_str(&negated, Some(cfg), &options).unwrap();
        assert!(
            matches!(
                check_migrated("negated.spock", &migrated.code).outcome,
                Outcome::TemporalViolated { .. }
            ),
            "{}",
            migrated.code
        );
        let quantified = tla.replace(
            "Waiting -+-> Progress",
            r"\AA h : (h \in BOOLEAN /\ [](h' \in BOOLEAN)) => ([](h = FALSE) -+-> Progress)",
        );
        let migrated = migrate_str(&quantified, Some(cfg), &options).unwrap();
        let report = check_migrated("quantified.spock", &migrated.code);
        assert!(
            matches!(report.outcome, Outcome::TemporalViolated { .. }),
            "{:?}\n{}",
            report.outcome,
            migrated.code
        );
        // If Waiting is false the implication is vacuous. Requiring
        // Progress unconditionally would now give a false violation.
        let absent = tla.replace("Waiting == [](x = FALSE)", "Waiting == [](x = TRUE)");
        let migrated = migrate_str(&absent, Some(cfg), &options).unwrap();
        assert_eq!(check_migrated("absent.spock", &migrated.code).outcome, Outcome::Ok);
    }
}

#[test]
fn property_checks_a_state_predicate_at_the_initial_instant() {
    // FuzzTLA irontla-002-v8 and manyan-008-v11.
    let tla = r#"
---- MODULE FirstState ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Prop == PRED
====
"#;
    for optimize in [true, false] {
        let check = |pred: &str| {
            let options = MigrateOptions { optimize, ..Default::default() };
            let migrated = migrate_str(
                &tla.replace("PRED", pred),
                Some("SPECIFICATION Spec\nPROPERTY Prop\n"),
                &options,
            )
            .unwrap();
            assert!(migrated.typecheck_errors.is_empty(), "{}", migrated.code);
            let report = check_migrated("first_state.spock", &migrated.code);
            assert!(report.unchecked.is_empty());
            report.outcome
        };
        assert_eq!(check("x = 0"), Outcome::Ok);
        assert!(matches!(check("x = 1"), Outcome::TemporalViolated { .. }));
        assert!(matches!(check("[](x = 0)"), Outcome::InvariantViolated { .. }));
    }
}

#[test]
fn except_only_replaces_existing_entries() {
    // FuzzTLA manyan-004-v3 and tla-rs-001. An out-of-domain EXCEPT
    // neither extends the function nor evaluates the new value.
    let tla = r#"
---- MODULE ReplaceExisting ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == PRED
====
"#;
    for optimize in [true, false] {
        let check = |pred: &str| {
            let options = MigrateOptions { optimize, ..Default::default() };
            let migrated = migrate_str(
                &tla.replace("PRED", pred),
                Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"),
                &options,
            )
            .unwrap();
            assert!(migrated.typecheck_errors.is_empty(), "{}", migrated.code);
            check_migrated("replace_existing.spock", &migrated.code).outcome
        };
        for pred in [
            r"[[i \in {1,2} |-> i] EXCEPT ![7] = 1 \div x] = [i \in {1,2} |-> i]",
            r"[[i \in {1,2} |-> 0] EXCEPT ![1] = @ + 1, ![0] = 9] = [i \in {1,2} |-> 2-i]",
            r#"[[s \in {"a"} |-> 1] EXCEPT !["b"] = 2] = [s \in {"a"} |-> 1]"#,
            r"[<<1,2>> EXCEPT ![0] = @ + 1] = <<1,2>>",
            r"[<<1,2>> EXCEPT ![3] = 10] = <<1,2>>",
            r"[<<1,2>> EXCEPT ![2] = @ + 1] = <<1,3>>",
        ] {
            assert_eq!(check(pred), Outcome::Ok, "{pred}");
        }
        // Inserting the missing key would make this false claim pass.
        assert!(matches!(
            check(r"7 \in DOMAIN [[i \in {1,2} |-> i] EXCEPT ![7] = 1]"),
            Outcome::InvariantViolated { .. }
        ));
    }
}

#[test]
fn a_demanded_tlc_assertion_cannot_be_negated_into_success() {
    // ValidationTestSuite Not/TlcAssert. TLC errors on a failed assertion,
    // so a surrounding negation must never turn it into a passing check.
    let tla = r#"
---- MODULE AssertProbe ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = TRUE
Next == x' = 1 - x /\ y' = (PRED)
Inv == y
====
"#;
    for optimize in [true, false] {
        let check = |expr: &str| {
            let options = MigrateOptions { optimize, ..Default::default() };
            let migrated = migrate_str(
                &tla.replace("PRED", expr),
                Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"),
                &options,
            )
            .unwrap();
            assert!(
                migrated.typecheck_errors.is_empty(),
                "{:?}\n{}",
                migrated.typecheck_errors,
                migrated.code
            );
            check_migrated("assert_probe.spock", &migrated.code).outcome
        };
        assert!(matches!(check(r#"~Assert(FALSE, "failure")"#), Outcome::Error { .. }));
        assert!(matches!(check(r"Assert(TRUE, 1 \div x)"), Outcome::Error { .. }));
        assert_eq!(check(r#"TRUE \/ Assert(FALSE, "skipped")"#), Outcome::Ok);
        assert_eq!(check(r#"Assert(x >= 0, "ok")"#), Outcome::Ok);
        assert_eq!(check("TLCEval(x + 1) > 0"), Outcome::Ok);
        assert!(matches!(check("TLCEval(x = 0)"), Outcome::InvariantViolated { .. }));
    }
}

#[test]
fn a_conditional_function_preserves_its_declared_domain() {
    let tla = r#"
---- MODULE Domain ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
F == [i \in {1,2} |-> i]
G == [i \in {1} |-> IF i = 3 THEN 7 ELSE F[i]]
Inv == x = 0 \/ 3 \in DOMAIN G
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for optimize in [true, false] {
        let options = MigrateOptions { optimize, ..Default::default() };
        let migrated = migrate_str(tla, Some(cfg), &options).unwrap();
        assert!(migrated.typecheck_errors.is_empty(), "{}", migrated.code);
        assert!(matches!(
            check_migrated("domain.spock", &migrated.code).outcome,
            Outcome::InvariantViolated { trace, .. } if trace.len() == 2
        ));
    }
}

#[test]
fn a_missing_instance_cannot_turn_into_a_passing_negation() {
    // ValidationTestSuite Not/InstanceNamedInFolder. A missing module
    // must be reported, even when the placeholder would be negated.
    let tla = r#"
---- MODULE MissingInstance ----
VARIABLE y
M == INSTANCE MissingLibrary
Init == y = TRUE
Next == y' = ~M!Value
Inv == y
====
"#;
    for optimize in [true, false] {
        let options = MigrateOptions { optimize, ..Default::default() };
        // Resolution now fails before any partially translated program can escape.
        let error =
            migrate_str(tla, Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"), &options).unwrap_err();
        assert!(error.contains("MissingInstance") && error.contains("MissingLibrary"), "{error}");
    }
}

#[test]
fn leads_to_false_excludes_every_occurrence_of_the_antecedent() {
    let tla = r#"
---- MODULE Exclusion ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Prop == PRED
====
"#;
    let check = |pred: &str, optimize| {
        let options = MigrateOptions { optimize, ..Default::default() };
        let migrated = migrate_str(
            &tla.replace("PRED", pred),
            Some("SPECIFICATION Spec\nPROPERTY Prop\n"),
            &options,
        )
        .unwrap();
        assert!(migrated.typecheck_errors.is_empty(), "{}", migrated.code);
        check_migrated("exclusion.spock", &migrated.code).outcome
    };
    for optimize in [true, false] {
        assert_eq!(check("(x = 2) ~> FALSE", optimize), Outcome::Ok);
        assert!(matches!(check("(x = 1) ~> FALSE", optimize), Outcome::TemporalViolated { .. }));
    }
    // FuzzTLA manyan-014. The expanded tableau used to exhaust the CPU budget.
    let mut nested = "(x = 1) ~> (x = 2)".to_string();
    for _ in 0..7 {
        nested = format!("({nested}) ~> FALSE");
    }
    assert!(matches!(check(&nested, true), Outcome::TemporalViolated { .. }));
}

#[test]
fn temporal_actions_short_circuit_before_evaluating_their_view() {
    let tla = r#"
---- MODULE PartialView ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
vars == x % 1
Prop == PRED
====
"#;
    for optimize in [true, false] {
        let check = |pred: &str| {
            let options = MigrateOptions { optimize, ..Default::default() };
            let migrated = migrate_str(
                &tla.replace("PRED", pred),
                Some("SPECIFICATION Spec\nPROPERTY Prop\n"),
                &options,
            )
            .unwrap();
            assert!(migrated.typecheck_errors.is_empty(), "{}", migrated.code);
            check_migrated("partial_view.spock", &migrated.code).outcome
        };
        for pred in [
            "<>[][x >= 0]_(Head(<<>>))",
            "[][x >= 0]_(Head(<<>>))",
            "<>[][x >= 0]_(<<x, Head(<<>>)>>)",
            "WF_(Head(<<>>))(FALSE)",
            "[][FALSE]_vars",
            "<>[][FALSE]_vars",
        ] {
            assert_eq!(check(pred), Outcome::Ok, "{pred}");
        }
        assert!(matches!(check("<>[][FALSE]_(Head(<<>>))"), Outcome::Error { .. }));
    }
}

#[test]
fn empty_function_spaces_and_products_do_not_enumerate_infinite_factors() {
    let tla = r#"
---- MODULE EmptySpaces ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == PRED
====
"#;
    for optimize in [true, false] {
        let check = |pred: &str| {
            let options = MigrateOptions { optimize, ..Default::default() };
            let migrated = migrate_str(
                &tla.replace("PRED", pred),
                Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"),
                &options,
            )
            .unwrap();
            assert!(migrated.typecheck_errors.is_empty(), "{pred}: {}", migrated.code);
            check_migrated("empty.spock", &migrated.code).outcome
        };
        for pred in [
            r"{} \X Int = {}",
            r"{} \subseteq Nat",
            r"{} \X Int \subseteq {<<1, 1>>}",
            "[a : {}, b : Int] = {}",
            r"\A f \in [Nat -> {}] : FALSE",
            r"{f[1] : f \in [Nat -> {}]} = {}",
            r"{f \in [{1} -> {}] : TRUE} = {}",
            r"\A a \in {} : \A b \in Int : FALSE",
            "[{} -> {}] # {}",
            "[{} -> Int] # {}",
            "{} = {}",
            "<<>> = <<>>",
        ] {
            assert_eq!(check(pred), Outcome::Ok, "{pred}");
        }
        for pred in [
            r"Nat # {}",
            r"{} # Int",
            r"STRING # {}",
            r"Nat \X Nat # {}",
            "[a : Nat] # {}",
            "[Nat -> {1}] # {}",
        ] {
            let options = MigrateOptions { optimize, ..Default::default() };
            let m = migrate_str(
                &tla.replace("PRED", pred),
                Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"),
                &options,
            )
            .unwrap();
            assert!(!m.typecheck_errors.is_empty(), "{pred}: {}", m.code);
        }
        for pred in [r"\E f \in [{1} -> {}] : TRUE", "[{} -> {1}] = {}"] {
            assert!(matches!(check(pred), Outcome::InvariantViolated { .. }), "{pred}");
        }
        assert!(matches!(check(r"{1 \div x} = {}"), Outcome::Error { .. }));
    }
}

#[test]
fn interval_equality_compares_endpoints_and_preserves_partial_bounds() {
    let tla = r#"
---- MODULE Intervals ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == PRED
====
"#;
    let check = |pred: &str, optimize| {
        let options = MigrateOptions { optimize, ..Default::default() };
        let migrated = migrate_str(
            &tla.replace("PRED", pred),
            Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"),
            &options,
        )
        .unwrap();
        assert!(migrated.typecheck_errors.is_empty(), "{pred}: {}", migrated.code);
        check_migrated("intervals.spock", &migrated.code).outcome
    };
    for optimize in [true, false] {
        for pred in [
            "(x..2) = (x..2)",
            "(2..x) = (5..3)",
            "(2..x) # (x..x)",
            "(0..x) # (0..2)",
            "((-1)..x) # (0..x)",
        ] {
            assert_eq!(check(pred, optimize), Outcome::Ok, "{pred}");
        }
        for pred in ["(0..x) = (0..0)", "(3..x) # (4..1)"] {
            assert!(matches!(check(pred, optimize), Outcome::InvariantViolated { .. }), "{pred}");
        }
        assert!(matches!(check(r"(0..x) = (2..(1 \div x))", optimize), Outcome::Error { .. }));
    }
    // sTLA+ InitialStateAsked compares against an interval of this size per state.
    assert_eq!(check("(0..(x * 400)) # (0..1600000)", true), Outcome::Ok);
}

#[test]
fn user_defined_number_sets_do_not_fold_to_nonempty_infinite_domains() {
    let tla = r#"
---- MODULE Shadow ----
VARIABLE x
Nat == {1} \ {1}
Init == x = 0
Next == x' = x
Inv == Nat # {}
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for optimize in [true, false] {
        let options = MigrateOptions { optimize, ..Default::default() };
        for name in ["Nat", "Int"] {
            let m = migrate_str(&tla.replace("Nat", name), Some(cfg), &options).unwrap();
            if m.typecheck_errors.is_empty() && !m.code.contains("TODO") {
                let outcome = check_migrated("shadow.spock", &m.code).outcome;
                assert!(matches!(outcome, Outcome::InvariantViolated { .. }), "{}", m.code);
            }
        }
    }
}

#[test]
fn empty_subset_guard_preserves_domain_evaluation_and_later_uses() {
    // FuzzTLA manyan-029. An unconstrained search here has 2^27 candidates.
    let tla = r#"
---- MODULE GuardedSubset ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == \E s \in SUBSET S : GUARD /\ x' = 1 - x + Cardinality(s)
Inv == x = 0
====
"#;
    let run = |domain: &str, guard: &str, optimize| {
        let src = tla.replace("SUBSET S", &format!("SUBSET ({domain})")).replace("GUARD", guard);
        let options = MigrateOptions { optimize, ..Default::default() };
        let m = migrate_str(&src, Some("INIT Init\nNEXT Next\nINVARIANT Inv\n"), &options).unwrap();
        assert!(m.typecheck_errors.is_empty(), "{}", m.code);
        if optimize && guard == "s = {}" {
            assert!(!m.code.contains(".subsets()"), "{}", m.code);
        }
        check_migrated("subset.spock", &m.code).outcome
    };
    for optimize in [true, false] {
        assert!(matches!(run("1..3", "s = {}", optimize), Outcome::InvariantViolated { .. }));
        assert!(matches!(run(r"{1 \div x}", "s = {}", optimize), Outcome::Error { .. }));
        assert!(matches!(run("1..2", "s # {}", optimize), Outcome::InvariantViolated { .. }));
    }
    assert!(matches!(
        run("IF x = 0 THEN 1..27 ELSE {}", "s = {}", true),
        Outcome::InvariantViolated { .. }
    ));
}

#[test]
fn inlined_existentials_cannot_capture_action_or_fairness_parameters() {
    // The inner t selects a notification, independently of the worker
    // taking the step. Capturing the fairness parameter can even rule out
    // *all* fair behaviors and make Impossible hold vacuously.
    let tla = r#"
---- MODULE Capture ----
EXTENDS Naturals
VARIABLES owner, notified
vars == <<owner, notified>>
Init == owner = 0 /\ notified = 0
Notify == \E t \in {3,4}: notified' = t
Step(p) == owner' = p /\ Notify
Next == \E t \in {1,2}: Step(t)
Spec == Init /\ [][Next]_vars /\ \A t \in {1,2}: WF_vars(Step(t))
Safe == owner \in 0..2
Progress == \A p \in {1,2}: []<>(owner = p)
Impossible == []<>(owner = 0)
====
"#;
    for optimize in [true, false] {
        let check = |property: &str| {
            let cfg = format!("SPECIFICATION Spec\nINVARIANT Safe\nPROPERTY {property}\n");
            let opts = MigrateOptions { optimize, ..Default::default() };
            let m = migrate_str(tla, Some(&cfg), &opts).unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            let r = check_migrated("capture.spock", &m.code);
            assert!(r.unchecked.is_empty(), "{}", m.code);
            assert_eq!((r.distinct, r.generated, r.depth), (5, 21, 2), "{}", m.code);
            r.outcome
        };
        assert_eq!(check("Progress"), Outcome::Ok);
        assert!(matches!(check("Impossible"), Outcome::TemporalViolated { .. }));
    }
}

#[test]
fn recursive_helpers_are_not_unfolded_indefinitely_during_migration() {
    let partial_update = r#"
---- MODULE Partial ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
RECURSIVE Store(_)
Store(n) == IF n = 0 THEN x' = 1 ELSE Store(n-1)
Next == Store(1) /\ UNCHANGED y
====
"#;
    let state_read = r#"
---- MODULE Read ----
EXTENDS Naturals
VARIABLES x, y
RECURSIVE Load(_)
Load(n) == IF n = 0 THEN x ELSE Load(n-1)
Init == x = 0 /\ y = Load(1)
Next == UNCHANGED <<x,y>>
====
"#;
    let pure = r#"
---- MODULE Pure ----
EXTENDS Naturals
VARIABLE x
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n-1)
Init == x = Sum(3)
Next == UNCHANGED x
Good == x = 6
====
"#;
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        let cfg = "INIT Init\nNEXT Next\n";
        for (source, name) in [(partial_update, "Store"), (state_read, "Load")] {
            let m = migrate_str(source, Some(cfg), &opts).unwrap();
            assert!(
                m.typecheck_errors
                    .iter()
                    .any(|error| error.contains("cannot inline recursive") && error.contains(name)),
                "{:?}\n{}",
                m.typecheck_errors,
                m.code
            );
            assert!(m.code.contains("_unresolved_tla_expression"));
        }
        let m = migrate_str(pure, Some(&format!("{cfg}INVARIANT Good\n")), &opts).unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        assert_eq!(check_migrated("pure.spock", &m.code).outcome, Outcome::Ok);
    }
}

#[test]
fn fairness_of_one_conjunct_does_not_freeze_other_fields() {
    let src = r"---- MODULE Projected ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Advance == x' = 1 - x
Wait == x' = x
Next == (Advance \/ Wait) /\ y' = 1 - y
Spec == Init /\ [][Next]_<<x,y>> /\ FAIR
Progress == <>(x = 1)
Impossible == <>(y = 2)
====";
    for optimize in [true, false] {
        for fair in ["WF_x(Advance)", "SF_x(Advance)", "WF_x(Wait)"] {
            for property in ["Progress", "Impossible"] {
                let opts = MigrateOptions { optimize, ..Default::default() };
                let cfg = format!("SPECIFICATION Spec\nPROPERTY {property}");
                let result = migrate_str(&src.replace("FAIR", fair), Some(&cfg), &opts).unwrap();
                assert!(
                    result.typecheck_errors.is_empty(),
                    "{:?}\n{}",
                    result.typecheck_errors,
                    result.code
                );
                let r = check_migrated("projected.spock", &result.code);
                assert!(r.unchecked.is_empty(), "{:?}\n{}", r.outcome, result.code);
                assert_eq!(r.distinct, 4);
                if property == "Progress" && fair.contains("Advance") {
                    assert_eq!(r.outcome, Outcome::Ok, "{fair}\n{}", result.code);
                } else {
                    assert!(
                        matches!(r.outcome, Outcome::TemporalViolated { .. }),
                        "{fair} {property} {:?}\n{}",
                        r.outcome,
                        result.code
                    );
                }
            }
        }
    }
}

#[test]
fn integer_filters_test_the_candidate_without_enumerating_the_codomain() {
    let source = r"---- MODULE Capacities ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Cap == [i \in {1, 2} |-> i + x]
Inv == PRED
====";
    for (predicate, expected) in [
        (r"Cap \in [{1, 2} -> {n \in Nat : n > 0}]", "ok"),
        (r"Cap \in [{1, 2} -> {n \in Nat : n < 3}]", "violation"),
        (r"x - 1 \in {i \in Int : i <= 0}", "ok"),
        (r"-1 \notin {n \in Nat : 1 \div (x - x) = 0}", "ok"),
        (r"x \in {n \in Nat : 1 \div (1 - n) = 1}", "error"),
        (r"(1 \div (1 - x)) \in {n \in Int : TRUE}", "error"),
    ] {
        for optimize in [false, true] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let m = migrate_str(
                &source.replace("PRED", predicate),
                Some("INIT Init NEXT Next INVARIANT Inv"),
                &opts,
            )
            .unwrap();
            assert!(
                m.typecheck_errors.is_empty(),
                "{predicate}: {:?}\n{}",
                m.typecheck_errors,
                m.code
            );
            let result = check_migrated("filter.spock", &m.code);
            match result.outcome {
                Outcome::Ok if expected == "ok" => assert_eq!(result.distinct, 2),
                Outcome::Error { trace, .. } if expected == "error" => assert_eq!(trace.len(), 2),
                Outcome::InvariantViolated { trace, .. } if expected == "violation" => {
                    assert_eq!(trace.len(), 2)
                }
                other => panic!("{predicate}: {other:?}\n{}", m.code),
            }
        }
    }
}

#[test]
fn undirected_paths_use_only_edges_between_two_nodes() {
    for (nodes, edges, ok, loop_free, connected) in [
        ("1..2", "{{1}, {1,2}}", true, false, true),
        ("1..3", "{{1,2}, {2,3}}", true, true, true),
        ("1..3", "{{1,2}}", true, true, false),
        ("1..3", "{{1,2,3}}", false, false, false),
        ("1..1", "{{1}}", true, false, true),
        ("1..0", "{{1}}", false, false, false),
    ] {
        let src = format!(
            r"---- MODULE Reach ----
EXTENDS Integers, UndirectedGraphs
VARIABLE n
Init == n = 0
Next == n' = 1 - n
G == [node |-> {nodes}, edge |-> {edges}]
Inv == n = 0 \/ (/\ IsUndirectedGraph(G) = {ok}
                  /\ IsLoopFreeUndirectedGraph(G) = {loop_free}
                  /\ IsStronglyConnected(G) = {connected})
====",
            ok = if ok { "TRUE" } else { "FALSE" },
            loop_free = if loop_free { "TRUE" } else { "FALSE" },
            connected = if connected { "TRUE" } else { "FALSE" }
        );
        let m = migrate_str(&src, Some("INIT Init NEXT Next INVARIANT Inv"), &Default::default())
            .unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        let report = check_migrated("reach.spock", &m.code);
        assert_eq!(report.outcome, Outcome::Ok, "{}", m.code);
    }
}

#[test]
fn function_override_keeps_the_first_binding_for_each_key() {
    // sTLA+ values.txt/value-434. Checking the graph alone cannot detect a
    // changed value in PrintT, so force the lookup into an invariant.
    let tla = r"
---- MODULE OverrideProbe ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == PRED
====
";
    for optimize in [true, false] {
        let options = MigrateOptions { optimize, ..Default::default() };
        let run = |pred: &str| {
            let input = tla.replace("PRED", pred);
            let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
            let migrated = migrate_str(&input, Some(cfg), &options).unwrap();
            assert!(
                migrated.typecheck_errors.is_empty(),
                "{pred}: {:?}\n{}",
                migrated.typecheck_errors,
                migrated.code
            );
            check_migrated("override_probe.spock", &migrated.code).outcome
        };
        for rhs in ["(1 :> 3)", r"[i \in 1..2 |-> 3]"] {
            let key = format!("((1 :> 2) @@ {rhs})[1]");
            assert_eq!(run(&format!("{key} = 2")), Outcome::Ok);
            assert!(
                matches!(run(&format!("{key} = 3")), Outcome::InvariantViolated { trace, .. } if trace.len() == 1)
            );
        }
        for pred in [
            r"((1 :> 2) @@ [i \in 1..2 |-> 3])[2] = 3",
            "((1 :> 2) @@ (2 :> 3) @@ (1 :> 4))[1] = 2",
            "((x :> 2) @@ (1 :> 3))[1] = IF x = 1 THEN 2 ELSE 3",
            r"\A k \in 1..2 : ((k :> k) @@ (k :> 0))[k] = k",
        ] {
            assert_eq!(run(pred), Outcome::Ok, "{pred}");
        }
        // Constructing the shadowed entry must still demand its value.
        assert!(matches!(run(r"((1 :> 2) @@ (1 :> (1 \div x)))[1] = 2"), Outcome::Error { .. }));
    }
}

#[test]
fn configured_function_override_resolves_equal_computed_keys() {
    let tla = r"
---- MODULE ConfiguredOverride ----
EXTENDS Integers, TLC
VARIABLE x
CONSTANT F
Default == (1 :> 2) @@ ((2 - 1) :> 3) @@ (2 :> 4)
Init == x = 0
Next == x' = 1 - x
Inv == F[1] = 2 /\ F[2] = 4
Wrong == F[1] = 3
====
";
    for optimize in [false, true] {
        let options = MigrateOptions { optimize, ..Default::default() };
        let check = |name: &str| {
            let cfg = format!("INIT Init\nNEXT Next\nCONSTANT F <- Default\nINVARIANT {name}\n");
            let migrated = migrate_str(tla, Some(&cfg), &options).unwrap();
            assert!(migrated.typecheck_errors.is_empty(), "{}", migrated.code);
            check_migrated("configured_override.spock", &migrated.code).outcome
        };
        assert_eq!(check("Inv"), Outcome::Ok);
        assert!(
            matches!(check("Wrong"), Outcome::InvariantViolated { trace, .. } if trace.len() == 1)
        );
    }
}

#[test]
fn configured_map_preserves_literals_only_for_distinct_atoms() {
    let tla = r"
---- MODULE Assigned ----
EXTENDS Integers, TLC
VARIABLE x
CONSTANTS CLIENT, F, c1, c2
Clients == {c1, c2}
Assignment == c1 :> 1 @@ c2 :> 2
Init == x \in CLIENT
Next == UNCHANGED x
Inv == F[x] = IF x = c1 THEN 1 ELSE 2
====
";
    let cfg = "CONSTANTS c1 = c1 c2 = c2 CLIENT <- Clients F <- Assignment\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    for repeat in [false, true] {
        let src = if repeat { tla.replace("c2 :> 2", "c1 :> 3 @@ c2 :> 2") } else { tla.into() };
        let result = migrate_str(&src, Some(cfg), &MigrateOptions::default()).unwrap();
        assert!(result.typecheck_errors.is_empty(), "{}", result.code);
        assert_eq!(
            result.code.contains("const F = {c1 -> 1, c2 -> 2};"),
            !repeat,
            "{}",
            result.code
        );
        let report = check_migrated("assigned.spock", &result.code);
        assert_eq!(report.outcome, Outcome::Ok);
        assert_eq!(report.distinct, 2);
    }
}

#[derive(Clone, Copy, Debug)]
enum Tlc {
    Ok(u64),
    Invariant,
    Liveness,
}

/// Migrates with and without optimizations, and checks that each model ends as Java TLC ends on
/// the source.
fn assert_ends_as_tlc(name: &str, tla: &str, cfg: &str, tlc: Tlc) -> String {
    let mut code = String::new();
    for optimize in [false, true] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        let result = migrate_str(tla, Some(cfg), &opts).unwrap();
        assert!(
            result.typecheck_errors.is_empty(),
            "{name}, optimize={optimize}: {:?}\n{}",
            result.typecheck_errors,
            result.code
        );
        let program = spock_types::load("migrated.spock", &result.code, None).unwrap();
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty(), "{name}: {:?}", report.unchecked);
        let agrees = match tlc {
            Tlc::Ok(distinct) => report.outcome == Outcome::Ok && report.distinct == distinct,
            Tlc::Invariant => matches!(report.outcome, Outcome::InvariantViolated { .. }),
            Tlc::Liveness => matches!(report.outcome, Outcome::TemporalViolated { .. }),
        };
        assert!(
            agrees,
            "{name}, optimize={optimize}: TLC gives {tlc:?}, got {:?} ({} states)\n{}",
            report.outcome, report.distinct, result.code
        );
        code = result.code;
    }
    code
}

#[test]
fn a_record_set_with_several_tags_keeps_its_members_in_a_union() {
    // Each of these makes the message type hold more than `Msg`, so `Msg` is written as a set,
    // and only a set with a single tag can be written as one variant's set.
    let model = r#"
---- MODULE T ----
EXTENDS Integers, FiniteSets
Workers == {"w1", "w2"}
Kinds == {"lock", "steal"}
Msg == {msg}
VARIABLES owner, held
vars == <<owner, held>>
TypeOK == owner \in {owners} /\ held \in 0..2
Init == owner = {init} /\ held = 0
Handle(m) == \/ m.type = "lock" /\ held < 2 /\ owner' = m.o /\ held' = held + 1
             \/ m.type = "tick" /\ UNCHANGED vars
Next == \E m \in Msg : Handle(m)
Inv == {inv}
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let sets = [
        r#"[type : {"lock", "steal"}, o : Workers] \cup [type : {"tick"}, n : {ns}]"#,
        r#"[type : Kinds, o : Workers] \cup [type : {"tick"}, n : {ns}]"#,
        r#"[type : {"tick"}, n : {ns}] \cup [type : {"lock", "steal"}, o : Workers]"#,
    ];
    let sentinel = (r#"{"none"} \cup Workers"#, r#""none""#, "{0, 1}");
    let gap = (r#"Workers \cup {"w1"}"#, r#""w1""#, "{0, 2}");
    for (at, msg) in sets.iter().enumerate() {
        for (wider, (owners, init, ns)) in [("sentinel", sentinel), ("gap", gap)] {
            let tla = model
                .replace("{msg}", &msg.replace("{ns}", ns))
                .replace("{owners}", owners)
                .replace("{init}", init);
            let check = |part: &str, inv: &str, tlc: Tlc| {
                let name = format!("set {at}, {wider}, {part}");
                assert_ends_as_tlc(&name, &tla.replace("{inv}", inv), cfg, tlc);
            };
            check("mutex", "held < 2", Tlc::Invariant);
            check("graph", "TRUE", Tlc::Ok(5));
            check("size", "Cardinality(Msg) = 6", Tlc::Ok(5));
        }
    }
    // Written inline, the set's elements are a struct, which holds every tag at once.
    let inline = r#"
---- MODULE T ----
Msg == [type : {"a", "c"}, o : {"w1"}] \cup [type : {"b"}, n : {0, 1}]
VARIABLES msgs
Init == msgs = {}
Next == \E m \in [type : {"a", "c"}, o : {"w1"}] : msgs' = msgs \cup {m}
Inv == TRUE
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    assert_ends_as_tlc("inline", inline, cfg, Tlc::Ok(4));
}

const LIVE_CFG: &str = "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n";

fn instanced_model(a: &str, sub: &str, with: &str, next: &str, live: &str) -> String {
    format!(
        "---- MODULE T ----\nEXTENDS Integers\n\
         ---- MODULE Low ----\nEXTENDS Integers\nVARIABLES c, d\nA == {a}\n\
         Fair == WF_{sub}(A)\n====\n\
         VARIABLE x\nL == INSTANCE Low WITH {with}\nInit == x = 0\nNext == {next}\n\
         Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\nLive == {live}\n====\n"
    )
}

#[test]
fn an_instance_takes_its_variables_for_independent_in_its_own_fairness() {
    let flip = r"d' = 1 - d /\ UNCHANGED c";
    let check = |sub: &str, next: &str, live: &str, tlc: Tlc| {
        let tla = instanced_model(flip, sub, "c <- x + 0, d <- x", next, live);
        assert_ends_as_tlc(&format!("WF_{sub}, {next}: {live}"), &tla, LIVE_CFG, tlc);
    };
    // `A` flips `d` and keeps `c`, which no step of `T` can do to `x` and `x + 0`: it is enabled
    // all the same, and no step is one.
    check("<<c, d>>", "x' = 1 - x", "L!Fair", Tlc::Liveness);
    // No step of `A` changes `c`, so `WF_c(A)` says nothing, though `x` does change.
    check("c", "x' = x", "L!Fair", Tlc::Ok(1));
    check("c", "x' = x", "~L!Fair", Tlc::Liveness);
    // The same holds for coincident plain-variable substitutions, with
    // either weak or strong fairness. A step in the outer model can never
    // both flip x and keep x unchanged.
    for mapping in ["c <- x, d <- x", "c <- x + 0, d <- x"] {
        let one = instanced_model(flip, "<<c, d>>", mapping, "UNCHANGED x", "L!Fair");
        for clause in ["WF_", "SF_"] {
            let model = one.replace("Fair == WF_", &format!("Fair == {clause}"));
            assert_ends_as_tlc(mapping, &model, LIVE_CFG, Tlc::Liveness);
        }
    }
    // If both variables flip, an actual step can satisfy the obligation.
    let both = instanced_model(
        r"d' = 1 - d /\ c' = 1 - c",
        "<<c, d>>",
        "c <- x, d <- x",
        "x' = 1 - x",
        "L!Fair",
    );
    assert_ends_as_tlc("both flip", &both, LIVE_CFG, Tlc::Ok(2));
}

#[test]
fn record_built_in_place_is_tested_field_by_field() {
    let model = r#"
---- MODULE T ----
EXTENDS Integers
Workers == {"w1", "w2"}
Mk(w) == [type |-> "a", o |-> w]
Locks == [type : {"a"}, o : Workers]
Msg == Locks \cup [type : {"b"}, n : {0, 1}]
VARIABLE owner
Init == owner = {init}
Next == owner' = owner
Inv == {inv}
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let values = [
        r#"[type |-> "a", o |-> owner]"#,
        r#"[[type |-> "a", o |-> "w1"] EXCEPT !.o = owner]"#,
        r#"Mk(owner)"#,
        r#"(IF owner = "zz" THEN [type |-> "b", n |-> 0] ELSE [type |-> "a", o |-> owner])"#,
        r#"(CASE owner = "zz" -> [type |-> "b", n |-> 0] [] OTHER -> Mk(owner))"#,
        r#"(LET m == Mk(owner) IN m)"#,
        // A definition may use the ones before it.
        r#"(LET a == owner b == Mk(a) IN b)"#,
    ];
    let sets = ["Msg", "Locks", r#"UNION {Locks, [type : {"b"}, n : {0, 1}]}"#];
    for value in values {
        for set in sets {
            for (init, member) in [(r#""w1""#, true), (r#""none""#, false)] {
                for (op, holds) in [(r"\in", member), (r"\notin", !member)] {
                    let inv = format!("{value} {op} {set}");
                    let tla = model.replace("{init}", init).replace("{inv}", &inv);
                    let tlc = if holds { Tlc::Ok(1) } else { Tlc::Invariant };
                    assert_ends_as_tlc(&format!("{inv} with {init}"), &tla, cfg, tlc);
                }
            }
        }
    }
    // Field names must be the set's, and a set-valued field is a subset.
    for (inv, holds) in [
        (r#"[o |-> owner, n |-> 0] \in Locks"#, false),
        (r#"[held |-> {owner}] \in [held : SUBSET Workers]"#, false),
        (r#"[by |-> [o |-> owner]] \in [by : [o : Workers]]"#, false),
        (r#"[o |-> owner] \in {m \in [o : {"none", "w1"}] : m.o \in Workers}"#, false),
    ] {
        let tla = model.replace("{init}", r#""none""#).replace("{inv}", inv);
        let tlc = if holds { Tlc::Ok(1) } else { Tlc::Invariant };
        assert_ends_as_tlc(inv, &tla, cfg, tlc);
    }
}

#[test]
fn record_domains_keep_multi_tag_arms_with_exact_nested_fields() {
    let model = r#"---- MODULE BoundDomain ----
EXTENDS Integers
CONSTANT Pool
VARIABLE owner
Init == owner = "w1"
Next == owner' = "w2"
Inner == [o : Pool]
AliasInner == Inner
Arm == [type : {"a", "c"}, x : AliasInner]
Msg == Arm \cup [type : {"b"}, n : {0, 1}]
Inv == LET M == Msg IN [type |-> "c", x |-> [o |-> owner]] \in M
===="#;
    let cfg = "CONSTANT Pool = {\"w1\", \"w2\"}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    assert_ends_as_tlc("nested field", model, cfg, Tlc::Ok(2));
    let bad = model.replace(r#"owner' = "w2""#, r#"owner' = "none""#);
    assert_ends_as_tlc("nested field outside Pool", &bad, cfg, Tlc::Invariant);
}
const PEERS: &str = r#"
---- MODULE T ----
EXTENDS Integers
CONSTANTS N, n1, n2
VARIABLES d, t
vars == <<d, t>>
Init == d = [p \in N \X N |-> FALSE] /\ t = 0
Do(s, k) == s # k /\ ~d[<<s,k>>] /\ d' = [d EXCEPT ![<<s,k>>] = TRUE] /\ UNCHANGED t
Peers(s) == N \ {s}
Tick == t' = 1 - t /\ UNCHANGED d
Next == (\E s, k \in N : Do(s, k)) \/ Tick
Spec == Init /\ [][Next]_vars /\ {fair}
Every == <>(\A s \in N : \A k \in Peers(s) : d[<<s,k>>])
One == <>(d[<<n1,n2>>])
====
"#;

fn assert_peers_end_as_tlc(fair: &str, property: &str, tlc: Tlc) {
    let tla = PEERS.replace("{fair}", fair);
    let cfg = format!(
        "CONSTANTS N = {{n1, n2}} n1 = n1 n2 = n2\nSPECIFICATION Spec\nPROPERTY {property}\n"
    );
    assert_ends_as_tlc(&format!("{fair} / {property}"), &tla, &cfg, tlc);
}

#[test]
fn a_nested_quantified_fairness_keeps_its_subscript() {
    let nested = |fair: &str| format!(r"\A s \in N : \A k \in Peers(s) : {fair}(Do(s, k))");
    // `Do` leaves `t` alone, so fairness over `t` asks for nothing and `Tick` can run forever.
    assert_peers_end_as_tlc(&nested("WF_t"), "One", Tlc::Liveness);
    assert_peers_end_as_tlc(&nested("SF_t"), "One", Tlc::Liveness);
    assert_peers_end_as_tlc(&nested("WF_vars"), "One", Tlc::Ok(8));
}

#[test]
fn a_fairness_can_name_what_nothing_else_does() {
    let domain = r"\A s \in {n1} : \A k \in Peers(s) : WF_vars(Do(s, k))";
    for (fair, one) in [(domain, Tlc::Ok(8)), ("WF_vars(Do(n1, n2))", Tlc::Ok(8))] {
        assert_peers_end_as_tlc(fair, "One", one);
        assert_peers_end_as_tlc(fair, "Every", Tlc::Liveness);
    }
    let empty = r"\A s \in {} : WF_vars(Do(s, s))";
    assert_peers_end_as_tlc(empty, "One", Tlc::Liveness);
}

#[test]
fn fairness_subscript_alias_to_vars_does_not_emit_dead_vars_helper() {
    // Regression for PR #148 review finding 1: an alias `al == vars` used as a
    // full-state fairness subscript must not mark `al` (and thus a nonexistent
    // `State::vars` method) reachable.
    let tla = r#"
---- MODULE AliasSubscript ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
al == vars
Init == x = 0 /\ y = 0
A == x < 2 /\ x' = x + 1 /\ UNCHANGED y
B == y' = 1 - y /\ UNCHANGED x
Next == A \/ B
Spec == Init /\ [][Next]_vars /\ WF_al(A)
Live == <>(x = 2)
====
"#;
    let cfg = "CHECK_DEADLOCK FALSE\nSPECIFICATION Spec\nPROPERTY Live\n";
    for optimize in [false, true] {
        let options = MigrateOptions { optimize, ..Default::default() };
        let m = migrate_str(tla, Some(cfg), &options).unwrap();
        assert!(
            m.typecheck_errors.is_empty(),
            "optimize={optimize}: {:?}\n{}",
            m.typecheck_errors,
            m.code
        );
        assert!(!m.code.contains("changes:"), "full-state alias needs no projection:\n{}", m.code);
        let report = check_migrated("alias_subscript.spock", &m.code);
        assert_eq!(report.outcome, Outcome::Ok, "optimize={optimize}");
        assert_eq!(report.distinct, 6, "optimize={optimize}");
    }
}

#[test]
fn a_fairness_subscript_keeps_fairness_to_the_steps_that_change_it() {
    let model = r#"
---- MODULE T ----
EXTENDS Integers
VARIABLES x, y
sub == <<y>>
vars == <<x, y>>
nest == <<x, sub>>
Positive == y > 0
Init == x = 0 /\ y = 0
A == {action}
Next == A \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ {fair}
Live == {live}
====
"#;
    let cfg = "SPECIFICATION Spec\nPROPERTY Live\n";
    // `A` only ever changes `y` from the states it can reach, as an `IF` or as plain conjuncts.
    let actions = [
        "IF x = 0 THEN y' = (y + 1) % 3 /\\ UNCHANGED x ELSE x' = 0 /\\ UNCHANGED y",
        "y' = (y + 1) % 3 /\\ UNCHANGED x",
    ];
    for action in actions {
        let tla = model.replace("{action}", action).replace("{live}", "<>(y = 1)");
        // No step of `A` changes `x`, so fairness on `x` asks nothing.
        for fair in ["WF_x(A)", "SF_x(A)", "WF_<<x>>(A)"] {
            assert_ends_as_tlc(fair, &tla.replace("{fair}", fair), cfg, Tlc::Liveness);
        }
        for fair in ["WF_y(A)", "SF_y(A)", "WF_sub(A)", "WF_Positive(A)"] {
            assert_ends_as_tlc(fair, &tla.replace("{fair}", fair), cfg, Tlc::Ok(3));
        }
        // These hold every variable, so any change counts.
        for fair in ["WF_vars(A)", "SF_vars(A)", "WF_<<x, y>>(A)", "WF_nest(A)"] {
            let code = assert_ends_as_tlc(fair, &tla.replace("{fair}", fair), cfg, Tlc::Ok(3));
            assert!(!code.contains("changes:"), "{fair}:\n{code}");
        }
    }
    // `y > 0` changes on the first step of `y` and not on the second.
    let tla = model
        .replace("{action}", actions[1])
        .replace("{fair}", "WF_Positive(A)")
        .replace("{live}", "<>(y = 2)");
    assert_ends_as_tlc("WF_Positive twice", &tla, cfg, Tlc::Liveness);
}

#[test]
fn unchanged_aliases_and_computed_views_constrain_an_assigned_successor() {
    for view in [
        "<<vars, z>>",
        r"v /\ UNCHANGED <<y, z>>",
        r"all_v /\ UNCHANGED z",
        r"(x + 0) /\ UNCHANGED <<y, z>>",
        "<<x + 0, y, z>>",
    ] {
        let tla = format!(
            r"---- MODULE Fixed ----
EXTENDS Integers
VARIABLES x, y, z
vars == <<x, y>>
v == x
all_v == vars
Init == x = 0 /\ y = 1 /\ z = 2
Next == x' = 1 /\ UNCHANGED {view}
===="
        );
        let cfg = "INIT Init\nNEXT Next\n";
        for optimize in [false, true] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let m = migrate_str(&tla, Some(cfg), &opts).unwrap();
            assert!(m.typecheck_errors.is_empty(), "{view}: {:?}\n{}", m.typecheck_errors, m.code);
            let report = check_migrated("unchanged.spock", &m.code);
            assert!(report.unchecked.is_empty());
            assert!(matches!(report.outcome, Outcome::Deadlock { trace } if trace.len() == 1));
            assert_eq!((report.distinct, report.generated), (1, 1));
        }
        assert_ends_as_tlc(view, &tla.replace("x' = 1", "x' = 0"), cfg, Tlc::Ok(1));
    }
}

#[test]
fn quantified_fairness_uses_the_same_index_for_enabled_and_taken_steps() {
    let model = r"---- MODULE Marked ----
EXTENDS Integers
CONSTANT Ids
VARIABLES x, done
vars == <<x, done>>
Init == x = 0 /\ done = [i \in Ids |-> FALSE]
Mark(i) == done' = [done EXCEPT ![i] = TRUE] /\ UNCHANGED x
Next == (\E i \in Ids : Mark(i)) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ FAIR
Live == \A i \in Ids : <>done[i]
====";
    let cfg = "CONSTANT Ids = {1, 2}\nSPECIFICATION Spec\nPROPERTY Live\n";
    for kw in ["WF", "SF"] {
        for (view, expected) in [
            ("<<done[i]>>", Tlc::Ok(4)),
            ("<<done[i], x>>", Tlc::Ok(4)),
            ("<<done[3-i]>>", Tlc::Liveness),
        ] {
            let fair = format!(r"\A i \in Ids : {kw}_{view}(Mark(i))");
            assert_ends_as_tlc(&fair, &model.replace("FAIR", &fair), cfg, expected);
        }
    }
}

#[test]
fn fairness_subscripts_in_properties_can_capture_outer_quantifiers() {
    let tla = r"---- MODULE Indexed ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == y' = (y + 1) % 3 /\ UNCHANGED x
Next == A \/ (x' = 1 - x /\ UNCHANGED y)
Spec == Init /\ [][Next]_vars
Live == \A i \in {1, 2} : (WF_(<<x, i>>)(A) => <>(y = i))
====";
    let cfg = "SPECIFICATION Spec\nPROPERTY Live\n";
    // A keeps x and i. It cannot force a change to either.
    assert_ends_as_tlc("WF_x", tla, cfg, Tlc::Liveness);
    let progress = tla.replace("<<x, i>>", "<<y, i>>");
    assert_ends_as_tlc("WF_y", &progress, cfg, Tlc::Ok(6));
}

#[test]
fn computed_fairness_compares_the_projection_after_a_witness_exists() {
    let model = r"---- MODULE Partial ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == ACTION
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_vars
Live == FAIR => <>(x = 1)
====";
    let cfg = "SPECIFICATION Spec\nPROPERTY Live\n";
    for kw in ["WF", "SF"] {
        for assumption in [false, true] {
            let source = if assumption {
                model.replace(
                    "Live == FAIR =>",
                    r"  /\ FAIR
Live ==",
                )
            } else {
                model.to_string()
            };
            let check = |action: &str, view: &str| {
                source.replace("ACTION", action).replace("FAIR", &format!("{kw}_({view})(A)"))
            };
            let flip = "x' = 1 - x";
            assert_ends_as_tlc(kw, &check(flip, "x % 1"), cfg, Tlc::Liveness);
            assert_ends_as_tlc(kw, &check(flip, "x + 1"), cfg, Tlc::Ok(2));
            assert_ends_as_tlc(kw, &check(r"x' \in {}", "x + y"), cfg, Tlc::Liveness);
            // A supplies no y'. Never report a checked success by looking
            // only at the change to x, or by copying y from the source.
            for optimize in [false, true] {
                let opts = MigrateOptions { optimize, ..Default::default() };
                let m = migrate_str(&check(flip, "x + y"), Some(cfg), &opts).unwrap();
                assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
                let r = check_migrated("partial.spock", &m.code);
                assert!(matches!(r.outcome, Outcome::Error { .. }), "{:?}\n{}", r.outcome, m.code);
            }
        }
    }
}

#[test]
fn a_parameter_named_as_a_variable_gives_it_no_next_value() {
    let model = r"---- MODULE T ----
EXTENDS Integers
---- MODULE Lib ----
EXTENDS Integers
Flip(y) == y' = 1 - y
====
INSTANCE Lib
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == ACTION
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Live == FAIR
====";
    // TLC requires y' to be assigned when it reaches the projection.
    // On this graph y is always zero, so {0,1} supplies both possible
    // equality outcomes for a free y' and covers every actual edge.
    for kw in ["WF", "SF"] {
        for (action, expected) in [
            (r"Flip(x) /\ x' = 1 - x", Tlc::Liveness),
            ("x' = x", Tlc::Liveness),
            (r"x' = x /\ x' = 1 - x", Tlc::Ok(2)),
            (r"x' \in {}", Tlc::Ok(2)),
        ] {
            let tla = model.replace("FAIR", &format!("{kw}_y(A)"));
            for suffix in ["", r" /\ y' \in {0,1}"] {
                let src = tla.replace("ACTION", &format!("{action}{suffix}"));
                assert_ends_as_tlc(&src, &src, LIVE_CFG, expected);
            }
            let fixed = tla.replace("ACTION", &format!(r"{action} /\ y' = y"));
            assert_ends_as_tlc(&fixed, &fixed, LIVE_CFG, Tlc::Ok(2));
        }
    }
}

#[test]
fn fairness_checks_composite_primes_on_the_same_successor() {
    let model = r"---- MODULE T ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A == ACTION
Next == y' = 1 - y /\ x' = x
Spec == Init /\ [][Next]_<<x, y>>
Live == WF_x(A) => <>(x = 1)
====";
    // Each expression rules out the flip of x, even if y' is free.
    for projection in ["UNCHANGED (x + 0)", "(x % 2)' = x % 2", "{x}' = {x}"] {
        for frame in ["", r" /\ y' = y"] {
            let action = format!(r"x' = 1 - x /\ {projection}{frame}");
            let tla = model.replace("ACTION", &action);
            assert_ends_as_tlc(&action, &tla, LIVE_CFG, Tlc::Liveness);
        }
    }
    // In an outer fairness clause the two primed expressions also
    // refer to the same x'. No successor can both flip and keep it.
    let outer = instanced_model(
        r"d' = 1 - d /\ UNCHANGED c",
        "d",
        "c <- x + 0, d <- x",
        "x' = 1 - x",
        "WF_x(L!A)",
    );
    assert_ends_as_tlc("outer WF_x", &outer, LIVE_CFG, Tlc::Ok(2));
}

#[test]
fn a_coupled_fairness_guard_reads_the_other_prime_only_after_a_choice() {
    let model = r"---- MODULE T ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' \in CHOICES /\ x' > y'
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_<<x, y>>
Live == WF_x(A) => <>(x = 1)
====";
    for kw in ["WF_", "SF_"] {
        let source = model.replace("WF_", kw);
        assert_ends_as_tlc(kw, &source.replace("CHOICES", "{}"), LIVE_CFG, Tlc::Liveness);
        for optimize in [false, true] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let m =
                migrate_str(&source.replace("CHOICES", "{0, 1}"), Some(LIVE_CFG), &opts).unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            let p = spock_types::load("coupled.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(
                matches!(&r.outcome, Outcome::Error { message, .. } if message.contains("choose found no element")),
                "{:?}\n{}",
                r.outcome,
                m.code
            );
        }
    }
}

#[test]
fn fairness_in_a_property_keeps_a_variable_a_temporal_quantifier_binds() {
    // Both with an extra unsaid variable `y` and in a single-variable spec where every state
    // variable is said, `\EE s` fairness must go through the written-out path cleanly.
    let two_var = "---- MODULE T ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\n\
         Next == x' = 1 - x /\\ y' = y\nSpec == Init /\\ [][Next]_<<x, y>> /\\ WF_x(Next)\n\
         Live == \\EE s : /\\ s \\in 0..1\n                /\\ s = 0\n\
         \x20               /\\ [][s' = s /\\ x' = 1 - x]_<<x, s>>\n\
         \x20               /\\ WF_<<x, s>>(s' = s /\\ x' = 1 - x)\n====\n";
    let one_var = "---- MODULE T ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\n\
         Next == x' = 1 - x\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
         Live == \\EE s : /\\ s \\in 0..1\n                /\\ s = 0\n\
         \x20               /\\ [][s' = s /\\ x' = 1 - x]_<<x, s>>\n\
         \x20               /\\ WF_<<x, s>>(s' = s /\\ x' = 1 - x)\n====\n";
    for tla in [two_var, one_var] {
        for optimize in [false, true] {
            let result = migrate_str(
                tla,
                Some(LIVE_CFG),
                &MigrateOptions { optimize, ..Default::default() },
            )
            .unwrap();
            assert!(
                result.typecheck_errors.is_empty(),
                "optimize={optimize}: {:?}\n{}",
                result.typecheck_errors,
                result.code
            );
            let report = check_migrated("migrated.spock", &result.code);
            assert_eq!(report.outcome, Outcome::Ok, "optimize={optimize}:\n{}", result.code);
        }
    }
}
