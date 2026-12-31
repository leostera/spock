//! Nat is an infinite set. Testing a number is different from enumerating the set.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn model(body: &str) -> String {
    format!("---- MODULE Infinite ----\nEXTENDS Integers\nVARIABLE x\n{body}\n====\n")
}

fn refuses(body: &str, cfg: &str) {
    for optimize in [true, false] {
        let r = migrate_str(
            &model(body),
            Some(cfg),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(!r.typecheck_errors.is_empty(), "{body}, optimize={optimize}\n{}", r.code);
    }
}

fn outcome(body: &str, cfg: &str, optimize: bool) -> Outcome {
    let r =
        migrate_str(&model(body), Some(cfg), &MigrateOptions { optimize, ..Default::default() })
            .unwrap();
    assert!(r.typecheck_errors.is_empty(), "{body}: {:?}\n{}", r.typecheck_errors, r.code);
    let p = spock_types::load("nat.spock", &r.code, None).unwrap();
    let report = check(&p, &Options { workers: 1, ..Options::exact() });
    assert!(report.unchecked.is_empty());
    report.outcome
}

#[test]
fn nonenumerable_domains_cannot_return_a_verdict() {
    for inv in
        [r"\A n \in Nat : n <= 10", r"11 \notin {n : n \in Nat}", r"LET B == Nat IN 11 \notin B"]
    {
        refuses(&format!("Init == x = 0\nNext == UNCHANGED x\nInv == {inv}"), CFG);
    }
    refuses("Init == x = 0\nNext == \\E n \\in Nat : n = 11 /\\ x' = n\nInv == x = 0", CFG);
}

#[test]
fn function_domain_membership_checks_the_key_without_enumerating_or_applying() {
    for optimize in [true, false] {
        let check = |inv: &str| {
            let body = format!("Init == x = 0\nNext == UNCHANGED x\nInv == {inv}");
            outcome(&body, CFG, optimize)
        };
        assert!(matches!(
            check(r"11 \notin DOMAIN [n \in Nat |-> n]"),
            Outcome::InvariantViolated { .. }
        ));
        assert_eq!(check(r"11 \in DOMAIN [n \in Nat |-> 1 \div 0]"), Outcome::Ok);
        assert_eq!(check(r"-1 \notin DOMAIN [n \in Nat |-> n]"), Outcome::Ok);
        assert!(matches!(check(r"(1 \div x) \in DOMAIN [n \in Nat |-> n]"), Outcome::Error { .. }));
    }
}

#[test]
fn filtered_integer_membership_queries_only_its_candidate() {
    // This membership test does not enumerate Nat. Its counterexample
    // is beyond a naive small-domain fallback.
    for optimize in [true, false] {
        let inv = r"11 \notin {n \in Nat : TRUE}";
        let body = format!("Init == x = 0\nNext == UNCHANGED x\nInv == {inv}");
        assert!(matches!(outcome(&body, CFG, optimize), Outcome::InvariantViolated { .. }));
    }
}

#[test]
fn record_fields_cannot_drop_large_members() {
    for defs in [
        r#"Ballot == Nat \ {0}
Msg == [type : {"a"}, k : {0}, b : Ballot]"#,
        r#"Msg == [type : {"a"}, k : {0}, b : {n \in Nat : n > 5}]"#,
        r#"Msg == [type : {"a"}, k : {0}, b : Nat \cup {-1}]"#,
        r#"Rec(S) == [type : {"a"}, k : {0}, b : S]
Msg == Rec(Nat)"#,
        r#"Msg == LET B == Nat IN [type : {"a"}, k : {0}, b : B]"#,
    ] {
        for inv in [r"~(x \subseteq Msg)", r"x \cap Msg = {}"] {
            let body = format!(
                r#"{defs}
Init == x = {{}}
Next == x = {{}} /\ x' = {{[type |-> "a", k |-> 0, b |-> 20]}}
Inv == x # {{}} => {inv}"#
            );
            for optimize in [true, false] {
                let r = migrate_str(
                    &model(&body),
                    Some(CFG),
                    &MigrateOptions { optimize, ..Default::default() },
                )
                .unwrap();
                if r.typecheck_errors.is_empty() {
                    assert!(
                        matches!(outcome(&body, CFG, optimize), Outcome::InvariantViolated { .. }),
                        "{body}, optimize={optimize}"
                    );
                }
            }
        }
    }
}

#[test]
fn nat_membership_checks_the_actual_integer() {
    for optimize in [true, false] {
        for (n, pass) in [(11, true), (-1, false), (0, false), (1, false)] {
            let b = format!("Init == x = {n}\nNext == UNCHANGED x\nInv == x \\in Nat \\ {{0,1}}");
            let result = outcome(&b, CFG, optimize);
            assert!(
                matches!(result, Outcome::Ok) && pass
                    || matches!(result, Outcome::InvariantViolated { .. }) && !pass,
                "{n}: {result:?}"
            );
        }
        let b = "MCNat == 0..3\nInit == x = 4\nNext == UNCHANGED x\nInv == x \\in Nat";
        assert!(matches!(
            outcome(b, &format!("{CFG}CONSTANT Nat <- MCNat\n"), optimize),
            Outcome::InvariantViolated { .. }
        ));
    }
}

#[test]
fn configured_expression_keeps_its_actual_value() {
    for optimize in [true, false] {
        let r = outcome(
            "CONSTANT C\nMCVal == IF TRUE THEN 12 ELSE 0\nInit == x = C\nNext == UNCHANGED x\nInv == x = 0",
            &format!("{CFG}CONSTANT C <- MCVal\n"),
            optimize,
        );
        assert!(matches!(r, Outcome::InvariantViolated { .. }));
    }
}

#[test]
fn unsupported_prime_is_not_false() {
    refuses(
        "CONSTANT C\nInit == x = FALSE\nNext == x' = C'\nInv == ~x",
        &format!("{CFG}CONSTANT C = TRUE\n"),
    );
}

#[test]
fn unsupported_choose_has_no_fabricated_domain() {
    refuses("Init == x = 1\nNext == UNCHANGED x\nInv == x = (CHOOSE y : y = 1)", CFG);
}

#[test]
fn negative_membership_and_configured_domains() {
    for optimize in [true, false] {
        for (n, ok) in [(-1, true), (11, false)] {
            let b = format!("Init == x = {n}\nNext == UNCHANGED x\nInv == x \\notin Nat");
            let r = outcome(&b, CFG, optimize);
            assert!(
                matches!(r, Outcome::Ok) && ok
                    || matches!(r, Outcome::InvariantViolated { .. }) && !ok,
                "{n}: {r:?}"
            );
        }
        let b = r"MCNat == 0..3
Init == x = 11
Next == UNCHANGED x
Inv == x \notin Nat /\ (\A n \in Nat : n <= 3)";
        assert_eq!(outcome(b, &format!("{CFG}CONSTANT Nat <- MCNat\n"), optimize), Outcome::Ok);
        let b = r"ASSUME 11 \in Nat \ {0,1}
Init == x = 11
Next == UNCHANGED x
Inv == x \in Nat /\ x \notin Nat \ {11}";
        assert_eq!(outcome(b, CFG, optimize), Outcome::Ok);
    }
}

#[test]
fn finite_nat_membership_uses_the_configured_domain_including_holes() {
    for (definition, setting) in [
        ("", "Nat = {0, 1, 2, 12}"),
        ("Small == {0, 1, 2, 12}", "Nat <- Small"),
        ("Small == 0..3", "Nat <- Small"),
    ] {
        let cfg = format!("{CFG}CONSTANT {setting}\n");
        for optimize in [true, false] {
            for inv in [
                r"x \in Nat",
                r"{x} \subseteq Nat",
                r"{x} \in SUBSET Nat",
                r"[n |-> x] \in [n : Nat]",
                r"x \in {n \in Nat : TRUE}",
                r"x \in Nat \ {0}",
            ] {
                let body =
                    format!("{definition}\nInit == x = 11\nNext == UNCHANGED x\nInv == {inv}");
                assert!(
                    matches!(outcome(&body, &cfg, optimize), Outcome::InvariantViolated { .. }),
                    "{body}, optimize={optimize}"
                );
                let good = body.replace("x = 11", "x = 2");
                assert_eq!(outcome(&good, &cfg, optimize), Outcome::Ok, "{good}");
            }
        }
    }
}

#[test]
fn finite_filters_are_evaluated_even_for_candidates_outside_the_domain() {
    let body = r"Init == x = 11
Next == UNCHANGED x
Inv == x \notin {n \in Nat : 1 \div (x - 11) = 0}";
    for optimize in [true, false] {
        let cfg = format!("{CFG}CONSTANT Nat = {{0,1,2,12}}\n");
        assert!(matches!(outcome(body, &cfg, optimize), Outcome::Error { .. }));
        let negative = body.replace("x = 11", "x = -1").replace("(x - 11)", "(x + 1)");
        assert_eq!(outcome(&negative, CFG, optimize), Outcome::Ok);
    }
}

#[test]
fn configured_integer_carrier_controls_enumeration_and_membership() {
    let cfg = format!("{CFG}CONSTANT Int <- Finite\n");
    let module = r"Finite == DOMAIN_PLACEHOLDER
Init == x \in [1..2 -> Int]
Next == UNCHANGED x
Inv == x[1] \in Int /\ 5 \notin Int";
    for optimize in [true, false] {
        for (carrier, count) in [("-1..1", 9), ("{-1,3}", 4)] {
            let src = module.replace("DOMAIN_PLACEHOLDER", carrier);
            let r = migrate_str(
                &model(&src),
                Some(&cfg),
                &MigrateOptions { optimize, ..Default::default() },
            )
            .unwrap();
            assert!(r.typecheck_errors.is_empty(), "{:?}\n{}", r.typecheck_errors, r.code);
            let p = spock_types::load("bounded.spock", &r.code, None).unwrap();
            let report = check(&p, &Options::exact());
            assert_eq!(report.outcome, Outcome::Ok, "{}", r.code);
            assert_eq!(report.distinct, count);
            assert!(matches!(
                outcome(&src.replace(r"5 \notin Int", r"5 \in Int"), &cfg, optimize),
                Outcome::InvariantViolated { .. }
            ));
        }
    }
}

#[test]
fn an_integer_override_cannot_use_the_carrier_it_replaces() {
    let source = model(
        r"Finite == {n \in Int : n >= 0}
Init == x = 0
Next == UNCHANGED x
Inv == x \in Int",
    );
    let cfg = format!("{CFG}CONSTANT Int <- Finite\n");
    let err = migrate_str(&source, Some(&cfg), &Default::default()).unwrap_err();
    assert!(err.contains("Int <- Finite"), "{err}");
}

#[test]
fn shifted_nat_sets_and_products_check_only_finite_candidates() {
    for optimize in [true, false] {
        for (pred, expected) in [
            (r"{x} \subseteq (Nat \ {1,0})", true),
            (r"{0,x} \subseteq (Nat \ {0})", false),
            (r"-1 \in (Nat \cup {-1})", true),
            (r"-3 \in (Nat \cup {-1,-2})", false),
            (r"<<TRUE,x>> \in BOOLEAN \X Nat", true),
            (r"<<FALSE,x>> \notin {TRUE} \X Nat", true),
            (r"<<x,-1>> \in Nat \X Nat", false),
        ] {
            let body = format!("Init == x = 99\nNext == UNCHANGED x\nInv == {pred}");
            let r = outcome(&body, CFG, optimize);
            assert!(
                matches!(r, Outcome::Ok) && expected
                    || matches!(r, Outcome::InvariantViolated { .. }) && !expected,
                "{pred}: {r:?}"
            );
        }
        let body = r"Init == x = 0
Next == UNCHANGED x
Inv == <<-1,x>> \in Nat \X {1 \div x}";
        assert!(matches!(outcome(body, CFG, optimize), Outcome::Error { .. }));
        let cfg = format!("{CFG}CONSTANT Nat = {{0,2,4}}\n");
        let body = r"Init == x = 3
Next == UNCHANGED x
Inv == x \notin (Nat \cup {-1}) /\ ~({x} \subseteq (Nat \ {0}))";
        assert!(matches!(outcome(body, &cfg, optimize), Outcome::Ok));
    }
}

#[test]
fn lifted_functions_demand_a_natural_key_only_at_application() {
    for optimize in [true, false] {
        for (domain, expr, fails) in [
            ("Nat", "F[-1] = 3", true),
            ("Nat", "F[x - 1] = 3", true),
            ("Nat", "IF x = 0 THEN TRUE ELSE F[-1] = 3", false),
            ("Nat", "F[0] = 3", false),
            ("Int", "F[-1] = 3", false),
        ] {
            let source = format!(
                "F == [i \\in {domain} |-> 3]\nInit == x = 0\nNext == UNCHANGED x\nInv == {expr}"
            );
            let actual = outcome(&source, CFG, optimize);
            if fails {
                assert!(matches!(actual, Outcome::Error { .. }), "{source}: {actual:?}");
            } else {
                assert_eq!(actual, Outcome::Ok, "{source}");
            }
        }
    }
}

#[test]
fn named_nat_domain_cannot_be_replaced_by_an_empty_set() {
    let body = r#"Ballot == Nat
Small == 0..20
Msg == [type : {"a"}, b : {20}]
Init == x = {}
Next == x = {} /\ x' = {[type |-> "a", b |-> 20]}
Inv == \A m \in x : {m.b} \cap Ballot = {}"#;
    refuses(body, CFG);
    for optimize in [true, false] {
        for bound in ["Ballot <- Small", "Nat <- Small", "Nat = {0, 20}"] {
            let cfg = format!("{CFG}CONSTANT {bound}\n");
            assert!(
                matches!(outcome(body, &cfg, optimize), Outcome::InvariantViolated { .. }),
                "{bound}, optimize={optimize}"
            );
        }
        let cfg = format!("{CFG}CONSTANT Nat = {{0, 18}}\n");
        assert!(matches!(outcome(body, &cfg, optimize), Outcome::Ok));
    }
}
