use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn override_preserves_disjoint_payloads_and_takes_the_left_on_shared_keys() {
    let source = r#"---- MODULE Overrides ----
EXTENDS Naturals, TLC
VARIABLE m
Init == m = [i \in 1..2 |-> 42] @@ [i \in 2..3 |-> "forty-two"]
Next == UNCHANGED m
Good == m[2] = 42 /\ m[3] = "forty-two"
Bad == m[3] = "wrong"
Fail == m[3] + 1 = 1
===="#;
    for optimize in [true, false] {
        for inv in ["Good", "Bad", "Fail"] {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n");
            let out =
                migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("mixed.spock", &out.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            if inv == "Good" {
                assert_eq!(r.outcome, Outcome::Ok, "{}", out.code);
            } else if inv == "Fail" {
                assert!(
                    matches!(r.outcome, Outcome::Error { .. }),
                    "{:?}\n{}",
                    r.outcome,
                    out.code
                );
            } else {
                assert!(matches!(r.outcome, Outcome::InvariantViolated { .. }), "{:?}", r.outcome);
            }
        }
    }
}

#[test]
fn configured_overrides_infer_the_union_domain_even_with_an_empty_tuple() {
    let model = r"---- MODULE Configured ----
EXTENDS Naturals, TLC
CONSTANTS Vals, a, b, First, M, R
MCM == (a :> 1) @@ (b :> 2)
MCR == EXPR
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0 /\ First = a /\ b \in Vals /\ (PRED)
====";
    let cfg = "CONSTANTS Vals = {a,b}\na = a\nb = b\nFirst = a\nM <- MCM\nR <- MCR\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (expr, holds, violates) in [
        ("(a :> 1) @@ <<>>", r"DOMAIN R = {a} /\ R[a] = 1", "R[a] = 2"),
        ("<<>> @@ (a :> 1)", r"DOMAIN R = {a} /\ R[a] = 1", "R[a] = 2"),
        ("(b :> 9) @@ M", r"DOMAIN R = Vals /\ R[b] = 9 /\ R[a] = 1", "R[b] = 2"),
        ("M @@ (b :> 9)", r"DOMAIN R = Vals /\ R[b] = 2 /\ R[a] = 1", "R[b] = 9"),
        ("(First :> 1) @@ (a :> 2) @@ (b :> 3)", r"R[a] = 1 /\ R[b] = 3", "R[a] = 2"),
    ] {
        for optimize in [true, false] {
            for (pred, valid) in [(holds, true), (violates, false)] {
                let source = model.replace("EXPR", expr).replace("PRED", pred);
                let opts = MigrateOptions { optimize, ..Default::default() };
                let out = migrate_str(&source, Some(cfg), &opts).unwrap();
                assert!(
                    out.typecheck_errors.is_empty(),
                    "{:?}\n{}",
                    out.typecheck_errors,
                    out.code
                );
                let p = spock_types::load("configured.spock", &out.code, None).unwrap();
                let r = check(&p, &Options { workers: 1, ..Options::exact() });
                assert!(r.unchecked.is_empty());
                if valid {
                    assert_eq!(r.outcome, Outcome::Ok, "{expr}\n{}", out.code);
                    assert_eq!((r.distinct, r.generated), (1, 2));
                } else {
                    assert!(
                        matches!(r.outcome, Outcome::InvariantViolated { trace, .. } if trace.len() == 1),
                        "{expr}\n{}",
                        out.code
                    );
                }
            }
        }
    }
}
