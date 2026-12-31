//! TLC samples anew at each RandomSubset evaluation. The selected members
//! can differ even at a single syntactic call site.

use spock_engine::{Backend, Options, Outcome, check_on};
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn sampled_members_cannot_be_replaced_with_a_fixed_choice() {
    for (definition, expr) in [
        ("", "RandomSubset(3, 1..10) = RandomSubset(3, 1..10)"),
        ("Draw(k) == RandomSubset(k, 1..10)", "Draw(3) = Draw(3)"),
        ("", r"Cardinality({RandomSubset(3, 1..10) : i \in 1..5}) = 1"),
        ("", r"1 \in RandomSubset(3, 1..10)"),
    ] {
        let src = format!(
            r"---- MODULE Draws ----
EXTENDS Integers, FiniteSets, Randomization
VARIABLE x
{definition}
Init == x = 0
Next == x' = 1 - x
Inv == x = 0 \/ ({expr})
===="
        );
        for optimize in [false, true] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let m = migrate_str(&src, Some(CFG), &opts).unwrap();
            assert!(
                m.typecheck_errors.iter().any(|e| e.contains("RandomSubset")),
                "{expr}: {:?}\n{}",
                m.typecheck_errors,
                m.code
            );
            assert!(spock_types::load("draw.spock", &m.code, None).is_err());
        }
    }
}

#[test]
fn subset_size_preserves_bounds_errors_and_shadowing_without_enumerating_subsets() {
    for (body, expr, error) in [
        ("", "Cardinality(RandomSubset(x, 1..100)) = x", false),
        ("", "Cardinality(RandomSubset(20, 1..3)) = 3", false),
        ("", "Cardinality(RandomSubset(0, 1..3)) = 0", false),
        ("", "Cardinality(RandomSubset(-1, 1..3)) = 0", true),
        ("", r"Cardinality(RandomSubset(0, {1 \div x})) = 0", true),
        ("", r"TRUE \/ Cardinality(RandomSubset(-1, 1..3)) = 0", false),
        ("RandomSubset(k, s) == {1}", "Cardinality(RandomSubset(2, 1..3)) = 1", false),
    ] {
        let src = format!(
            r"---- MODULE Count ----
EXTENDS Integers, FiniteSets
VARIABLE x
{body}
Init == x = 0
Next == x' = 1 - x
Inv == {expr}
===="
        );
        for optimize in [false, true] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let m = migrate_str(&src, Some(CFG), &opts).unwrap();
            assert!(m.typecheck_errors.is_empty(), "{expr}: {:?}\n{}", m.typecheck_errors, m.code);
            assert!(!m.code.contains(".subsets()"), "{}", m.code);
            let p = spock_types::load("count.spock", &m.code, None).unwrap();
            let options = Options { workers: 1, ..Options::exact() };
            for backend in [Backend::Vm, Backend::MachineCode] {
                let result = check_on(&p, &options, backend);
                if error {
                    assert!(
                        matches!(result.outcome, Outcome::Error { .. }),
                        "{expr}: {:?}\n{}",
                        result.outcome,
                        m.code
                    );
                } else {
                    assert_eq!(result.outcome, Outcome::Ok, "{expr}\n{}", m.code);
                    assert_eq!(result.distinct, 2);
                }
            }
        }
    }
}

#[test]
fn independent_initial_draws_cannot_prove_equality() {
    // sTLA+ 1.12.0 with seed 1 draws {3,8,10} and {1,3,8}.
    let source = r"---- MODULE DrawTwice ----
EXTENDS Naturals, Randomization
VARIABLE x, y
Init == x = RandomSubset(3, 1..10) /\ y = RandomSubset(3, 1..10)
Next == UNCHANGED <<x,y>>
TypeOK == x \in SUBSET (1..10) /\ y \in SUBSET (1..10)
Same == x = y
====";
    for optimize in [false, true] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Same\n";
        let m = migrate_str(source, Some(cfg), &opts).unwrap();
        assert!(m.typecheck_errors.iter().any(|e| e.contains("RandomSubset")));
        assert!(spock_types::load("draw_twice.spock", &m.code, None).is_err());
    }
}
