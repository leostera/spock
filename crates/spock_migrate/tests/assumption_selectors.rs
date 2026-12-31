use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Shape ----
EXTENDS Naturals, Sequences
T == <<6,8,9>>
Pick(n) == /\ TRUE
           /\ Len(<<1,T[n]>>) > 0
Bundle == [key |-> 99, tag |-> 777]
Field == Bundle.tag
Guard == CASE 1 -> 2 [] OTHER -> 3
Hold == LET my == 18 IN my
my == 20
Step == WF_T(17)
Check == \E k \in {5}, j \in {7,8} : k*j > 5
Tab == [x,y \in {2,3}, z \in {5} |-> x*y+z]
Call(F(_)) == F(8)
Binder == \A x \in {} : 3*x
Wrapper == /\ LET F(n) == n+1 IN FALSE
           /\ TRUE
ASSUME Pick(2)!2!<<!1 = <<1,8>>
ASSUME Check!2 = {7,8}
ASSUME Check!(2,3)!1 = 6
ASSUME Tab!(4,5,2) = 22
ASSUME Hold!1 = 18
ASSUME Call(Wrapper!1!F) = 9
ASSUME Wrapper!1!F(2)!: = 3
ASSUME Call(Binder!@) = 24
ASSUME Guard!2!2 = 3
ASSUME Step!1 = T
ASSUME Step!2 = 17
ASSUME Field!2 = "tag"
ASSUME Bundle!1 = 99
===="#;

#[test]
fn selectors_keep_arguments_scope_and_fairness_order_in_closed_assumptions() {
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (from, to) in [
            ("<<1,8>>", "<<1,8>>"),
            ("<<1,8>>", "<<1,9>>"),
            ("Check!2 = {7,8}", "Check!2 = {7}"),
            ("Tab!(4,5,2) = 22", "Tab!(4,5,2) = 20"),
            ("Hold!1 = 18", "Hold!1 = 20"),
            ("Call(Binder!@) = 24", "Call(Binder!@) = 8"),
            ("Guard!2!2 = 3", "Guard!2!2 = 2"),
            ("Step!2 = 17", "Step!2 = 18"),
            (r#"Field!2 = "tag""#, r#"Field!2 = "key""#),
        ] {
            let m = migrate_str(&SOURCE.replace(from, to), Some(""), &opts).unwrap();
            assert!(
                m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
                "{to}: {:?}\n{:?}\n{}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("shape.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            assert_eq!((r.distinct, r.generated, r.depth), (0, 0, 0));
            if from == to {
                assert_eq!(r.outcome, Outcome::Ok);
            } else {
                assert!(
                    matches!(r.outcome, Outcome::AssumptionViolated { .. }),
                    "{to}: {:?}",
                    r.outcome
                );
            }
        }
        for bad in ["Field!3", "my!1"] {
            if let Ok(m) = migrate_str(&SOURCE.replace("Field!2", bad), Some(""), &opts) {
                assert!(!m.typecheck_errors.is_empty(), "{bad}: {}", m.code);
            }
        }
    }
}
