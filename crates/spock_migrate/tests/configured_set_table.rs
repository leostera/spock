use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Buckets ----
EXTENDS Naturals
CONSTANTS Table, Roles
Tables == <<{"left"}, {"right"}, {}>>
Assignments == <<"read","write","read">>
VARIABLES role, current, i
Kinds == {"read","write","admin"}
Init ==
    /\ i = 1
    /\ role = Roles
    /\ current = Table[1]
Next ==
    /\ i < 3
    /\ current' = Table[i + 1]
    /\ i' = i + 1
    /\ UNCHANGED role
TypeOK ==
    /\ i \in 1..3
    /\ current \in SUBSET {"left","right"}
    /\ role \in [1..3 -> Kinds]
Inv == IF i = 3 THEN current = {} ELSE current # {}
RoleOK == IF i = 2 THEN role[i] = "write" ELSE role[i] = "read"
===="#;
const CFG: &str = "CONSTANTS
  Table <- Tables
  Roles <- Assignments
INIT Init
NEXT Next
INVARIANTS TypeOK Inv RoleOK
CHECK_DEADLOCK FALSE";

#[test]
fn dynamic_lookup_in_configured_tuple_keeps_empty_string_sets() {
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (old, new, bad) in [
            ("Init ==", "Init ==", ""),
            ("THEN current = {}", "THEN current # {}", "State::inv"),
            (r#"role[i] = "write""#, r#"role[i] = "read""#, "State::role_ok"),
        ] {
            let input = SOURCE.replace(old, new);
            let m = migrate_str(&input, Some(CFG), &opts).unwrap();
            assert!(
                m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
                "{new}: {:?} {:?} {}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("sets.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match &r.outcome {
                Outcome::Ok if bad.is_empty() => {
                    assert_eq!((r.distinct, r.generated, r.depth), (3, 3, 3))
                }
                Outcome::InvariantViolated { name, trace } if name == bad => {
                    assert_eq!(trace.len(), if bad == "State::inv" { 3 } else { 2 })
                }
                other => panic!("{bad}: {other:?}\n{}", m.code),
            }
        }
        let mixed = SOURCE.replace(r#"{"right"}, {}"#, r#"{"right"}, {1}"#);
        if let Ok(m) = migrate_str(&mixed, Some(CFG), &opts) {
            assert!(!m.typecheck_errors.is_empty(), "{}", m.code);
        }
    }
}
