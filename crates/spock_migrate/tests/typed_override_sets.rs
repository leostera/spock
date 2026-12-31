//! Configured maps of atom sets retain the type of an empty entry.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Payloads ----
EXTENDS TLC
CONSTANTS a, b, x, y, Owners, Keys, Lookup
Tier == {a, b}
Domain == {x, y}
Routes == a :> {} @@ b :> {x, y}
VARIABLE v
Init == v = Lookup
Next == UNCHANGED v
Keep == /\ DOMAIN v = Owners /\ v[a] = {} /\ v[b] = Keys
Broken == v[b] = {}
===="#;
const CFG: &str = r#"CONSTANTS
  a = a
  b = b
  x = x
  y = y
  Owners <- Tier
  Keys <- Domain
  Lookup <- Routes
INIT Init
NEXT Next
INVARIANT Keep"#;

#[test]
fn empty_payload_is_specific_to_its_owner() {
    for optimize in [true, false] {
        for (source, cfg, valid) in [
            (SOURCE.to_owned(), CFG.to_owned(), true),
            (SOURCE.to_owned(), CFG.replace("Keep", "Broken"), false),
            (SOURCE.replace("a :> {} @@ b", "b :> {} @@ a"), CFG.to_owned(), false),
        ] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(&source, Some(&cfg), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("example.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            assert_eq!(report.distinct, 1);
            if valid {
                assert_eq!(report.outcome, Outcome::Ok);
            } else {
                assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{report:?}");
            }
        }
    }
}
