//! A field read on a tagged record union that no variant carries must be a
//! guarded evaluation error even when no expected type is demanded.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Good";

fn module(read: &str) -> String {
    format!(
        r#"---- MODULE AbsentField ----
VARIABLE s, out
Init == s = {{[kind |-> "a", k |-> 1]}} /\ out = TRUE
A1 == s' = s \cup {{[kind |-> "b", k |-> 2, extra |-> "z"]}} /\ out' = out
A2 == \E ev \in s : out' = ({read}) /\ s' = s
Next == A1 \/ A2
Good == out = out
===="#
    )
}

#[test]
fn absent_field_read_without_demanded_type_is_guarded_not_projected() {
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        // No expected type: the read is guarded by a typed missing-value hole.
        let out = migrate_str(&module("ev.voters = ev.voters"), Some(CFG), &opts).unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        assert!(
            !out.code.contains("ev.voters"),
            "raw projection leaked:\n{}",
            out.code
        );
        assert!(out.code.contains("_absent"), "guarded hole missing:\n{}", out.code);
        // The absent read is a demanded evaluation error, like the typed case.
        let p = spock_types::load("example.spock", &out.code, None).unwrap();
        let report = check(&p, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty());
        assert!(matches!(report.outcome, Outcome::Error { .. }), "{:?}", report.outcome);
        assert!(!report.outcome.is_engine_failure());
        // A tag field read still resolves to a plain match.
        let tag = migrate_str(&module("ev.kind = \"vote\""), Some(CFG), &opts).unwrap();
        assert!(tag.typecheck_errors.is_empty(), "{:?}\n{}", tag.typecheck_errors, tag.code);
        assert!(tag.code.contains("match ev"), "{}", tag.code);
        // A demanded type keeps the typed hole.
        let demanded =
            migrate_str(&module("IF \"voters\" \\in DOMAIN ev THEN ev.voters = 1 ELSE TRUE"), Some(CFG), &opts)
                .unwrap();
        assert!(demanded.typecheck_errors.is_empty(), "{:?}\n{}", demanded.typecheck_errors, demanded.code);
    }
}
