use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn domain_of_a_record_preserves_case_and_evaluation_errors() {
    let source = r#"---- MODULE Records ----
EXTENDS Naturals, Sequences
VARIABLE i
Init == i = 1
Next == i' = IF i = 1 THEN 2 ELSE i
Fields == DOMAIN [myField |-> i, Other |-> TRUE]
Good == /\ Fields = {"myField", "Other"}
        /\ DOMAIN [Other |-> {}, myField |-> <<>>] = {"myField", "Other"}
        /\ DOMAIN [myField |-> i, Other |-> {}] = {"myField", "Other"}
Bad == i = 1 \/ "my_field" \in Fields
EmptyFail == "myField" \in DOMAIN [myField |-> <<1>>[i], Other |-> {}]
Fail == "myField" \in DOMAIN [myField |-> <<1>>[i], Other |-> FALSE]
===="#;
    for optimize in [true, false] {
        let run = |inv| {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\n");
            let m =
                migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(m.diagnostics.is_empty(), "{:?}", m.diagnostics);
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            let p = spock_types::load("records.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            r.outcome
        };
        assert_eq!(run("Good"), Outcome::Ok);
        assert!(matches!(run("Bad"), Outcome::InvariantViolated { trace, .. } if trace.len() == 2));
        assert!(matches!(run("Fail"), Outcome::Error { .. }));
        assert!(matches!(run("EmptyFail"), Outcome::Error { .. }));
    }
}
