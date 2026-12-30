use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn run(next: &str) {
    let source = format!(
        r"---- MODULE Aliases ----
EXTENDS Integers
VARIABLES x, y, z
Init == /\ x = 0 /\ y = 0 /\ z = 3
Update(v) == /\ x' = v /\ UNCHANGED z
Forward(v) == Update(v + 1)
Step == Forward(x)
Twice == Step
Wrap(stmt) == stmt /\ y' = x'
Next == {next}
Consistent == x = y /\ z = 3 /\ x <= 2
===="
    );
    for optimize in [true, false] {
        let output = migrate_str(
            &source,
            Some("INIT Init\nNEXT Next\nINVARIANT Consistent\n"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(
            output.typecheck_errors.is_empty(),
            "{:?}\n{}",
            output.typecheck_errors,
            output.code
        );
        let program = spock_types::load("case.spock", &output.code, None).unwrap();
        let result = check(&program, &Options::exact());
        assert_eq!(result.outcome, Outcome::Ok, "{}", output.code);
        assert_eq!((result.distinct, result.generated, result.depth), (3, 4, 3));
    }
}

#[test]
fn nested_action_calls_bind_one_shared_successor() {
    run(r"(x < 2 /\ Twice /\ y' = x') \/ (x = 2 /\ UNCHANGED <<x,y,z>>)");
    run(r"(x < 2 /\ Forward(x) /\ y' = x') \/ (x = 2 /\ UNCHANGED <<x,y,z>>)");
}

#[test]
fn caller_guards_still_disable_undefined_arguments() {
    run(r"(x < 2 /\ Forward(x + 0 \div (2 - x)) /\ y' = x') \/ (x = 2 /\ UNCHANGED <<x,y,z>>)");
}

#[test]
fn action_arguments_share_the_wrappers_successor() {
    // Like LangGraphHarness's DQ(guards /\ Resolve(t, res)).
    run(r"Wrap(x < 2 /\ Forward(x)) \/ (x = 2 /\ UNCHANGED <<x,y,z>>)");
    run(r"Wrap(x < 2 /\ Twice) \/ (x = 2 /\ UNCHANGED <<x,y,z>>)");
}
