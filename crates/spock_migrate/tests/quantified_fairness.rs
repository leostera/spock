use spock_engine::{Backend, Options, Outcome, check_on};
use spock_migrate::{MigrateOptions, migrate_str};

// Presence5 quantifies delivery over each source's peers. Waiting in
// state 0 needs weak fairness, looping through 1 and 3 needs strong fairness.
const SPEC: &str = r#"
---- MODULE LinkFairness ----
EXTENDS Integers
VARIABLE x
Peers(s) == {3 - s}
Init == x = 0
Start(s,d) == s = 1 /\ d = 2 /\ x = 0 /\ x' = 1
Finish(s,d) == s = 2 /\ d = 1 /\ x = 1 /\ x' = 2
Back == x = 3 /\ x' = 1
Next == \/ Start(1,2)
        \/ Finish(2,1)
        \/ x = 1 /\ x' = 3
        \/ Back
        \/ x' = x
Fair == /\ WF_x(Back)
        /\ \A s \in 1..2 : \A d \in Peers(s) : (WF_x(Start(s,d)) /\ SF_x(Finish(s,d)))
Spec == Init /\ [][Next]_x /\ Fair
Done == <>(x = 2)
Impossible == <>(x = 4)
====
"#;

fn run(source: &str, property: &str, optimize: bool) -> Outcome {
    let cfg = format!("SPECIFICATION Spec\nPROPERTY {property}\nCHECK_DEADLOCK FALSE\n");
    let opts = MigrateOptions { optimize, ..Default::default() };
    let m = migrate_str(source, Some(&cfg), &opts).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    let p = spock_types::load("links.spock", &m.code, None).unwrap();
    let opts = Options { workers: 1, ..Options::exact() };
    let vm = check_on(&p, &opts, Backend::Vm);
    let native = check_on(&p, &opts, Backend::MachineCode);
    assert_eq!(vm.outcome, native.outcome);
    assert_eq!(vm.unchecked, native.unchecked);
    if !matches!(vm.outcome, Outcome::Error { .. }) {
        assert!(vm.unchecked.is_empty());
    }
    vm.outcome
}

#[test]
fn nested_fairness_retains_both_strengths_and_dependent_domains() {
    for opt in [false, true] {
        assert_eq!(run(SPEC, "Done", opt), Outcome::Ok);
        assert!(matches!(run(SPEC, "Impossible", opt), Outcome::TemporalViolated { .. }));
        for changed in [
            SPEC.replace("SF_x(Finish", "WF_x(Finish"),
            SPEC.replace(r"WF_x(Start(s,d)) /\ ", ""),
            SPEC.replace("{3 - s}", "{s}"),
        ] {
            assert!(
                matches!(run(&changed, "Done", opt), Outcome::TemporalViolated { .. }),
                "{changed}"
            );
        }
    }
}

#[test]
fn dependent_domain_errors_are_demanded_only_for_existing_outer_values() {
    for opt in [false, true] {
        let demanded = SPEC.replace("{3 - s}", r"{1 \div (2 - s)}");
        let out = run(&demanded, "Done", opt);
        assert!(
            matches!(&out, Outcome::Error { message, .. } if message.contains("division by zero")),
            "{out:?}"
        );
        let empty = demanded.replace("1..2", "1..0");
        assert!(matches!(run(&empty, "Done", opt), Outcome::TemporalViolated { .. }));
    }
}

#[test]
fn fairness_of_an_inlined_conditional_requires_a_changing_step() {
    let source = r"---- MODULE Queue ----
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Advance == /\ x = 0
           /\ IF y = 1 THEN UNCHANGED vars ELSE x' = 1 /\ UNCHANGED y
SystemNext == Advance \/ UNCHANGED vars
Next == SystemNext \/ (x = 1 /\ UNCHANGED vars)
Spec == Init /\ [][Next]_vars /\ WF_vars(Advance)
Done == <>(x = 1)
====";
    for opt in [true, false] {
        for strength in ["WF", "SF"] {
            let src = source.replace("WF", strength);
            assert_eq!(run(&src, "Done", opt), Outcome::Ok);
            let stutter = src.replace("y = 1 THEN", "y = 0 THEN");
            assert!(matches!(run(&stutter, "Done", opt), Outcome::TemporalViolated { .. }));
        }
    }
}

#[test]
fn fairness_supplies_the_type_of_an_otherwise_unused_parameter() {
    let source = r"---- MODULE Dormant ----
VARIABLE x
Init == x = 0
Next == x' = x
Dormant(i) == FALSE
Fair == \A i \in BOOLEAN : WF_x(Dormant(i))
Spec == Init /\ [][Next]_x /\ Fair
Never == <>(x = 1)
====";
    for optimize in [false, true] {
        let cfg = "SPECIFICATION Spec\nPROPERTY Never\nCHECK_DEADLOCK FALSE\n";
        let opts = MigrateOptions { optimize, ..Default::default() };
        let m = migrate_str(source, Some(cfg), &opts).unwrap();
        assert!(m.diagnostics.is_empty(), "{:?}\n{}", m.diagnostics, m.code);
        assert!(m.code.contains("dormant(i: Bool)"), "{}", m.code);
        assert!(matches!(run(source, "Never", optimize), Outcome::TemporalViolated { .. }));
    }
}

#[test]
fn fairness_recognizes_guarded_cases_of_named_actions() {
    // ModelAliasDiscovery's Advance includes a guarded CASE of named actions.
    let source = r"---- MODULE Routed ----
VARIABLE x
Init == x = 0
Move(to) == x' = to
Route == /\ x = 0
         /\ CASE x = 0 -> Move(1) [] OTHER -> Move(2)
Advance == Route \/ (x = 1 /\ x' = 2)
Next == Advance \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Advance)
Done == <>(x = 2)
====";
    for optimize in [false, true] {
        for strength in ["WF", "SF"] {
            let src = source.replace("WF", strength);
            assert_eq!(run(&src, "Done", optimize), Outcome::Ok);
            let stutter = src.replace("Move(1)", "Move(0)");
            assert!(matches!(run(&stutter, "Done", optimize), Outcome::TemporalViolated { .. }));
        }
        // An unbound branch can admit arbitrary successors.
        let partial = source.replace("OTHER -> Move(2)", "OTHER -> TRUE");
        let m = migrate_str(
            &partial,
            Some("SPECIFICATION Spec\nPROPERTY Done\n"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(m.typecheck_errors.iter().any(|s| s.contains("explicit successor bindings")));
    }
}
