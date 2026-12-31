use spock_migrate::{
    cfg::parse_cfg,
    infer::{Ty, infer_module},
    parse::parse_tla,
};

#[test]
fn configured_type_supplies_the_element_of_an_empty_function_result() {
    let spec = parse_tla(
        r"---- MODULE Deps ----
EXTENDS Naturals
CONSTANTS NumWorks, Blockers
Works == 1..NumWorks
ASSUME Blockers \in [Works -> SUBSET Works]
NoBlockers == [w \in Works |-> {}]
====",
    )
    .unwrap();
    let cfg = parse_cfg("CONSTANTS NumWorks = 3\nBlockers <- NoBlockers\n").unwrap();
    let env = infer_module(&spec, &cfg);
    let work = Ty::Alias("Works".into());
    assert_eq!(
        env.ops["NoBlockers"].ret,
        Ty::Map(Box::new(work.clone()), Box::new(Ty::Set(Box::new(work))))
    );
    assert!(env.diagnostics.is_empty(), "{:?}", env.diagnostics);
    let plain = parse_cfg("CONSTANTS NumWorks = 3\n").unwrap();
    let env = infer_module(&spec, &plain);
    assert!(env.diagnostics.iter().any(|d| d.message.contains("return of NoBlockers")));
}

#[test]
fn sharing_a_definition_does_not_force_conflicting_element_types() {
    let spec = parse_tla(
        r"---- MODULE TwoTypes ----
EXTENDS Naturals
CONSTANTS N, X, Y
Keys == 1..N
ASSUME /\ X \in [Keys -> SUBSET Keys]
       /\ Y \in [Keys -> SUBSET BOOLEAN]
Empty == [k \in Keys |-> {}]
====",
    )
    .unwrap();
    let cfg = parse_cfg("CONSTANTS N = 3\nX <- Empty\nY <- Empty\n").unwrap();
    let env = infer_module(&spec, &cfg);
    assert_ne!(env.consts["X"].ty, env.consts["Y"].ty);
    assert!(env.diagnostics.iter().any(|d| d.message.contains("return of Empty")));
}

#[test]
fn an_empty_override_needs_no_record_projection_but_stays_pinned() {
    use spock_engine::{Options, Outcome, check};
    use spock_migrate::{MigrateOptions, migrate_str};
    let src = r"---- MODULE EmptyDomains ----
CONSTANT Cases
VARIABLE flag
Empty == {}
Init == flag = TRUE
Next == UNCHANGED flag
Good == \A item \in Cases : item.value = flag
Bad == \E item \in Cases : item.value = flag
====";
    for optimize in [true, false] {
        for inv in ["Good", "Bad"] {
            let cfg = format!(
                "INIT Init\nNEXT Next\nCONSTANT Cases <- Empty\nINVARIANT {inv}\nCHECK_DEADLOCK FALSE\n"
            );
            let out =
                migrate_str(src, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let run = |code: &str| {
                let p = spock_types::load("empty.spock", code, None).unwrap();
                let r = check(&p, &Options { workers: 1, ..Options::exact() });
                assert!(r.unchecked.is_empty());
                r.outcome
            };
            let got = run(&out.code);
            if inv == "Good" {
                assert_eq!(got, Outcome::Ok);
            } else {
                assert!(matches!(got, Outcome::InvariantViolated { .. }));
            }
            let changed = out.code.replace("const CASES = {};", "const CASES = {1};");
            assert!(matches!(run(&changed), Outcome::Error { .. }), "{changed}");
        }
    }
}

#[test]
fn empty_override_referred_to_outside_quantifiers_keeps_its_diagnostics() {
    let source = parse_tla(
        r"---- MODULE Domains ----
CONSTANT Cases
Empty == {}
Good == \A item \in Cases : item.value = TRUE
Other == Cases
====",
    )
    .unwrap();
    let cfg = parse_cfg("CONSTANT Cases <- Empty\n").unwrap();
    let env = infer_module(&source, &cfg);
    assert!(env.empty_quantifier_domains.is_empty());
    assert!(env.diagnostics.iter().any(|d| d.message.contains("const Cases")));
}

#[test]
fn configured_action_ranges_only_over_the_replacement() {
    use spock_engine::{Options, Outcome, check};
    use spock_migrate::{MigrateOptions, migrate_str};
    let source = r#"---- MODULE ReplacedAction ----
EXTENDS Naturals
VARIABLE n
Huge(s) == [s -> Nat]
Choices(s) == Huge(s)
Disabled(s) == {}
Step(s) == {1}
Init == n = 0
Next == \/ \E d \in Choices({0}) : n' = d
        \/ UNCHANGED n
Still == n = 0
===="#;
    for optimize in [true, false] {
        for replacement in ["Disabled", "Step"] {
            let cfg = format!(
                "INIT Init\nNEXT Next\nCONSTANT Choices <- {replacement}\nINVARIANT Still\n"
            );
            let out =
                migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.diagnostics.is_empty(), "{:?}\n{}", out.diagnostics, out.code);
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("replaced.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            if replacement == "Disabled" {
                assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
                assert_eq!((report.distinct, report.generated), (1, 2));
            } else {
                assert!(
                    matches!(report.outcome, Outcome::InvariantViolated { ref trace, .. } if trace.len() == 2),
                    "{report:?}\n{}",
                    out.code
                );
            }
        }
    }
}

#[test]
fn an_assumption_does_not_make_an_unbound_configuration_complete() {
    let module = parse_tla(
        r"---- MODULE Closed ----
CONSTANT Limit
Unselected == {}
ASSUME Limit = 1
====",
    )
    .unwrap();
    let missing = parse_cfg("").unwrap();
    let bound = parse_cfg("CONSTANT Limit = 1\n").unwrap();
    let warns = |cfg| {
        infer_module(&module, cfg)
            .diagnostics
            .iter()
            .any(|d| d.message.contains("return of Unselected"))
    };
    assert!(warns(&missing));
    assert!(!warns(&bound));
}
