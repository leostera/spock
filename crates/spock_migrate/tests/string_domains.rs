//! TLA+ strings can cross inferred storage domains without changing set membership.
use spock_engine::{Options, Outcome, Report, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn run(tla: &str, cfg: &str, inv: &str, optimize: bool) -> Report {
    let cfg = format!("INIT Init\nNEXT Next\nINVARIANT {inv}\n{cfg}\n");
    let opts = MigrateOptions { optimize, ..Default::default() };
    let m = migrate_str(tla, Some(&cfg), &opts).unwrap();
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    let program = spock_types::load("strings.spock", &m.code, None).unwrap();
    let report = check(&program, &Options::exact());
    assert!(report.unchecked.is_empty(), "{:?}", report.unchecked);
    report
}

#[test]
fn a_record_constructor_can_receive_literals_and_multiple_string_domains() {
    // Reduced from Block12. An operator receives strings from a constant, a
    // named set and a literal outside both. None of those sets can grow.
    let tla = r#"
---- MODULE Mixed ----
CONSTANT Keys
VARIABLE m
MCKeys == {"A"} \cup {"B"}
Kinds == {"read","write"}
Msg(k) == [kind |-> k]
Init == m = Msg("none")
Next == \/ \E k \in Kinds : m' = Msg(k)
        \/ \E k \in Keys : m' = Msg(k)
Safe == m.kind = "none" \/ m.kind \in Kinds \/ m.kind \in Keys
Bad == m.kind = "none" \/ m.kind \in Kinds
====
"#;
    for cfg in [r#"CONSTANT Keys = {"A","B"}"#, "CONSTANT Keys <- MCKeys"] {
        for optimize in [false, true] {
            let safe = run(tla, cfg, "Safe", optimize);
            assert_eq!(safe.outcome, Outcome::Ok);
            assert_eq!(safe.distinct, 5);
            assert!(matches!(
                run(tla, cfg, "Bad", optimize).outcome,
                Outcome::InvariantViolated { trace, .. } if trace.len() == 2
            ));
        }
    }
}

#[test]
fn another_assignment_cannot_widen_an_initial_domain_or_an_invariant() {
    // Enlarging the enum to include purple would admit an extra initial state
    // and silently turn the false invariant into a tautology.
    let tla = r#"
---- MODULE Palette ----
SOURCE
VARIABLE color
Init == color \in Colors
Next == color' CHOICE
Safe == color = "purple" \/ color \in Colors
Bad == color \in Colors
====
"#;
    for (source, cfg) in [
        (r#"Colors == {"red","blue"}"#, ""),
        ("CONSTANT Colors", r#"CONSTANT Colors = {"red","blue"}"#),
    ] {
        for choice in [r#"= "purple""#, r#"\in {"red","blue","purple"}"#] {
            let tla = tla.replace("SOURCE", source).replace("CHOICE", choice);
            for optimize in [false, true] {
                let safe = run(&tla, cfg, "Safe", optimize);
                assert_eq!(safe.outcome, Outcome::Ok);
                assert_eq!(safe.distinct, 3);
                assert!(
                    matches!(
                        run(&tla, cfg, "Bad", optimize).outcome,
                        Outcome::InvariantViolated { trace, .. } if trace.len() == 2
                    ),
                    "{tla}"
                );
            }
        }
    }
}

#[test]
fn a_record_set_enumerates_its_declared_fields_even_with_string_storage() {
    // WorkloadIdentity uses an input record with both named and inline
    // domains. Only initial inputs are constrained by those domains.
    let tla = r#"
---- MODULE InputDomain ----
VARIABLE input
Providers == {"one","two"}
Inputs == [provider : Providers, mode : {"read","write"}]
Init == input \in Inputs
Next == input' = [input EXCEPT !.provider = "none"]
Safe == input \in Inputs \/ input.provider = "none"
Bad == input \in Inputs
====
"#;
    for optimize in [false, true] {
        let safe = run(tla, "", "Safe", optimize);
        assert_eq!(safe.outcome, Outcome::Ok);
        assert_eq!(safe.distinct, 6);
        assert!(matches!(
            run(tla, "", "Bad", optimize).outcome,
            Outcome::InvariantViolated { trace, .. } if trace.len() == 2
        ));
    }
}

#[test]
fn finite_record_binders_preserve_each_fields_declared_domain() {
    // AdmissionConclusion shares an enum across fields. Only the endpoint
    // permits "absent", so there are 3 * 2 * 2 inputs, not 3 * 3 * 3.
    let tla = r#"
---- MODULE ContextDomain ----
VARIABLE input
Contexts == [endpoint : {"absent","valid","invalid"},
             session : {"valid","invalid"}, identity : {"valid","invalid"}]
Init == INITIAL
Next == UNCHANGED input
Safe == /\ input \in Contexts
        /\ {c : c \in Contexts} = Contexts
        /\ \A c \in Contexts: c.session # "absent"
Bad == input.endpoint # "absent"
====
"#;
    for initial in [r"\E c \in Contexts: input = c", r"input \in Contexts"] {
        let source = tla.replace("INITIAL", initial);
        for optimize in [true, false] {
            let good = run(&source, "", "Safe", optimize);
            assert_eq!(good.outcome, Outcome::Ok);
            assert_eq!(good.distinct, 12);
            assert!(matches!(
                run(&source, "", "Bad", optimize).outcome,
                Outcome::InvariantViolated { .. }
            ));
        }
    }
}

#[test]
fn a_string_set_enum_used_where_a_string_is_expected_is_unwrapped() {
    // Reduced from gh-aw UnifiedAgentSession. `record` is called with a
    // literal outside the closed set (typing its parameter as String) and
    // with a binder over the closed set (typing the binder as the enum).
    let tla = r#"
---- MODULE StringSetParam ----
VARIABLE out
Kinds == {"start", "complete"}
Record(kind, id) == [kind |-> kind, id |-> id]
Init == out = Record("other", "x")
Next == \E k \in Kinds : out' = Record(k, "x")
Safe == out.kind \in Kinds \/ out.kind = "other"
Bad == out.kind \in Kinds
====
"#;
    for optimize in [false, true] {
        let safe = run(tla, "", "Safe", optimize);
        assert_eq!(safe.outcome, Outcome::Ok);
        // The closed set has two members plus the initial literal.
        assert_eq!(safe.distinct, 3);
        assert!(matches!(
            run(tla, "", "Bad", optimize).outcome,
            Outcome::InvariantViolated { .. }
        ));
    }
}
