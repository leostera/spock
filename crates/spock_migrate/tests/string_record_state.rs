use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn string_sentinel_and_record_keep_distinct_identities() {
    let src = r#"---- MODULE Request ----
EXTENDS Integers
CONSTANT Missing
VARIABLE request
Init == request = Missing
Next == \/ request' = [id |-> "none"]
        \/ request' = Missing
        \/ request' = "other"
Good == request = Missing \/ request = "other" \/ request.id = Missing
Bad == request.id = Missing
===="#;
    for optimize in [true, false] {
        for inv in ["Good", "Bad"] {
            let cfg =
                format!("CONSTANTS Missing = \"none\"\nINIT Init\nNEXT Next\nINVARIANT {inv}\n");
            let out =
                migrate_str(src, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("request.spock", &out.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            if inv == "Good" {
                assert_eq!(r.outcome, Outcome::Ok, "{}", out.code);
                assert_eq!((r.distinct, r.generated), (3, 10));
            } else {
                assert!(
                    matches!(r.outcome, Outcome::Error { .. }),
                    "{:?}\n{}",
                    r.outcome,
                    out.code
                );
            }
        }
    }
}

#[test]
fn string_and_model_value_with_the_same_spelling_are_distinct_states() {
    let src = r#"---- MODULE Mutex ----
CONSTANT Clients
VARIABLE owner
Init == owner = "none"
Grant(c) == owner = "none" /\ owner' = c
Release(c) == owner = c /\ owner' = "none"
Next == \E c \in Clients : Grant(c) \/ Release(c)
Good == owner = "none" => \A c \in Clients : owner # c
Bad == owner = "none"
===="#;
    for optimize in [true, false] {
        for inv in ["Good", "Bad"] {
            let cfg = format!(
                "CONSTANT Clients = {{none, other}}\nINIT Init\nNEXT Next\nINVARIANT {inv}\n"
            );
            let out =
                migrate_str(src, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            let p = spock_types::load("owner.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            if inv == "Good" {
                assert_eq!(report.outcome, Outcome::Ok, "{}", out.code);
                assert_eq!((report.distinct, report.generated), (3, 5), "{}", out.code);
            } else {
                assert!(
                    matches!(report.outcome,Outcome::InvariantViolated { trace, .. } if trace.len() == 2)
                );
            }
        }
    }
}
#[test]
fn string_sentinel_and_sequence_share_a_state_slot() {
    // Reduced from UnifiedAgentSession. `published` starts as the string
    // sentinel NoArtifact and later receives `collected`, a sequence.
    let src = r#"---- MODULE Publish ----
EXTENDS Naturals, Sequences
VARIABLE published, collected
NoArtifact == "unpublished"
Init == published = NoArtifact /\ collected = <<>>
Publish == published = NoArtifact /\ collected' = Append(collected, 1)
           /\ published' = collected
Next == Publish
Good == published = NoArtifact \/ published # NoArtifact
===="#;
    for optimize in [true, false] {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Good\n";
        let out =
            migrate_str(src, Some(cfg), &MigrateOptions { optimize, ..Default::default() }).unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let p = spock_types::load("publish.spock", &out.code, None).unwrap();
        let r = check(&p, &Options { workers: 1, ..Options::exact() });
        assert!(matches!(r.outcome, Outcome::Ok | Outcome::Deadlock { .. }), "{:?}\n{}", r.outcome, out.code);
    }
}
