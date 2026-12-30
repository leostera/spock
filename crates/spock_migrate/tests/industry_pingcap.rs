//! ResolvedTS needs recursive Seq membership checks even when TypeOK is only
//! partly guaranteed by the inferred storage types.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn verify(source: &str, expected: fn(&Outcome) -> bool) {
    for optimize in [true, false] {
        let output = migrate_str(
            source,
            Some("INIT Init\nNEXT Next\nINVARIANT Good\nCHECK_DEADLOCK FALSE\n"),
            &MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(
            output.typecheck_errors.is_empty(),
            "{:?}\n{}",
            output.typecheck_errors,
            output.code
        );
        assert!(!output.code.contains("TODO"), "{}", output.code);
        let p = spock_types::load("seq.spock", &output.code, None).unwrap();
        let r = check(&p, &Options::exact());
        assert!(expected(&r.outcome), "{r:?}\n{}", output.code);
        assert!(r.unchecked.is_empty());
    }
}

#[test]
fn sequence_membership_checks_natural_elements() {
    verify(
        r"---- MODULE NaturalElements ----
EXTENDS Integers, Sequences
VARIABLE xs
Init == xs = <<1>>
Next == xs' = <<-1>>
Good == xs \in Seq(Nat)
====",
        |r| matches!(r, Outcome::InvariantViolated { trace, .. } if trace.len() == 2),
    );
}

#[test]
fn sequence_membership_checks_record_fields() {
    verify(
        r"---- MODULE RecordElements ----
EXTENDS Integers, Sequences
VARIABLE xs
Init == xs = <<[ts |-> 1, index |-> 0]>>
Next == xs' = <<[ts |-> 1, index |-> -1]>>
Good == xs \in Seq([ts: Nat, index: Nat])
====",
        |r| matches!(r, Outcome::InvariantViolated { trace, .. } if trace.len() == 2),
    );
}

#[test]
fn sequence_membership_demands_the_left_operand() {
    verify(
        r"---- MODULE DemandSequence ----
EXTENDS Integers, Sequences
VARIABLE xs
Init == xs = << <<1>> >>
Next == UNCHANGED xs
Good == xs[2] \in Seq(Int)
====",
        |r| matches!(r, Outcome::Error { .. }),
    );
}

#[test]
fn nested_state_views_keep_their_inner_tuple() {
    // FastAddIndexOwnerHistoryTest extends the base model with a step counter.
    let source = r"---- MODULE NestedVars ----
VARIABLES x, y, step
vars == <<x, y>>
testVars == <<vars, step>>
Init == x = 0 /\ y = FALSE /\ step = 0
Next == \/ step = 0 /\ x' = 1 /\ y' = TRUE /\ step' = 1
        \/ step = 1 /\ UNCHANGED testVars
Good == testVars[1][1] = step
====";
    verify(source, |out| matches!(out, Outcome::Ok));
    verify(
        &source.replace("x' = 1", "x' = 0"),
        |out| matches!(out, Outcome::InvariantViolated { trace, .. } if trace.len() == 2),
    );
}
