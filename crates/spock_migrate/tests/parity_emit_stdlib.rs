use spock_migrate::{MigrateOptions, migrate_str};

fn assert_clean(tla: &str, cfg: Option<&str>) {
    let res = migrate_str(tla, cfg, &MigrateOptions::default()).unwrap();
    assert!(
        res.typecheck_errors.is_empty(),
        "unexpected typecheck errors: {:?}\n--- spock ---\n{}",
        res.typecheck_errors,
        res.code
    );
}

#[test]
fn desugars_quantify_last_contains_and_relation_under_ops() {
    let tla = r#"
---- MODULE StdlibCommunity ----
EXTENDS Naturals, Sequences, FiniteSets, FiniteSetsExt, SequencesExt, Relation
ASSUME IsStrictlyTotallyOrderedUnder(<, 1..3)
VARIABLE s
Init == s = <<1, 2, 3>>
Next ==
    /\ Quantify(1..5, LAMBDA n : n > 2) = 3
    /\ Last(s) = 3
    /\ Contains(s, 2)
    /\ s' = s
====
"#;
    assert_clean(tla, None);
}

#[test]
fn keeps_mc_prefixed_helper_actions_reachable_from_next() {
    let tla = r#"
---- MODULE MCActions ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
MCStepAction == x < 2 /\ x' = x + 1
MCNextAction == MCStepAction \/ UNCHANGED x
MCSpec == Init /\ [][MCNextAction]_x
====
"#;
    assert_clean(tla, Some("SPECIFICATION MCSpec\n"));
}

#[test]
fn transitive_primed_refs_hoist_predecessor_and_inline_partial_subaction() {
    let tla = r#"
---- MODULE TransitivePrime ----
EXTENDS Naturals
VARIABLE a, b
Helper(v) == IF a' = 1 THEN v + 1 ELSE v
SubStep == b' = Helper(b)
Init == a = 0 /\ b = 0
Step == a' = 1 /\ SubStep
Next == Step \/ UNCHANGED <<a, b>>
====
"#;
    assert_clean(tla, None);
}

#[test]
fn indexing_model_value_or_self_primed_var_migrates_to_demanded_runtime_error() {
    let etest4 = r#"
---- MODULE IndexModelVal ----
EXTENDS Naturals
CONSTANT A
VARIABLE x
Req == [mask |-> A]
Init == x = 1 /\ Req.mask[1] = 1
Next == UNCHANGED x
====
"#;
    assert_clean(etest4, Some("CONSTANT A = A\nINIT Init\nNEXT Next\n"));

    let etest6 = r#"
---- MODULE SelfPrime ----
EXTENDS Naturals
VARIABLE x
Init == x = [i \in {1, 2} |-> i]
Next == x' = [x EXCEPT ![1] = (x[2])']
====
"#;
    assert_clean(etest6, None);
}
