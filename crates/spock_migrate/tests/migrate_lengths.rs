use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const MODEL: &str = r"---- MODULE Lengths ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x = 0 \/ (PRED)
====";
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

fn outcome(model: &str, optimize: bool) -> Result<Outcome, Vec<String>> {
    let r =
        migrate_str(model, Some(CFG), &MigrateOptions { optimize, ..Default::default() }).unwrap();
    if !r.typecheck_errors.is_empty() {
        return Err(r.typecheck_errors);
    }
    let program = spock_types::load("lengths.spock", &r.code, None).unwrap();
    let report = check(
        &program,
        &Options { workers: 1, max_memory_bytes: Some(200000000), ..Options::exact() },
    );
    assert!(report.unchecked.is_empty());
    Ok(report.outcome)
}

#[test]
fn map_size_cannot_stand_in_for_sequence_length_or_set_size() {
    let mut wrong = Vec::new();
    for pred in [
        r"LET z == [i \in {1,3} |-> i] IN Len(z) = 2",
        r"LET z == [i \in {1,3} |-> i] IN Cardinality(z) = 2",
        r"Len(IF x = 1 THEN [i \in {1,3} |-> i] ELSE [i \in {1,2} |-> i]) = 2",
        r"Len(CASE x = 1 -> [i \in {1,3} |-> i] [] OTHER -> [i \in {1,2} |-> i]) = 2",
        r"Len(CHOOSE z \in {[i \in {1,3} |-> i]} : TRUE) = 2",
        r"Len([j \in {1} |-> [i \in {1,3} |-> i]][1]) = 2",
    ] {
        for optimize in [true, false] {
            if let Ok(result) = outcome(&MODEL.replace("PRED", pred), optimize)
                && !matches!(result, Outcome::Error { .. })
            {
                wrong.push((pred, optimize, result));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}

#[test]
fn valid_indirect_lengths_still_check() {
    for pred in
        [r"LET z == [i \in 1..2 |-> i] IN Len(z) = 2", "LET z == {1,3} IN Cardinality(z) = 2"]
    {
        for optimize in [true, false] {
            assert_eq!(outcome(&MODEL.replace("PRED", pred), optimize).unwrap(), Outcome::Ok);
        }
    }
}

#[test]
fn unused_action_length_does_not_demand_the_map_domain() {
    let model = MODEL
        .replace("PRED", "TRUE")
        .replace("Next == ", r"Next == LET z == Len([i \in {1,3} |-> i]) IN ");
    for optimize in [true, false] {
        assert_eq!(outcome(&model, optimize).unwrap(), Outcome::Ok);
    }
}

#[test]
fn lengths_follow_the_result_type_through_bindings_and_branches() {
    for (value, len) in [
        (r#"LET s == "abc" IN Len(s)"#, 3),
        (r#"Len(LET a == "a" b == a \o "bc" IN b)"#, 3),
        (r#"Len(IF x = 0 THEN "ab" ELSE "cd")"#, 2),
        (r#"Len(CASE x = 0 -> "ab" [] OTHER -> "cd")"#, 2),
        (r"LET a == [i \in {2,1,2} |-> i] b == a IN Len(b)", 2),
        (r"Len(LET a == [i \in 1..2 |-> i] b == a IN b)", 2),
        (r"Len(CHOOSE z \in {[i \in {1,2} |-> i]} : TRUE)", 2),
        (r"Len([j \in {1} |-> [i \in 1..2 |-> i]][1])", 2),
        (r"Len(TLCEval([i \in {2,1} |-> i]))", 2),
        (r"Len(LET a == [i \in {1,2} |-> i + 1] b == a IN b)", 2),
        (r"LET a == [i \in {1,2} |-> i > 0] IN Len(a)", 2),
        ("LET f == (1 :> 5) @@ (2 :> 6) IN Len(f)", 2),
        ("LET a == (1 :> 4) IN Len(a)", 1),
        (r"Len([k \in {b \in BOOLEAN : FALSE} |-> k])", 0),
        (r#"Len([k \in {"abc"} \ {"abc"} |-> 1])"#, 0),
    ] {
        for optimize in [true, false] {
            let run = |n| outcome(&MODEL.replace("PRED", &format!("({value}) = {n}")), optimize);
            assert_eq!(run(len), Ok(Outcome::Ok), "{value}");
            assert!(
                matches!(run(len + 1), Ok(Outcome::InvariantViolated { trace, .. }) if trace.len() == 2),
                "{value}"
            );
        }
    }
}

#[test]
fn sparse_aliases_fail_when_demanded_and_keep_map_indexing() {
    for optimize in [true, false] {
        for operand in ["a", "TLCEval(a)"] {
            let pred = format!(
                r"LET a == [i \in {{1,3}} |-> i] IN a[3] = 3 /\ (GUARD \/ Len({operand}) = 2)"
            );
            let run =
                |guard| outcome(&MODEL.replace("PRED", &pred.replace("GUARD", guard)), optimize);
            assert_eq!(run("x = 1"), Ok(Outcome::Ok));
            assert!(matches!(run("x = 0"), Ok(Outcome::Error { .. })));
        }
        for operand in [r"[k \in {b \in BOOLEAN : TRUE} |-> k]", r#"[k \in {"abc"} |-> 1]"#] {
            let model = MODEL.replace("PRED", &format!("Len({operand}) = 1"));
            assert!(matches!(outcome(&model, optimize), Ok(Outcome::Error { .. })));
        }
        let action = MODEL.replace("PRED", "TRUE").replace(
            "Next == x' = 1 - x",
            r"Next == LET z == [i \in {1,3} |-> i] n == Len(z) IN x' = n",
        );
        assert!(matches!(outcome(&action, optimize), Ok(Outcome::Error { .. })));
    }
}

#[test]
fn cardinality_identifies_the_map_behind_a_sequence_alias() {
    let model = MODEL.replace("PRED", r"LET s == [i \in 1..2 |-> i] IN Cardinality(s) = 2");
    for optimize in [true, false] {
        let errors = outcome(&model, optimize).unwrap_err();
        assert!(
            errors.iter().any(|e| e.contains("Cardinality") && e.contains("Map")),
            "{errors:?}"
        );
    }
}

#[test]
fn tlc_eval_preserves_the_domain_of_the_size_operand() {
    for optimize in [true, false] {
        let run = |pred| outcome(&MODEL.replace("PRED", pred), optimize);
        assert_eq!(run("Cardinality(TLCEval({1,3})) = 2"), Ok(Outcome::Ok));
        assert!(matches!(
            run(r"Len(TLCEval([i \in {1,3} |-> i])) = 2"),
            Ok(Outcome::Error { trace, .. }) if trace.len() == 2
        ));
        let errors = run(r"Cardinality(TLCEval([i \in {1,3} |-> i])) = 2").unwrap_err();
        assert!(
            errors.iter().any(|e| e.contains("Cardinality") && e.contains("Map")),
            "{errors:?}"
        );
    }
}
