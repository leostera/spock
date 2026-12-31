use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

fn run(value: &str, next: &str, inv: &str, error: bool) {
    let source = format!(
        r"---- MODULE Typed ----
EXTENDS Integers
CONSTANTS First, Other, k, A_2
VARIABLE n, x
Init == n = 0 /\ x = {value}
Next == n < 9 /\ n' = n + 1 /\ x' = {next}
Inv == n < 7 \/ ({inv})
===="
    );
    let config = "CONSTANTS First = A_1 Other = B_1 k = k A_2 = A_2\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv";
    for optimize in [true, false] {
        let model =
            migrate_str(&source, Some(config), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        assert!(model.typecheck_errors.is_empty(), "{:?}\n{}", model.typecheck_errors, model.code);
        let program = spock_types::load("typed.spock", &model.code, None).unwrap();
        let result = check(&program, &Options::exact());
        match result.outcome {
            Outcome::Error { trace, .. } if error => assert_eq!(trace.len(), 8),
            Outcome::Ok if !error => assert_eq!(result.distinct, 10),
            other => panic!("{other:?}\n{}", model.code),
        }
    }
}

#[test]
fn compare_dynamic_types_when_demanded() {
    run("First", "IF n = 5 THEN Other ELSE x", "x # First", true);
    run("First", "IF x = First THEN A_2 ELSE First", "x = Other", true);
    run("First", "x", "x # A_2", false);
    run("k", "x", "x # First", false);
    run("First", "x", "TRUE \\/ x = Other", false);
}

#[test]
fn unsorted_literal_membership_stops_on_the_first_hit() {
    run("Other", "x", r"x \notin {First, k}", true);
    run("Other", "x", r"x \in {Other, First}", false);
    run("Other", "x", r"x \in {First, Other}", true);
}

#[test]
fn typed_model_values_from_configured_sets_and_untyped_literal_members() {
    for predicate in [r"x # Other", r"x \in {Other, y}"] {
        let source = format!(
            r"---- MODULE Sets ----
CONSTANTS Nodes, Names, Other
VARIABLES x, y
Init == x \in Nodes /\ y \in Names
Next == UNCHANGED <<x, y>>
Inv == {predicate}
===="
        );
        let cfg =
            "CONSTANTS Nodes = {A_1} Names = {k} Other = B_1\nINIT Init\nNEXT Next\nINVARIANT Inv";
        let m = migrate_str(&source, Some(cfg), &MigrateOptions::default()).unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        let program = spock_types::load("sets.spock", &m.code, None).unwrap();
        let result = check(&program, &Options::exact());
        assert!(
            matches!(result.outcome, Outcome::Error { .. }),
            "{:?}\n{}",
            result.outcome,
            m.code
        );
    }
}

#[test]
fn configured_atom_renaming_preserves_tags_of_unnamed_peers() {
    // A scalar alias renames A_1 to a_1_atom in the carrier. Only the
    // original spelling determines its tag. A_2 has no scalar name.
    let source = r"---- MODULE Aliased ----
CONSTANTS Nodes, First, Other
VARIABLE x
Init == x \in Nodes
Next == UNCHANGED x
Inv == x = First \/ x # Other
====";
    for (nodes, first, other, error) in [
        ("A_1,A_2", "A_1", "B_1", true),
        ("A_1,A_2", "A_2", "a_3", true),
        ("A_1,A_2", "A_1", "A_3", false),
        ("A_1,k", "A_1", "B_1", false),
        ("K,M", "K", "B_1", false),
    ] {
        let cfg = format!(
            "CONSTANTS Nodes = {{{nodes}}} First = {first} Other = {other}\nINIT Init\nNEXT Next\nINVARIANT Inv"
        );
        for optimize in [true, false] {
            let m =
                migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            let program = spock_types::load("aliases.spock", &m.code, None).unwrap();
            let result = check(&program, &Options::exact());
            assert!(result.unchecked.is_empty());
            match result.outcome {
                Outcome::Error { trace, .. } if error => assert_eq!(trace.len(), 1),
                Outcome::Ok if !error => assert_eq!(result.distinct, 2),
                other => panic!("{other:?}\n{cfg}\n{}", m.code),
            }
        }
    }
}

#[test]
fn comparing_an_atom_to_a_set_preserves_demanded_errors() {
    let source = r"---- MODULE CompareSet ----
EXTENDS Integers
CONSTANTS Plain, Tagged
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Good == Plain # {1,2} /\ {} # Plain /\ (x = 0 \/ Tagged = {1})
Bad == {1,2} = Plain
TaggedError == {1} # Tagged
Partial == Plain # {1 \div x}
====";
    for optimize in [true, false] {
        for name in ["Good", "Bad", "TaggedError", "Partial"] {
            let cfg =
                format!("CONSTANTS Plain = K Tagged = A_1\nINIT Init\nNEXT Next\nINVARIANT {name}");
            let m =
                migrate_str(source, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            let p = spock_types::load("compare_set.spock", &m.code, None).unwrap();
            let result = check(&p, &Options::exact());
            assert!(result.unchecked.is_empty());
            assert!(
                matches!(
                    (name, &result.outcome),
                    ("Good", Outcome::Ok)
                        | ("Bad", Outcome::InvariantViolated { .. })
                        | ("TaggedError" | "Partial", Outcome::Error { .. })
                ),
                "{name}: {:?}\n{}",
                result.outcome,
                m.code
            );
        }
    }
}

#[test]
fn typed_tuple_membership_tests_fields_and_candidates_in_order() {
    for (predicate, error) in [
        // The successful disjunct after the test cannot hide a demanded error.
        (r"{<<1,x>>} \in SUBSET {<<1,k>>, <<1,First>>} \/ TRUE", true),
        (r"{<<1,x>>} \notin SUBSET {<<1,First>>, <<1,x>>}", true),
        (r"{<<1,x>>} \subseteq {<<1,First>>, <<1,x>>}", true),
        (r"<<1,x>> \in {<<1,First>>, <<1,x>>}", true),
        (r"<<1,x>> = <<1,First>> \/ TRUE", true),
        // Mismatched tuple prefixes and earlier hits skip the bad comparison.
        (r"<<1,x>> # <<0,First>>", false),
        (r"{<<1,x>>} \notin SUBSET {<<0,First>>, <<1,k>>}", false),
        (r"{<<1,x>>} \in SUBSET {<<1,x>>, <<1,First>>}", false),
        (r"TRUE \/ {<<1,x>>} \in SUBSET {<<1,First>>}", false),
        // Construct all literal members before probing any of them.
        (r"{<<1,x>>} \in SUBSET {<<1,x>>, <<1 \div (n-7),First>>}", true),
    ] {
        run("Other", "x", predicate, error);
    }
}

#[test]
fn typed_union_probes_the_left_literal_only_when_inserting() {
    let cfg = "CONSTANTS First = A_1 Other = B_1 k = k\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv";
    for (union, count) in [
        (r"{y[1],k} \cup {x[1]}", None),
        (r"{k,x[1]} \cup {y[1]}", None),
        (r"{k,x[1]} \cup {x[1]}", Some(2)),
        (r"{y[1],k} \cup {y[1]}", Some(2)),
        (r"{y[1]} \cup {y[1]}", Some(1)),
        (r"IF n = 7 THEN {y[1],k} \cup {x[1]} ELSE {x[1]}", Some(1)),
    ] {
        let source = format!(
            r"---- MODULE UnionProbe ----
EXTENDS Integers, FiniteSets
CONSTANTS First, Other, k
VARIABLE n, x, y, s
Init == n = 0 /\ x = <<Other, 1>> /\ y = <<First, 1>> /\ s = {{}}
Next == n < 9 /\ n' = n + 1 /\ UNCHANGED <<x,y>>
        /\ s' = IF n = 6 THEN {union} ELSE s
Inv == n < 7 \/ Cardinality(s) = {}
====",
            count.unwrap_or(3)
        );
        for optimize in [true, false] {
            let m =
                migrate_str(&source, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
            let program = spock_types::load("union.spock", &m.code, None).unwrap();
            let result = check(&program, &Options::exact());
            assert!(result.unchecked.is_empty());
            match result.outcome {
                Outcome::Error { trace, .. } if count.is_none() => assert_eq!(trace.len(), 7),
                Outcome::Ok if count.is_some() => assert_eq!(result.distinct, 10),
                other => panic!("{other:?}\n{union}\n{}", m.code),
            }
        }
    }
}

#[test]
fn a_configured_string_is_distinct_from_a_model_value_with_the_same_spelling() {
    let tla = r#"
---- MODULE ConfiguredMembership ----
CONSTANTS Missing, Values
VARIABLE x
Init == x = FALSE
Next == UNCHANGED x
Absent == Missing \notin Values
Present == Missing \in Values
Literal == "X" \notin Values
Guarded == ~x \/ Missing \in Values
====
"#;
    for optimize in [true, false] {
        for atoms in ["X, Y", "X_1, X_2"] {
            for inv in ["Absent", "Present", "Literal", "Guarded"] {
                let cfg = format!(
                    "CONSTANTS Missing = \"X\" Values = {{{atoms}}}\nINIT Init\nNEXT Next\nINVARIANT {inv}\n"
                );
                let opts = MigrateOptions { optimize, ..Default::default() };
                let result = migrate_str(tla, Some(&cfg), &opts).unwrap();
                assert!(
                    result.typecheck_errors.is_empty(),
                    "{:?}\n{}",
                    result.typecheck_errors,
                    result.code
                );
                let program =
                    spock_types::load("configured_membership.spock", &result.code, None).unwrap();
                let report = check(&program, &Options::exact());
                assert!(report.unchecked.is_empty());
                match (inv, atoms, &report.outcome) {
                    ("Guarded", _, Outcome::Ok) => (),
                    (_, "X_1, X_2", Outcome::Error { .. }) if inv != "Guarded" => (),
                    ("Present", "X, Y", Outcome::InvariantViolated { trace, .. }) => {
                        assert_eq!(trace.len(), 1)
                    }
                    ("Absent" | "Literal", "X, Y", Outcome::Ok) => (),
                    _ => panic!("{cfg}\n{:?}\n{}", report.outcome, result.code),
                }
            }
        }
    }
}
