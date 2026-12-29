//! TLC treats model values as case-sensitive. Escaping a keyword, generating
//! a constant, or widening its storage must not merge or shadow two atoms.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[derive(Clone, Copy, Debug)]
enum Expected {
    Holds(u64, u64),
    InitialViolation,
    SwapViolation,
    Refused(&'static str),
}
use Expected::*;

fn assert_case(tla: &str, cfg: &str, expected: Expected) {
    for optimize in [true, false] {
        let result =
            migrate_str(tla, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        let context =
            format!("optimize={optimize}, expected {expected:?}\n{tla}\n{cfg}\n{}", result.code);
        if let Refused(reason) = expected {
            assert!(
                result.typecheck_errors.iter().any(|s| s.contains(reason)),
                "{context}\n{:?}",
                result.typecheck_errors
            );
            assert!(result.code.is_empty(), "{context}");
            continue;
        }
        assert!(result.typecheck_errors.is_empty(), "{context}\n{:?}", result.typecheck_errors);
        let program = spock_types::load("names.spock", &result.code, None).unwrap();
        assert_eq!(program.model.invariants.len(), 1, "{context}");
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty(), "{context}\n{:?}", report.unchecked);
        let counts = (report.distinct, report.generated);
        match (expected, &report.outcome) {
            (Holds(d, g), Outcome::Ok) => assert_eq!(counts, (d, g), "{context}"),
            (InitialViolation, Outcome::InvariantViolated { name, trace }) => {
                assert_eq!(name, "State::inv", "{context}");
                assert_eq!(counts, (1, 1), "{context}");
                assert_eq!(trace.len(), 1, "{context}");
            }
            (SwapViolation, Outcome::InvariantViolated { name, trace }) => {
                assert_eq!(name, "State::inv", "{context}");
                assert_eq!(counts, (2, 2), "{context}");
                assert_eq!(trace.len(), 2, "{context}");
                assert!(matches!((&trace[0].fields[..], &trace[1].fields[..]),
                    ([x, y], [next_x, next_y]) if x != y && next_x == y && next_y == x));
            }
            _ => panic!("{context}\n{report:?}"),
        }
    }
}
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

const SENTINELS: &str = r"---- MODULE Sentinels ----
EXTENDS FiniteSets, Integers
CONSTANTS Vals, None, NoValue
VARIABLES x, y
Init == x = None /\ y = NoValue
Next == UNCHANGED <<x,y>>
TypeOK == x \in Vals \cup {None, NoValue} /\ y \in Vals \cup {None, NoValue}
Inv == PRED
====";
const SENTINEL_CFG: &str = "CONSTANTS Vals = {a,b}\nNoValue = NoValue\nNone = None\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn assert_one_and_two_sentinels(model: &str, cfg: &str, expected: Expected) {
    let single = model.replace(", NoValue", "").replace("y = NoValue", "y = None");
    assert_case(&single, &cfg.replace("NoValue = NoValue\n", ""), expected);
    assert_case(model, cfg, expected);
}

#[test]
fn distinct_sentinels_keep_case_sensitive_model_values() {
    let model = SENTINELS
        .replace("NoValue", "NONE")
        .replace("PRED", r"x # y /\ y \notin Vals /\ Cardinality(Vals \cup {x,y}) = 4");
    let cfg = SENTINEL_CFG.replace("NoValue", "NONE").replace("{a,b}", "{mv_NONE,none_atom}");
    assert_case(&model, &cfg, Holds(1, 2));
}

#[test]
fn promoted_sentinels_do_not_shadow_domain_atoms() {
    let cfg = SENTINEL_CFG.replace("{a,b}", "{NONE,b}");
    for (pred, expected) in [
        (r"x \in Vals", InitialViolation),
        (r"x \notin Vals", Holds(1, 2)),
        (r"Cardinality(Vals \cup {None, NoValue}) = 4", Holds(1, 2)),
        (r"Cardinality(Vals \cup {None, NoValue}) = 3", InitialViolation),
        ("x # y", Holds(1, 2)),
    ] {
        assert_case(&SENTINELS.replace("PRED", pred), &cfg, expected);
    }
    let from_domain = SENTINELS
        .replace(r"x = None /\ y = NoValue", r"x \in Vals /\ y = None")
        .replace("PRED", "x # y");
    assert_case(&from_domain, &cfg, Holds(2, 4));
}

#[test]
fn promoted_constants_reserve_normalized_and_suffixed_atom_names() {
    let model = SENTINELS.replace("PRED", r"y \in Vals");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{NO_VALUE,b}");
    assert_case(&model, &cfg, InitialViolation);

    let alias = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Empty")
        .replace("x = None", "x = Empty")
        .replace("PRED", r"x \in Vals");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{EMPTY,b}\nEmpty = None");
    assert_case(&alias, &cfg, InitialViolation);

    let model = SENTINELS.replace("NoValue", "NONE").replace("PRED", r"x \in Vals \/ y \in Vals");
    let cfg = SENTINEL_CFG.replace("NoValue", "NONE").replace("{a,b}", "{NONE_,b}");
    assert_case(&model, &cfg, InitialViolation);
}

#[test]
fn promoted_bare_model_value_does_not_shadow_a_domain_atom() {
    let model = SENTINELS
        .replace("None, NoValue", "Other")
        .replace("x = None", "x = Other")
        .replace("y = NoValue", "y = Other")
        .replace("PRED", r"x \in Vals");
    let cfg = format!("CONSTANTS Vals = {{OTHER,b}}\nOther = other\n{CFG}CHECK_DEADLOCK FALSE\n");
    assert_case(&model, &cfg, InitialViolation);
}

#[test]
fn sentinel_domain_map_override_uses_the_renamed_constant() {
    let model = SENTINELS
        .replace("Integers", "Integers, TLC")
        .replace("CONSTANTS Vals", "CONSTANTS Vals, First, M")
        .replace("VARIABLES", "MCM == (First :> 1) @@ (a :> 2) @@ (b :> 3)\nVARIABLES");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{FIRST,a,b}\nFirst = a\nM <- MCM");
    // First and a are equal. @@ keeps the left binding for that key.
    assert_one_and_two_sentinels(&model.replace("PRED", "M[First] = 2"), &cfg, InitialViolation);
    assert_one_and_two_sentinels(&model.replace("PRED", "M[First] = 1"), &cfg, Holds(1, 2));
}

#[test]
fn sentinel_domain_string_constant_cannot_shadow_an_atom() {
    let model = SENTINELS
        .replace("x = None", r#"x = "none""#)
        .replacen("{None, NoValue}", r#"{None, NoValue} \cup {"none"}"#, 1)
        .replace("PRED", r"x \in Vals");
    assert_case(&model, &SENTINEL_CFG.replace("{a,b}", "{NONE,b}"), InitialViolation);
}

#[test]
fn sentinel_binding_overrides_refer_to_the_configured_atom() {
    let model = SENTINELS
        .replace("Integers", "Integers, TLC")
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Leader, M, S")
        .replace("VARIABLES", "MCM == (P1 :> 1) @@ (b :> 2)\nMCS == {P1}\nVARIABLES");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{P1,b}\nLeader = P1\nM <- MCM\nS <- MCS");
    for (pred, expected) in [
        (r"M[Leader] = 1 /\ Leader \in S", Holds(1, 2)),
        (r"M[Leader] = 2 \/ Leader \notin S", InitialViolation),
    ] {
        assert_one_and_two_sentinels(&model.replace("PRED", pred), &cfg, expected);
    }
}

#[test]
fn sentinel_binding_range_bounds_refer_to_the_integer() {
    for (domain, decl) in [("Ballot", ", Ballot"), ("Nat", "")] {
        let model = SENTINELS
            .replace("CONSTANTS Vals", &format!("CONSTANTS Vals, K{decl}"))
            .replace("VARIABLES", &format!("MCK == 5\nMC{domain} == 0..K\nVARIABLES"));
        for binding in ["K = 5", "K <- MCK"] {
            let cfg = SENTINEL_CFG
                .replace("{a,b}", &format!("{{K,b}}\n{binding}\n{domain} <- MC{domain}"));
            let pred = format!(r"5 \in {domain} /\ 6 \notin {domain} /\ Cardinality(Vals) = 2");
            assert_one_and_two_sentinels(&model.replace("PRED", &pred), &cfg, Holds(1, 2));
        }
    }
}

#[test]
fn sentinel_binding_escaped_keyword_is_distinct_from_its_neighbor() {
    let cfg = SENTINEL_CFG.replace("{a,b}", "{any,any_v}");
    for (size, expected) in [(1, InitialViolation), (2, Holds(1, 2))] {
        let pred = format!("Cardinality(Vals) = {size}");
        assert_one_and_two_sentinels(&SENTINELS.replace("PRED", &pred), &cfg, expected);
    }
}

#[test]
fn sentinel_binding_nested_sets_use_the_same_atom_names() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Leader, Q")
        .replace("PRED", r"Vals \in Q /\ Leader \in Vals /\ Cardinality(Vals) = 2");
    for (leader, other) in [("P1", "p1_atom"), ("any", "any_v")] {
        let values = format!("{{{leader},{other}}}");
        let cfg = SENTINEL_CFG
            .replace("{a,b}", &format!("{values}\nLeader = {leader}\nQ = {{{values}}}"));
        assert_one_and_two_sentinels(&model, &cfg, Holds(1, 2));
    }
}

#[test]
fn sentinel_binding_refuses_conflicting_assignments() {
    let cfg = SENTINEL_CFG.replace("None = None", "None = None\nNone = NoValue");
    assert_case(&SENTINELS.replace("PRED", "x = y"), &cfg, Refused("ambiguous model value for"));
}

#[test]
fn sentinel_alias_keeps_a_constant_named_like_the_sentinel() {
    let model = r"---- MODULE SentinelAlias ----
EXTENDS FiniteSets
CONSTANTS Vals, none, Alias, NONE
MCAlias == none
VARIABLE x
Init == x = NONE
Next == UNCHANGED x
TypeOK == x \in Vals \cup {NONE}
Inv == Alias = none
====";
    let cfg = format!(
        "CONSTANTS Vals = {{a,b}}\nnone = a\nAlias <- MCAlias\nNONE = NONE\n{CFG}CHECK_DEADLOCK FALSE\n"
    );
    assert_case(model, &cfg, Holds(1, 2));
}

#[test]
fn sentinel_alias_keeps_a_constant_named_like_an_unused_model_value() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Foo, Alias, Unused")
        .replace("VARIABLES", "MCAlias == Foo\nVARIABLES")
        .replace("PRED", "Alias = Foo");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{a,b}\nFoo = a\nAlias <- MCAlias\nUnused = FOO");
    assert_one_and_two_sentinels(&model, &cfg, Holds(1, 2));
}

#[test]
fn colliding_string_labels_decode_both_states_of_the_counterexample() {
    use spock_engine::Value;
    use std::collections::BTreeMap;
    let source = r#"---- MODULE Spelling ----
CONSTANT Vals
VARIABLE x
TypeOK == x \in {"None"} \cup (Vals \cup {"NONE"})
Init == x = "NONE"
Next == x' = "None"
Inv == x # "None"
===="#;
    let cfg = "CONSTANT Vals = {NONE,none_atom,b}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for optimize in [false, true] {
        let migrated =
            migrate_str(source, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        assert!(
            migrated.typecheck_errors.is_empty(),
            "{:?}\n{}",
            migrated.typecheck_errors,
            migrated.code
        );
        let metadata = migrated
            .optimizations_applied
            .iter()
            .find_map(|line| line.strip_prefix("string-atom labels: "))
            .unwrap();
        let labels: BTreeMap<String, Vec<(String, String)>> =
            serde_json::from_str(metadata).unwrap();
        let program = spock_types::load("labels.spock", &migrated.code, None).unwrap();
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert!(report.unchecked.is_empty());
        let Outcome::InvariantViolated { trace, .. } = report.outcome else {
            panic!("{report:?}\n{}", migrated.code)
        };
        assert_eq!(trace.len(), 2);
        for (state, source) in trace.iter().zip(["NONE", "None"]) {
            let [Value::Ctor(_, _, fields)] = state.fields.as_slice() else { panic!("{state:?}") };
            let [atom @ Value::Atom(id, _)] = fields.as_slice() else { panic!("{state:?}") };
            let emitted = atom.show(&program);
            let decoded = labels[&program.def(*id).name]
                .iter()
                .find_map(|(label, name)| (name == &emitted).then_some(label.as_str()));
            assert_eq!(decoded, Some(source), "{labels:?}\n{}", migrated.code);
        }
    }
}

#[test]
fn an_escaped_atom_keeps_its_distinct_source_constant_for_graph_replay() {
    // The DOT comparison joins the original config and compiled binding by
    // the constant name. NOBODY is a constant, nobody_atom is the atom.
    let tla = SENTINELS.replace("NoValue", "NOBODY").replace("PRED", r"x # y /\ y \notin Vals");
    let cfg = SENTINEL_CFG.replace("NoValue", "NOBODY");
    assert_case(&tla, &cfg, Holds(1, 2));
    for optimize in [false, true] {
        let output =
            migrate_str(&tla, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                .unwrap();
        let p = spock_types::load("names.spock", &output.code, None).unwrap();
        let binding = p.consts.iter().find(|b| b.name == "NOBODY");
        assert!(binding.is_some(), "{}", output.code);
        assert!(output.code.contains("const NOBODY = nobody_atom;"), "{}", output.code);
    }
}

#[test]
fn distinct_sentinels_in_separate_domains() {
    let model = SENTINELS.replace("CONSTANTS Vals", "CONSTANTS Vals, Nodes").replace(
        r"Vals \cup {None, NoValue} /\ y \in Vals \cup {None, NoValue}",
        r"Vals \cup {None} /\ y \in Nodes \cup {NoValue}",
    );
    let cfg = SENTINEL_CFG.replace("Vals =", "Nodes = {c,d}\nVals =");
    assert_case(&model.replace("PRED", "x = y"), &cfg, InitialViolation);
    let pred =
        r"Cardinality({x,y}) = 2 /\ x \notin Nodes \cup {NoValue} /\ y \notin Vals \cup {None}";
    assert_case(&model.replace("PRED", pred), &cfg, Holds(1, 2));
    let swap = model.replace("UNCHANGED <<x,y>>", r"x' = y /\ y' = x").replace("PRED", "x = None");
    assert_case(&swap, &cfg, Expected::SwapViolation);
}

#[test]
fn sentinel_binding_reserves_bare_values_before_renaming() {
    let model = SENTINELS
        .replace("CONSTANTS Vals", "CONSTANTS Vals, Other")
        .replace("y = NoValue", "y = Other")
        .replace("{None, NoValue}", "{None, NoValue, Other}");
    let cfg = SENTINEL_CFG.replace("{a,b}", "{a,None}\nOther = none_atom");
    for (pred, expected) in [
        ("x = y", InitialViolation),
        (r"y \in Vals", InitialViolation),
        (r"Cardinality(Vals \cup {None, NoValue, Other}) = 3", InitialViolation),
        (r"Cardinality(Vals \cup {None, NoValue, Other}) = 4", Holds(1, 2)),
    ] {
        assert_case(&model.replace("PRED", pred), &cfg, expected);
    }
}

#[test]
fn promoted_domain_can_already_contain_a_sentinel() {
    let model = SENTINELS.replace(
        "PRED",
        r"x \in Vals /\ y \notin Vals /\ x # y /\ Cardinality(Vals \cup {None, NoValue}) = 3",
    );
    assert_case(&model, &SENTINEL_CFG.replace("{a,b}", "{a,None}"), Holds(1, 2));
}

#[test]
fn singleton_extensions_of_one_domain_still_compare_as_distinct_atoms() {
    let model =
        SENTINELS.replacen("{None, NoValue}", "{None}", 1).replace("{None, NoValue}", "{NoValue}");
    assert_case(&model.replace("PRED", "x = y"), SENTINEL_CFG, InitialViolation);
    assert_case(&model.replace("PRED", "x # y"), SENTINEL_CFG, Holds(1, 2));
}
