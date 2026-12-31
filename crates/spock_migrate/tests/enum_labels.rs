use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

#[test]
fn imported_labels_record_the_original_spelling_and_type() {
    let source = r#"
---- MODULE Labels ----
Colors == {"red", "blue"}
Modes == {"Red", "amber"}
VARIABLE color, mode
Init == /\ color \in Colors
        /\ mode \in Modes
Next == UNCHANGED <<color, mode>>
====
"#;
    let out =
        migrate_str(source, Some("INIT Init\nNEXT Next\n"), &MigrateOptions::default()).unwrap();
    assert!(out.typecheck_errors.is_empty(), "{:?}", out.typecheck_errors);
    let json = out
        .optimizations_applied
        .iter()
        .find_map(|s| s.strip_prefix("string-set labels: "))
        .unwrap();
    let labels: std::collections::BTreeMap<String, Vec<(String, String)>> =
        serde_json::from_str(json).unwrap();
    assert!(labels["Colors"].contains(&("red".into(), "Red".into())));
    assert!(labels["Modes"].contains(&("Red".into(), "Red".into())));
}

#[test]
fn string_set_enums_preserve_tla_string_order() {
    let source = r#"
---- MODULE StringOrder ----
VARIABLE x
Init == x \in {"none", "scheduled", "manual"}
Next == UNCHANGED x
Inv == x = "none"
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let out = migrate_str(source, Some(cfg), &MigrateOptions::default()).unwrap();
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    let json = out
        .optimizations_applied
        .iter()
        .find_map(|s| s.strip_prefix("string-set labels: "))
        .unwrap();
    let labels: std::collections::BTreeMap<String, Vec<(String, String)>> =
        serde_json::from_str(json).unwrap();
    let raw_order: Vec<&str> = labels["X"].iter().map(|(raw, _)| raw.as_str()).collect();
    assert_eq!(raw_order, vec!["manual", "none", "scheduled"]);
    let program = spock_types::load("string_order.spock", &out.code, None).unwrap();
    let report = spock_engine::check(&program, &spock_engine::Options::exact());
    match report.outcome {
        spock_engine::Outcome::InvariantViolated { trace, .. } => {
            assert_eq!(trace.len(), 1);
            match &trace[0].fields[0] {
                spock_engine::Value::Ctor(def_id, ctor, args) => {
                    assert!(args.is_empty());
                    match &program.def(*def_id).kind {
                        spock_ir::TypeDefKind::Variant(ctors) => {
                            assert_eq!(ctors[*ctor as usize].name, "Manual");
                        }
                        other => panic!("expected Variant typedef, got {other:?}"),
                    }
                }
                other => panic!("expected Ctor value for x, got {other:?}"),
            }
        }
        other => panic!("expected InvariantViolated with Manual first, got {other:?}"),
    }
}

#[test]
fn enum_metadata_keeps_dangerous_text_in_one_log_line() {
    use spock_migrate::{
        cfg::parse_cfg, emit::emit_spock, infer::EnumDef, infer::infer_module, parse::parse_tla,
    };
    let module =
        parse_tla("---- MODULE Toy ----\nVARIABLE x\nInit == x = 1\nNext == UNCHANGED x\n====")
            .unwrap();
    let raw = "\"\n  - diagnostics:\r\u{1b}[31m\u{0085}\u{2028}\u{2029}";
    let cfg = parse_cfg("INIT Init\nNEXT Next\n").unwrap();
    let mut env = infer_module(&module, &cfg);
    env.enums.insert(
        "Text".into(),
        EnumDef {
            name: "Text".into(),
            variants: vec![(raw.into(), "Red".into()), ("green".into(), "Green".into())],
        },
    );
    let out = emit_spock(&module, &cfg, &env, &Default::default());
    let json = out
        .optimizations_applied
        .iter()
        .find_map(|s| s.strip_prefix("string-set labels: "))
        .unwrap();
    assert!(!json.contains(|c: char| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}')));
    let values: serde_json::Value = serde_json::from_str(json).unwrap();
    assert_eq!(values["Text"], serde_json::json!([[raw, "Red"], ["green", "Green"]]));
}

#[test]
fn a_sentinel_name_is_available_only_for_unambiguous_option_traces() {
    let source = r"---- MODULE Pending ----
CONSTANTS Vals, Nil, Other
VARIABLE v
Init == v = Nil
Next == v' \in Vals
TypeOK == v \in Vals \cup {Nil}
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTANTS\n  Vals = {v1}\n  Nil = Nil\n  Other = Other\n";
    for (other, expected) in [("Other", vec!["sentinel name: Nil"]), ("NoVal", vec![])] {
        let source = source.replace("Other", other);
        let cfg = cfg.replace("Other", other);
        let out = migrate_str(&source, Some(&cfg), &MigrateOptions::default()).unwrap();
        let labels: Vec<_> = out
            .optimizations_applied
            .iter()
            .filter(|l| l.starts_with("sentinel name:"))
            .map(String::as_str)
            .collect();
        assert_eq!(labels, expected, "{:?} {}", out.optimizations_applied, out.code);
    }
}

#[test]
fn normalized_enum_names_do_not_merge_distinct_tla_strings() {
    let source = r#"---- MODULE TokensTest ----
EXTENDS FiniteSets
VARIABLE token
Tokens == {"(", ")", "[", "]", "Empty2", "a-b", "aB"}
Init == token \in Tokens
Next == UNCHANGED token
Good == Cardinality(Tokens) = 7
Bad == token # ")"
===="#;
    for optimize in [true, false] {
        for invariant in ["Good", "Bad"] {
            let out = migrate_str(
                source,
                Some(&format!("INIT Init NEXT Next INVARIANT {invariant}")),
                &MigrateOptions { optimize, ..Default::default() },
            )
            .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let p = spock_types::load("tokens.spock", &out.code, None).unwrap();
            let verdict = check(&p, &Options::exact()).outcome;
            if invariant == "Good" {
                assert_eq!(verdict, Outcome::Ok);
            } else {
                assert!(matches!(verdict, Outcome::InvariantViolated { .. }), "{verdict:?}");
            }
        }
    }
}

#[test]
fn late_string_domains_keep_both_case_sensitive_labels() {
    let source = r#"
---- MODULE LateLabels ----
VARIABLE x
Init == \E r \in {"A", "a"} : x = [selector |-> r]
Next == \E r \in {"Other", "*"} :
          LET b == x.selector # "a" IN IF b THEN x' = x ELSE UNCHANGED x
Bad == x.selector = "a"
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Bad\n";
    let module = spock_migrate::parse::parse_tla(source).unwrap();
    let config = spock_migrate::cfg::parse_cfg(cfg).unwrap();
    let env = spock_migrate::infer::infer_module(&module, &config);
    // Inspect the optimized layout before any retry using plain strings.
    let labels = &env.enums["Elem"].variants;
    assert!(labels.windows(2).all(|pair| pair[0].0 < pair[1].0), "{labels:?}");
    assert!(labels.contains(&("A".into(), "A".into())));
    assert!(labels.contains(&("a".into(), "A2".into())));
    for optimize in [true, false] {
        for valid in [true, false] {
            let control = if valid {
                source.replace("Bad == x.selector = \"a\"", "Bad == x = x")
            } else {
                source.to_owned()
            };
            let out = migrate_str(
                &control,
                Some(cfg),
                &MigrateOptions { optimize, ..Default::default() },
            )
            .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}", out.typecheck_errors);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let program = spock_types::load("labels.spock", &out.code, None).unwrap();
            let report = check(&program, &Options::exact());
            if valid {
                assert_eq!(report.outcome, Outcome::Ok);
                assert_eq!(report.distinct, 2);
            } else {
                assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }));
            }
        }
    }
}
