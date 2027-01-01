//! File migration must account for the whole input, including modules that supply all behavior.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, MigrateResult, migrate_file};
use std::fs;
use std::path::PathBuf;

struct Modules(PathBuf);

impl Modules {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("spock_import_{name}_{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, name: &str, body: &str) {
        fs::write(self.0.join(format!("{name}.tla")), body).unwrap();
    }

    fn migrate(&self) -> Result<MigrateResult, String> {
        migrate_file(&self.0.join("Wrapper.tla"), None, &MigrateOptions::default())
    }

    fn rejects(&self, missing: &str) {
        match self.migrate() {
            Ok(result) => panic!("migration omitted {missing}: {}", result.code),
            Err(error) => assert!(error.contains(missing), "expected {missing} in {error}"),
        }
    }
}

impl Drop for Modules {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn entry_module_must_match_its_file_stem() {
    let files = Modules::new("entry_name");
    files.write("Wrapper", COUNTER);
    files.rejects("expected MODULE Wrapper, found Counter");
    files.write("Wrapper", &COUNTER.replace("MODULE Counter", "MODULE Wrapper"));
    files.migrate().unwrap();
}

#[test]
fn direct_aliases_need_a_visible_target_even_when_unused() {
    let migrate = |defs: &str| {
        let src = format!(
            "---- MODULE Aliases ----\nVARIABLE x\n{defs}\nInit == x = 0\nNext == x' = x\n===="
        );
        spock_migrate::migrate_str(&src, Some("INIT Init NEXT Next"), &MigrateOptions::default())
    };
    for defs in [
        "A == A",
        "A == B\nB == A",
        "A == B\nB == C\nC == A",
        "A == B\nB == 1",
        "A == B\nRECURSIVE B\nB == 1",
    ] {
        let error = migrate(defs).unwrap_err();
        assert!(error.contains("before its declaration"), "{defs}: {error}");
    }
    for defs in ["B == 1\nA == B", "RECURSIVE B\nA == B\nB == 1", "A(B) == B\nB == 1"] {
        let result = migrate(defs).unwrap();
        assert!(result.typecheck_errors.is_empty(), "{}", result.code);
    }
}

#[test]
fn config_values_do_not_hide_incompatible_symbol_declarations() {
    let migrate = |declarations: &str, cfg| {
        let src = format!(
            "---- MODULE Collision ----\n{declarations}\nInit == x = 0\nNext == x' = x\n===="
        );
        spock_migrate::migrate_str(&src, Some(cfg), &MigrateOptions::default())
    };
    for decl in ["VARIABLE x\nCONSTANT x", "CONSTANT x\nVARIABLE x"] {
        for cfg in ["INIT Init NEXT Next", "INIT Init NEXT Next CONSTANT x = 2"] {
            let e = migrate(decl, cfg).unwrap_err();
            assert!(e.contains("constant x"), "{e}");
        }
    }
    let cfg = "INIT Init NEXT Next CONSTANT N = 2";
    let err = migrate("VARIABLE x\nCONSTANT N\nN == 1", cfg).unwrap_err();
    assert!(err.contains("constant N"), "{err}");
    let cfg = "INIT Init NEXT Next";
    assert!(migrate("VARIABLE x\nx == 1", cfg).is_err());
    for declarations in ["VARIABLE x\nVARIABLE x", "VARIABLES x, x"] {
        let result = migrate(declarations, cfg).unwrap();
        let program = spock_types::load("dup.spock", &result.code, None).unwrap();
        let report = check(&program, &Options { workers: 1, ..Options::exact() });
        assert_eq!(report.outcome, Outcome::Ok);
        assert_eq!((report.distinct, report.generated), (1, 2));
    }
}

const COUNTER: &str = r#"
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Zero == x = 0
====
"#;

#[test]
fn missing_extends_cannot_erase_the_entire_transition_system() {
    let files = Modules::new("extends");
    files.write("Wrapper", "---- MODULE Wrapper ----\nEXTENDS Counter\n====");
    fs::write(files.0.join("Wrapper.cfg"), "INIT Init\nNEXT Next\nINVARIANT Zero\n").unwrap();
    files.rejects("Counter");

    files.write("Counter", COUNTER);
    let migration = files.migrate().unwrap();
    assert!(migration.typecheck_errors.is_empty(), "{}", migration.code);
    let program = spock_types::load("wrapper.spock", &migration.code, None).unwrap();
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{report:?}");
    assert!(report.unchecked.is_empty());
}

#[test]
fn missing_transitive_instance_is_reported_even_if_the_alias_is_unused() {
    let files = Modules::new("nested");
    files.write("Wrapper", "---- MODULE Wrapper ----\nC == INSTANCE Counter\n====");
    files.rejects("Counter");
    files.write("Counter", "---- MODULE Counter ----\nINSTANCE Behavior\n====");
    files.rejects("Behavior");
    files.write("Behavior", "---- MODULE Wrong ----\n====");
    files.rejects("Behavior");
}

#[test]
fn a_cycle_is_not_a_diamond_dependency() {
    let files = Modules::new("diamond");
    files.write("Wrapper", "---- MODULE Wrapper ----\nEXTENDS Left, Right\n====");
    files.write("Left", "---- MODULE Left ----\nEXTENDS Shared\n====");
    files.write("Right", "---- MODULE Right ----\nEXTENDS Shared\n====");
    files.write("Shared", "---- MODULE Shared ----\nEXTENDS Left\n====");
    files.rejects("Left");

    files.write("Shared", "---- MODULE Shared ----\nEXTENDS Naturals\n====");
    let graph = spock_migrate::parse::load_module_graph(&files.0.join("Wrapper.tla")).unwrap();
    let names: Vec<_> = graph.iter().map(|module| module.name.as_str()).collect();
    assert_eq!(names, ["Shared", "Left", "Right", "Wrapper"]);
}

#[test]
fn unrelated_files_do_not_satisfy_an_undeclared_dependency() {
    let files = Modules::new("isolation");
    files.write("Wrapper", "---- MODULE Wrapper ----\nLocal == INSTANCE Behavior\n====");
    files.write("Unrelated", "---- MODULE Behavior ----\nValue == TRUE\n====");
    files.rejects("Behavior");
}

#[test]
fn embedded_modules_are_resolved_without_searching_other_files() {
    let files = Modules::new("embedded");
    files.write(
        "Wrapper",
        r#"
---- MODULE Wrapper ----
---- MODULE Embedded ----
Flag == FALSE
====
E == INSTANCE Embedded
ASSUME E!Flag
====
"#,
    );
    let result = files.migrate().unwrap();
    assert!(result.typecheck_errors.is_empty(), "{}", result.code);
    let program = spock_types::load("wrapper.spock", &result.code, None).unwrap();
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(matches!(report.outcome, Outcome::AssumptionViolated { .. }), "{report:?}");
}

#[test]
fn embedded_module_cannot_leak_out_of_a_dependency() {
    let files = Modules::new("hidden");
    files.write(
        "Other",
        "---- MODULE Other ----\n---- MODULE Private ----\nFlag == TRUE\n====\n====",
    );
    files.write(
        "Wrapper",
        "---- MODULE Wrapper ----\nEXTENDS Other\nP == INSTANCE Private\nASSUME P!Flag\n====",
    );
    files.rejects("Private");
}

#[test]
fn same_private_name_in_different_scopes_does_not_conflict() {
    let files = Modules::new("scopes");
    for (module, value) in [("Left", "TRUE"), ("Right", "FALSE")] {
        files.write(module, &format!("---- MODULE {module} ----\n---- MODULE Helper ----\nFlag == {value}\n====\n{module}H == INSTANCE Helper\n{module}Flag == {module}H!Flag\n===="));
    }
    files.write(
        "Wrapper",
        "---- MODULE Wrapper ----\nEXTENDS Left, Right\nASSUME LeftFlag /\\ ~RightFlag\n====",
    );
    let result = files.migrate().unwrap();
    assert!(result.typecheck_errors.is_empty(), "{}", result.code);
    let program = spock_types::load("scopes.spock", &result.code, None).unwrap();
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert_eq!(report.outcome, Outcome::Ok, "{report:?}");
}

#[test]
fn duplicate_declarations_in_one_scope_are_ambiguous() {
    let files = Modules::new("ambiguous");
    files.write("Wrapper", "---- MODULE Wrapper ----\n---- MODULE Hidden ----\nFlag == TRUE\n====\n---- MODULE Hidden ----\nFlag == FALSE\n====\n====");
    files.rejects("Hidden");
}

#[test]
fn in_memory_migration_has_no_implicit_filesystem_search() {
    let options = MigrateOptions::default();
    for import in ["EXTENDS Missing", "INSTANCE Missing", "X == INSTANCE Missing"] {
        let source = format!("---- MODULE Wrapper ----\n{import}\nASSUME TRUE\n====");
        let error = spock_migrate::migrate_str(&source, None, &options).unwrap_err();
        assert!(error.contains("Wrapper") && error.contains("Missing"), "{error}");
    }

    let source = "---- MODULE Wrapper ----\n---- MODULE Local ----\nFlag == FALSE\n====\nX == INSTANCE Local\nASSUME X!Flag\n====";
    let result = spock_migrate::migrate_str(source, None, &options).unwrap();
    assert!(result.typecheck_errors.is_empty(), "{}", result.code);
    let program = spock_types::load("embedded.spock", &result.code, None).unwrap();
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(matches!(report.outcome, Outcome::AssumptionViolated { .. }), "{report:?}");
}

#[test]
fn forward_declarations_cannot_replace_a_dependency() {
    let files = Modules::new("forward");
    files.write("A", "---- MODULE A ----\nFlag == FALSE\n====");
    files.write(
        "Wrapper",
        r#"
---- MODULE Wrapper ----
X == INSTANCE A
---- MODULE A ----
Flag == TRUE
====
ASSUME X!Flag
====
"#,
    );
    files.rejects("A");
}

#[test]
fn local_sequence_operator_stays_in_its_defining_module() {
    let files = Modules::new("private_tail");
    fs::write(
        files.0.join("Wrapper.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    for (value, expected) in [("1", "1"), ("Tail(<<1,2>>)", "<<99>>")] {
        files.write("Helper", &format!("---- MODULE Helper ----\nEXTENDS Integers\nLOCAL Tail(s) == <<99>>\nHelperVal == {value}\n===="));
        files.write(
            "Wrapper",
            &format!(
                r"---- MODULE Wrapper ----
EXTENDS Integers, Sequences, Helper
VARIABLE x
Init == x = 0
Next == x' = x
Inv == HelperVal = {expected} /\ Tail(<<1,2>>) = <<2>>
===="
            ),
        );
        for optimize in [true, false] {
            let result = migrate_file(
                &files.0.join("Wrapper.tla"),
                None,
                &MigrateOptions { optimize, ..Default::default() },
            )
            .unwrap();
            let program = spock_types::load("wrapper.spock", &result.code, None).unwrap();
            let report =
                check(&program, &Options { workers: 1, max_distinct: Some(8), ..Options::exact() });
            assert_eq!(report.outcome, Outcome::Ok, "{}", result.code);
            assert!(report.unchecked.is_empty());
        }
    }
}

#[test]
fn transitive_sequence_import_prevents_redeclaration() {
    let files = Modules::new("transitive_tail");
    files.write("Helper", "---- MODULE Helper ----\nEXTENDS Sequences\n====");
    files.write("Wrapper", "---- MODULE Wrapper ----\nEXTENDS Helper\nTail(s) == s\n====");
    files.rejects("Tail");
}

#[test]
fn conflicting_public_exports_keep_the_first_listed_binding() {
    // TLC warns about the duplicate and keeps the first-listed module's
    // definition: `EXTENDS Sequences, Helper` selects the builtin, while
    // `EXTENDS Helper, Sequences` selects Helper's Tail.
    for (imports, expected) in [("Sequences, Helper", "<<2>>"), ("Helper, Sequences", "<<99>>")] {
        let files = Modules::new("sibling_tail");
        fs::write(
            files.0.join("Wrapper.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        files.write("Helper", "---- MODULE Helper ----\nEXTENDS Integers\nTail(s) == <<99>>\n====");
        files.write(
            "Wrapper",
            &format!(
                r"---- MODULE Wrapper ----
EXTENDS Integers, {imports}
VARIABLE x
Init == x = 0
Next == x' = x
Inv == Tail(<<1, 2>>) = {expected}
===="
            ),
        );
        for optimize in [true, false] {
            let result = migrate_file(
                &files.0.join("Wrapper.tla"),
                None,
                &MigrateOptions { optimize, ..Default::default() },
            )
            .unwrap();
            assert!(
                result.typecheck_errors.is_empty(),
                "{:?}\n{}",
                result.typecheck_errors,
                result.code
            );
            let program = spock_types::load("wrapper.spock", &result.code, None).unwrap();
            let report =
                check(&program, &Options { workers: 1, max_distinct: Some(8), ..Options::exact() });
            assert_eq!(report.outcome, Outcome::Ok, "{imports}\n{}", result.code);
            assert!(report.unchecked.is_empty());
        }
    }
}

#[test]
fn instance_boundaries_keep_both_tail_bindings() {
    for (tag, imports, instance, helper, value) in [
        (
            "with",
            ", Sequences",
            "INSTANCE Helper WITH c <- 99",
            "\nCONSTANT c\nLOCAL Tail(s) == <<c>>",
            "HelperVal",
        ),
        ("local", ", Sequences, Helper", "", "\nLOCAL INSTANCE Sub", "HelperVal"),
        ("builtin", ", Helper", "Tail(s) == <<99>>", "\nLOCAL INSTANCE Sequences", "HelperVal"),
        ("alias", "", "H == INSTANCE Helper\nTail(s) == <<99>>", ", Sequences", "H!HelperVal"),
    ] {
        let files = Modules::new(tag);
        files.write("Sub", "---- MODULE Sub ----\nEXTENDS Integers\nTail(s) == <<99>>\n====");
        files.write("Helper",&format!("---- MODULE Helper ----\nEXTENDS Integers{helper}\nHelperVal == Tail(<<1,2>>)\n===="));
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let reverse = matches!(tag, "builtin" | "alias");
        let (inner, outer) = if reverse { (2, 99) } else { (99, 2) };
        for good in [true, false] {
            let expected = if good { inner } else { outer };
            files.write(
                "Wrapper",
                &format!(
                    r"---- MODULE Wrapper ----
EXTENDS Integers{imports}
VARIABLE x
{instance}
Init == x = 0
Next == x' = x
Inv == {value} = <<{expected}>> /\ Tail(<<1,2>>) = <<{outer}>>
===="
                ),
            );
            fs::write(files.0.join("Wrapper.cfg"), cfg).unwrap();
            for optimize in [true, false] {
                let result = migrate_file(
                    &files.0.join("Wrapper.tla"),
                    None,
                    &MigrateOptions { optimize, ..Default::default() },
                )
                .unwrap();
                let p = spock_types::load("wrapper.spock", &result.code, None).unwrap();
                let report =
                    check(&p, &Options { workers: 1, max_distinct: Some(8), ..Options::exact() });
                assert!(report.unchecked.is_empty());
                assert!(
                    matches!(
                        (good, report.outcome),
                        (true, Outcome::Ok) | (false, Outcome::InvariantViolated { .. })
                    ),
                    "{tag} optimize={optimize}\n{}",
                    result.code
                );
            }
        }
        if reverse {
            fs::write(files.0.join("Wrapper.cfg"), format!("{cfg}CONSTANT Tail <- Head\n"))
                .unwrap();
            files.rejects("Tail");
        }
    }
}
