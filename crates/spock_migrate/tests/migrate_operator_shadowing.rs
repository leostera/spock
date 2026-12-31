use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
const CASES: &[(&str, &str)] = &[
    ("Tail(s) == <<99>>", "Tail(<<1, 2>>) = <<2>>"),
    ("Append(s, v) == <<99>>", "Append(<<1>>, 2) = <<1, 2>>"),
    ("SubSeq(s, a, b) == <<99>>", "SubSeq(<<1, 2, 3>>, 1, 2) = <<1, 2>>"),
];

// Each model has at most two states. Bound the individual search, since
// process-wide memory also includes all the other tests running in parallel.
fn options() -> Options {
    Options { workers: 1, max_distinct: Some(3), ..Options::exact() }
}

fn run(imports: &str, definition: &str, predicate: &str, cfg: &str, optimize: bool) -> Outcome {
    let src = format!(
        r"---- MODULE M ----
EXTENDS Integers{imports}
VARIABLE x
{definition}
Init == x = 0
Next == x' = x
Inv == x # 0 \/ ({predicate})
===="
    );
    let result =
        migrate_str(&src, Some(cfg), &MigrateOptions { optimize, ..Default::default() }).unwrap();
    assert!(
        result.typecheck_errors.is_empty(),
        "{src}\n{:?}\n{}",
        result.typecheck_errors,
        result.code
    );
    let p = spock_types::load("operator.spock", &result.code, None).unwrap();
    let report = check(&p, &options());
    assert!(report.unchecked.is_empty());
    report.outcome
}

#[test]
fn declared_operators_can_disagree_with_the_sequence_builtins() {
    let mut misses = Vec::new();
    for &(definition, predicate) in CASES {
        for optimize in [true, false] {
            let result = run("", definition, predicate, CFG, optimize);
            if !matches!(result, Outcome::InvariantViolated { .. }) {
                misses.push((definition, optimize, result));
            }
        }
    }
    assert!(misses.is_empty(), "{misses:?}");
}

#[test]
fn imported_sequences_and_configured_replacements() {
    for &(definition, predicate) in CASES {
        let (name, _) = definition.split_once('(').unwrap();
        let cfg = format!("{CFG}CONSTANT {name} <- Custom\n");
        for optimize in [true, false] {
            assert_eq!(run(", Sequences", "", predicate, CFG, optimize), Outcome::Ok);
            let replacement = definition.replacen(name, "Custom", 1);
            assert!(matches!(
                run(", Sequences", &replacement, predicate, &cfg, optimize),
                Outcome::InvariantViolated { .. }
            ));
        }
    }
}

#[test]
fn extending_sequences_cannot_redeclare_its_operators() {
    for &(definition, predicate) in CASES {
        let src = format!(
            r"---- MODULE M ----
EXTENDS Integers, Sequences
VARIABLE x
{definition}
Init == x = 0
Next == x' = x
Inv == {predicate}
===="
        );
        for optimize in [true, false] {
            let error =
                migrate_str(&src, Some(CFG), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap_err();
            assert!(error.contains("Sequences"), "{error}");
        }
    }
}

#[test]
fn adjacent_collection_names_accept_user_signatures() {
    for (name, params, args) in [
        ("IsTreeWithRoot", "s,t", "1,2"),
        ("Range", "s", "1"),
        ("ToSet", "s", "1"),
        ("SelectSeq", "s,t", "1,2"),
        ("IsStrictPrefix", "s,t", "1,2"),
        ("IsPrefix", "s,t", "1,2"),
        ("SetToBag", "s", "1"),
        ("BagToSet", "s", "1"),
        ("BagIn", "s,t", "1,2"),
        ("CopiesIn", "s,t", "1,2"),
        ("BagAdd", "s,t", "1,2"),
        ("BagRemove", "s,t", "1,2"),
        ("BoundedSeq", "s,t", "1,2"),
        ("LongestCommonPrefix", "s", "1"),
        ("Transpose", "s", "1"),
    ] {
        for optimize in [true, false] {
            assert_eq!(
                run(
                    "",
                    &format!("{name}({params}) == s + 1"),
                    &format!("{name}({args}) = 2"),
                    CFG,
                    optimize
                ),
                Outcome::Ok,
                "{name}"
            );
        }
    }
}

#[test]
fn sequence_shortcuts_respect_the_selected_operator() {
    for optimize in [true, false] {
        // The usual ToSet(SelectSeq(...)) rewrite would discard this definition.
        assert_eq!(
            run("", "SelectSeq(s, n) == <<n>>", "ToSet(SelectSeq(1, 7)) = {7}", CFG, optimize),
            Outcome::Ok
        );
    }
}

#[test]
fn seq_membership_uses_the_declared_set() {
    for optimize in [true, false] {
        assert!(matches!(
            run("", "Seq(S) == {<<99>>}", r"<<1>> \in Seq({1})", CFG, optimize),
            Outcome::InvariantViolated { .. }
        ));
        assert_eq!(run("", "Seq(S) == {99}", r"99 \in Seq({1})", CFG, optimize), Outcome::Ok);
        assert_eq!(run(", Sequences", "", r"<<1>> \in Seq({1})", CFG, optimize), Outcome::Ok);
        let cfg = format!("{CFG}CONSTANT Seq <- Custom\n");
        assert_eq!(
            run(", Sequences", "Custom(S) == {99}", r"99 \in Seq({1})", &cfg, optimize),
            Outcome::Ok
        );
    }
}

#[test]
fn length_names_can_return_sequences() {
    for (name, imports, arg) in
        [("Len", ", Sequences", "<<1,2>>"), ("Cardinality", ", FiniteSets", "{1,2}")]
    {
        let predicate = format!("{name}({arg}) = <<99>>");
        let cfg = format!("{CFG}CONSTANT {name} <- Custom\n");
        for optimize in [true, false] {
            assert_eq!(
                run("", &format!("{name}(s) == <<99>>"), &predicate, CFG, optimize),
                Outcome::Ok
            );
            assert_eq!(
                run(imports, "Custom(s) == <<99>>", &predicate, &cfg, optimize),
                Outcome::Ok
            );
            assert_eq!(run(imports, "", &format!("{name}({arg}) = 2"), CFG, optimize), Outcome::Ok);
        }
    }
}

#[test]
fn imported_names_are_reserved_only_when_visible() {
    for (import, def, name) in [
        ("INSTANCE Sequences", "Tail(s) == s", "Tail"),
        ("EXTENDS BagsExt", "BagAdd(b,e) == b", "BagAdd"),
        ("EXTENDS BagsExt", "BagRemove(b,e) == b", "BagRemove"),
        ("EXTENDS BagsExt", "F == BagIn(1,2)", "BagIn"),
        ("EXTENDS Sequences", r"F == \A Tail \in {1,2} : Tail > 0", "Tail"),
        ("EXTENDS Bags", "BagIn(e,b) == FALSE", "BagIn"),
        ("EXTENDS SequencesExt", "ToSet(s) == {}", "ToSet"),
        ("EXTENDS SequencesExt", "Tail(s) == s", "Tail"),
        ("EXTENDS Sequences", "F(Tail(_)) == Tail(1)", "Tail"),
        ("EXTENDS Sequences", "F == LET Tail(s) == s IN Tail(1)", "Tail"),
    ] {
        let src = format!("---- MODULE M ----\n{import}\n{def}\n====");
        let err = migrate_str(&src, None, &MigrateOptions::default()).unwrap_err();
        assert!(err.contains(name), "{err}");
    }
    assert_eq!(run(", TLC", "Tail(s) == <<99>>", "Tail(<<1,2>>) = <<99>>", CFG, true), Outcome::Ok);
}

#[test]
fn type_ok_uses_recursive_operators_even_when_they_cannot_be_unfolded() {
    for (op, module, base, init, next, predicate, valid) in [
        (
            "Seq",
            "Sequences",
            "{<<99>>}",
            "= <<>>",
            "IF x = <<>> THEN <<1>> ELSE x",
            r"x \in Seq({1})",
            false,
        ),
        ("Cardinality", "FiniteSets", "0", r"\in 1..2", "x", r"x \in 1..Cardinality({1,2})", false),
        ("Cardinality", "FiniteSets", "5", "= 3", "x", r"x \in 1..Cardinality({1,2})", true),
    ] {
        for configured in [true, false] {
            let (name, imports, extra) = if configured {
                ("Custom", format!(", {module}"), format!("CONSTANT {op} <- Custom\n"))
            } else {
                (op, String::new(), String::new())
            };
            let src = format!(
                r"---- MODULE M ----
EXTENDS Integers{imports}
VARIABLE x
RECURSIVE {name}(_)
{name}(S) == IF S = {{}} THEN {base} ELSE {name}({{}})
Init == x {init}
Next == x' = {next}
TypeOK == {predicate}
===="
            );
            let cfg =
                format!("INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n{extra}");
            for optimize in [true, false] {
                let result = migrate_str(
                    &src,
                    Some(&cfg),
                    &MigrateOptions { optimize, ..Default::default() },
                )
                .unwrap();
                let p = spock_types::load("typeok.spock", &result.code, None).unwrap();
                let report = check(&p, &options());
                assert!(report.unchecked.is_empty());
                assert!(
                    matches!(
                        (valid, report.outcome),
                        (true, Outcome::Ok) | (false, Outcome::InvariantViolated { .. })
                    ),
                    "{op} optimize={optimize}\n{}",
                    result.code
                );
            }
        }
    }
}

#[test]
fn a_builtin_can_replace_head() {
    let cfg = format!("{CFG}CONSTANT Head <- Tail\n");
    for optimize in [true, false] {
        assert_eq!(run(", Sequences", "", "Head(<<1,2>>) = <<2>>", &cfg, optimize), Outcome::Ok);
    }
}

#[test]
fn bags_ext_keeps_its_bags_instance_private() {
    for optimize in [true, false] {
        assert!(matches!(
            run(", BagsExt", "BagIn(e,b) == FALSE", "BagIn(1,2)", CFG, optimize),
            Outcome::InvariantViolated { .. }
        ));
        assert_eq!(
            run(", Bags, BagsExt", "", "BagIn(1, BagAdd(SetToBag({2}),1))", CFG, optimize),
            Outcome::Ok
        );
    }
}

#[test]
fn quantified_names_are_escaped_after_case_conversion() {
    let module = r"---- MODULE Participants ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Found == \E AS \in 1..2: AS = x
====";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Found\n";
    for optimize in [true, false] {
        let out = spock_migrate::migrate_str(
            module,
            Some(cfg),
            &spock_migrate::MigrateOptions { optimize, ..Default::default() },
        )
        .unwrap();
        assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
        let p = spock_types::load("participants.spock", &out.code, None).unwrap();
        let r = check(&p, &options());
        assert_eq!(r.outcome, spock_engine::Outcome::Ok);
    }
}
