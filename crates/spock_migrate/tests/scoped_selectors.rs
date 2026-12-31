use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_file, migrate_str};

const CELL: &str = r"---- MODULE Cell ----
CONSTANT F(_,_,_,_), C
Val == C
Run(n) == F(7,8,n,10)
Local(n) == \A j \in {0}: mark(j) :: LET a ++ b == <<b,n,j,a>> IN FALSE
====";
const SELECT: &str = r"---- MODULE Select ----
EXTENDS Naturals
Op(q) == CHOOSE i : mark(i) :: LET a ++ b == <<q,i,a,b>> IN 0
Call(G(_,_,_,_)) == G(3,4,5,6)
I == INSTANCE Cell WITH F <- Op!@!++, C <- 1
J(m) == INSTANCE Cell WITH F <- Op!mark!:!++, C <- m
ASSUME Call(Op!mark!:!++) = <<3,4,5,6>>
ASSUME I!Run(9) = <<7,8,9,10>>
ASSUME J(91)!Local(3)!mark(4)!:!++(5,6) = <<6,3,4,5>>
ASSUME I!Local(3)!(4)!++(5,6) = <<6,3,4,5>>
ASSUME Call(I!Local!mark!:!++) = <<6,3,4,5>>
Deep(a) == CHOOSE i : upper(i) :: LET k ++ m == {inner(x):: a+i+k+m+x : x \in {7}} IN TRUE
ASSUME Deep(1)!upper(2)!:!++(3,4)!inner(5) = 15
ASSUME J(99)!Val = 99
====";

#[test]
fn symbolic_selectors_keep_label_and_instance_arguments_in_lexical_order() {
    let dir = std::env::temp_dir().join(format!("spock-selectors-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cell.tla"), CELL).unwrap();
    let path = dir.join("Select.tla");
    std::fs::write(path.with_extension("cfg"), "").unwrap();
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (old, new, fail) in [
            ("Run(9)", "Run(9)", 0),
            ("<<3,4,5,6>>", "<<3,4,5,7>>", 1),
            ("Run(9)", "Run(7)", 2),
            ("mark(4)", "mark(7)", 3),
            ("!(4)!++", "!(3)!++", 4),
            ("inner(5)", "inner(4)", 6),
            ("Val = 99", "Val = 98", 7),
        ] {
            std::fs::write(&path, SELECT.replace(old, new)).unwrap();
            let m = migrate_file(&path, None, &opts).unwrap();
            assert!(
                m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
                "{new}: {:?} {:?} {}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("scope.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            assert_eq!((r.distinct, r.generated, r.depth), (0, 0, 0));
            if fail == 0 {
                assert_eq!(r.outcome, Outcome::Ok);
            } else {
                assert!(
                    matches!(&r.outcome, Outcome::AssumptionViolated { name } if name == &format!("assumption_{fail}")),
                    "{new}: {:?}",
                    r.outcome
                );
            }
        }
        for replacement in ["mark(4,5)", "missing(4)", "mark(4"] {
            std::fs::write(&path, SELECT.replace("mark(4)", replacement)).unwrap();
            if let Ok(m) = migrate_file(&path, None, &opts) {
                assert!(!m.typecheck_errors.is_empty(), "{replacement}: {}", m.code);
            }
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn quoted_symbolic_selector_text_stays_literal() {
    let src = r#"---- MODULE Quoted ----
EXTENDS Naturals
Op(q) == CHOOSE i : mark(i) :: LET a ++ b == <<q,i,a,b>> IN 0
Call(G(_,_,_,_)) == G(1,2,3,4)
\* !++ here is comment text
ASSUME Call(Op!@!++) = <<1,2,3,4>>
ASSUME "!++" # "!pp"
===="#;
    let invalid = src.replace("LET a ++ b", "LET op_plusplus(a,b)");
    if let Ok(m) = migrate_str(&invalid, Some(""), &MigrateOptions::default()) {
        assert!(!m.typecheck_errors.is_empty(), "{}", m.code);
    }
    let m = migrate_str(src, Some(""), &MigrateOptions::default()).unwrap();
    assert!(
        m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
        "{:?} {:?} {}",
        m.typecheck_errors,
        m.diagnostics,
        m.code
    );
    let p = spock_types::load("quoted.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert_eq!(r.outcome, Outcome::Ok);
    assert!(r.unchecked.is_empty());
}

#[test]
fn inactive_record_sets_do_not_force_field_types_in_closed_assumptions() {
    let dir = std::env::temp_dir().join(format!("spock-records-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Cell.tla"),
        "---- MODULE Cell ----\nCONSTANT C\nRecord == [a : 1, b : 2]\nVal == C\n====",
    )
    .unwrap();
    let path = dir.join("Select.tla");
    std::fs::write(path.with_extension("cfg"), "").unwrap();
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for expected in [10, 11] {
            std::fs::write(&path, format!("---- MODULE Select ----\nI == INSTANCE Cell WITH C <- 9\nJ == INSTANCE Cell WITH C <- 10\nASSUME I!Val = 9\nASSUME J!Val = {expected}\n====")).unwrap();
            let m = migrate_file(&path, None, &opts).unwrap();
            assert!(m.typecheck_errors.is_empty() && m.diagnostics.is_empty(), "{}", m.code);
            let p = spock_types::load("record.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            if expected == 10 {
                assert_eq!(r.outcome, Outcome::Ok);
            } else {
                assert!(
                    matches!(&r.outcome, Outcome::AssumptionViolated { name } if name == "assumption_2")
                );
            }
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}
