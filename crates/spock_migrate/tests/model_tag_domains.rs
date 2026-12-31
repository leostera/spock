//! A configured model atom may identify a record layout. Its trace
//! metadata must distinguish the atom from a string of the same spelling.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE Tags ----
EXTENDS Integers, Sequences
CONSTANTS StartTag, WriteTag, BatchTag
VARIABLE log
Entry == LET Plain == [type : {StartTag}] \cup [type : {WriteTag}, n : Nat]
         IN Plain \cup [type : {BatchTag}, entries : Seq(Plain)]
State == [logs : Seq(Entry)]
Init == log = [logs |-> << [type |-> StartTag] >>]
Next == /\ Len(log.logs) < 2
        /\ log' = [log EXCEPT !.logs = Append(@, [type |-> BatchTag, entries |-> @])]
TypeInvariant == log \in State
First == log.logs[1].type = StartTag
===="#;

const CFG: &str = r#"CONSTANTS
StartTag = StartTag
WriteTag = WriteTag
BatchTag = BatchTag
INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
INVARIANTS TypeInvariant First"#;

#[test]
fn model_tags_preserve_guards_and_nested_membership() {
    for optimize in [true, false] {
        for (source, failure) in [
            (SOURCE.to_owned(), None),
            (SOURCE.replace("< 2", "< 3"), Some(("type_invariant", 3))),
            (SOURCE.replace("type = StartTag", "type = WriteTag"), Some(("first", 1))),
        ] {
            let opts = MigrateOptions { optimize, ..Default::default() };
            let out = migrate_str(&source, Some(CFG), &opts).unwrap();
            assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let labels = out
                .optimizations_applied
                .iter()
                .find_map(|s| s.strip_prefix("variant labels: "))
                .unwrap();
            let entries: serde_json::Value = serde_json::from_str(labels).unwrap();
            assert_eq!(entries[0][2][1], serde_json::json!({"atom":"StartTag"}));
            let p = spock_types::load("tags.spock", &out.code, None).unwrap();
            let report = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(report.unchecked.is_empty());
            if let Some((target, depth)) = failure {
                assert!(
                    matches!(&report.outcome, Outcome::InvariantViolated{name,trace} if name.ends_with(target) && trace.len()==depth),
                    "{report:?}"
                );
            } else {
                assert_eq!(report.outcome, Outcome::Ok);
                assert_eq!((report.distinct, report.generated), (2, 2));
            }
        }
    }
}

#[test]
fn ambiguous_or_malformed_atoms_cannot_select_the_tag_layout() {
    for (source, cfg) in [
        (SOURCE.replace("[type |-> StartTag]", "[n |-> 0]"), CFG.to_owned()),
        (SOURCE.replace("|-> StartTag", "|-> WriteTag"), CFG.to_owned()),
        (SOURCE.replace("|-> StartTag", "|-> StartTag, n |-> 0"), CFG.to_owned()),
        (SOURCE.replace("|-> StartTag", "|-> \"StartTag\""), CFG.to_owned()),
        (SOURCE.replace("First ==", "Other(StartTag) == StartTag\nFirst =="), CFG.to_owned()),
        (SOURCE.replace("First ==", "Other == StartTag\nFirst =="), CFG.to_owned()),
        (SOURCE.to_owned(), CFG.replace("WriteTag = WriteTag", "WriteTag = StartTag")),
    ] {
        let out = migrate_str(&source, Some(&cfg), &Default::default()).unwrap();
        assert!(!out.typecheck_errors.is_empty(), "{source}\n{cfg}\n{}", out.code);
    }
}
