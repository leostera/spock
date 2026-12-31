use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const FAMILIES: &str = r#"---- MODULE Families ----
EXTENDS Naturals
VARIABLE x
Tags == {"first","second"}
Ints == \E k \in Tags, n \in BOOLEAN:
   x = [kind |-> k, value |-> 0, flag |-> n]
Words == x = [kind |-> "third", value |-> "", label |-> "text"]
Init == Ints \/ Words
Raise ==
   /\ x.kind \in Tags
   /\ x.value = 0
   /\ x' = [x EXCEPT !.value = IF x.flag THEN 2 ELSE 1]
Mark ==
   /\ x.kind = "third"
   /\ x.value = ""
   /\ x' = [x EXCEPT !.value = IF x.label = "text" THEN "done" ELSE @]
Next == Raise \/ Mark
Inv == IF x.kind \in Tags
       THEN IF x.flag THEN x.value \in {0,2} ELSE x.value \in {0,1}
       ELSE x.value \in {"","done"}
===="#;
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

#[test]
fn immutable_record_tags_preserve_both_field_types_and_demanded_errors() {
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (old, new) in [
            ("Init ==", "Init =="),
            ("{0,2}", "{0,3}"),
            (r#"{"","done"}"#, r#"{"","other"}"#),
            ("Inv == IF", r"Inv == (1 \div 0 = 1) /\ IF"),
        ] {
            let input = FAMILIES.replace(old, new);
            let m = migrate_str(&input, Some(CFG), &opts).unwrap();
            assert!(
                m.diagnostics.is_empty() && m.typecheck_errors.is_empty(),
                "{new}: {:?} {:?}\n{}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("variant.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match &r.outcome {
                Outcome::Ok if old == new => {
                    assert_eq!((r.distinct, r.generated, r.depth), (10, 10, 2))
                }
                Outcome::InvariantViolated { name, trace } if old.starts_with('{') => {
                    assert_eq!(name, "State::inv");
                    assert_eq!(trace.len(), 2);
                }
                Outcome::Error { message, .. } if old == "Inv == IF" => {
                    assert!(message.contains("division by zero"))
                }
                other => panic!("{new}: {other:?}\n{}", m.code),
            }
        }
    }
}

#[test]
fn incompatible_records_refuse_ambiguous_tags_missing_fields_and_tag_changes() {
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (old, new) in [
            ("kind |-> \"third\"", "kind |-> \"second\""),
            ("x.label = \"text\"", "x.flag"),
            ("!.value = IF x.flag", "!.kind = \"third\", !.value = IF x.flag"),
        ] {
            if let Ok(m) = migrate_str(&FAMILIES.replace(old, new), Some(CFG), &opts) {
                assert!(!m.typecheck_errors.is_empty(), "{new}: {}", m.code);
            }
        }
    }
}

#[test]
fn only_stuttering_can_observe_the_whole_record_tuple() {
    let src = FAMILIES
        .replace("VARIABLE x", "VARIABLE x\nvars == <<x>>")
        .replace("Inv == IF", "Spec == Init /\\ [][Next]_vars\nInv == IF");
    let cfg = "SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let opts = MigrateOptions::default();
    let m = migrate_str(&src, Some(cfg), &opts).unwrap();
    assert!(m.diagnostics.is_empty() && m.typecheck_errors.is_empty(), "{}", m.code);
    let p = spock_types::load("stutter.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert!(r.unchecked.is_empty());
    assert_eq!(r.outcome, Outcome::Ok);
    assert_eq!((r.distinct, r.generated, r.depth), (10, 10, 2));

    let escaped = src.replace("Inv == IF", r#"Inv == "kind" \in DOMAIN vars[1] /\ IF"#);
    if let Ok(m) = migrate_str(&escaped, Some(cfg), &opts) {
        assert!(!m.typecheck_errors.is_empty(), "{}", m.code);
    }
}
