use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};
#[test]
fn tuple_with_a_string_remains_distinct_from_a_configured_atom() {
    let src = r#"---- MODULE Links ----
EXTENDS Naturals
CONSTANT Nodes
VARIABLE cur
Absent == <<"a",0>>
Links == {<<n, i>> : n \in Nodes, i \in {0,1}}
Next == \/ \E link \in Links : cur' = link
        \/ cur' = Absent
Init == cur = Absent
Good == (cur = Absent) \/ (\E link \in Links : cur = link)
===="#;
    let cfg = "CONSTANT Nodes = {a,b}\nINIT Init\nNEXT Next\nINVARIANT Good";
    for optimize in [false, true] {
        let m = migrate_str(src, Some(cfg), &MigrateOptions { optimize, ..Default::default() })
            .unwrap();
        assert!(
            m.typecheck_errors.is_empty() && m.diagnostics.is_empty(),
            "{:?} {:?}\n{}",
            m.typecheck_errors,
            m.diagnostics,
            m.code
        );
        let p = spock_types::load("links.spock", &m.code, None).unwrap();
        let r = check(&p, &Options { workers: 1, ..Options::exact() });
        assert!(matches!(r.outcome, Outcome::Ok), "{:?}\n{}", r.outcome, m.code);
        assert_eq!(r.distinct, 5);
    }
}

#[test]
fn fixed_image_components_and_destructured_keys_keep_the_same_sum_type() {
    let source = r#"---- MODULE Mixed ----
EXTENDS Naturals, Sequences
CONSTANT Data, Addr
VARIABLE q
Events == Data \X Addr \union {<<d, a, PAYLOAD>> : BINDERS}
Init == q = <<>>
Next == \/ UNCHANGED q
        \/ /\ Len(q) < 1
           /\ \E event \in Events: q' = q \o <<event>>
Exact == q \in Seq(Events)
Bad == Len(q) = 0
===="#;
    for (pat, payload) in [
        (r"d \in Data, a \in Addr", r#""*""#),
        (r"<<d, a>> \in Data \X Addr", r#""*""#),
        (r"d \in Data, a \in Addr", "TRUE"),
        (r"d \in Data, a \in Addr", "7"),
    ] {
        let src = source.replace("BINDERS", pat).replace("PAYLOAD", payload);
        for optimize in [true, false] {
            for name in ["Exact", "Bad"] {
                let cfg = format!(
                    "INIT Init NEXT Next INVARIANT {name} CONSTANT Data = {{d1}} Addr = {{a1,a2}}"
                );
                let out = migrate_str(
                    &src,
                    Some(&cfg),
                    &MigrateOptions { optimize, ..Default::default() },
                )
                .unwrap();
                assert!(
                    out.typecheck_errors.is_empty() && out.diagnostics.is_empty(),
                    "{src}\n{:?}\n{:?}\n{}",
                    out.typecheck_errors,
                    out.diagnostics,
                    out.code
                );
                let program = spock_types::load("events.spock", &out.code, None).unwrap();
                let report = check(&program, &Options { workers: 1, ..Options::exact() });
                assert!(report.unchecked.is_empty());
                if name == "Exact" {
                    assert_eq!(report.outcome, Outcome::Ok);
                    assert_eq!((report.distinct, report.generated), (5, 10));
                } else {
                    assert!(
                        matches!(report.outcome, Outcome::InvariantViolated {trace,..} if trace.len()==2)
                    );
                }
            }
        }
    }
}
