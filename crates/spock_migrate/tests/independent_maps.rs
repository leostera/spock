use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_str};

const SOURCE: &str = r#"---- MODULE MapTypes ----
EXTENDS Naturals, TLC
CONSTANT Marker
VARIABLES labels, counts
Put(files, key, value) == (key :> value) @@ files
Fetch(files, key) == files[key]
PutForcounts == 99
Init == /\ labels = <<>>
        /\ counts = <<>>
SetLabel ==
    /\ DOMAIN labels = {}
    /\ labels' = Put(labels, 1, Marker)
    /\ UNCHANGED counts
SetCount ==
    /\ DOMAIN counts = {}
    /\ counts' = Put(counts, 1, 7)
    /\ UNCHANGED labels
Next == SetLabel \/ SetCount
LabelsOK == \A i \in DOMAIN labels : Fetch(labels, i) = Marker
CountsOK == \A i \in DOMAIN counts : Fetch(counts, i) = 7 /\ PutForcounts = 99
===="#;
const CFG: &str = "CONSTANT Marker = Marker
INIT Init
NEXT Next
INVARIANTS LabelsOK CountsOK
CHECK_DEADLOCK FALSE";

#[test]
fn shared_helpers_do_not_unify_map_value_types() {
    let generated = SOURCE
        .replace(
            "Put(files,",
            r"Generation(files) ==
            IF DOMAIN files = {} THEN 0
            ELSE CHOOSE i \in DOMAIN files : \A j \in DOMAIN files : i >= j
Put(files,",
        )
        .replace(
            "labels' = Put(labels, 1,",
            "LET n == Generation(labels) + 1 IN labels' = Put(labels, n,",
        )
        .replace(
            "counts' = Put(counts, 1,",
            "LET n == Generation(counts) + 1 IN counts' = Put(counts, n,",
        );
    for optimize in [true, false] {
        let opts = MigrateOptions { optimize, ..Default::default() };
        for (src, bad) in [
            (SOURCE.to_owned(), ""),
            (generated.clone(), ""),
            (SOURCE.replace("Fetch(labels, i) =", "Fetch(labels, i) #"), "State::labels_ok"),
            (SOURCE.replace("Fetch(counts, i) = 7", "Fetch(counts, i) = 8"), "State::counts_ok"),
            (SOURCE.replace("Fetch(counts, i) = 7", "Fetch(counts, 2) = 7"), "missing"),
        ] {
            let m = migrate_str(&src, Some(CFG), &opts).unwrap();
            assert!(
                m.diagnostics.is_empty() && m.typecheck_errors.is_empty(),
                "{bad}: {:?} {:?}\n{}",
                m.typecheck_errors,
                m.diagnostics,
                m.code
            );
            let p = spock_types::load("independent.spock", &m.code, None).unwrap();
            let r = check(&p, &Options { workers: 1, ..Options::exact() });
            assert!(r.unchecked.is_empty());
            match &r.outcome {
                Outcome::Ok if bad.is_empty() => {
                    assert_eq!((r.distinct, r.generated, r.depth), (4, 5, 3))
                }
                Outcome::InvariantViolated { name, trace } if name == bad => {
                    assert_eq!(trace.len(), 2)
                }
                Outcome::Error { message, .. } if bad == "missing" => {
                    assert!(message.contains("key"), "{message}")
                }
                other => panic!("{bad}: {other:?}\n{}", m.code),
            }
        }
    }
}
