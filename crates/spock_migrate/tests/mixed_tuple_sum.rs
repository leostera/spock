//! Mixed-arity heterogeneous tuple unions infer a disjoint sum type, and
//! constant overrides containing `<<>>` inherit their configured element type.

use spock_engine::{Options, Outcome, check};
use spock_migrate::infer::{Ty, infer_module};
use spock_migrate::{MigrateOptions, cfg, migrate_str, parse};

const BOUNDED_COLLECTION_TLA: &str = r#"
---- MODULE MCBoundedCollection ----
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS WRITES, MAX_ELEMENTS, SETS, DELETES

c_WRITES == {<<1, 2, "+">>, <<2, 3, "+">>, <<3, 4, "+">>}
c_MAX_ELEMENTS == 2
c_SETS == {<<<<>>, 1>>}
c_DELETES == {<<3, 5, "-">>}

VARIABLE databaseResult, pendingOperations, expectedResult, tombstones,
          databaseRowTimestamp

vars == <<databaseResult, pendingOperations, expectedResult, tombstones,
          databaseRowTimestamp>>

FilterSets(entries) ==
    { x \in entries : \A y \in SETS : x[2] > y[2] }

FilterDeletes(entries) ==
    { x \in entries : \A y \in DELETES : ~(x[1] = y[1] /\ x[2] <= y[2]) }

RetainLargestWrites ==
    { x \in WRITES : \A y \in WRITES : ~(x[1] = y[1]) \/ x[2] >= y[2] }

FilterWritesWithMaxSize(writes) ==
    { x \in writes : Cardinality({ y \in writes :
      y[2] > x[2] \/ (y[2] = x[2] /\ y[1] > x[1]) }) < MAX_ELEMENTS }

ComputeExpectedResult ==
    IF MAX_ELEMENTS > 0
    THEN FilterSets(FilterDeletes(FilterWritesWithMaxSize(RetainLargestWrites)))
    ELSE FilterSets(FilterDeletes(RetainLargestWrites))

Filter(time) == { x \in databaseResult : x[2] >= time }

Insert(element) ==
    IF \E tombstone \in tombstones : tombstone[1] = element[1] /\
       tombstone[2] >= element[2]
    THEN databaseResult
    ELSE { element } \union databaseResult

InsertWithMaxSize(element) ==
    IF ~(Cardinality(databaseResult) = MAX_ELEMENTS)
    THEN Insert(element)
    ELSE FilterWritesWithMaxSize(Insert(element))

Remove(element) ==
    databaseResult \ { x \in databaseResult : x[1] = element[1] /\
    x[2] <= element[2] }

ApplyOperation ==
    \E x \in pendingOperations :
        /\ pendingOperations' = pendingOperations \ { x }
        /\  IF x[2] > databaseRowTimestamp
            THEN IF Len(x) = 2
                 THEN
                    /\ databaseRowTimestamp' = x[2]
                    /\ databaseResult' = Filter(x[2])
                    /\ UNCHANGED << expectedResult, tombstones >>
                 ELSE IF x[3] = "+"
                      THEN
                        /\ IF MAX_ELEMENTS > 0
                           THEN databaseResult' = InsertWithMaxSize(x)
                           ELSE databaseResult' = Insert(x)
                        /\ UNCHANGED << expectedResult, tombstones,
                                     databaseRowTimestamp >>
                       ELSE
                            /\ databaseResult' = Remove(x)
                            /\ tombstones' = tombstones \union { x }
                            /\ UNCHANGED << expectedResult, databaseRowTimestamp >>
            ELSE UNCHANGED <<databaseResult, expectedResult, tombstones,
                            databaseRowTimestamp >>

Live == <>[](Cardinality(pendingOperations) = 0 => expectedResult = databaseResult)

Safe ==
    /\ MAX_ELEMENTS > 0 => Cardinality(databaseResult) <= MAX_ELEMENTS
    /\ MAX_ELEMENTS > 0 => Cardinality(expectedResult) <= MAX_ELEMENTS

Init ==
    /\ databaseResult = {}
    /\ pendingOperations = (WRITES \union DELETES) \union SETS
    /\ expectedResult = ComputeExpectedResult
    /\ tombstones = {}
    /\ databaseRowTimestamp = 0

Spec == Init /\ [][ApplyOperation]_vars
====
"#;

const BOUNDED_COLLECTION_CFG: &str = r#"
SPECIFICATION Spec
CONSTANTS
    WRITES <- c_WRITES
    MAX_ELEMENTS <- c_MAX_ELEMENTS
    SETS <- c_SETS
    DELETES <- c_DELETES

PROPERTIES
    Live
    Safe
"#;

#[test]
fn heterogeneous_mixed_arity_tuple_union_infers_disjoint_sum_without_diagnostics() {
    let module = parse::parse_tla(BOUNDED_COLLECTION_TLA).expect("parse");
    let parsed_cfg = cfg::parse_cfg(BOUNDED_COLLECTION_CFG).expect("cfg");
    let env = infer_module(&module, &parsed_cfg);

    assert!(env.diagnostics.is_empty(), "unexpected diagnostics: {:?}", env.diagnostics);

    let write_tuple = Ty::Tuple(vec![Ty::Int, Ty::Int, Ty::Str]);
    let set_tuple = Ty::Tuple(vec![Ty::Seq(Box::new(Ty::Int)), Ty::Int]);

    assert_eq!(env.consts["SETS"].ty, Ty::Set(Box::new(set_tuple.clone())));
    assert_eq!(env.ops["c_SETS"].ret, Ty::Set(Box::new(set_tuple.clone())));
    assert_eq!(env.vars["databaseResult"], Ty::Set(Box::new(write_tuple.clone())));
    assert_eq!(env.vars["expectedResult"], Ty::Set(Box::new(write_tuple.clone())));

    let Ty::Set(pending_elem) = &env.vars["pendingOperations"] else {
        panic!("expected Set for pendingOperations, got {:?}", env.vars["pendingOperations"]);
    };
    let Ty::Sum(sum_name) = pending_elem.as_ref() else {
        panic!("expected disjoint Sum for mixed-arity tuple union, got {:?}", pending_elem);
    };
    let sum_def = env.sums.get(sum_name).expect("sum def");
    assert_eq!(sum_def.variants.len(), 2, "variants: {:?}", sum_def.variants);
    assert!(sum_def.variants.iter().any(|(_, t)| t == &write_tuple), "{:?}", sum_def.variants);
    assert!(sum_def.variants.iter().any(|(_, t)| t == &set_tuple), "{:?}", sum_def.variants);

    // Insert keeps its concrete 3-tuple parameter so call sites unwrap from the sum.
    assert_eq!(env.ops["Insert"].params, vec![("element".to_string(), write_tuple.clone())]);
    assert_eq!(env.ops["InsertWithMaxSize"].params, vec![("element".to_string(), write_tuple)]);

    let out = migrate_str(
        BOUNDED_COLLECTION_TLA,
        Some(BOUNDED_COLLECTION_CFG),
        &MigrateOptions::default(),
    )
    .expect("migrate");
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    assert!(out.typecheck_errors.is_empty(), "{:?}", out.typecheck_errors);
    let program = spock_types::load("mixed.spock", &out.code, None).unwrap();
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(
        matches!(report.outcome, Outcome::Deadlock { ref trace } if trace.len() == 6),
        "{:?}",
        report.outcome
    );
    assert_eq!((report.distinct, report.generated, report.depth), (34, 82, 6));
    assert_eq!(report.unchecked, vec!["State::live"]);
}

#[test]
fn homogeneous_mixed_arity_tuple_union_still_infers_seq() {
    let tla = r#"
---- MODULE HomoMixed ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = {<<1, 2>>} \union {<<1, 2, 3>>}
Next == \E x \in s : Len(x) >= 2 /\ s' = s
Spec == Init /\ [][Next]_s
====
"#;
    let cfg = "SPECIFICATION Spec\n";
    let out = migrate_str(tla, Some(cfg), &MigrateOptions::default()).expect("migrate");
    assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    assert!(out.code.contains("s: Set<Seq<Int>>"), "{}", out.code);
}

#[test]
fn mixed_tuple_reads_only_fail_on_the_demanded_constructor() {
    let cfg = BOUNDED_COLLECTION_CFG
        .replace("PROPERTIES\n    Live\n    Safe", "INVARIANT Inv\nCHECK_DEADLOCK FALSE");
    for optimize in [true, false] {
        let run = |predicate: &str| {
            let src = BOUNDED_COLLECTION_TLA.replace(
                "\n====",
                &format!("\nInv == \\A op \\in pendingOperations : {predicate}\n===="),
            );
            let out =
                migrate_str(&src, Some(&cfg), &MigrateOptions { optimize, ..Default::default() })
                    .unwrap();
            assert!(out.typecheck_errors.is_empty(), "{predicate} {:?}", out.typecheck_errors);
            assert!(out.diagnostics.is_empty(), "{:?}", out.diagnostics);
            let program = spock_types::load("mixed.spock", &out.code, None).unwrap();
            check(&program, &Options { workers: 1, ..Options::exact() }).outcome
        };
        assert_eq!(run(r#"op[2] > 0 /\ (Len(op) = 2 \/ op[3] \in {"+", "-"})"#), Outcome::Ok);
        assert!(matches!(run("Len(op) = 3"), Outcome::InvariantViolated { .. }));
        for bad in [
            r#"Len(op) # 2 \/ op[3] = "+""#,
            r"Len(op) # 2 \/ op[1] = 1",
            r"Len(op) # 2 \/ 1 # op[1]",
        ] {
            let verdict = run(bad);
            assert!(matches!(verdict, Outcome::Error { .. }), "{bad} {verdict:?}");
        }
    }
}
