//! A refined module can suggest state layouts without limiting the reachable states.

use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_file};

fn check_migrated(code: &str) -> spock_engine::Report {
    let program = spock_types::load_all("migrated.spock", code, None)
        .unwrap_or_else(|errs| panic!("typecheck failed:\n{code}\nerrors: {errs:?}"));
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(report.unchecked.is_empty(), "{report:?}");
    report
}

/// Writes `modules` to a fresh directory, migrates the first with `cfg`, checks the result, and
/// returns the generated code with the engine's report.
fn migrate_modules_and_check(
    name: &str,
    modules: &[(&str, &str)],
    cfg: &str,
) -> (String, spock_engine::Report) {
    let dir = std::env::temp_dir().join(format!("spock_migrate_{name}_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("creates the directory");
    for (module, tla) in modules {
        std::fs::write(dir.join(format!("{module}.tla")), tla).expect("writes the module");
    }
    let root = dir.join(format!("{}.tla", modules[0].0));
    let cfg_path = root.with_extension("cfg");
    std::fs::write(&cfg_path, cfg).expect("writes the config");
    let migrate = |optimize| {
        let opts = MigrateOptions { optimize, ..MigrateOptions::default() };
        let result = migrate_file(&root, Some(&cfg_path), &opts).expect("migrates");
        assert!(result.typecheck_errors.is_empty(), "{result:?}");
        assert!(result.diagnostics.is_empty(), "{result:?}");
        result.code
    };
    let code = migrate(true);
    let plain = migrate(false);
    std::fs::remove_dir_all(&dir).expect("removes the directory");

    let report = check_migrated(&code);
    let other = check_migrated(&plain);
    assert_eq!(other.outcome.exit_code(), report.outcome.exit_code(), "{plain}");
    assert_eq!((other.distinct, other.depth), (report.distinct, report.depth), "{plain}");
    (code, report)
}

const STORE: &str = r#"
---- MODULE Store ----
EXTENDS Naturals
CONSTANTS Keys, Vals, NIL
VARIABLES args, ret
TypeOK == /\ args \in {<<k>> : k \in Keys} \union {<<k, v>> : k \in Keys, v \in Vals} \union {NIL}
          /\ ret \in Vals \union {NIL}
Init == args = NIL /\ ret = NIL
====
"#;

const TREE: &str = r#"
---- MODULE Tree ----
EXTENDS Naturals, Sequences
CONSTANTS Keys, Vals, READY, GET, PUT
NIL == CHOOSE x : x \notin Keys
VARIABLES args, ret, dict, state
vars == <<args, ret, dict, state>>
TypeOk == /\ ret \in Vals \union {NIL}
          /\ state \in {READY, GET, PUT}
Init == args = NIL /\ ret = NIL /\ dict = [k \in 1..3 |-> NIL] /\ state = READY
GetReq(key) == /\ state = READY
               /\ args' = <<key>>
               /\ ret' = NIL
               /\ state' = GET
               /\ UNCHANGED dict
PutReq(key, val) == /\ state = READY
                    /\ args' = <<key, val>>
                    /\ ret' = NIL
                    /\ state' = PUT
                    /\ UNCHANGED dict
Get == LET key == args[1] IN
       /\ state = GET
       /\ ret' = dict[key]
       /\ state' = READY
       /\ UNCHANGED <<args, dict>>
Put == LET key == args[1]
           val == args[2] IN
       /\ state = PUT
       /\ dict' = [dict EXCEPT ![key] = val]
       /\ state' = READY
       /\ UNCHANGED <<args, ret>>
Next == \/ \E key \in Keys, val \in Vals : PutReq(key, val)
        \/ \E key \in Keys : GetReq(key)
        \/ Get
        \/ Put
Spec == Init /\ [][Next]_vars
Mapping == INSTANCE Store
====
"#;

const TREE_CFG: &str = "SPECIFICATION Spec
CONSTANTS
    READY = ready
    GET = get
    PUT = put
    NIL = nil
    Vals = {x, y}
    Keys = {1, 2, 3}
INVARIANT TypeOk
CHECK_DEADLOCK FALSE
";

/// `Tree`'s distinct states and depth, as TLC counts them.
const TREE_COUNTS: (u64, u32) = (379, 9);

#[test]
fn migrate_union_of_one_and_two_tuples_comes_from_a_refined_module() {
    // `MCbtree`: only `Mapping!TypeOK`, which the `.cfg` doesn't check, says that `args` is a
    // `<<key>>` or a `<<key, val>>`.
    let (code, report) =
        migrate_modules_and_check("union", &[("Tree", TREE), ("Store", STORE)], TREE_CFG);
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!((report.distinct, report.depth), TREE_COUNTS, "{code}");
    assert!(code.contains("VSeq { val: Seq<"), "{code}");
    assert!(code.contains("args: Option<ArgsVal>,"), "{code}");
}

#[test]
fn migrate_unchecked_union_of_tuples_does_not_narrow_its_payload() {
    // The unchecked `TypeOK` is wrong about the keys, which TLC never notices.
    let narrow = STORE
        .replace("{<<k>> : k \\in Keys}", "{<<k>> : k \\in 1..2}")
        .replace("k \\in Keys, v", "k \\in 1..2, v");
    assert_eq!(narrow.matches("1..2").count(), 2, "{narrow}");
    let (code, report) =
        migrate_modules_and_check("narrow", &[("Tree", TREE), ("Store", &narrow)], TREE_CFG);
    assert_eq!(report.outcome, Outcome::Ok, "{code}");
    assert_eq!((report.distinct, report.depth), TREE_COUNTS, "{code}");

    // A checked key restriction must still fail on requests for key 3.
    let checked = TREE
        .replace("TypeOk == ", "TypeOk == /\\ (state = READY \\/ args[1] \\in 1..2)\n          ");
    let (code, report) = migrate_modules_and_check(
        "checked_key",
        &[("Tree", &checked), ("Store", &narrow)],
        TREE_CFG,
    );
    assert!(matches!(report.outcome, Outcome::InvariantViolated { .. }), "{report:?}\n{code}");
    assert_eq!(report.depth, 2, "{code}");
}

#[test]
fn migrate_drops_only_the_unchecked_hints_that_are_wrong() {
    // `args` needs its shape from `Mapping!TypeOK`, and `bad` and `worse` are integers whatever
    // the unchecked `TypeInvariant` says of them.
    let with_bad = TREE
        .replace("VARIABLES args,", "VARIABLES bad, worse, args,")
        .replace("vars == <<args,", "vars == <<bad, worse, args,")
        .replace("Init == args", "Init == bad = 3 /\\ worse = 3 /\\ args")
        .replace("UNCHANGED dict", "UNCHANGED <<bad, worse, dict>>")
        .replace("UNCHANGED <<args,", "UNCHANGED <<bad, worse, args,");
    let hints = [
        "bad \\in BOOLEAN",
        "bad \\in Seq(1..2)",
        "bad \\in BOOLEAN /\\ worse \\in Seq(1..2)",
        "bad \\in BOOLEAN /\\ args \\in BOOLEAN",
    ];
    // Unrelated variables, and then ones whose wrong hints agree with each other.
    let related = with_bad.replace(
        "UNCHANGED <<bad, worse, args, dict>>",
        "UNCHANGED <<args, dict>> /\\ bad' = worse /\\ worse' = bad",
    );
    assert_ne!(related, with_bad);
    let cases = hints
        .map(|hint| (&with_bad, hint))
        .into_iter()
        .chain([(&related, "bad \\in BOOLEAN /\\ worse \\in BOOLEAN")]);
    for (tree, hint) in cases {
        let tree = tree.replace("Mapping ==", &format!("TypeInvariant == {hint}\nMapping =="));
        let (code, report) =
            migrate_modules_and_check("wrong_hint", &[("Tree", &tree), ("Store", STORE)], TREE_CFG);
        assert_eq!(report.outcome, Outcome::Ok, "{hint}:\n{code}");
        assert_eq!((report.distinct, report.depth), TREE_COUNTS, "{hint}:\n{code}");
        assert!(code.contains("args: Option<ArgsVal>,"), "{hint}:\n{code}");
        assert!(code.contains("bad: Int,"), "{hint}:\n{code}");
    }
}
