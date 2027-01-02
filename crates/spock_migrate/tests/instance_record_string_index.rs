use spock_engine::{Options, Outcome, check};
use spock_migrate::MigrateOptions;

/// A record field read or updated through a string index (`m[n][t]["active"]`)
/// inside an INSTANCE must not pin the unresolved base to a string-keyed map.
/// The instance operator's parameter only becomes a record once its callers are
/// seen, so the string index has to defer on every inference pass, not just the
/// first one.
#[test]
fn string_indexed_record_fields_in_an_instance_keep_their_record_layout() {
    let storage = r#"---- MODULE Storage ----
EXTENDS Naturals
VARIABLE m
CONSTANT Node, Tid
Init_m == [t \in Tid |-> [active |-> FALSE, committed |-> FALSE, aborted |-> FALSE]]
Read(n, t) == m[n][t]["active"]
Abort(n, t) == m' = [m EXCEPT ![n][t]["aborted"] = TRUE]
====
"#;
    let main = r#"---- MODULE Main ----
EXTENDS Naturals
CONSTANT Shards, Txns
VARIABLE txnSnapshots
S(s) == INSTANCE Storage WITH m <- txnSnapshots, Node <- Shards, Tid <- Txns
Init == txnSnapshots = [s \in Shards |-> S(s)!Init_m]
Abort(n, tid) == S(n)!Abort(n, tid)
Next == \E n \in Shards : \E tid \in Txns : Abort(n, tid)
Good == \A s \in Shards : \A t \in Txns :
    /\ txnSnapshots[s][t].aborted \/ ~S(s)!Read(s, t)
    /\ ~txnSnapshots[s][t].aborted \/ txnSnapshots[s][t].aborted
===="#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT Shards = {s1, s2}\nCONSTANT Txns = {t1, t2}\nINVARIANT Good\n";
    let opts = MigrateOptions { optimize: true, ..Default::default() };
    let m = migrate_str_with_sibling(main, storage, cfg, &opts);
    assert!(m.diagnostics.is_empty(), "{:?}\n{}", m.diagnostics, m.code);
    assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
    assert!(
        !m.code.contains("Map<String, Bool>"),
        "record fields were typed as a string-keyed map:\n{}",
        m.code
    );
    let p = spock_types::load("main.spock", &m.code, None).unwrap();
    let r = check(&p, &Options { workers: 1, ..Options::exact() });
    assert!(r.unchecked.is_empty());
    assert_eq!(r.outcome, Outcome::Ok);
}

fn migrate_str_with_sibling(
    main: &str,
    storage: &str,
    cfg: &str,
    opts: &MigrateOptions,
) -> spock_migrate::MigrateResult {
    let dir = std::env::temp_dir().join(format!("spock-inst-str-idx-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Storage.tla"), storage).unwrap();
    std::fs::write(dir.join("Main.tla"), main).unwrap();
    std::fs::write(dir.join("Main.cfg"), cfg).unwrap();
    let res = spock_migrate::migrate_file(&dir.join("Main.tla"), Some(&dir.join("Main.cfg")), opts)
        .unwrap();
    let _ = std::fs::remove_dir_all(&dir);
    res
}
