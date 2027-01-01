use spock_migrate::{MigrateOptions, migrate_str};

// A helper outside the configured dependency closure still gets types for
// its own diagnostics, but indexing a state map with the wrong atom must not
// bind that map's domain before the live model's Init supplies the real one.
#[test]
fn an_unreferenced_helper_does_not_bind_a_state_map_domain() {
    let src = r#"---- MODULE Logs ----
CONSTANT Node, TxId
VARIABLES log, snapshots
DeadLookup(t) == snapshots[t]
Init == /\ log = [n \in Node |-> <<>>]
        /\ snapshots = [n \in Node |-> [t \in TxId |-> 0]]
Next == UNCHANGED <<log, snapshots>>
Good == DOMAIN log = Node
===="#;
    let cfg = "CONSTANT Node = {n1, n2}\n\
               TxId = {t1, t2}\n\
               INIT Init\nNEXT Next\nINVARIANT Good\n";
    for optimize in [true, false] {
        let m =
            migrate_str(src, Some(cfg), &MigrateOptions { optimize, ..Default::default() }).unwrap();
        assert!(m.typecheck_errors.is_empty(), "{:?}\n{}", m.typecheck_errors, m.code);
        assert!(
            m.code.contains("log: Map<Node, Seq<Int"),
            "expected Node-keyed log, got:\n{}",
            m.code
        );
        assert!(
            m.code.contains("snapshots: Map<Node, Map<TxId, Int>>"),
            "expected Node-keyed snapshots, got:\n{}",
            m.code
        );
        // The dead helper is dropped from the emitted model.
        assert!(!m.code.contains("dead_lookup"), "{}", m.code);
    }
}
