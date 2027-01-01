//! A module that EXTENDS a shared base re-exports its sentinel. The instanced
//! copy is the same `CHOOSE` value, so it must not become a second absence.
use spock_engine::{Options, Outcome, check};
use spock_migrate::{MigrateOptions, migrate_file};

#[test]
fn an_instanced_sentinel_keeps_the_base_definition() {
    let dir = std::env::temp_dir().join(format!("spock-shared-sentinel-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("Base.tla"),
        r"---- MODULE Base ----
CONSTANT Node
unassigned == CHOOSE n : n \notin Node
====",
    )
    .unwrap();
    std::fs::write(
        dir.join("Spec.tla"),
        r"---- MODULE Spec ----
EXTENDS Base
VARIABLE x
Init == x = unassigned
Next == x' = x
====",
    )
    .unwrap();
    std::fs::write(
        dir.join("Impl.tla"),
        r"---- MODULE Impl ----
EXTENDS Base
WS == INSTANCE Spec
VARIABLE y
Init == y = unassigned
Next == y' = y
====",
    )
    .unwrap();
    std::fs::write(
        dir.join("Impl.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT Node = {n1}\n",
    )
    .unwrap();

    let out = migrate_file(
        &dir.join("Impl.tla"),
        None,
        &MigrateOptions { optimize: true, ..Default::default() },
    )
    .unwrap();
    assert!(out.typecheck_errors.is_empty(), "{:?}\n{}", out.typecheck_errors, out.code);
    assert!(!out.code.contains("WS_unassigned"), "{}", out.code);
    let program = spock_types::load("impl.spock", &out.code, None).unwrap();
    let report = check(&program, &Options { workers: 1, ..Options::exact() });
    assert!(matches!(report.outcome, Outcome::Ok | Outcome::Deadlock { .. }), "{report:?}");
    let _ = std::fs::remove_dir_all(&dir);
}
