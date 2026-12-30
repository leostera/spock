use spock_migrate::{MigrateOptions, migrate_file};
use std::fs;
use std::path::{Path, PathBuf};

fn temp_repo(tag: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!(
        "spock-modres-{tag}-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join(".git")).unwrap();
    root
}

fn write_tla(path: &Path, name: &str, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
}

fn assert_migrates_cleanly(entry: &Path) {
    let res = migrate_file(entry, None, &MigrateOptions::default()).unwrap();
    assert!(
        res.typecheck_errors.is_empty(),
        "unexpected typecheck errors: {:?}\n{}",
        res.typecheck_errors,
        res.code
    );
}

#[test]
fn resolves_extends_across_parent_child_and_sibling_subtrees_in_repo() {
    let root = temp_repo("extends");

    write_tla(&root.join("tla/Base.tla"), "Base", "EXTENDS Naturals\nBaseVal == 1");
    write_tla(
        &root.join("tracekit/tla/TraceKit.tla"),
        "TraceKit",
        "EXTENDS Naturals\nTraceVal == 2",
    );
    write_tla(
        &root.join("tla/examples/sub/Child.tla"),
        "Child",
        "EXTENDS Naturals\nChildVal == 3",
    );
    let entry = root.join("tla/examples/Main.tla");
    write_tla(
        &entry,
        "Main",
        "EXTENDS Naturals, Base, TraceKit, Child\n\
         VARIABLE x\n\
         Init == x = BaseVal + TraceVal + ChildVal\n\
         Next == x' = x",
    );

    assert_migrates_cleanly(&entry);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn resolves_instance_from_distant_repo_directory() {
    let root = temp_repo("instance");

    write_tla(
        &root.join("src/primitives/SharedCounter.tla"),
        "SharedCounter",
        "EXTENDS Naturals\n\
         VARIABLE count\n\
         Init == count = 0\n\
         Step == count < 2 /\\ count' = count + 1",
    );
    let entry = root.join("tests/fixtures/MCSharedCounter.tla");
    write_tla(
        &entry,
        "MCSharedCounter",
        "EXTENDS Naturals\n\
         VARIABLE count\n\
         C == INSTANCE SharedCounter\n\
         Init == C!Init\n\
         Next == C!Step",
    );

    assert_migrates_cleanly(&entry);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn transitive_extends_sees_both_module_dir_and_entry_dir() {
    let root = temp_repo("transitive");

    write_tla(&root.join("lib/Helper.tla"), "Helper", "EXTENDS Naturals\nHelperConst == 4");
    write_tla(
        &root.join("lib/Core.tla"),
        "Core",
        "EXTENDS Naturals, Helper, EntryLocal\nCoreVal == HelperConst + LocalConst",
    );
    write_tla(&root.join("app/EntryLocal.tla"), "EntryLocal", "EXTENDS Naturals\nLocalConst == 5");
    let entry = root.join("app/App.tla");
    write_tla(
        &entry,
        "App",
        "EXTENDS Naturals, Core\n\
         VARIABLE x\n\
         Init == x = CoreVal\n\
         Next == x' = x",
    );

    assert_migrates_cleanly(&entry);
    let _ = fs::remove_dir_all(&root);
}
