use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use spock_migrate::{MigrateObserver, MigrateOptions, migrate_file_with_observer};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir()
            .join(format!("spock-migrate-observe-{label}-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        Self(path)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Default, Debug)]
struct TestObserver {
    reads: Vec<(PathBuf, String)>,
    missing: Vec<PathBuf>,
    listings: Vec<(PathBuf, Vec<String>)>,
    incomplete: bool,
}

impl MigrateObserver for TestObserver {
    fn on_file_read(&mut self, path: &Path, content: &str) {
        self.reads.push((path.to_path_buf(), content.to_owned()));
    }

    fn on_missing_probe(&mut self, path: &Path) {
        self.missing.push(path.to_path_buf());
    }

    fn on_dir_listing(&mut self, dir: &Path, entries: &[String]) {
        self.listings.push((dir.to_path_buf(), entries.to_vec()));
    }

    fn on_incomplete_observation(&mut self) {
        self.incomplete = true;
    }
}

#[test]
fn tla_observer_records_root_extends_cfg_and_negative_probes() {
    let tmp = TempDir::new("tla");
    let sub = tmp.path().join("spec");
    fs::create_dir_all(&sub).expect("create spec subdir");

    // Current module resolution requires the exact filename beside the entry file.
    let helper_path = sub.join("Helper.tla");
    fs::write(&helper_path, "---- MODULE Helper ----\nEXTENDS Naturals\nInc(n) == n + 1\n====\n")
        .expect("write Helper.tla");

    // Direct EXTENDS module in `sub/`.
    let ext_path = sub.join("Defs.tla");
    fs::write(&ext_path, "---- MODULE Defs ----\nEXTENDS Naturals\nMaxVal == 2\n====\n")
        .expect("write Defs.tla");

    let root_path = sub.join("Main.tla");
    fs::write(
        &root_path,
        "---- MODULE Main ----\n\
         EXTENDS Naturals, Defs\n\
         VARIABLE x\n\
         H == INSTANCE Helper\n\
         Init == x = 0\n\
         Next == x < MaxVal /\\ x' = H!Inc(x)\n\
         ====\n",
    )
    .expect("write Main.tla");

    // No Main.cfg on disk: should record a negative probe for `sub/Main.cfg`.
    let mut obs = TestObserver::default();
    let res = migrate_file_with_observer(&root_path, None, &MigrateOptions::default(), &mut obs)
        .expect("migrate Main.tla");
    assert!(!res.code.is_empty());
    assert!(!obs.incomplete);

    let read_paths: Vec<&Path> = obs.reads.iter().map(|(p, _)| p.as_path()).collect();
    assert!(read_paths.contains(&root_path.as_path()), "missing root read: {read_paths:?}");
    assert!(read_paths.contains(&ext_path.as_path()), "missing EXTENDS read: {read_paths:?}");
    assert!(read_paths.contains(&helper_path.as_path()), "missing INSTANCE read: {read_paths:?}");

    let missing_cfg = sub.join("Main.cfg");
    assert!(
        obs.missing.contains(&missing_cfg),
        "expected negative probe for absent Main.cfg, got {:?}",
        obs.missing
    );
    assert!(obs.listings.is_empty(), "exact-filename resolution must not scan directories");
}

#[test]
fn tla_observer_records_missing_exact_filename_without_sibling_search() {
    let tmp = TempDir::new("tla-sibling");
    let root_dir = tmp.path().join("project");
    let spec_dir = root_dir.join("main_spec");
    let early_dir = root_dir.join("a_early");
    let late_dir = root_dir.join("z_lib");
    fs::create_dir_all(&spec_dir).expect("create spec dir");
    fs::create_dir_all(&early_dir).expect("create early dir");
    fs::create_dir_all(&late_dir).expect("create late dir");

    let lib_path = late_dir.join("SubMod.tla");
    fs::write(&lib_path, "---- MODULE SubMod ----\nEXTENDS Naturals\nStep(n) == n + 1\n====\n")
        .expect("write SubMod.tla");

    let main_path = spec_dir.join("App.tla");
    fs::write(
        &main_path,
        "---- MODULE App ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         S == INSTANCE SubMod\n\
         Init == x = 0\n\
         Next == x < 2 /\\ x' = S!Step(x)\n\
         ====\n",
    )
    .expect("write App.tla");

    let mut obs = TestObserver::default();
    let err = migrate_file_with_observer(&main_path, None, &MigrateOptions::default(), &mut obs)
        .expect_err("a sibling directory must not supply an undeclared module");
    assert!(err.contains("SubMod"), "{err}");
    assert!(!obs.incomplete);
    assert!(obs.missing.contains(&spec_dir.join("SubMod.tla")));
    assert!(!obs.reads.iter().any(|(path, _)| path == &lib_path));
    assert!(obs.listings.is_empty());
}

#[test]
fn quint_observer_records_root_imports_and_missing_imports() {
    let tmp = TempDir::new("qnt");
    let lib_path = tmp.path().join("lib.qnt");
    fs::write(&lib_path, "module lib {\n  pure def bump(n: int): int = n + 1\n}\n")
        .expect("write lib.qnt");

    let main_path = tmp.path().join("main.qnt");
    fs::write(
        &main_path,
        "module main {\n\
           import lib.* from \"./lib\"\n\
           import absent.* from \"./absent\"\n\
           var x: int\n\
           action init = { x' = 0 }\n\
           action step = all { x < 2, x' = bump(x) }\n\
         }\n",
    )
    .expect("write main.qnt");

    let mut obs = TestObserver::default();
    let res = migrate_file_with_observer(&main_path, None, &MigrateOptions::default(), &mut obs)
        .expect("migrate main.qnt");
    assert!(!res.code.is_empty());
    assert!(!obs.incomplete);

    let read_paths: Vec<&Path> = obs.reads.iter().map(|(p, _)| p.as_path()).collect();
    assert!(read_paths.contains(&main_path.as_path()), "missing root read: {read_paths:?}");
    assert!(
        read_paths.iter().any(|p| p.ends_with("lib.qnt")),
        "missing imported lib.qnt read: {read_paths:?}"
    );
    assert!(
        obs.missing.iter().any(|p| p.ends_with("absent.qnt")),
        "expected missing probe for absent.qnt, got {:?}",
        obs.missing
    );
}

#[cfg(unix)]
#[test]
fn quint_observer_records_skipped_symlink_alias() {
    use std::os::unix::fs::symlink;

    let tmp = TempDir::new("qnt-symlink-alias");
    let real_path = tmp.path().join("real.qnt");
    let alias_path = tmp.path().join("alias.qnt");
    fs::write(&real_path, "module real_mod {\n  pure val LIMIT = 4\n}\n").expect("write real.qnt");
    symlink(&real_path, &alias_path).expect("symlink alias.qnt -> real.qnt");

    let main_path = tmp.path().join("main.qnt");
    fs::write(
        &main_path,
        "module main {\n\
           import alt_mod.* from \"./alias\"\n\
           import real_mod.* from \"./real\"\n\
           var x: int\n\
           action init = { x' = 0 }\n\
           action step = { x' = if (x < LIMIT) x + 1 else 0 }\n\
         }\n",
    )
    .expect("write main.qnt");

    let mut obs = TestObserver::default();
    let res = migrate_file_with_observer(&main_path, None, &MigrateOptions::default(), &mut obs)
        .expect("migrate main.qnt");
    assert!(!res.code.is_empty());
    assert!(!obs.incomplete);

    let read_paths: Vec<&Path> = obs.reads.iter().map(|(p, _)| p.as_path()).collect();
    assert!(
        read_paths.iter().any(|p| p.ends_with("real.qnt")),
        "missing real.qnt read: {read_paths:?}"
    );
    assert!(
        read_paths.iter().any(|p| p.ends_with("alias.qnt")),
        "skipped symlink alias.qnt must still be observed: {read_paths:?}"
    );
}
