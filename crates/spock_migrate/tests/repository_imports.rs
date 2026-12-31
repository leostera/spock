//! Missing imports resolve from the pinned repository checkout, never by guesswork.
use spock_migrate::{MigrateObserver, MigrateOptions, migrate_file, migrate_file_with_observer};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Repo(PathBuf);

impl Repo {
    fn new(label: &str) -> Self {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir()
            .join(format!("spock-repo-import-{label}-{}-{n}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(path.join(".git")).expect("create .git marker");
        Self(path)
    }

    fn write(&self, rel: &str, body: &str) -> PathBuf {
        let path = self.0.join(rel);
        fs::create_dir_all(path.parent().unwrap()).expect("create parent dir");
        fs::write(&path, body).expect("write module");
        path
    }

    fn migrate(&self, rel: &str) -> Result<spock_migrate::MigrateResult, String> {
        migrate_file(&self.0.join(rel), None, &MigrateOptions::default())
    }
}

impl Drop for Repo {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const LIB: &str = "---- MODULE Lib ----\nEXTENDS Naturals\nStep(n) == n + 1\n====\n";
const APP: &str = "---- MODULE App ----\n\
EXTENDS Naturals, Lib\n\
VARIABLE x\n\
Init == x = 0\n\
Next == x < 2 /\\ x' = Step(x)\n\
====\n";

#[test]
fn unique_module_elsewhere_in_the_repository_resolves() {
    let repo = Repo::new("unique");
    repo.write("lib/Lib.tla", LIB);
    repo.write("spec/App.tla", APP);
    let result = repo.migrate("spec/App.tla").expect("repository module resolves");
    assert!(result.typecheck_errors.is_empty(), "{}", result.code);
}

#[test]
fn a_module_beside_the_importer_wins_over_a_repository_copy() {
    let repo = Repo::new("local-first");
    repo.write("spec/Lib.tla", LIB);
    repo.write("lib/Lib.tla", LIB);
    repo.write("spec/App.tla", APP);
    let result = repo.migrate("spec/App.tla").expect("local module resolves");
    assert!(result.typecheck_errors.is_empty(), "{}", result.code);
}

#[test]
fn duplicate_repository_modules_are_ambiguous_not_chosen() {
    let repo = Repo::new("ambiguous");
    repo.write("a/Lib.tla", LIB);
    repo.write("b/Lib.tla", LIB);
    repo.write("spec/App.tla", APP);
    let err = repo.migrate("spec/App.tla").expect_err("two copies must not be guessed between");
    assert!(err.contains("ambiguous module Lib"), "{err}");
}

#[test]
fn an_absent_module_still_fails_with_its_name() {
    let repo = Repo::new("absent");
    repo.write("spec/App.tla", APP);
    let err = repo.migrate("spec/App.tla").expect_err("no copy exists to resolve");
    assert!(err.contains("Lib"), "{err}");
}

#[test]
fn a_repository_resolution_is_not_cached_as_a_complete_manifest() {
    let repo = Repo::new("observe");
    repo.write("lib/Lib.tla", LIB);
    let main = repo.write("spec/App.tla", APP);
    let mut reads = Vec::new();
    let mut missing = Vec::new();
    let mut incomplete = false;
    struct Observe<'a> {
        reads: &'a mut Vec<PathBuf>,
        missing: &'a mut Vec<PathBuf>,
        incomplete: &'a mut bool,
    }
    impl MigrateObserver for Observe<'_> {
        fn on_file_read(&mut self, path: &Path, _content: &str) {
            self.reads.push(path.to_path_buf());
        }
        fn on_missing_probe(&mut self, path: &Path) {
            self.missing.push(path.to_path_buf());
        }
        fn on_incomplete_observation(&mut self) {
            *self.incomplete = true;
        }
    }
    let mut obs = Observe { reads: &mut reads, missing: &mut missing, incomplete: &mut incomplete };
    migrate_file_with_observer(&main, None, &MigrateOptions::default(), &mut obs)
        .expect("repository module resolves");
    assert!(reads.iter().any(|p| p.ends_with("lib/Lib.tla")), "{reads:?}");
    assert!(missing.iter().any(|p| p.ends_with("spec/Lib.tla")), "{missing:?}");
    assert!(incomplete, "a repository-wide lookup cannot be a complete dependency manifest");
}

#[test]
fn relative_entry_paths_resolve_from_the_repository_too() {
    let repo = Repo::new("relative");
    repo.write("lib/Lib.tla", LIB);
    let app = repo.write("spec/App.tla", APP);
    let cwd = std::env::current_dir().expect("current dir");
    let depth = cwd.components().filter(|c| matches!(c, std::path::Component::Normal(_))).count();
    let relative =
        PathBuf::from("../".repeat(depth)).join(app.strip_prefix("/").expect("absolute temp path"));
    let result = migrate_file(&relative, None, &MigrateOptions::default())
        .expect("relative entry resolves repository module");
    assert!(result.typecheck_errors.is_empty(), "{}", result.code);
}
