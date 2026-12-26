//! End-to-end CLI tests for traits, `any Trait` multi-impl model expansion, cross-module `use`,
//! and `spock fmt`.

use std::{fs, path::PathBuf, process::Command, sync::OnceLock};

fn cache() -> &'static PathBuf {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    DIR.get_or_init(|| tempfile::tempdir().expect("temp cache dir").keep())
}

fn run_spock(args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_spock"))
        .env("SPOCK_CACHE_DIR", cache())
        .args(args)
        .output()
        .expect("spock runs");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn cli_expands_cross_module_traits_and_filters_by_model_name() {
    let dir = tempfile::tempdir().expect("tempdir");
    let db_path = dir.path().join("db.spock");
    let app_path = dir.path().join("app.spock");

    fs::write(
        &db_path,
        "\
type Task = 0..2;
type Status = | Missing | Open | Done;
type Ack = | Ok | Failed;

trait Db {
    action init() -> Self;
    action put(self, t: Task, s: Status) -> (Self, Ack);
    action get(&self, t: Task) -> Status;
}

struct Mem {
    rows: Map<Task, Status>,
}

impl Db for Mem {
    action init() -> Self { Mem { rows: { t -> Status::Missing for t: Task } } }

    action put(self, t: Task, s: Status) -> (Self, Ack) {
        (Self { rows: self.rows.update(t, s) }, Ack::Ok)
    }

    action get(&self, t: Task) -> Status { self.rows[t] }
}

struct Flaky {
    inner: Mem,
}

impl Db for Flaky {
    action init() -> Self {
        let inner = Mem::init();
        Flaky { inner }
    }

    action put(self, t: Task, s: Status) -> (Self, Ack) {
        any {
            {
                let (inner, ack) = self.inner.put(t, s);
                (Self { inner }, ack)
            },
            (self, Ack::Failed),
        }
    }

    action get(&self, t: Task) -> Status { self.inner.get(t) }
}
",
    )
    .expect("write db.spock");

    fs::write(
        &app_path,
        "\
use db;

struct App {
    shown: Map<db::Task, db::Status>,
    finished: Set<db::Task>,
    db: any db::Db,
}

impl App {
    action init() -> App {
        let d = db::Db::init();
        App { shown: { t -> db::Status::Missing for t: db::Task }, finished: {}, db: d }
    }

    action add(self, t: db::Task) -> App {
        require self.shown[t] == db::Status::Missing;
        let (d, ack) = self.db.put(t, db::Status::Open);
        match ack {
            Ok => App { ..self, shown: self.shown.update(t, db::Status::Open), db: d },
            Failed => App { ..self, db: d },
        }
    }

    action complete(self, t: db::Task) -> App {
        require self.shown[t] == db::Status::Open;
        let (d, _) = self.db.put(t, db::Status::Done);
        App { ..self, shown: self.shown.update(t, db::Status::Done), finished: self.finished | {t}, db: d }
    }

    action refresh(self, t: db::Task) -> App {
        let s = self.db.get(t);
        App { ..self, shown: self.shown.update(t, s) }
    }

    action next(self) -> App {
        any t: db::Task { self.add(t), self.complete(t), self.refresh(t) }
    }

    fn no_zombies(self) -> Bool {
        all t in self.finished { self.shown[t] != db::Status::Open }
    }
}

model app {
    init = App::init;
    next = App::next;
    invariants = [App::no_zombies];
}

model mem_only {
    ..app;
    type db::Db = db::Mem;
}
",
    )
    .expect("write app.spock");

    let app = app_path.to_str().expect("utf8 path");

    // 1. `--model app` runs both `app[db::Db=db::Mem]` (ok) and `app[db::Db=db::Flaky]` (fail).
    let (code, stdout, stderr) = run_spock(&["check", app, "--model", "app", "--workers", "2"]);
    let combined = format!("{stdout}\n{stderr}");
    assert_ne!(code, 0, "Flaky should violate no_zombies:\n{combined}");
    assert!(combined.contains("app[db::Db=db::Mem]"), "{combined}");
    assert!(combined.contains("app[db::Db=db::Flaky]"), "{combined}");
    assert!(combined.contains("App::no_zombies"), "{combined}");

    // From within spec/, inferring the entry's parent as the root silently checks
    // only Mem. The failure in the other implementation must still be reported.
    let root = dir.path().join("spec");
    fs::create_dir_all(root.join("lib")).unwrap();
    fs::copy(&db_path, root.join("db.spock")).unwrap();
    fs::copy(&app_path, root.join("lib/app.spock")).unwrap();
    let nested = Command::new(env!("CARGO_BIN_EXE_spock"))
        .current_dir(root)
        .env("SPOCK_CACHE_DIR", cache())
        .args(["check", "lib/app.spock", "--model", "app", "--json", "--no-cache"])
        .output()
        .unwrap();
    assert_eq!(nested.status.code(), Some(1), "{nested:?}");
    let reports: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&nested.stdout)
        .into_iter()
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(reports.len(), 2);
    assert_eq!(reports[0]["model"], "app[db::Db=db::Mem]");
    assert_eq!(reports[1]["model"], "app[db::Db=db::Flaky]");
    assert_eq!(reports[1]["outcome"]["name"], "App::no_zombies");

    // 2. `--model app[db::Db=db::Mem]` runs only the passing impl.
    let (code, stdout, stderr) =
        run_spock(&["check", app, "--model", "app[db::Db=db::Mem]", "--workers", "2"]);
    assert_eq!(code, 0, "stdout={stdout}\nstderr={stderr}");

    // 3. `--model mem_only` (explicit `type db::Db = db::Mem;`) passes cleanly.
    let (code, stdout, stderr) =
        run_spock(&["check", app, "--model", "mem_only", "--workers", "2"]);
    assert_eq!(code, 0, "stdout={stdout}\nstderr={stderr}");

    // 4. `spock check --symbolic` works on monomorphized trait models too (zero SMT changes).
    let (code, stdout, stderr) = run_spock(&[
        "check",
        app,
        "--model",
        "app[db::Db=db::Flaky]",
        "--symbolic",
        "--depth",
        "4",
    ]);
    let combined = format!("{stdout}\n{stderr}");
    assert_ne!(code, 0, "symbolic check should find Flaky zombie bug:\n{combined}");
    assert!(combined.contains("App::no_zombies"), "{combined}");

    // 5. `spock fmt` formats both files idempotently and preserves `&self` and `any db::Db`.
    let db = db_path.to_str().expect("utf8 path");
    let (code, _, stderr) = run_spock(&["fmt", db, app]);
    assert_eq!(code, 0, "fmt failed: {stderr}");
    let (code, _, stderr) = run_spock(&["fmt", "--check", db, app]);
    assert_eq!(code, 0, "fmt --check failed: {stderr}");
    let fmt_db = fs::read_to_string(&db_path).expect("read db");
    let fmt_app = fs::read_to_string(&app_path).expect("read app");
    assert!(fmt_db.contains("action get(&self, t: Task) -> Status"), "{fmt_db}");
    assert!(fmt_app.contains("db: any db::Db"), "{fmt_app}");
}
