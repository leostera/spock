//! Linux CUDA checks use a private socket so the tests never reach a user's daemon.
#![cfg(all(target_os = "linux", target_env = "gnu"))]

use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::PathBuf,
    process::{Command, Output},
    thread,
    time::{Duration, Instant},
};

use serde_json::Value;

struct Fixture(tempfile::TempDir);

impl Fixture {
    fn new() -> Self {
        Self(
            tempfile::Builder::new()
                .permissions(fs::Permissions::from_mode(0o700))
                .tempdir()
                .unwrap(),
        )
    }

    fn socket(&self) -> PathBuf {
        self.0.path().join("spock.sock")
    }

    fn spock(&self) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_spock"));
        cmd.current_dir(self.0.path())
            .env("SPOCK_DAEMON_SOCKET", self.socket())
            .env("SPOCK_NO_MESH", "1")
            .env("SPOCK_CACHE_DIR", self.0.path().join("cache"))
            .env_remove("SPOCK_GPU_DAEMON")
            .env_remove("SPOCK_GPU_DEBUG")
            .env_remove("SPOCK_CUDA_DEBUG");
        cmd
    }

    fn counter(&self, limit: u32) {
        let source = format!(
            "struct State {{ x: Int }}
             impl State {{
                 action init() -> State {{ State {{ x: 0 }} }}
                 action next(self) -> State {{
                     require self.x < {limit};
                     Self {{ ..self, x: self.x + 1 }}
                 }}
             }}
             model count {{ init = State::init; next = State::next; deadlock = false; }}"
        );
        fs::write(self.0.path().join("counter.spock"), source).unwrap();
    }

    fn check(&self) -> Command {
        let mut cmd = self.spock();
        cmd.args([
            "check",
            "--local",
            "counter.spock",
            "--exact",
            "--workers",
            "1",
            "--no-cache",
            "--no-config",
            "--json",
        ]);
        cmd
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        if self.socket().exists() {
            let _ = self.spock().args(["daemon", "stop"]).output();
        }
    }
}

fn json(out: &Output) -> Value {
    assert!(out.status.success(), "{out:?}");
    serde_json::from_slice(&out.stdout).unwrap_or_else(|_| panic!("{out:?}"))
}

fn check(cmd: &mut Command, distinct: u32) -> (Value, String) {
    let out = cmd.output().unwrap();
    let mut report = json(&out);
    assert_eq!(report["passed"], true, "{out:?}");
    assert_eq!(report["distinct"], distinct, "{out:?}");
    report.as_object_mut().unwrap().remove("seconds");
    (report, String::from_utf8(out.stderr).unwrap())
}

#[test]
fn cpu_and_local_gpu_checks_leave_the_daemon_stopped() {
    let f = Fixture::new();
    f.counter(3);
    let (cpu, _) = check(f.check().arg("--no-gpu"), 4);
    assert!(!f.socket().exists());
    let (local, notes) = check(
        f.check().arg("--gpu").env("SPOCK_GPU_DAEMON", "0").env("CUDA_VISIBLE_DEVICES", ""),
        4,
    );
    assert!(!notes.contains("resident worker"), "{notes}");
    assert!(!f.socket().exists());
    assert_eq!(cpu, local);
}

#[test]
fn a_daemon_disconnect_while_negotiating_cuda_keeps_the_local_answer() {
    use std::{
        io::{BufRead as _, BufReader},
        os::unix::net::{UnixListener, UnixStream},
    };

    let f = Fixture::new();
    f.counter(3);
    let (cpu, _) = check(f.check().arg("--no-gpu"), 4);
    let listener = UnixListener::bind(f.socket()).unwrap();
    let server = thread::spawn(move || {
        let (stream, _) = listener.accept().unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let mut line = String::new();
        BufReader::new(stream).read_line(&mut line).unwrap();
        line
    });
    let (report, _) = check(f.check().arg("--gpu").env("CUDA_VISIBLE_DEVICES", ""), 4);
    // Unblock accept even if a regression skipped the daemon altogether.
    drop(UnixStream::connect(f.socket()));
    let request: Value = serde_json::from_str(&server.join().unwrap()).unwrap();
    assert_eq!(request["method"], "cuda.identity");
    assert_eq!(report, cpu);
}

fn resident(f: &Fixture, distinct: u32) -> (Value, u32) {
    let (report, notes) = check(f.check().arg("--gpu"), distinct);
    assert!(notes.contains("checked on CUDA GPU") && !notes.contains("replayed"), "{notes}");
    let (_, id) = notes.split_once("resident worker ").unwrap_or_else(|| panic!("{notes}"));
    let pid = id.split_once(|c: char| !c.is_ascii_digit()).unwrap().0.parse().unwrap();
    (report, pid)
}

#[test]
#[ignore = "requires an NVIDIA GPU"]
fn checks_reuse_one_worker_across_edits_and_recover_after_worker_exit() {
    let f = Fixture::new();
    f.counter(3);
    let (_, worker) = resident(&f, 4);
    let daemon = json(&f.spock().args(["daemon", "start", "--gpu", "--json"]).output().unwrap());
    assert_eq!(daemon["cuda_worker_pid"], worker, "{daemon}");

    f.counter(5);
    let (updated, reused) = resident(&f, 6);
    assert_eq!(worker, reused);
    let (local, notes) = check(f.check().arg("--gpu").env("SPOCK_GPU_DAEMON", "0"), 6);
    assert!(notes.contains("checked on CUDA GPU") && !notes.contains("resident worker"), "{notes}");
    assert_eq!(updated, local);

    // Signal only this private daemon's worker. Wait for exit before asking for a replacement.
    let status = format!("/proc/{worker}/status");
    let parent = format!("PPid:\t{}", daemon["pid"]);
    assert!(worker > 1 && fs::read_to_string(&status).unwrap().lines().any(|line| line == parent));
    assert!(Command::new("kill").args(["-KILL", &worker.to_string()]).status().unwrap().success());
    let deadline = Instant::now() + Duration::from_secs(5);
    while let Ok(s) = fs::read_to_string(&status) {
        if s.contains("State:\tZ") {
            break;
        }
        assert!(Instant::now() < deadline, "worker {worker} did not exit");
        thread::sleep(Duration::from_millis(10));
    }
    let (recovered, replacement) = resident(&f, 6);
    assert_ne!(replacement, worker);
    assert_eq!(recovered, local);
}

/// Milliseconds after "jit " in a GPU note, e.g. "jit 237.8 ms".
fn jit_ms(note: &str) -> f64 {
    let (_, rest) = note.split_once("jit ").unwrap_or_else(|| panic!("{note}"));
    rest.split_once(" ms").unwrap().0.parse().unwrap()
}

#[test]
#[ignore = "requires an NVIDIA GPU"]
fn no_cache_still_reuses_compiled_cuda_kernels() {
    let f = Fixture::new();
    f.counter(3);
    let (_, first) = resident(&f, 4);
    let ptx = f.0.path().join("cache/cuda-ptx");
    assert!(fs::read_dir(&ptx).unwrap().next().is_some(), "the compiler cache is kept");
    // The same model and cache dir compile no kernel again, still without the answer cache.
    let (_, notes) = check(f.check().arg("--gpu"), 4);
    assert!(notes.contains("resident worker"), "{notes}");
    assert!(jit_ms(&notes) < 50.0, "{notes}");
    let (_, again) = resident(&f, 4);
    assert_eq!(first, again);
    // SPOCK_CUDA_NO_CACHE=1 still bypasses the PTX cache and module reuse.
    let (_, bypassed) = check(f.check().arg("--gpu").env("SPOCK_CUDA_NO_CACHE", "1"), 4);
    assert!(bypassed.contains("checked on CUDA GPU"), "{bypassed}");
    assert!(jit_ms(&bypassed) > 50.0, "{bypassed}");
}

#[test]
#[ignore = "requires an NVIDIA GPU"]
fn gpu_successes_are_cached_like_cpu_ones_and_fallback_still_populates_it() {
    let f = Fixture::new();
    f.counter(3);
    let run = |hide_gpu: bool| {
        let mut cmd = f.spock();
        cmd.args([
            "check",
            "--local",
            "counter.spock",
            "--gpu",
            "--exact",
            "--workers",
            "1",
            "--no-config",
            "--json",
        ]);
        if hide_gpu {
            cmd.env("CUDA_VISIBLE_DEVICES", "");
        }
        check(&mut cmd, 4)
    };
    // A completed GPU check is stored under the same report key as the CPU
    // (9df35fa4), so the second run is answered from the cache.
    let (gpu, notes) = run(false);
    assert!(notes.contains("resident worker"), "{notes}");
    assert!(f.0.path().join("cache/v1/builds").exists());
    let (cached, notes) = run(false);
    assert!(notes.contains("answered from the cache"), "{notes}");
    assert_eq!(cached, gpu);
    // A fresh model that falls back to the CPU populates the same cache.
    f.counter(5);
    let fallback = |hide_gpu: bool| {
        let mut cmd = f.spock();
        cmd.args([
            "check",
            "--local",
            "counter.spock",
            "--gpu",
            "--exact",
            "--workers",
            "1",
            "--no-config",
            "--json",
        ]);
        if hide_gpu {
            cmd.env("CUDA_VISIBLE_DEVICES", "");
        }
        check(&mut cmd, 6)
    };
    let (cpu, notes) = fallback(true);
    assert!(notes.contains("falling back to CPU"), "{notes}");
    let (cached_cpu, notes) = fallback(true);
    assert!(notes.contains("answered from the cache"), "{notes}");
    assert_eq!(cached_cpu, cpu);
}
