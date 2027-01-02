#!/usr/bin/env python3
"""Tests for first_launch.py. They run a fake `spock`, never a real one.

    python3 bench/featured/test_first_launch.py

The fake follows the real CLI: notes go to stderr and the report to stdout, and the
first GPU check on a socket starts a detached daemon that outlives the check. Here that
daemon is a small Python process, so the tests can tell whether cleanup really ended it.

A `sitecustomize` module loaded into the capture process scripts the load average and
records every process it starts or signals, so nothing depends on how busy the host is.
"""

import contextlib
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cold_cache  # noqa: E402

PRODUCER = HERE / "first_launch.py"
CASES = json.loads((HERE / "cases.json").read_text())
CASE = "two_phase_9"
SPEC = ((HERE.parents[1] / "specs" / (CASES[CASE]["base"] + ".spock")).read_text()
        + "\n\n" + CASES[CASE]["model"] + "\n")
KINDS = ("first_launch_no_worker", "second_launch_worker_up")
WORKER = re.compile(r"resident worker (\d+)")
LAUNCHES = 6
QUIET, BUSY = 1.0, 9.0

# Values a capture must not pass on: each would change what is measured, or where.
POISON = {
    "SPOCK_GPU_DAEMON": "0",
    "SPOCK_GPU_DEBUG": "1",
    "SPOCK_CUDA_DEBUG": "1",
    "SPOCK_CUDA_NO_CACHE": "1",
    "SPOCK_WORKERS": "1",
    "SPOCK_MAX_MEMORY": "1M",
}

FAKE = r'''
import fcntl, json, os, socket, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CONFIG = json.loads((ROOT / "config.json").read_text())


def log(event, **fields):
    with (ROOT / "log.jsonl").open("a") as out:
        out.write(json.dumps({"event": event, **fields}) + "\n")


def events(name):
    path = ROOT / "log.jsonl"
    rows = [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []
    return [row for row in rows if row["event"] == name]


def option(argv, name):
    return argv[argv.index(name) + 1] if name in argv else None


def private(path):
    if not Path(path).resolve().is_relative_to(ROOT / "tmp"):
        sys.exit("fake CLI refuses paths outside its temporary directory")
    return path


def ask(path, request):
    """One request to the daemon on `path`, or None when nothing is listening."""
    with socket.socket(socket.AF_UNIX) as client:
        try:
            client.connect(path)
        except OSError:
            return None
        client.sendall(request.encode() + b"\n")
        return client.makefile().readline().strip()


def serve(path):
    lock = open(path + ".lock", "w")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    listener = socket.socket(socket.AF_UNIX)
    listener.bind(path)
    listener.listen()
    listener.settimeout(0.05)
    # Real CUDA notes identify a separate process, not the daemon status pid.
    worker_pid = os.getpid() + 100000
    log("serve", socket=path, pid=os.getpid(), worker=worker_pid)
    deadline = time.monotonic() + 90
    while time.monotonic() < deadline and not (ROOT / "quit").exists():
        try:
            client, _ = listener.accept()
        except socket.timeout:
            continue
        with client:
            request = client.makefile().readline().strip()
            pid = worker_pid if request == "worker" else os.getpid()
            client.sendall(f"{pid}\n".encode())
        if request == "shutdown" and not CONFIG["ignore_stop"]:
            break
    # Like the real daemon, the socket goes first and the lock only once threads join.
    Path(path).unlink(missing_ok=True)
    time.sleep(0.05)
    log("exit", socket=path, pid=os.getpid())
    Path(path + ".lock").unlink(missing_ok=True)


def worker(path):
    pid = ask(path, "worker")
    if pid is None:
        subprocess.Popen([sys.executable, __file__, "fake-serve", path], start_new_session=True,
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL)
        deadline = time.monotonic() + 20
        while pid is None and time.monotonic() < deadline:
            time.sleep(0.01)
            pid = ask(path, "worker")
    return int(pid)


def check(argv):
    index = len(events("check"))
    mode = CONFIG["modes"].get(str(index), "ok")
    spec = private(next(Path(arg) for arg in argv if arg.endswith(".spock")))
    cache = private(Path(os.environ["SPOCK_CACHE_DIR"]))
    path = private(os.environ["SPOCK_DAEMON_SOCKET"])
    log("check", argv=argv, cwd=os.getcwd(), pid=os.getpid(), socket=path, cache=str(cache),
        cache_used=cache.exists() and any(cache.iterdir()), spec=spec.read_text(),
        inherited=[k for k, v in CONFIG["poison"].items() if os.getenv(k) == v])
    cache.mkdir(parents=True, exist_ok=True)
    (cache / "kernel").write_text("compiled")

    pid = worker(path)
    if mode == "hang":
        log("hanging")
        time.sleep(90)
    if mode == "changed_binary":
        with open(__file__, "a") as out:
            out.write("\n# replaced during the run\n")
    if mode == "other_worker":
        pid += 1
    if mode == "earlier_worker":
        pid = events("serve")[0]["worker"]
    if mode == "zero_worker":
        pid = 0

    model = option(argv, "--model")
    timings = f"jit 1.0 ms, bfs 2.0 ms, resident worker {pid}"
    message = {
        "no_note": None,
        "cpu_fallback": "spock: GPU unavailable (no device); falling back to CPU engine",
        "ineligible": "spock: GPU ineligible (too wide); falling back to CPU engine",
        "no_worker": "spock: checked on CUDA GPU (2 words, 3b ints, jit 1.0 ms, bfs 2.0 ms)",
        "replayed": f"spock: checked on CUDA GPU (2 words, 3b ints, resident worker {pid};"
                    " replayed on CPU)",
    }.get(mode, f"spock: checked on CUDA GPU (2 words, 3b ints, {timings})")
    if message:
        note = {"version": 1, "kind": "note", "spec": str(spec), "model": model,
                "message": message}
        if mode == "wrong_note":
            note["model"] = "three_rms"
        print(json.dumps(note), file=sys.stderr, flush=True)
        if mode == "two_notes":
            print(json.dumps(note), file=sys.stderr)

    report = {"version": 1, "spec": str(spec), "model": model, "outcome": {"kind": "ok"},
              "distinct": CONFIG["distinct"], "generated": CONFIG["generated"], "depth": 29,
              "seconds": 0.1, "unchecked": [], "trace": [], "expected": "ok",
              "expectation_matched": True, "passed": True}
    report.update({
        "distinct": {"distinct": report["distinct"] + 1},
        "generated": {"generated": report["generated"] + 1},
        "violation": {"outcome": {"kind": "invariant", "name": "consistent"}},
        "not_passed": {"passed": False},
        "unmatched": {"expectation_matched": False},
        "bad_flag": {"passed": 1},
        "float_count": {"distinct": float(report["distinct"])},
        "wrong_spec": {"spec": "other.spock"},
        "nonfinite": {"seconds": float("nan")},
        "with_trace": {"trace": [{}]},
        "unchecked": {"unchecked": ["liveness"]},
        "other_model": {"model": "two_rms"},
    }.get(mode, {}))
    if mode == "malformed":
        print('{"version": 1, "distinct":')
    elif mode == "duplicate_key":
        print('{"distinct": 0, ' + json.dumps(report)[1:])
    elif mode != "no_report":
        print(json.dumps(report))
    if mode == "two_reports":
        print(json.dumps(report))
    return 1 if mode == "exit_code" else 0


def daemon(argv):
    path = private(option(argv, "--socket") or os.environ["SPOCK_DAEMON_SOCKET"])
    command = next((arg for arg in argv if arg in ("stop", "status")), None)
    log("daemon", command=command, argv=argv, socket=path)
    if command == "stop":
        stopped = ask(path, "shutdown") is not None
        print(json.dumps({"status": "stopped" if stopped else "not_running", "socket": path}))
        return 0
    if command == "status":
        pid = ask(path, "status")
        if pid is None:
            if CONFIG["status"] == "already_running":
                print(json.dumps({"pid": 1234, "socket": path}, indent=2))
                return 0
            if CONFIG["status"] == "wrong_endpoint":
                path += ".other"
            print(json.dumps({"running": False, "socket": path, "error": "not running"}))
            return 1
        if CONFIG["status"] == "changed_daemon" and len(events("check")) == 2:
            pid = int(pid) + 1
        print(json.dumps({"pid": int(pid), "socket": path}, indent=2))
        return 0
    return 2


command, *rest = sys.argv[1:] or [""]
if command == "fake-serve":
    serve(private(rest[0]))
elif command == "check":
    sys.exit(check(rest))
elif command == "daemon":
    sys.exit(daemon(rest))
else:
    log("unexpected", argv=sys.argv[1:])
    sys.exit(2)
'''

GUARD = r'''
import json, os, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if Path(sys.argv[0]).name == "first_launch.py":
    CONFIG = json.loads((ROOT / "config.json").read_text())

    def record(event, args):
        if event == "subprocess.Popen":
            row = {"event": "spawn", "argv": [os.fsdecode(arg) for arg in args[1]]}
        elif event in ("os.kill", "os.killpg"):
            row = {"event": "signal", "pid": args[0]}
        elif event in ("os.system", "os.exec", "os.posix_spawn"):
            row = {"event": "spawn", "argv": [event]}
        else:
            return
        with (ROOT / "guard.jsonl").open("a") as out:
            out.write(json.dumps(row) + "\n")
        if row["event"] == "spawn":
            if event != "subprocess.Popen" or os.fsdecode(args[0]) != str(ROOT / "spock"):
                raise PermissionError("only the fake CLI may be launched")
        else:
            events = (ROOT / "log.jsonl").read_text().splitlines()
            if not any(e["event"] == "check" and e["pid"] == args[0] for e in map(json.loads, events)):
                raise PermissionError("only fake checks may be signalled")

    def getloadavg():
        log = ROOT / "log.jsonl"
        checks = log.read_text().count('"event": "check"') if log.exists() else 0
        busy = CONFIG["busy_after"] is not None and checks >= CONFIG["busy_after"]
        load = CONFIG["busy"] if busy else CONFIG["quiet"]
        return (load, load, load)

    os.getloadavg = getloadavg
    sys.addaudithook(record)
'''


def rows(path):
    return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []


class Capture:
    """One private sandbox: a fake spock, a temp root, and the process under test."""

    def __init__(self, modes=None, *, busy_after=None, ignore_stop=False, status=None):
        # A Unix socket path holds about 100 bytes, and macOS's default temp root uses half.
        self.root = Path(tempfile.mkdtemp(prefix="fl-", dir="/tmp")).resolve()
        self.tmp = self.root / "tmp"
        self.tmp.mkdir()
        (self.root / "guard").mkdir()
        (self.root / "guard/sitecustomize.py").write_text(GUARD)
        (self.root / "config.json").write_text(json.dumps({
            "modes": {str(k): v for k, v in (modes or {}).items()},
            "busy_after": busy_after, "busy": BUSY, "quiet": QUIET, "ignore_stop": ignore_stop,
            "distinct": CASES[CASE]["distinct"], "generated": CASES[CASE]["generated"],
            "status": status, "poison": POISON,
        }))
        self.spock = self.root / "spock"
        self.spock.write_text(f"#!{sys.executable}\n{FAKE}")
        self.spock.chmod(0o755)
        self.sha = hashlib.sha256(self.spock.read_bytes()).hexdigest()
        self.inherited = self.root / "inherited"
        self.env = {
            **POISON, "HOME": str(self.root), "TMPDIR": str(self.tmp), "PATH": str(self.root),
            "PYTHONNOUSERSITE": "1", "PYTHONDONTWRITEBYTECODE": "1",
            "PYTHONPATH": str(self.root / "guard"),
            "SPOCK_CACHE_DIR": str(self.inherited / "cache"),
            "SPOCK_DAEMON_SOCKET": str(self.inherited / "spockd.sock"),
        }

    def start(self, **overrides):
        options = {"spock": self.spock, "workers": 64, "max-load": 4, "timeout": 30, **overrides}
        argv = [sys.executable, str(PRODUCER)]
        for name, value in options.items():
            # `--name=value` so a negative value is not read as another option.
            argv.append(f"--{name}={value}")
        self.process = subprocess.Popen(argv, cwd=self.root, env=self.env, text=True,
                                        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                        stderr=subprocess.PIPE)
        return self.process

    def finish(self, process):
        try:
            self.stdout, self.stderr = process.communicate(timeout=90)
        except subprocess.TimeoutExpired:
            process.kill()
            process.communicate()
            raise
        self.rc = process.returncode
        return self

    def run(self, **overrides):
        return self.finish(self.start(**overrides))

    def events(self, name):
        return [row for row in rows(self.root / "log.jsonl") if row["event"] == name]

    def guarded(self, name):
        return [row for row in rows(self.root / "guard.jsonl") if row["event"] == name]

    def wait_for(self, name, count=1):
        deadline = time.monotonic() + 30
        while len(self.events(name)) < count and time.monotonic() < deadline:
            time.sleep(0.02)
        return len(self.events(name)) >= count

    def close(self):
        """End any fake daemon a faulty capture left behind, then drop the sandbox."""
        if hasattr(self, "process") and self.process.poll() is None:
            self.process.terminate()
            self.finish(self.process)
        (self.root / "quit").touch()
        self.wait_for("exit", len(self.events("serve")))
        shutil.rmtree(self.root)


class FirstLaunchTest(unittest.TestCase):
    def capture(self, *args, **kwargs):
        capture = Capture(*args, **kwargs)
        self.addCleanup(capture.close)
        return capture

    def assert_isolated(self, run):
        """Only the given binary was started, and only its own launches were signalled."""
        self.assertEqual({row["argv"][0] for row in run.guarded("spawn")} - {str(run.spock)}, set())
        launched = {row["pid"] for row in run.events("check")}
        self.assertLessEqual({row["pid"] for row in run.guarded("signal")}, launched)
        self.assertEqual(run.events("unexpected"), [])
        self.assertEqual(len(run.guarded("spawn")),
                         len(run.events("check")) + len(run.events("daemon")))
        self.assertFalse(run.inherited.exists(), "used an inherited cache or socket")
        for row in run.events("check") + run.events("daemon"):
            self.assertTrue(Path(row["socket"]).resolve().is_relative_to(run.tmp), row["socket"])
        for row in run.events("check"):
            self.assertTrue(Path(row["cache"]).resolve().is_relative_to(run.tmp), row["cache"])
            self.assertEqual(row["inherited"], [])

    def assert_cleaned_up(self, run):
        self.assert_isolated(run)
        started = {row["pid"] for row in run.events("serve")}
        self.assertEqual({row["pid"] for row in run.events("exit")}, started, "daemon left running")
        self.assertEqual(list(run.tmp.iterdir()), [], "private files left behind")

    def assert_refused(self, run, launches=None):
        self.assertNotEqual(run.rc, 0)
        self.assertEqual(run.stdout, "", "a failed capture must not look usable")
        self.assertTrue(run.stderr.strip(), "a failure needs a reason")
        self.assertNotIn("Traceback", run.stderr)
        if launches is not None:
            self.assertEqual(len(run.events("check")), launches, run.stderr)

    def assert_succeeded(self, run):
        self.assertEqual(run.rc, 0, run.stderr)
        self.assertEqual(len(run.events("check")), LAUNCHES)

    def test_capture_records_three_validated_pairs(self):
        run = self.capture().run()
        self.assert_succeeded(run)
        self.assert_cleaned_up(run)

        head, *records = [json.loads(line) for line in run.stdout.splitlines()]
        meta = head["meta"]
        self.assertEqual(meta["spock_sha256"], run.sha)
        self.assertEqual(meta["spock_sha256_16"], run.sha[:16])
        self.assertEqual((meta["max_load"], meta["timeout_s"]), (4, 30))
        self.assertEqual(meta["host"], os.uname().nodename)
        self.assertEqual(meta["os"], f"{os.uname().sysname} {os.uname().release}")
        self.assertEqual((meta["workers"], meta["mode"], meta["case"]),
                         ("64", "first-launch-no-worker", CASE))
        self.assertRegex(meta["started"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")

        self.assertEqual([(r["trial"], r["kind"]) for r in records],
                         [(trial, kind) for trial in range(3) for kind in KINDS])
        for record in records:
            self.assertEqual(record["rc"], 0)
            self.assertTrue(math.isfinite(record["wall_s"]) and record["wall_s"] > 0)
            self.assertEqual((record["load_before"], record["load_after"]), (QUIET, QUIET))
            self.assertIn("checked on CUDA GPU", record["note"])

            for key in ("distinct", "generated"):
                self.assertEqual(record[key], CASES[CASE][key])
            self.assertEqual(int(WORKER.search(record["note"])[1]), record["worker_pid"])

        # A daemon can replace its CUDA worker without changing its own pid.
        for field, key in (("daemon_pid", "pid"), ("worker_pid", "worker")):
            served = [row[key] for row in run.events("serve")]
            self.assertEqual([r[field] for r in records], [pid for pid in served for _ in KINDS])
            self.assertEqual(len(set(served)), 3)

    def test_launches_use_private_state(self):
        run = self.capture().run()
        self.assert_succeeded(run)
        checks = run.events("check")
        for check in checks:
            argv = check["argv"]
            self.assertEqual(argv[argv.index("--model") + 1], CASES[CASE]["model"].split()[1])
            self.assertEqual(argv[argv.index("--workers") + 1], "64")
            flags = {"--gpu", "--exact", "--json", "--local", "--no-config", "--workers", "--model"}
            self.assertEqual({arg for arg in argv if arg.startswith("--")}, flags)
            self.assertTrue(Path(check["cwd"]).is_relative_to(run.tmp))
            self.assertEqual(check["spec"], SPEC)
            self.assertFalse(check["cache_used"], "a launch started with a warm cache")
        self.assertEqual(len({check["cache"] for check in checks}), LAUNCHES)

        sockets = [check["socket"] for check in checks]
        self.assertEqual(sockets[::2], sockets[1::2])
        self.assertEqual(len(set(sockets)), 3)
        controls = run.events("daemon")
        for row in controls:
            self.assertIn("--json", row["argv"])
            if row["command"] == "stop":
                self.assertIn("--socket", row["argv"])
        self.assertEqual([row["socket"] for row in controls if row["command"] == "stop"],
                         sockets[::2])

    def test_each_worker_exits_before_the_next_trial(self):
        run = self.capture().run()
        self.assert_succeeded(run)
        order = [row["event"] for row in rows(run.root / "log.jsonl")
                 if row["event"] in ("check", "exit")]
        self.assertEqual(order, ["check", "check", "exit"] * 3)

    def test_cold_cache_accepts_the_capture(self):
        run = self.capture().run()
        self.assert_succeeded(run)
        first = run.root / "first.jsonl"
        first.write_text(run.stdout)
        launches = run.root / "launches.jsonl"
        launches.write_text("\n".join(
            [json.dumps({"meta": {**json.loads(run.stdout.splitlines()[0])["meta"],
                                  "spock_sha256_16": run.sha[:16]}})]
            + [json.dumps({"case": case, "ok": True, "rc": 0, "distinct": CASES[case]["distinct"],
                           "generated": CASES[case]["generated"],
                           "load_before": 0.5, "load_after": 0.5,
                           "wall_s": 1.0}) for case in CASES for _ in range(3)]))
        out = run.root / "snapshot.json"
        argv = ["cold_cache.py", "--cold", f"linux={launches}", "--warm", f"linux={launches}",
                "--first-launch", f"linux={first}", "--spock-version", "test", "--out", str(out)]
        with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()):
            cold_cache.main()

        records = [json.loads(line) for line in run.stdout.splitlines()][1:]
        walls = [round(r["wall_s"], 6) for r in records if r["kind"] == KINDS[0]]
        linux = json.loads(out.read_text())["platforms"]["linux"]
        self.assertEqual(linux["first_launch_samples_s"], walls)
        self.assertEqual(linux["first_launch_s"], min(walls))

    def test_refuses_busy_or_misrouted_socket_before_launch(self):
        for status in ("already_running", "wrong_endpoint"):
            with self.subTest(status):
                run = self.capture(status=status).run()
                self.assert_refused(run, launches=0)
                self.assertEqual([row["command"] for row in run.events("daemon")], ["status"])
                self.assert_cleaned_up(run)

    def test_refuses_a_daemon_change_even_with_a_stable_worker(self):
        run = self.capture(status="changed_daemon").run()
        self.assert_refused(run, launches=2)
        self.assert_cleaned_up(run)

    def test_rejects_an_invalid_launch(self):
        for mode in ("distinct", "generated", "violation", "not_passed", "unchecked", "other_model",
                     "malformed", "no_report", "two_reports", "exit_code", "no_note",
                     "cpu_fallback", "ineligible", "no_worker", "replayed", "zero_worker",
                     "unmatched", "bad_flag", "float_count", "wrong_spec", "nonfinite",
                     "with_trace", "duplicate_key", "wrong_note", "two_notes"):
            with self.subTest(mode):
                run = self.capture({0: mode}).run()
                self.assert_refused(run, launches=1)
                self.assert_cleaned_up(run)

    def test_rejects_a_worker_that_breaks_the_pairing(self):
        for index, mode in ((1, "other_worker"), (2, "earlier_worker")):
            with self.subTest(mode):
                run = self.capture({index: mode}).run()
                self.assert_refused(run, launches=index + 1)
                self.assert_cleaned_up(run)

    def test_last_launch_failing_discards_the_earlier_ones(self):
        run = self.capture({LAUNCHES - 1: "distinct"}).run()
        self.assert_refused(run, launches=LAUNCHES)
        self.assert_cleaned_up(run)

    def test_rejects_a_binary_replaced_during_the_run(self):
        run = self.capture({LAUNCHES - 1: "changed_binary"}).run()
        self.assert_refused(run, launches=LAUNCHES)
        self.assert_isolated(run)
        # Don't execute the replacement, even for cleanup. Leave recovery instructions.
        last = run.events("serve")[-1]
        self.assertIn(last["socket"], run.stderr)
        self.assertTrue(Path(last["socket"]).is_socket())
        self.assertNotIn(last["socket"], [row["socket"] for row in run.events("daemon")
                                          if row["command"] == "stop"])

    def test_timeout_ends_the_launch_and_its_daemon(self):
        run = self.capture({1: "hang"}).run(timeout=5)
        self.assert_refused(run, launches=2)
        self.assert_cleaned_up(run)
        self.assertEqual([r["pid"] for r in run.guarded("signal")], [run.events("check")[-1]["pid"]])

    def test_interruption_cleans_up(self):
        for number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
            with self.subTest(number.name):
                run = self.capture({0: "hang"})
                process = run.start()
                self.assertTrue(run.wait_for("hanging"))
                process.send_signal(number)
                run.finish(process)
                self.assertNotEqual(run.rc, 0)
                self.assertEqual(run.stdout, "")
                self.assert_cleaned_up(run)

    def test_a_daemon_that_will_not_stop_is_a_failure(self):
        run = self.capture(ignore_stop=True).run()
        self.assert_refused(run, launches=2)
        self.assert_isolated(run)
        self.assertIn(run.events("serve")[0]["socket"], run.stderr)
        self.assertEqual(run.events("daemon")[-1]["command"], "stop")

    def test_load_gate_covers_the_whole_run(self):
        for launches in (0, 1, LAUNCHES):
            with self.subTest(busy_after=launches):
                run = self.capture(busy_after=launches).run()
                self.assert_refused(run, launches=launches)
                self.assert_cleaned_up(run)

    def test_bad_arguments_launch_nothing(self):
        for option, value in (("workers", 0), ("workers", -1), ("timeout", 0), ("timeout", "nan"),
                              ("workers", 2**64), ("timeout", "inf"), ("max-load", "inf"),
                              ("max-load", -1), ("max-load", "nan"), ("spock", "spock")):
            with self.subTest(option=option, value=str(value)):
                run = self.capture().run(**{option: value})
                self.assert_refused(run, launches=0)
                self.assertEqual(run.guarded("spawn"), [])
                self.assert_cleaned_up(run)

    def test_missing_or_non_executable_binary(self):
        for filename in ("missing", "config.json"):
            with self.subTest(filename):
                run = self.capture()
                run.run(spock=run.root / filename)
                self.assert_refused(run, launches=0)
                self.assertEqual(run.guarded("spawn"), [])
                self.assert_cleaned_up(run)


if __name__ == "__main__":
    unittest.main()
