#!/usr/bin/env python3
"""Capture first launches with no CUDA worker running, as raw JSONL for cold_cache.py.

    python3 bench/featured/first_launch.py --spock /absolute/path/to/spock \\
        --workers 64 --max-load 4 --timeout 120 > first_launch_linux.jsonl

Each of three trials owns a private daemon socket. Its first launch starts the
daemon and CUDA worker; its second reuses them. Every launch gets an empty
SPOCK_CACHE_DIR. The NVIDIA driver and its own caches are not reset, so this is
a first launch of Spock, not of the driver.

Stdout receives one meta line and six records, and only once all six launches
passed. Any failure exits nonzero with an explanation on stderr and no output.
Cleanup only ever asks the daemon on a trial's own socket to stop. It never
looks up or signals processes it did not spawn.
"""

import argparse
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
CASE = "two_phase_9"
TRIALS = 3
KINDS = ("first_launch_no_worker", "second_launch_worker_up")
CONTROL_TIMEOUT = 10.0
STOP_DEADLINE = 20.0
# Match the client's startup window if a launch died before its daemon bound.
LATE_START_GRACE = 6.0
# The shortest sun_path limit we run on (macOS), including its trailing NUL.
MAX_SOCKET_PATH = 104
CUDA_NOTE = re.compile(
    r"spock: checked on CUDA GPU \([1-9]\d* words?, [1-9]\d*b ints, "
    r"jit \d+\.\d ms, bfs \d+\.\d ms, resident worker ([1-9]\d*)\)", re.ASCII
)


class CaptureError(Exception):
    """The capture cannot produce trustworthy data."""


class Binary(NamedTuple):
    path: Path
    sha256: str
    identity: tuple


class Workload(NamedTuple):
    source: str
    model: str
    distinct: int
    generated: int


class Finished(NamedTuple):
    rc: int
    stdout: str
    stderr: str
    wall_s: float


def file_identity(path):
    s = path.stat()
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def load_binary(raw):
    path = Path(raw)
    if not path.is_absolute():
        raise CaptureError(f"--spock must be an absolute path: {raw}")
    path = path.resolve(strict=True)
    if not path.is_file() or not os.access(path, os.X_OK):
        raise CaptureError(f"--spock is not an executable file: {path}")
    identity = file_identity(path)
    binary = Binary(path, sha256(path), identity)
    check_unchanged(binary)
    return binary


def check_unchanged(binary):
    if file_identity(binary.path) != binary.identity:
        raise CaptureError(f"{binary.path} changed during the capture")


def load_workload():
    case = json.loads((HERE / "cases.json").read_text())[CASE]
    spec = (HERE.parents[1] / "specs" / (case["base"] + ".spock")).read_text()
    return Workload(
        source=spec + "\n\n" + case["model"] + "\n",
        model=case["model"].split()[1],
        distinct=case["distinct"],
        generated=case["generated"],
    )


def run(binary, args, *, cwd, env, timeout):
    """Time only the CLI invocation, not setup, daemon probes or validation."""
    argv = [str(binary.path), *args]
    check_unchanged(binary)
    start = time.perf_counter()
    proc = subprocess.Popen(argv, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            start_new_session=True)
    try:
        stdout, stderr = proc.communicate(timeout=timeout)
        wall_s = time.perf_counter() - start
    except BaseException as error:
        # Until it is reaped, the child's pid (and so its group id) cannot be reused.
        if proc.returncode is None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            proc.wait()
        proc.stdout.close()
        proc.stderr.close()
        if isinstance(error, subprocess.TimeoutExpired):
            raise CaptureError(f"timed out after {timeout:g} s: {' '.join(argv[1:])}") from None
        raise
    check_unchanged(binary)
    if not math.isfinite(wall_s) or round(wall_s, 6) <= 0 or wall_s > timeout:
        raise CaptureError(f"invalid or over-budget elapsed time: {wall_s} s")
    return Finished(proc.returncode, stdout.decode(), stderr.decode(), wall_s)


def unique_fields(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise CaptureError("duplicate JSON field")
    return obj


def invalid_number(value):
    raise CaptureError(f"invalid JSON number: {value}")


def json_object(label, text):
    # A running daemon pretty-prints status. Both compact and indented output
    # must be exactly one object, never a partial report or multiple results.
    try:
        obj = json.loads(text, object_pairs_hook=unique_fields, parse_constant=invalid_number)
    except ValueError:
        obj = None
    if not isinstance(obj, dict):
        raise CaptureError(f"expected one JSON object for {label}: {text[:200]!r}")
    return obj


def require_fields(label, obj, expected):
    for key, want in expected.items():
        got = obj.get(key)
        if type(got) is not type(want) or got != want:
            raise CaptureError(f"{label} has {key}={got!r}, expected {want!r}")


def parse_launch(done, workload, spec):
    """Return the CUDA note and worker pid only for an exact, complete check."""
    if done.rc != 0:
        raise CaptureError(f"spock exited {done.rc}: {(done.stderr or done.stdout)[-1500:].strip()}")
    report = json_object("spock stdout", done.stdout)
    common = {"version": 1, "spec": str(spec), "model": workload.model}
    require_fields("report", report, {
        **common,
        "outcome": {"kind": "ok"},
        "expected": "ok",
        "unchecked": [],
        "trace": [],
        "passed": True,
        "expectation_matched": True,
        "distinct": workload.distinct,
        "generated": workload.generated,
    })
    seconds = report.get("seconds")
    if type(seconds) not in (float, int) or not math.isfinite(seconds) or seconds < 0:
        raise CaptureError(f"invalid report duration: {seconds!r}")
    # A cache hit, CPU fallback, replay or extra note invalidates the pair.
    diagnostic = json_object("spock stderr", done.stderr)
    require_fields("note", diagnostic, {**common, "kind": "note"})
    note = diagnostic.get("message")
    match = CUDA_NOTE.fullmatch(note) if isinstance(note, str) else None
    if match is None:
        raise CaptureError(f"the check was not completed by a resident CUDA worker: {note!r}")
    return note, parse_pid(int(match.group(1)), "CUDA worker")


def parse_pid(pid, label):
    if type(pid) is not int or not 0 < pid <= 0xFFFFFFFF:
        raise CaptureError(f"invalid {label} pid: {pid!r}")
    return pid


def gated_load(max_load):
    load = os.getloadavg()[0]
    if not math.isfinite(load) or load < 0:
        raise CaptureError(f"invalid 1-minute load average: {load}")
    if load > max_load:
        raise CaptureError(f"1-minute load average {load:.2f} is above the {max_load:g} gate")
    return round(load, 2)


def is_socket(path):
    try:
        return stat.S_ISSOCK(path.lstat().st_mode)
    except FileNotFoundError:
        return False


def daemon_gone(socket):
    """The daemon holds `<socket>.lock` until it exits, even after removing its socket."""
    if os.path.lexists(socket):
        return False
    try:
        with open(f"{socket}.lock", "rb") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except FileNotFoundError:
        return True
    except BlockingIOError:
        return False
    return True


def wait_until(condition, seconds):
    deadline = time.monotonic() + seconds
    while not condition():
        if time.monotonic() >= deadline:
            return False
        time.sleep(0.01)
    return True


class Trial:
    """One private daemon endpoint, and the only daemon this trial may stop."""

    def __init__(self, binary, workload, options):
        self.binary = binary
        self.workload = workload
        self.options = options
        self.launched = False
        self.root = Path(tempfile.mkdtemp(prefix="spock-fl-")).resolve()
        self.socket = self.root / "d.sock"
        # Inherited settings could select another daemon, cache, engine or cloud.
        self.env = {k: v for k, v in os.environ.items()
                    if not k.startswith("SPOCK_") and k != "XDG_RUNTIME_DIR"}
        self.env.update(SPOCK_DAEMON_SOCKET=str(self.socket),
                        SPOCK_CACHE_DIR=str(self.root / "control-cache"),
                        XDG_RUNTIME_DIR=str(self.root), TMPDIR=str(self.root))

    def __enter__(self):
        return self

    def __exit__(self, exc_type, *_):
        # A second Ctrl-C must not abandon the daemon halfway through stopping it.
        signals = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)
        handlers = [(s, signal.signal(s, signal.SIG_IGN)) for s in signals]
        try:
            if self.launched:
                self.stop_daemon(completed=exc_type is None)
            shutil.rmtree(self.root)
        finally:
            for signum, handler in handlers:
                signal.signal(signum, handler)

    def control(self, *args):
        done = run(self.binary, ["daemon", *args, "--json"], cwd=self.root, env=self.env,
                   timeout=CONTROL_TIMEOUT)
        if done.stderr.strip():
            raise CaptureError(f"daemon {args[0]}: {done.stderr[:500]}")
        reply = json_object(f"daemon {args[0]}", done.stdout)
        require_fields("daemon reply", reply, {"socket": str(self.socket)})
        return done.rc, reply

    def require_private_endpoint(self):
        """Check the same env-based endpoint resolution as the GPU client."""
        if len(os.fsencode(self.socket)) >= MAX_SOCKET_PATH:
            raise CaptureError(f"socket path is too long, set a shorter TMPDIR: {self.socket}")
        rc, status = self.control("status")
        if (rc != 1 or status.get("running") is not False or "pid" in status
                or not daemon_gone(self.socket)):
            raise CaptureError(f"private daemon is not stopped: rc={rc} {status}")

    def daemon_pid(self):
        # StatusInfo.pid is the daemon, NOT the worker identified by the CUDA note.
        if not is_socket(self.socket):
            raise CaptureError(f"missing private daemon socket: {self.socket}")
        rc, status = self.control("status")
        if rc != 0 or status.get("running", True) is not True:
            raise CaptureError(f"private daemon is not running: rc={rc} {status}")
        return parse_pid(status.get("pid"), "daemon")

    def launch(self, trial, kind):
        """Time the check and separately identify the daemon serving it."""
        work = self.root / kind
        cache = work / "cache"
        cache.mkdir(parents=True)
        spec = work / f"{CASE}.spock"
        spec.write_text(self.workload.source)
        args = ["check", str(spec), "--model", self.workload.model,
                "--workers", str(self.options.workers), "--gpu", "--exact",
                "--json", "--local", "--no-config"]
        load_before = gated_load(self.options.max_load)
        self.launched = True
        done = run(self.binary, args, cwd=work, env={**self.env, "SPOCK_CACHE_DIR": str(cache)},
                   timeout=self.options.timeout)
        load_after = gated_load(self.options.max_load)
        note, worker = parse_launch(done, self.workload, spec)
        return {
            "trial": trial, "kind": kind, "wall_s": round(done.wall_s, 6), "rc": done.rc,
            "load_before": load_before, "load_after": load_after, "note": note,
            "daemon_pid": self.daemon_pid(), "worker_pid": worker,
            "distinct": self.workload.distinct, "generated": self.workload.generated,
        }

    def stop_daemon(self, *, completed):
        if not completed:
            wait_until(lambda: os.path.lexists(self.socket), LATE_START_GRACE)
        try:
            if completed or os.path.lexists(self.socket):
                if not is_socket(self.socket):
                    raise CaptureError("not a Unix socket")
                rc, reply = self.control("stop", "--socket", str(self.socket))
                if rc != 0 or reply.get("status") != "stopped":
                    raise CaptureError(f"daemon stop failed: rc={rc} {reply}")
            # The CLI can return success even if the shutdown RPC failed.
            if not wait_until(lambda: daemon_gone(self.socket), STOP_DEADLINE):
                raise CaptureError("daemon did not release its socket and lock")
        except (CaptureError, OSError, ValueError) as error:
            raise CaptureError(f"{error}; preserving {self.root}. With a trusted binary run: "
                               f"spock daemon stop --socket {shlex.quote(str(self.socket))}") from error


def capture(options):
    binary = load_binary(options.spock)
    workload = load_workload()
    uname = os.uname()
    meta = {
        "host": uname.nodename,
        "os": f"{uname.sysname} {uname.release}",
        "workers": str(options.workers),
        "max_load": options.max_load,
        "timeout_s": options.timeout,
        "mode": "first-launch-no-worker",
        "spock_sha256_16": binary.sha256[:16],
        "spock_sha256": binary.sha256,
        "case": CASE,
        "started": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    records = []
    seen = set()
    for index in range(TRIALS):
        with Trial(binary, workload, options) as trial:
            trial.require_private_endpoint()
            first = trial.launch(index, KINDS[0])
            worker = first["worker_pid"]
            if worker in seen:
                raise CaptureError(f"trial {index} reused worker {worker} from an earlier trial")
            seen.add(worker)
            second = trial.launch(index, KINDS[1])
            reused = second["worker_pid"]
            if first["daemon_pid"] != second["daemon_pid"]:
                raise CaptureError(f"trial {index} changed daemon between launches")
            if reused != worker:
                raise CaptureError(f"trial {index} started worker {worker} but then used {reused}")
            records += [first, second]
    if sha256(binary.path) != binary.sha256:
        raise CaptureError(f"{binary.path} changed during the capture")
    return [{"meta": meta}, *records]


def positive_int(text):
    value = int(text)
    if not 1 <= value <= 2 * sys.maxsize + 1:
        raise argparse.ArgumentTypeError("must be positive and fit this platform")
    return value


def positive_seconds(text):
    value = float(text)
    if not math.isfinite(value) or value <= 0:
        raise argparse.ArgumentTypeError("must be a positive number")
    return value


def load_limit(text):
    value = float(text)
    if not math.isfinite(value) or value < 0:
        raise argparse.ArgumentTypeError("must be a finite number, zero or more")
    return value


def interrupted(signum, _frame):
    raise CaptureError(f"interrupted by {signal.Signals(signum).name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--spock", required=True, metavar="PATH", help="absolute path of the binary to measure")
    parser.add_argument("--workers", type=positive_int, required=True)
    parser.add_argument("--max-load", type=load_limit, default=4.0, help="refuse a higher 1-minute load average")
    parser.add_argument("--timeout", type=positive_seconds, default=120.0, help="seconds allowed per launch")
    options = parser.parse_args()
    for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(signum, interrupted)
    try:
        rows = capture(options)
        sys.stdout.write("".join(json.dumps(row) + "\n" for row in rows))
        sys.stdout.flush()
    except (CaptureError, OSError, ValueError, KeyError, OverflowError) as error:
        # A cleanup failure must not hide the failure that led to it.
        if error.__context__ is not None and not error.__suppress_context__:
            print(f"first_launch: {error.__context__}", file=sys.stderr)
        print(f"first_launch: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
