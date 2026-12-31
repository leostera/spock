"""Run one archived TLA+ configuration in an isolated Linux directory."""
import hashlib
import os
from pathlib import Path
import select
import signal
import subprocess
import tempfile
import time


def key(case):
    return hashlib.sha256((case["project"] + "/" + case["config"] + "\n" + case["module"]).encode()).hexdigest()[:20]


MAX_DOT_MIB = 4096


def file_limit_mib(args, requested, *, spock, sandbox):
    # The large corpus graphs can exceed 1 GiB. Keep the standard cap
    # for the checker and for ordinary reference runs, including traces.
    dot = (sandbox and not spock and "-dump" in args
           and list(args[args.index("-dump") + 1:][:2]) == ["dot", "graph.dot"])
    maximum = MAX_DOT_MIB if dot else 1024
    if type(requested) is not int or not 1 <= requested <= maximum:
        raise ValueError(f"expected an output limit of 1 to {maximum} MiB")
    return requested


def invoke(exe, args, folder, seconds, *, spock, sandbox=True, spock_gib=4, file_mib=8):
    """Include process startup and shutdown. Keep the model directory private."""
    file_mib = file_limit_mib(args, file_mib, spock=spock, sandbox=sandbox)
    limits = ["prlimit", "--core=0", "--stack=33554432", f"--fsize={file_mib << 20}"]
    if spock:
        if type(spock_gib) is not int or spock_gib < 1:
            raise ValueError("expected a positive Spock address-space limit")
        limits.append(f"--as={spock_gib << 30}")
    cmd = [
        *limits, "--", "bwrap", "--unshare-all", "--die-with-parent",
        "--ro-bind", "/usr", "/usr", "--ro-bind", "/lib", "/lib",
        "--ro-bind", "/lib64", "/lib64", "--proc", "/proc", "--dev", "/dev",
        "--ro-bind", str(exe), "/bin/tool", "--bind", str(folder), "/tmp",
        "--chdir", "/tmp", "--clearenv", "--setenv", "HOME", "/tmp",
        "--setenv", "PATH", "/usr/bin:/bin", "--setenv", "LC_ALL", "C.UTF-8",
        "--setenv", "SPOCK_CACHE_DIR", "/tmp/cache", "/bin/tool", *args,
    ]
    # Only the offline CI regressions use the trusted local CLI directly.
    # They never invoke sTLA+, access external inputs or run upstream scripts.
    cwd = None
    if not sandbox:
        if not spock:
            raise ValueError("reference must run in isolation")
        cmd = [*limits, "--", str(exe), *args]
        cwd = folder
    with tempfile.TemporaryFile() as log:
        start = time.monotonic_ns()
        with subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.DEVNULL, stdout=log,
                              stderr=subprocess.STDOUT, start_new_session=True) as proc:
            try:
                fd = os.pidfd_open(proc.pid)
                try:
                    ready, _, _ = select.select([fd], [], [], seconds)
                finally:
                    os.close(fd)
                if ready:
                    status = proc.wait()
                else:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
                    status = 124
            except BaseException:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)
                raise
        ns = time.monotonic_ns() - start
        log.seek(0)
        return status, ns, log.read().decode("utf-8", errors="replace")


def relative(value):
    path = Path(value)
    if not path.parts or path.is_absolute() or ".." in path.parts or "\\" in value or str(path) != value:
        raise ValueError(f"bad path: {value!r}")
    if path.name.startswith("-"):
        raise ValueError(f"option-like file name: {value!r}")
    return path


def populate(case, root, work):
    if not {case["module"], case["config"]} <= case["files"].keys():
        raise ValueError("missing module or config")
    for name, digest in case["files"].items():
        data = (root / relative(case["project"]) / relative(name)).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"source mismatch for {name}")
        target = work / Path(name).name
        if target.exists():
            raise ValueError(f"duplicate input {target.name}")
        target.write_bytes(data)


def execute(case, root, exe, stage, seconds, code=None, *, sandbox=True, workers=1, spock_gib=4, no_gpu=False):
    if type(workers) is not int or workers < 1:
        raise ValueError("workers must be a positive integer")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if stage == "check":
            (work / "probe.spock").write_text(code)
            # `--json` writes the report to stdout. A GPU fallback or cache hit
            # is a separate `kind: note` line on stderr. invoke merges them;
            # classify reads that JSONL stream and ignores notes.
            args = ["check", "--json", "--no-cache", "--no-config", "--ignore-expect",
                    "--exact", "--workers", str(workers), "probe.spock"]
            if no_gpu:
                args.insert(-1, "--no-gpu")
        else:
            populate(case, root, work)
            module = Path(case["module"]).name
            config = Path(case["config"]).name
            if stage == "reference":
                args = ["-Xmx4096m", "-Xss16m", "tlc", "-workers", str(workers), "-seed", "1",
                        "-fp", "1", "-noTE", "-config", config, module]
            elif stage == "migrate":
                args = ["migrate", module, config, "--model", "probe", "-o", "probe.spock"]
            else:
                raise ValueError(stage)
        status, ns, log = invoke(
            exe, args, work, seconds, spock=stage != "reference",
            sandbox=sandbox, spock_gib=spock_gib,
        )
        generated = work / "probe.spock"
        result = generated.read_text() if stage == "migrate" and generated.is_file() else None
        return status, ns, log, result
