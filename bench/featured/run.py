#!/usr/bin/env python3
"""Reproduce the four comparisons on the home page. See README.md for pinned tools."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CASES = json.loads((HERE / "cases.json").read_text())
TOOLS = ("spock", "sTLA+", "warpspec", "manyan", "everystate", "ttla", "TLC", "Quint")
COUNTS = re.compile(r"([\d,]+) states generated, ([\d,]+) distinct states found, 0 states left on queue")


WORKERS = 12
WARPSPEC_CPU = False


def _spock_cache_root() -> Path:
    if root := os.environ.get("SPOCK_CACHE_DIR"):
        return Path(root)
    if sys.platform == "darwin":
        return Path.home() / "Library/Caches/spock"
    return Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "spock"


CACHE_ROOT = _spock_cache_root()


def prepare(work, key, tool):
    case = CASES[key]
    if tool == "spock":
        source = (HERE.parents[1] / "specs" / (case["base"] + ".spock")).read_text()
        file = key + ".spock"
        (work / file).write_text(source + "\n\n" + case["model"] + "\n")
        model = case["model"].split()[1]
        # Clear the report store so the check always executes, but keep the compiled-kernel
        # cache (metal/ or cuda-ptx/) warm: --no-cache would discard both and pay JIT. The
        # binary digest lives in v1/builds, so only the v1/store file goes: dropping it re-hashes
        # the 53 MB binary every launch.
        (CACHE_ROOT / "v1" / "store").unlink(missing_ok=True)
        return ["spock", "check", file, "--model", model, "--workers", str(WORKERS), "--json"]

    if tool == "Quint":
        source = ""
        if case["quint"]:
            path = Path(os.environ["QUINT_REPO"]) / "examples/classic/distributed" / case["quint"]
            source = path.read_text() + "\n"
        file = key + ".qnt"
        (work / file).write_text(source + (HERE / file).read_text())
        (work / "quint-tlc.json").write_text(f'{{"workers":{WORKERS}, "maxHeap":"-Xmx5g","stackSize":"-Xss16m"}}\n')
        return ["quint", "verify", "--backend", "tlc", "--tlc-config", "quint-tlc.json",
                "--verbosity", "3", "--main", case["main"], *case["args"], file]

    folder = Path(os.environ["TLA_EXAMPLES"]) / "specifications" / case["directory"]
    for module in [case["tla"], *case["dependencies"]]:
        name = module + ".tla"
        text = (folder / name).read_text()
        if module == case["tla"] and "invariant" in case:
            # Check the same consistency condition as the Spock and Quint ports.
            end = text.rindex("\n====")
            text = text[:end] + "\n" + case["invariant"] + text[end:]
        (work / name).write_text(text)
    cfg = case["tla"] + ".cfg"
    spec = case["tla"] + ".tla"
    (work / cfg).write_text(case["config"])
    if tool == "warpspec":
        if WARPSPEC_CPU:
            return [tool, "check", "--cpu", "--threads", str(WORKERS), spec, cfg]
        return [tool, "check", "--gpu", spec, cfg]
    if tool in ("manyan", "everystate", "ttla"):
        jit = ["-jit"] if tool == "manyan" else []
        gpu = ["--gpu"] if tool == "ttla" else []
        return [tool, *gpu, "-workers", str(WORKERS), *jit, "-lncheck", "final", "-config", cfg, spec]
    command = (["stla", "-Xmx6g", "tlc"] if tool == "sTLA+" else
               ["java", "-XX:+UseParallelGC", "-Xmx6g", "-cp", os.environ["TLC_JAR"], "tlc2.TLC"])
    return [*command, "-workers", str(WORKERS), "-lncheck", "final", "-cleanup", "-metadir", "states",
            "-config", cfg, spec]


def counts(tool, output, *, gpu=False):
    if tool == "spock":
        records = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
        reports = [row for row in records if "distinct" in row]
        if len(reports) != 1:
            raise ValueError("expected exactly one model report")
        report = reports[0]
        if gpu:
            prefixes = ("spock: checked on Metal GPU", "spock: checked on CUDA GPU")
            notes = [row["message"] for row in records
                     if row.get("kind") == "note" and row.get("model") == report["model"]]
            if not any(note.startswith(prefixes) and "replayed on CPU" not in note for note in notes):
                raise ValueError("Spock did not complete the check on the GPU")
        if report["passed"] and report["outcome"]["kind"] == "ok" and not report["unchecked"]:
            return report["generated"], report["distinct"]
    else:
        matches = COUNTS.findall(output)
        if (matches and "Model checking completed. No error has been found." in output
                and (tool != "Quint" or "[ok] No violation found" in output)):
            return tuple(int(n.replace(",", "")) for n in matches[-1])
    raise ValueError("no complete, successful verification report")


def measure(key, tool, *, gpu=False, warmup=False):
    case = CASES[key]
    samples = []
    env = os.environ.copy()
    if tool == "Quint":
        env.update(_JAVA_OPTIONS=f"-Xmx5g -XX:ActiveProcessorCount={WORKERS}", NODE_OPTIONS="--max-old-space-size=4096")
    for trial in range(-1 if warmup else 0, 3):
        with tempfile.TemporaryDirectory(prefix="spock-checkers-") as folder:
            args = prepare(Path(folder), key, tool)
            if gpu:
                args.append("--gpu")
            start = time.perf_counter()
            proc = subprocess.Popen(args, cwd=folder, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, start_new_session=True)
            try:
                output = proc.communicate(timeout=120)[0]
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.communicate()
                return {"status": "timeout"}
            duration = round(time.perf_counter() - start, 6)
            text = output.decode(errors="replace")
            if proc.returncode:
                raise RuntimeError(f"{tool} exited {proc.returncode}\n{text[-1500:]}")
            generated, distinct = counts(tool, text, gpu=gpu)
            if (generated, distinct) != (case["generated"], case["distinct"]):
                raise ValueError(f"{tool} disagrees on {key}: {generated} generated, {distinct} distinct")
            if trial < 0:
                continue
            samples.append(duration)
            if samples[0] >= 15:
                break
    return {"generated": generated, "distinct": distinct, "seconds": samples}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", choices=[*CASES, "all"])
    parser.add_argument("--tool", choices=[*TOOLS, "all"], default="spock")
    parser.add_argument("--gpu", action="store_true", help="require Spock to finish on Metal or CUDA")
    parser.add_argument("--warmup", action="store_true", help="validate one extra launch before timing")
    parser.add_argument("--workers", type=int, default=12, help="worker count (12 on M4 Pro, 64 on the 2990WX)")
    parser.add_argument("--warpspec-cpu", action="store_true", help="run warpspec with --cpu --threads N")
    options = parser.parse_args()
    WORKERS = options.workers
    WARPSPEC_CPU = options.warpspec_cpu
    if options.gpu and options.tool != "spock":
        parser.error("--gpu requires --tool spock")
    for model in CASES if options.model == "all" else [options.model]:
        for checker in TOOLS if options.tool == "all" else [options.tool]:
            result = measure(model, checker, gpu=options.gpu, warmup=options.warmup)
            print(json.dumps({"model": model, "tool": checker, **result}), flush=True)
