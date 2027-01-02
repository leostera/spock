#!/usr/bin/env python3
"""Build bench/results/2027-01-01-spock-cold-cache.json from raw JSONL runs.

The page renders two questions per host: how long Spock takes on a first-time
launch (fresh SPOCK_CACHE_DIR, no warmup) and on a warm compiled-kernel cache
with the report store cleared per launch. Both sides must come from the same
binary and under the same load gate, or the table compares two different
machines to itself.

    python3 bench/featured/cold_cache.py \
        --cold macos=cold_mac.jsonl --cold linux=cold_linux.jsonl \
        --warm macos=warm_mac.jsonl --warm linux=warm_linux.jsonl \
        --spock-version '0.21.0+ff76c531 (pre-v0.22.0)' \
        --out bench/results/2027-01-01-spock-cold-cache.json

Each input is one of the JSONL files the featured harness writes: a `meta` line
(host, os, workers, max_load, mode, spock_sha256_16) followed by one record per
launch. The fastest of the last `--samples` complete launches is the cell, and
the samples themselves are kept so a reader can see the spread.
"""

import argparse
import json
import math
import re
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CASES = json.loads((HERE / "cases.json").read_text())
PLATFORM_LABELS = {"macos": "macOS", "linux": "Linux"}


def check_meta(meta, label):
    if not isinstance(meta, dict):
        sys.exit(f"{label}: missing or invalid meta")
    digest = meta.get("spock_sha256_16")
    if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{16}", digest):
        sys.exit(f"{label}: missing or malformed spock_sha256_16")
    for key in ("host", "os", "workers"):
        if not meta.get(key):
            sys.exit(f"{label}: missing {key}")


def match_host(cold, other, label):
    for key in ("host", "os", "workers"):
        if str(cold[key]) != str(other[key]):
            sys.exit(f"{label}: {key} differs from cold run")


def timed_seconds(record, label, gate):
    for key in ("load_before", "load_after", "wall_s"):
        value = record.get(key)
        if type(value) not in (float, int) or not math.isfinite(value) or value < 0:
            sys.exit(f"{label}: missing or invalid {key}")
        if key != "wall_s" and value > gate:
            sys.exit(f"{label}: {key} {value} above the {gate} gate")
    seconds = round(record["wall_s"], 6)
    if seconds <= 0:
        sys.exit(f"{label}: nonpositive wall_s")
    return seconds


def load(path, label, gate):
    """Return (meta, {case: [timed wall_s, ...]}) for one raw JSONL file."""
    meta = None
    rows = {}
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        record = json.loads(line)
        if "meta" in record:
            if meta is not None:
                sys.exit(f"{label}: {path} has more than one meta line")
            meta = record["meta"]
            check_meta(meta, label)
        elif record.get("summary"):
            continue
        elif record.get("warmup"):
            continue
        else:
            if record.get("case") not in CASES:
                sys.exit(f"{label}: unknown case")
            rows.setdefault(record["case"], []).append(record)
    if meta is None:
        sys.exit(f"{label}: {path} has no meta line")
    for case, rs in rows.items():
        for r in rs:
            if r.get("ok") is not True or r.get("rc") != 0 or r.get("timed_out"):
                sys.exit(f"{label}: {path} has a failed {case} launch")
            if r.get("generated") != CASES[case]["generated"]:
                sys.exit(f"{label}: {path} {case} generated count mismatch")
            expected = CASES[case]["distinct"]
            if r.get("distinct") != expected:
                sys.exit(f"{label}: {path} {case} distinct {r.get('distinct')} != {expected}")
    samples = {case: [timed_seconds(r, f"{label} {case}", gate) for r in rs] for case, rs in rows.items()}
    # Whether the timed launches were served by an already-running GPU worker. A cold kernel
    # cache on a warm worker excludes the one-time worker start, so it is not the same thing
    # as a first launch on a fresh machine.
    resident = any("resident worker" in (r.get("note") or "") for rs in rows.values() for r in rs)
    return meta, samples, resident


def cell(samples, case, count, label):
    chosen = samples[-count:]
    if len(chosen) != count:
        sys.exit(f"{label} {case}: {len(chosen)} samples, need {count}")
    return [round(s, 6) for s in chosen]


def load_first_launch(path, label, gate):
    """Return (meta, [wall_s, ...]) for a first-launch run with no GPU worker.

    Each trial begins without a running worker, so the first launch pays the one-time
    worker start. The trials are kept so the cell is the same statistic as every other
    cell (the fastest of the last `--samples` trials).
    """
    meta = None
    trials = []
    seen = set()
    for line in Path(path).read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        record = json.loads(line)
        if "meta" in record:
            if meta is not None:
                sys.exit(f"{label}: {path} has more than one meta line")
            meta = record["meta"]
            check_meta(meta, label)
            if meta.get("mode") != "first-launch-no-worker" or meta.get("case") != "two_phase_9":
                sys.exit(f"{label}: expected first-launch-no-worker on two_phase_9")
        elif record.get("kind") == "first_launch_no_worker":
            trial = record.get("trial")
            if type(trial) is not int or trial < 0 or trial in seen:
                sys.exit(f"{label}: missing, invalid or duplicate trial")
            seen.add(trial)
            if record.get("rc") != 0 or record.get("timed_out") or record.get("ok") is False:
                sys.exit(f"{label}: {path} trial {record.get('trial')} exited {record.get('rc')}")
            trials.append(timed_seconds(record, f"{label} trial {trial}", gate))
    if meta is None:
        sys.exit(f"{label}: {path} has no meta line")
    if not trials:
        sys.exit(f"{label}: {path} has no first_launch_no_worker trials")
    return meta, trials


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cold", action="append", default=[], metavar="PLATFORM=FILE")
    ap.add_argument("--warm", action="append", default=[], metavar="PLATFORM=FILE")
    ap.add_argument(
        "--no-daemon",
        action="append",
        default=[],
        metavar="PLATFORM=FILE",
        help="cold run with SPOCK_GPU_DAEMON=0 (no resident worker), shown as its own column",
    )
    ap.add_argument(
        "--first-launch",
        action="append",
        default=[],
        metavar="PLATFORM=FILE",
        help="raw JSONL of a launch with no GPU worker running (it starts one); the cell is the fastest trial",
    )
    ap.add_argument("--samples", type=int, default=3, help="timed launches per cell (a warmup is dropped)")
    ap.add_argument("--gate", type=float, default=4.0, help="refuse a run above this 1-minute load average")
    ap.add_argument("--spock-version", required=True)
    ap.add_argument(
        "--platform-version",
        action="append",
        default=[],
        metavar="PLATFORM=VERSION",
        help="version of the binary measured on one host, when the hosts ran different builds",
    )
    ap.add_argument(
        "--commit",
        action="append",
        default=[],
        metavar="PLATFORM=COMMIT",
        help="source commit the measured binary was built from, per platform",
    )
    ap.add_argument("--versions", metavar="FILE", help="snapshot whose versions block to copy")
    ap.add_argument(
        "--checkers",
        metavar="FILE",
        help="checkers snapshot to record the fastest competing tool per case, so the page can say honestly where a cold start is not fastest",
    )
    ap.add_argument("--date", default="2027-01-01")
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    if a.samples < 1 or not math.isfinite(a.gate) or a.gate < 0:
        sys.exit("--samples must be positive and --gate finite and nonnegative")

    def pairs(items, kind):
        out = {}
        for item in items:
            platform, _, path = item.partition("=")
            if platform not in PLATFORM_LABELS or not path:
                sys.exit(f"--{kind} needs PLATFORM=FILE with PLATFORM in {sorted(PLATFORM_LABELS)}")
            if platform in out:
                sys.exit(f"duplicate --{kind} for {platform}")
            out[platform] = path
        return out

    cold_files, warm_files = pairs(a.cold, "cold"), pairs(a.warm, "warm")
    if set(cold_files) != set(warm_files):
        sys.exit("every platform needs both a --cold and a --warm file")
    if not cold_files:
        sys.exit("nothing to build")
    commits = pairs(a.commit, "commit")
    no_daemon_files = pairs(a.no_daemon, "no-daemon")
    if no_daemon_files and not set(no_daemon_files) <= set(cold_files):
        sys.exit("--no-daemon needs the same platform as --cold")
    first_launch_files = pairs(a.first_launch, "first-launch")
    if first_launch_files and not set(first_launch_files) <= set(cold_files):
        sys.exit("--first-launch needs the same platform as --cold")
    platform_versions = pairs(a.platform_version, "platform-version")
    if platform_versions and not set(platform_versions) <= set(cold_files):
        sys.exit("--platform-version needs the same platform as --cold")

    platforms = {}
    for platform, cold_path in cold_files.items():
        label = PLATFORM_LABELS[platform]
        cold_meta, cold, cold_resident = load(cold_path, f"{label} cold", a.gate)
        warm_meta, warm, warm_resident = load(warm_files[platform], f"{label} warm", a.gate)
        if cold_meta["spock_sha256_16"] != warm_meta["spock_sha256_16"]:
            sys.exit(f"{label}: cold is {cold_meta['spock_sha256_16']} but warm is "
                     f"{warm_meta['spock_sha256_16']}; a cold and a warm cell must be the same binary")
        match_host(cold_meta, warm_meta, f"{label} warm")
        platform_block = {
            "label": label,
            "host": cold_meta.get("host"),
            "os": cold_meta.get("os"),
            "workers": cold_meta.get("workers"),
            "spock_sha256_16": cold_meta["spock_sha256_16"],
            "cold_s": {},
            "warm_s": {},
            "cold_resident_worker": cold_resident,
            "warm_resident_worker": warm_resident,
            "cold_samples_s": {},
            "warm_samples_s": {},
        }
        for case in CASES:
            for samples, kind, key, sample_key in (
                (cold, "cold", "cold_s", "cold_samples_s"),
                (warm, "warm", "warm_s", "warm_samples_s"),
            ):
                chosen = cell(samples.get(case, []), case, a.samples, f"{label} {kind}")
                platform_block[sample_key][case] = chosen
                platform_block[key][case] = min(chosen)
        if platform in commits:
            platform_block["commit"] = commits[platform]
        if platform in no_daemon_files:
            nod_meta, nod, nod_resident = load(no_daemon_files[platform], f"{label} no-daemon", a.gate)
            if nod_meta["spock_sha256_16"] != cold_meta["spock_sha256_16"]:
                sys.exit(f"{label}: cold is {cold_meta['spock_sha256_16']} but no-daemon is "
                         f"{nod_meta['spock_sha256_16']}; they must be the same binary")
            match_host(cold_meta, nod_meta, f"{label} no-daemon")
            if nod_resident:
                sys.exit(f"{label}: no-daemon run was served by a resident worker")
            platform_block["no_daemon_s"] = {}
            platform_block["no_daemon_samples_s"] = {}
            for case in CASES:
                chosen = cell(nod.get(case, []), case, a.samples, f"{label} no-daemon")
                platform_block["no_daemon_samples_s"][case] = chosen
                platform_block["no_daemon_s"][case] = min(chosen)
        if platform in first_launch_files:
            fl_meta, fl_trials = load_first_launch(first_launch_files[platform], f"{label} first launch", a.gate)
            if fl_meta["spock_sha256_16"] != cold_meta["spock_sha256_16"]:
                sys.exit(f"{label}: cold is {cold_meta['spock_sha256_16']} but first-launch is "
                         f"{fl_meta['spock_sha256_16']}; they must be the same binary")
            match_host(cold_meta, fl_meta, f"{label} first launch")
            chosen = cell(fl_trials, fl_meta["case"], a.samples, f"{label} first launch")
            platform_block["first_launch_samples_s"] = chosen
            platform_block["first_launch_s"] = min(chosen)
        if platform in platform_versions:
            platform_block["spock_version"] = platform_versions[platform]
        platforms[platform] = platform_block
    versions = {}
    if a.versions:
        versions = json.loads(Path(a.versions).read_text())["versions"]
    versions["spock"] = a.spock_version
    # The two hosts can run different builds. When they do, the top-level version cannot
    # name just one of them, or a development build would read as the release.
    seen = {b.get("spock_version") for b in platforms.values() if b.get("spock_version")}
    if len(seen) > 1:
        versions["spock"] = "; ".join(
            f"{platforms[p]['spock_version']} on {platforms[p]['label']}"
            for p in sorted(platforms, key=lambda k: platforms[k]['label'])
        )

    if a.checkers:
        snapshot = json.loads(Path(a.checkers).read_text())
        by_id = {p["id"]: p for p in snapshot["platforms"]}
        for platform, block in platforms.items():
            results = by_id.get(platform, {}).get("results", {})
            fastest = {}
            for case, tools in results.items():
                others = [
                    (min(entry["seconds"]), name)
                    for name, entry in tools.items()
                    if name != "spock" and isinstance(entry, dict) and entry.get("seconds")
                ]
                if others:
                    secs, name = min(others)
                    fastest[case] = {"tool": name, "secs": round(secs, 6)}
            block["fastest_other"] = fastest

    doc = {
        "date": a.date,
        "timeout_s": a.timeout,
        "method": (
            "Cold: a fresh SPOCK_CACHE_DIR per launch, no warmup and no --no-cache, so the PTX or Metal "
            "kernel compiles and the report store is empty (a first-time user). Warm: the compiled-kernel "
            "cache is kept and only the report store is cleared per launch. Each host was gated on a "
            f"1-minute load average below {a.gate}; the fastest of {a.samples} launches is shown and all "
            "samples are kept."
        ),
        "versions": versions,
        "platforms": platforms,
    }
    Path(a.out).write_text(json.dumps(doc, indent=2) + "\n")
    for platform, p in platforms.items():
        for kind in ("cold", "warm"):
            for case, secs in p[f"{kind}_s"].items():
                print(f"{p['label']:<6} {kind:<4} {case:<18} {secs:.6f}  {p[f'{kind}_samples_s'][case]}")
    print(f"wrote {a.out}")


if __name__ == "__main__":
    main()
