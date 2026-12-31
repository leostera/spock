"""Run one model at a time. Only clean exact searches enter the speed comparison."""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import tempfile

from compare import CONFIRMED, UNREDUCED, classify
from witness_constants import constant_extension
from controls import check_advisory, pluscal_control, symmetry_control
from corpus import BASE, cases, read_manifest, stage
from declarations import declaration_control
from runner import execute, key
from replay import confirmed, projection, replay, replay_status


def digest(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def run_one(case, root, opts, folder, reverse):
    result = {"key": key(case), **{k: case[k] for k in ("project", "config", "module")}}
    logs = {}
    code = None
    folder.mkdir(parents=True)
    for action in (("migrate", "check", "reference") if reverse else ("reference", "migrate", "check")):
        if action == "check" and code is None:
            continue
        exe = opts.stla if action == "reference" else opts.spock
        status, elapsed, log, generated = execute(
            case, root, exe, action, opts.seconds, code, workers=opts.workers,
            spock_gib=opts.spock_gib,
        )
        (folder / f"{action}.log").write_text(log)
        logs[action] = log
        result[action] = status
        result[action + "_ns"] = elapsed
        if action == "migrate" and status == 0 and generated:
            code = generated
            (folder / "probe.spock").write_text(code)
    result.update(status="import-failed", eligible=False)
    if result["reference"] not in (0, 11, 12, 13):
        result.update(status="reference-incomplete")
    elif code is not None:
        model = dict(
            migration=logs["migrate"], code=code,
            config=(root / case["project"] / case["config"]).read_text(errors="replace"),
            source=(root / case["project"] / case["module"]).read_text(errors="replace"),
            extension=constant_extension(case, root),
        )
        result.update(classify(
            result["reference"], logs["reference"], result["check"], logs["check"], **model,
        ))
        deadlock = result["reference"] == result["check"] == 11
        if opts.check_advisories and (result["status"] == "warnings-review" or deadlock):
            target = check_advisory(
                case, root, opts.spock, opts.seconds, result, logs["reference"], model,
                stla=opts.stla, dest=folder, spock_gib=opts.spock_gib,
                deadlock_check=logs["check"] if deadlock else None,
            )
            if target:
                status = "controlled-deadlock" if deadlock else "controlled-invariant"
                result.update(status=status, advisory=target, eligible=False)
            elif pluscal_control(case, root, opts.spock, opts.seconds, result, logs["reference"],
                                 model, stla=opts.stla, dest=folder, workers=opts.workers,
                                 spock_gib=opts.spock_gib):
                result.update(status="controlled-pluscal", eligible=False)
        if (opts.check_advisories and result["reference"] == result["check"]
                and declaration_control(
                    case, root, opts.spock, opts.seconds, logs["reference"], logs["check"], model,
                    expected=result["reference"], stla=opts.stla, dest=folder,
                    workers=opts.workers, spock_gib=opts.spock_gib,
                )):
            result.update(status="controlled-declarations", eligible=False)
        if opts.replay_witnesses:
            rc = result["reference"]
            if (rc in UNREDUCED and rc == result["check"]
                    and result.get("witness_review") in ("configuration", "diagnostics")
                    and symmetry_control(case, root, opts.spock, opts.seconds, logs["reference"],
                                         logs["check"], model, stla=opts.stla, dest=folder,
                                         expected=rc, spock_gib=opts.spock_gib)):
                result.update(status=UNREDUCED[rc], eligible=False)
            predicate = projection(result, logs["check"], logs["reference"], **model)
            if predicate is not None:
                # TLC can report an invariant violation on a generated
                # successor even when a state constraint excludes it from
                # the BFS queue. If that hides our path, restrict the
                # original action itself and check the entire trace again.
                attempts = (False, True) if result.get("kind") == "invariant" else (False,)
                for restrict in attempts:
                    rerun = replay(case, root, opts.stla, opts.seconds, predicate, folder,
                                   filter_steps=restrict)
                    if rerun is None:
                        break
                    result["replay_exit"] = rerun[0]
                    if confirmed(result, *rerun, result["check"], logs["check"], **model):
                        result.update(status=replay_status(result), eligible=False)
                        break
    if "check_ns" in result:
        result["end_to_end_ns"] = result["migrate_ns"] + result["check_ns"]
    return result


def summarize(rows):
    # Include the warm-up in correctness checks but exclude it from statistics.
    if not rows or not all(r["eligible"] for r in rows):
        return {}
    if len({(r["generated"], r["distinct"], r["depth"]) for r in rows}) != 1:
        return {}
    if len(rows) < 4:
        return {}
    medians = {}
    for key in ("reference_ns", "check_ns", "migrate_ns", "end_to_end_ns"):
        values = [r[key] for r in rows[1:]]
        medians[key] = dict(median=statistics.median(values), low=min(values), high=max(values))
    return medians


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for flag in ("--spock", "--stla", "--output"):
        p.add_argument(flag, type=Path, required=True)
    p.add_argument("--workers", type=int, default=1, help="same checker worker count for both tools")
    p.add_argument("--seconds", type=float, default=30)
    p.add_argument("--repeats", type=int, default=0, help="0 for audit, or at least 3 after one warm-up")
    p.add_argument("--sources", type=Path, help="local root for the projects without archived bytes")
    p.add_argument("--fetch", action="store_true", help="fetch missing files from pinned revisions")
    p.add_argument("--spock-gib", type=int, default=4,
                   help="Spock virtual address-space limit in GiB (default 4)")
    p.add_argument("--all", action="store_true", help="include projects without archived bytes")
    p.add_argument("--check-advisories", action="store_true",
                   help="check constant invariants, PlusCal renaming and inherited declarations with reruns")
    p.add_argument("--replay-witnesses", action="store_true",
                   help="ask sTLA+ to reproduce alternate invariant, deadlock and temporal counterexamples")
    p.add_argument("--project", action="append", default=[])
    p.add_argument("--keys", type=Path, help="one case key per line")
    opts = p.parse_args()
    if opts.spock_gib < 1:
        p.error("expected a positive Spock address-space limit")
    if opts.workers < 1:
        p.error("expected a positive worker count")
    if (opts.repeats != 0 and opts.repeats < 3) or opts.seconds <= 0:
        p.error("expected 0 or >=3 repetitions and a positive timeout")
    opts.spock = opts.spock.resolve(strict=True)
    opts.stla = opts.stla.resolve(strict=True)
    manifest = read_manifest()
    keys = set(opts.keys.read_text().split()) if opts.keys else None
    selected = [
        c for c in cases(manifest)
        if (opts.all or manifest[c["project"]]["vendored"])
        and (not opts.project or c["project"] in opts.project)
        and (keys is None or key(c) in keys)
    ]
    if not selected or (keys is not None and len(selected) != len(keys)):
        p.error("empty selection or missing key. Fetch-only cases require --all")
    opts.output.mkdir(parents=True)
    (opts.output / "run.json").write_text(json.dumps(dict(
        spock=digest(opts.spock), stla=digest(opts.stla), corpus=digest(BASE / "models.json"),
        system=platform.platform(), cpus=sorted(os.sched_getaffinity(0)),
        repeats=opts.repeats, seconds=opts.seconds, count=len(selected), workers=opts.workers,
        replay_witnesses=opts.replay_witnesses, check_advisories=opts.check_advisories,
        spock_gib=opts.spock_gib,
    ), indent=2))
    counts = collections.Counter()
    passed = 0
    with tempfile.TemporaryDirectory() as tmp, (opts.output / "results.jsonl").open("x") as report:
        root = Path(tmp)
        stage(manifest, selected, root, sources=opts.sources, fetch=opts.fetch)
        for index, case in enumerate(selected):
            ident = key(case)
            rows = []
            for i in range(opts.repeats + 1):
                folder = opts.output / ident / str(i)
                row = run_one(case, root, opts, folder, (index + i) % 2)
                rows.append(row)
                if not row["eligible"]:
                    break
            timings = summarize(rows)
            status = rows[-1]["status"]
            if status == "clean-match" and opts.repeats and not timings:
                status = "unstable"
            print(json.dumps(dict(key=ident, status=status, samples=rows, timings=timings)),
                  file=report, flush=True)
            counts[status] += 1
            passed += status in CONFIRMED
            if (index + 1) % 25 == 0:
                print(index + 1, dict(counts), flush=True)
    print(dict(counts), flush=True)
    return int(passed != len(selected))


if __name__ == "__main__":
    raise SystemExit(main())
