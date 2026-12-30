#!/usr/bin/env python3
"""Run `spock migrate` + `spock check --exact` across the TLA+ corpus and grade parity against TLC.

For each row in `~/stla-diff-corpus/corpus.tsv`:
  1. Shallow-fetch and checkout the repository at its recorded commit (cached in `--repos-dir`).
  2. Verify module and cfg exist; copy CommunityModules/*.tla alongside the module when absent.
  3. Run `<binary> migrate <module> <cfg> -o /tmp/parity-out/<hash>.spock`.
  4. Run `<binary> check --exact --workers 1 --no-config --no-cache --max-distinct <N> <migrated.spock>`.
  5. Parse verdict, distinct states, depth, and classify parity against TLC ground truth.
  6. Write one JSONL record per row to `--out` (resumable, with `--redo-outcomes`).

Python 3 standard library only.
"""

from __future__ import annotations

import argparse
import collections
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

DEFAULT_DATA_DIR = Path.home() / "stla-diff-corpus"
DEFAULT_CORPUS = DEFAULT_DATA_DIR / "corpus.tsv"
DEFAULT_REPOS_DIR = DEFAULT_DATA_DIR / "repos"
DEFAULT_OUT = DEFAULT_DATA_DIR / "parity-results.jsonl"
PARITY_TMP_DIR = Path("/tmp/parity-out")

TLC_EXIT_TO_VERDICT: dict[int, str] = {
    0: "ok",
    11: "deadlock",
    12: "invariant",
    13: "property",
}

SEMANTIC_VERDICTS = frozenset({"ok", "deadlock", "invariant", "property"})

SUMMARY_RE = re.compile(
    r"^(?P<model>[^:]+): (?P<ok>ok, )?(?P<n>[0-9,]+) distinct states, depth (?P<d>[0-9]+)"
)
LIMIT_STOP_RE = re.compile(
    r"stopped after [0-9,]+ (?:distinct|generated) states \(limit\b", re.IGNORECASE
)

_REPO_LOCKS_GUARD = threading.Lock()
_REPO_LOCKS: dict[str, threading.Lock] = {}


def get_repo_lock(repo: str) -> threading.Lock:
    with _REPO_LOCKS_GUARD:
        lock = _REPO_LOCKS.get(repo)
        if lock is None:
            lock = threading.Lock()
            _REPO_LOCKS[repo] = lock
        return lock


def run_cmd(
    cmd: list[str],
    *,
    timeout: float,
    cwd: Path | str | None = None,
) -> tuple[int, str, str, bool]:
    """Run subprocess; return (rc, stdout, stderr, timed_out)."""
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd) if cwd is not None else None,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, proc.stderr, False
    except subprocess.TimeoutExpired as exc:
        out = (
            exc.stdout.decode("utf-8", errors="replace")
            if isinstance(exc.stdout, bytes)
            else (exc.stdout or "")
        )
        err = (
            exc.stderr.decode("utf-8", errors="replace")
            if isinstance(exc.stderr, bytes)
            else (exc.stderr or "")
        )
        return 124, out, (err + "\nTIMEOUT").strip(), True
    except OSError as exc:
        return 127, "", str(exc), False


def first_meaningful_line(text: str, limit: int = 300) -> str:
    """Return the first meaningful diagnostic line (skipping warnings and generic headers)."""
    lines = [raw.strip() for raw in text.splitlines() if raw.strip()]
    for idx, line in enumerate(lines):
        low = line.lower()
        if low.startswith(("typecheck error", "parse error", "migrate error", "error:")):
            if low.endswith(":") and idx + 1 < len(lines):
                nxt = lines[idx + 1].lstrip("- ").strip()
                if nxt:
                    return nxt[:limit]
            return line[:limit]
    for line in lines:
        low = line.lower()
        if low.startswith("warning") or low in ("diagnostics:", "errors:"):
            continue
        return line.lstrip("- ").strip()[:limit]
    return ""


def first_error_line(text: str, limit: int = 300) -> str:
    """Return the raw first `error:` line if present, else first meaningful line."""
    for raw in text.splitlines():
        line = raw.strip()
        if line.lower().startswith("error:"):
            return line[:limit]
    return first_meaningful_line(text, limit=limit)


def normalize_msg(msg: str, limit: int = 200) -> str:
    """Normalize a diagnostic line by stripping absolute paths, spans, and thread IDs."""
    s = first_meaningful_line(msg, limit=limit)
    if not s:
        return "(empty)"
    s = re.sub(r"/[^\s:]+", "<path>", s)
    s = re.sub(r":\d+:\d+", ":<line>:<col>", s)
    s = re.sub(r"(thread '[^']+') \(\d+\)", r"\1 (<tid>)", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s


def parse_optional_int(raw: str | None) -> int | None:
    if raw is None:
        return None
    cleaned = raw.strip().replace(",", "")
    if not cleaned:
        return None
    try:
        return int(cleaned)
    except ValueError:
        return None


def parse_tlc_verdict(tlc_rc: int | None) -> str | None:
    if tlc_rc is None:
        return None
    return TLC_EXIT_TO_VERDICT.get(tlc_rc)


def discover_community_modules(corpus_dir: Path, explicit_dir: Path | None) -> list[Path]:
    candidates: list[Path] = []
    if explicit_dir is not None:
        candidates.append(explicit_dir)
    else:
        candidates.append(corpus_dir / "CommunityModules")
        candidates.append(DEFAULT_DATA_DIR / "CommunityModules")
        candidates.append(Path.home() / ".cache" / "spock" / "tlc-deps" / "CommunityModules")

    seen_names: set[str] = set()
    found: list[Path] = []
    for root in candidates:
        if root.is_dir():
            for p in sorted(root.rglob("*.tla")):
                if p.name not in seen_names:
                    seen_names.add(p.name)
                    found.append(p)
            if found:
                break
    return found


def ensure_repo(
    repo: str,
    commit: str,
    repos_dir: Path,
    git_timeout: float,
) -> tuple[Path | None, str]:
    """Shallow-fetch `repo` at `commit` under a per-repo lock with a `.commit` marker."""
    lock = get_repo_lock(repo)
    with lock:
        dest = repos_dir / repo.replace("/", "__")
        marker = dest / ".commit"
        if marker.is_file() and marker.read_text(encoding="utf-8").strip() == commit:
            return dest, ""

        shutil.rmtree(dest, ignore_errors=True)
        dest.mkdir(parents=True, exist_ok=True)

        git_prefix = ["git", "-c", "advice.detachedHead=false"]
        rc, _, err, _ = run_cmd([*git_prefix, "init", "-q"], timeout=30, cwd=dest)
        if rc != 0:
            return None, f"git init failed: {first_meaningful_line(err)}"

        url = f"https://github.com/{repo}.git"
        rc, _, err, _ = run_cmd([*git_prefix, "remote", "add", "origin", url], timeout=30, cwd=dest)
        if rc != 0:
            return None, f"git remote add failed: {first_meaningful_line(err)}"

        rc, _, err, _ = run_cmd(
            [*git_prefix, "fetch", "-q", "--depth", "1", "origin", commit],
            timeout=git_timeout,
            cwd=dest,
        )
        if rc != 0:
            rc, _, err, _ = run_cmd(
                [*git_prefix, "fetch", "-q", "origin", commit],
                timeout=max(git_timeout, 600.0),
                cwd=dest,
            )
        if rc != 0:
            rc, _, err, _ = run_cmd(
                [*git_prefix, "fetch", "-q", "origin"],
                timeout=max(git_timeout, 600.0),
                cwd=dest,
            )
        if rc != 0:
            return None, f"git fetch failed: {first_meaningful_line(err)}"

        rc, _, err, _ = run_cmd(
            [*git_prefix, "checkout", "-q", "FETCH_HEAD"],
            timeout=120,
            cwd=dest,
        )
        if rc != 0:
            return None, f"git checkout failed: {first_meaningful_line(err)}"

        marker.write_text(commit + "\n", encoding="utf-8")
        return dest, ""


def copy_community_modules(repo: str, mod_dir: Path, community_modules: list[Path]) -> None:
    """Copy missing CommunityModules/*.tla into `mod_dir` safely under the per-repo lock."""
    if not community_modules:
        return
    lock = get_repo_lock(repo)
    with lock:
        for cm in community_modules:
            dst = mod_dir / cm.name
            if not dst.exists():
                try:
                    shutil.copyfile(cm, dst)
                except OSError:
                    pass


def parse_check_output(
    check_rc: int,
    stdout: str,
    stderr: str,
    timed_out: bool,
) -> tuple[str, int | None, int | None, str]:
    """Parse `spock check --exact` output into (spock_verdict, states, depth, message)."""
    combined = (stdout + "\n" + stderr).strip()
    if timed_out or check_rc == 124:
        return "timeout", None, None, "check timeout"

    states: int | None = None
    depth: int | None = None
    has_ok_summary = False
    for raw in combined.splitlines():
        m = SUMMARY_RE.match(raw.strip())
        if m:
            states = int(m.group("n").replace(",", ""))
            depth = int(m.group("d"))
            has_ok_summary = bool(m.group("ok"))
            break

    low = combined.lower()
    err_line = first_error_line(combined)

    # 1. State-budget limit takes precedence over generic error.
    if (
        LIMIT_STOP_RE.search(combined)
        or "max-distinct" in low
        or "max_distinct" in low
        or "state limit" in low
    ):
        return "limit", states, depth, err_line or "state limit reached"

    # 2. Exhaustive ok (exit 0 and summary has `ok, N distinct states`).
    if check_rc == 0 and has_ok_summary:
        return "ok", states, depth, ""

    # 3. Semantic violations parsed from report text (independent of `expect` grading rc).
    if "error: deadlock" in low:
        return "deadlock", states, depth, err_line
    if "error: invariant " in low:
        return "invariant", states, depth, err_line
    if any(
        pat in low
        for pat in (
            "error: temporal property",
            "error: step property",
            "error: branching-time property",
            "error: qualitative probability property",
            "error: assumption",
        )
    ):
        return "property", states, depth, err_line

    # 4. Generic error (e.g. rc 150 runtime/typecheck/compile error).
    if check_rc == 150 or "error:" in low:
        return "error", states, depth, err_line or f"check exited {check_rc}"

    # 5. Fallback for unexpected exit codes (e.g. rc 15 unchecked temporal warning).
    return f"rc{check_rc}", states, depth, err_line or f"check exited {check_rc}"


def classify_parity(
    tlc_verdict: str | None,
    tlc_states: int | None,
    spock_verdict: str,
    states: int | None,
) -> str:
    """Classify the parity outcome for a row that reached `spock check`."""
    if spock_verdict == "timeout":
        return "timeout"
    if spock_verdict == "limit":
        return "limit"
    if spock_verdict not in SEMANTIC_VERDICTS:
        return "error"

    if tlc_verdict is None:
        return "spock_only"

    if spock_verdict != tlc_verdict:
        return "verdict_mismatch"

    if spock_verdict == "ok":
        if tlc_states is not None and states is not None and states == tlc_states:
            return "parity"
        return "count_mismatch"

    return "parity"


def row_key(row: dict[str, str]) -> str:
    return f"{row['repository']}|{row['module']}|{row['configuration']}"


def process_row(
    row: dict[str, str],
    *,
    binary: str,
    repos_dir: Path,
    community_modules: list[Path],
    max_distinct: int,
    git_timeout: float,
    migrate_timeout: float,
    check_timeout: float,
    no_gpu: bool,
) -> dict[str, Any]:
    t_total = time.monotonic()
    repo = row["repository"]
    commit = row["commit"]
    module = row["module"]
    cfg = row["configuration"]
    key = row_key(row)

    tlc_rc = parse_optional_int(row.get("TLC exit code"))
    tlc_states = parse_optional_int(row.get("TLC distinct states"))
    tlc_verdict = parse_tlc_verdict(tlc_rc)

    rec: dict[str, Any] = {
        "key": key,
        "repository": repo,
        "module": module,
        "configuration": cfg,
        "tlc_rc": tlc_rc,
        "tlc_states": tlc_states,
        "tlc_verdict": tlc_verdict,
        "migrate_rc": None,
        "migrate_secs": 0.0,
        "check_rc": None,
        "check_secs": 0.0,
        "states": None,
        "depth": None,
        "spock_verdict": None,
        "outcome": None,
        "message": "",
        "secs": 0.0,
    }

    try:
        repo_dir, checkout_err = ensure_repo(repo, commit, repos_dir, git_timeout)
        if repo_dir is None:
            rec["outcome"] = "checkout_error"
            rec["message"] = checkout_err
            rec["secs"] = round(time.monotonic() - t_total, 3)
            return rec

        mod_path = repo_dir / module
        cfg_path = repo_dir / cfg
        if not mod_path.is_file():
            rec["outcome"] = "missing_module"
            rec["message"] = f"missing module: {module}"
            rec["secs"] = round(time.monotonic() - t_total, 3)
            return rec
        if not cfg or not cfg_path.is_file():
            rec["outcome"] = "missing_cfg"
            rec["message"] = f"missing cfg: {cfg}"
            rec["secs"] = round(time.monotonic() - t_total, 3)
            return rec

        copy_community_modules(repo, mod_path.parent, community_modules)

        PARITY_TMP_DIR.mkdir(parents=True, exist_ok=True)
        digest = hashlib.sha256(key.encode("utf-8")).hexdigest()[:16]
        migrated_path = PARITY_TMP_DIR / f"{digest}-{os.getpid()}-{threading.get_ident()}.spock"

        try:
            # Step 1: migrate <module> <cfg> -o /tmp/parity-out/<hash>.spock
            t_mig = time.monotonic()
            mig_cmd = [binary, "migrate", str(mod_path), str(cfg_path), "-o", str(migrated_path)]
            mig_rc, mig_out, mig_err, mig_to = run_cmd(
                mig_cmd, timeout=migrate_timeout, cwd=repo_dir
            )
            rec["migrate_secs"] = round(time.monotonic() - t_mig, 3)
            rec["migrate_rc"] = mig_rc

            if mig_to:
                rec["outcome"] = "migrate_error"
                rec["message"] = "migrate timeout"
                rec["secs"] = round(time.monotonic() - t_total, 3)
                return rec

            if mig_rc != 0 or not migrated_path.is_file():
                combined_mig = (mig_err + "\n" + mig_out).strip()
                rec["outcome"] = "migrate_error"
                rec["message"] = first_meaningful_line(combined_mig) or f"migrate exited {mig_rc}"
                rec["secs"] = round(time.monotonic() - t_total, 3)
                return rec

            # Step 2: check --exact --workers 1 --no-config --no-cache --max-distinct <N>
            t_chk = time.monotonic()
            chk_cmd = [
                binary,
                "check",
                "--exact",
                "--workers",
                "1",
                "--no-config",
                "--no-cache",
                "--max-distinct",
                str(max_distinct),
            ]
            if no_gpu:
                chk_cmd.append("--no-gpu")
            chk_cmd.append(str(migrated_path))

            chk_rc, chk_out, chk_err, chk_to = run_cmd(
                chk_cmd, timeout=check_timeout, cwd=repo_dir
            )
            rec["check_secs"] = round(time.monotonic() - t_chk, 3)
            rec["check_rc"] = chk_rc

            spock_verdict, states, depth, msg = parse_check_output(
                chk_rc, chk_out, chk_err, chk_to
            )
            rec["spock_verdict"] = spock_verdict
            rec["states"] = states
            rec["depth"] = depth
            rec["message"] = msg
            rec["outcome"] = classify_parity(tlc_verdict, tlc_states, spock_verdict, states)
            rec["secs"] = round(time.monotonic() - t_total, 3)
            return rec
        finally:
            try:
                migrated_path.unlink(missing_ok=True)
            except OSError:
                pass
    except Exception as exc:  # noqa: BLE001
        rec["outcome"] = "runner_error"
        rec["message"] = f"{type(exc).__name__}: {exc}"
        rec["secs"] = round(time.monotonic() - t_total, 3)
        return rec


def load_existing_records(out_path: Path) -> dict[str, dict[str, Any]]:
    records: dict[str, dict[str, Any]] = {}
    if not out_path.is_file():
        return records
    with out_path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
                k = rec.get("key")
                if k:
                    records[k] = rec
            except json.JSONDecodeError:
                pass
    return records


def print_summary(records: list[dict[str, Any]], elapsed: float, out_path: Path) -> None:
    by_outcome = collections.Counter(r.get("outcome") or "none" for r in records)
    tlc_rows = [r for r in records if r.get("tlc_verdict") is not None]
    parity_count = sum(1 for r in tlc_rows if r.get("outcome") == "parity")
    tlc_total = len(tlc_rows)
    rate = (100.0 * parity_count / tlc_total) if tlc_total else 0.0

    print("\n=== Parity Corpus Summary ===")
    print(f"Rows recorded: {len(records)}  wall: {elapsed:.1f}s")
    print(f"Output file:   {out_path}")
    print(f"Parity rate:   {parity_count}/{tlc_total} ({rate:.2f}%) over rows with a TLC verdict")
    print("\nOutcomes:")
    for outcome, count in by_outcome.most_common():
        pct = 100.0 * count / len(records) if records else 0.0
        print(f"  {outcome:<18} {count:>5}  ({pct:5.1f}%)")


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(
        description="Run `spock migrate` + `spock check --exact` on the TLA+ corpus and compare with TLC."
    )
    ap.add_argument("--binary", required=True, help="Path to `spock` binary")
    ap.add_argument(
        "--corpus",
        default=str(DEFAULT_CORPUS),
        help=f"Path to corpus.tsv (default: {DEFAULT_CORPUS})",
    )
    ap.add_argument(
        "--repos-dir",
        default=str(DEFAULT_REPOS_DIR),
        help=f"Cache dir for git checkouts (default: {DEFAULT_REPOS_DIR})",
    )
    ap.add_argument(
        "--community-modules",
        default=None,
        help="Optional path to CommunityModules directory (auto-discovered if omitted)",
    )
    ap.add_argument(
        "--out",
        default=str(DEFAULT_OUT),
        help=f"Output JSONL path (default: {DEFAULT_OUT})",
    )
    ap.add_argument("--workers", type=int, default=4, help="Parallel worker threads (default: 4)")
    ap.add_argument(
        "--max-distinct",
        type=int,
        default=200000,
        help="Pass `--max-distinct N` to `spock check` (default: 200000)",
    )
    ap.add_argument(
        "--migrate-timeout",
        type=float,
        default=60.0,
        help="Per-row migrate timeout seconds (default: 60)",
    )
    ap.add_argument(
        "--check-timeout",
        type=float,
        default=60.0,
        help="Per-row check timeout seconds (default: 60)",
    )
    ap.add_argument(
        "--git-timeout",
        type=float,
        default=300.0,
        help="Git fetch timeout seconds (default: 300)",
    )
    ap.add_argument(
        "--resume",
        action="store_true",
        help="Skip rows already present in `--out` and append new results",
    )
    ap.add_argument(
        "--redo-outcomes",
        default="",
        help="Comma-separated list of outcomes to re-run when `--resume` is set",
    )
    ap.add_argument(
        "--filter",
        default=None,
        help="Substring filter on key (`repo|module|configuration`, case-insensitive)",
    )
    ap.add_argument("--limit", type=int, default=None, help="Process at most N remaining rows")
    ap.add_argument(
        "--no-gpu",
        action="store_true",
        help="Pass `--no-gpu` to `spock check` (force CPU engine)",
    )
    args = ap.parse_args(argv)

    corpus_path = Path(args.corpus).expanduser().resolve()
    repos_dir = Path(args.repos_dir).expanduser().resolve()
    out_path = Path(args.out).expanduser().resolve()
    cm_dir = Path(args.community_modules).expanduser().resolve() if args.community_modules else None

    if not corpus_path.is_file():
        print(f"error: corpus file not found: {corpus_path}", file=sys.stderr)
        return 2

    repos_dir.mkdir(parents=True, exist_ok=True)
    out_path.parent.mkdir(parents=True, exist_ok=True)

    with corpus_path.open("r", encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))

    if args.filter:
        sub = args.filter.lower()
        rows = [r for r in rows if sub in row_key(r).lower()]

    redo_outcomes = {s.strip() for s in args.redo_outcomes.split(",") if s.strip()}

    kept_records: dict[str, dict[str, Any]] = {}
    if args.resume and out_path.is_file():
        existing = load_existing_records(out_path)
        for k, rec in existing.items():
            if rec.get("outcome") not in redo_outcomes:
                kept_records[k] = rec
        # Rewrite output cleanly if we dropped any redone outcomes or duplicates.
        if len(kept_records) != len(existing) or redo_outcomes:
            tmp_out = out_path.with_suffix(out_path.suffix + ".tmp")
            with tmp_out.open("w", encoding="utf-8") as f:
                for rec in kept_records.values():
                    f.write(json.dumps(rec, separators=(",", ":")) + "\n")
            tmp_out.replace(out_path)

    todo = [r for r in rows if row_key(r) not in kept_records]
    if args.limit is not None:
        todo = todo[: args.limit]

    print(
        f"Corpus: {len(rows)} matching rows, {len(kept_records)} kept/resumed, {len(todo)} to run "
        f"(workers={args.workers}, max_distinct={args.max_distinct}, binary={args.binary})",
        flush=True,
    )

    community_modules = discover_community_modules(corpus_path.parent, cm_dir)
    write_lock = threading.Lock()
    new_records: list[dict[str, Any]] = []
    t_start = time.monotonic()

    mode = "a" if args.resume else "w"
    with out_path.open(mode, encoding="utf-8") as out_f:
        with ThreadPoolExecutor(max_workers=max(1, args.workers)) as pool:
            futs = [
                pool.submit(
                    process_row,
                    row,
                    binary=args.binary,
                    repos_dir=repos_dir,
                    community_modules=community_modules,
                    max_distinct=args.max_distinct,
                    git_timeout=args.git_timeout,
                    migrate_timeout=args.migrate_timeout,
                    check_timeout=args.check_timeout,
                    no_gpu=args.no_gpu,
                )
                for row in todo
            ]
            done_count = 0
            for fut in as_completed(futs):
                rec = fut.result()
                with write_lock:
                    out_f.write(json.dumps(rec, separators=(",", ":")) + "\n")
                    out_f.flush()
                    new_records.append(rec)
                    done_count += 1
                    print(
                        f"[{done_count}/{len(todo)}] {rec['outcome']:<16} "
                        f"tlc={rec['tlc_verdict'] or '-'}/{rec['tlc_states'] if rec['tlc_states'] is not None else '-'} "
                        f"spock={rec['spock_verdict'] or '-'}/{rec['states'] if rec['states'] is not None else '-'} "
                        f"{rec['repository']} :: {rec['module']} ({Path(rec['configuration']).name}) "
                        f"({rec['secs']:.2f}s)",
                        flush=True,
                    )

    if args.resume:
        combined_map = dict(kept_records)
        for r in new_records:
            combined_map[r["key"]] = r
        all_records = list(combined_map.values())
    else:
        all_records = new_records

    print_summary(all_records, time.monotonic() - t_start, out_path)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
