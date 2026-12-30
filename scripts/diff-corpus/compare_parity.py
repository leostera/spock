#!/usr/bin/env python3
"""Summarize and analyze a `run_parity.py` JSONL results file.

Prints:
  - Outcome histogram
  - Parity rate over rows with a TLC verdict (overall and by TLC verdict)
  - Top `migrate_error` clusters (normalized message, count, example keys)
  - Top `error` clusters (normalized message, count, example keys)
  - Every `verdict_mismatch` and `count_mismatch` row with TLC vs Spock values
  - Summary of rows with a TLC verdict but no Spock verdict
  - Rows with no TLC verdict

Pass `--json` for a machine-readable JSON summary.
Python 3 standard library only.
"""

from __future__ import annotations

import argparse
import collections
import json
import re
import sys
from pathlib import Path
from typing import Any

SEMANTIC_VERDICTS = frozenset({"ok", "deadlock", "invariant", "property"})


def normalize_msg(msg: str | None, limit: int = 200) -> str:
    if not msg:
        return "(empty)"
    s = msg.strip().splitlines()[0].strip() if msg.strip() else ""
    if not s:
        return "(empty)"
    s = re.sub(r"/[^\s:]+", "<path>", s)
    s = re.sub(r":\d+:\d+", ":<line>:<col>", s)
    s = re.sub(r"(thread '[^']+') \(\d+\)", r"\1 (<tid>)", s)
    s = re.sub(r"\s+", " ", s).strip()
    return s[:limit]


def load_records(path: Path) -> list[dict[str, Any]]:
    by_key: dict[str, dict[str, Any]] = {}
    with path.open("r", encoding="utf-8") as f:
        for line_no, raw in enumerate(f, start=1):
            line = raw.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError as exc:
                print(f"warning: skipping malformed JSON at line {line_no}: {exc}", file=sys.stderr)
                continue
            key = rec.get("key") or f"__line_{line_no}"
            by_key[key] = rec
    return list(by_key.values())


def build_clusters(
    records: list[dict[str, Any]],
    outcome: str,
    *,
    top_n: int,
    max_examples: int,
) -> list[dict[str, Any]]:
    groups: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in records:
        if r.get("outcome") != outcome:
            continue
        norm = normalize_msg(r.get("message"))
        groups[norm].append(r)

    ranked = sorted(groups.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    out: list[dict[str, Any]] = []
    for msg, items in ranked[:top_n]:
        out.append(
            {
                "message": msg,
                "count": len(items),
                "examples": [it["key"] for it in items[:max_examples]],
            }
        )
    return out


def analyze(
    records: list[dict[str, Any]],
    *,
    top_n: int = 25,
    max_examples: int = 3,
) -> dict[str, Any]:
    total = len(records)
    outcome_counts = collections.Counter(r.get("outcome") or "none" for r in records)

    tlc_rows = [r for r in records if r.get("tlc_verdict") is not None]
    no_tlc_rows = [r for r in records if r.get("tlc_verdict") is None]

    parity_rows = [r for r in tlc_rows if r.get("outcome") == "parity"]
    spock_verdict_tlc_rows = [
        r for r in tlc_rows if r.get("spock_verdict") in SEMANTIC_VERDICTS
    ]
    tlc_without_spock = [
        r for r in tlc_rows if r.get("spock_verdict") not in SEMANTIC_VERDICTS
    ]

    by_tlc_verdict: dict[str, dict[str, Any]] = {}
    for v in ("ok", "deadlock", "invariant", "property"):
        subset = [r for r in tlc_rows if r.get("tlc_verdict") == v]
        sub_outcomes = collections.Counter(r.get("outcome") or "none" for r in subset)
        sub_parity = sub_outcomes.get("parity", 0)
        by_tlc_verdict[v] = {
            "total": len(subset),
            "parity": sub_parity,
            "parity_rate": round(sub_parity / len(subset), 6) if subset else 0.0,
            "outcomes": dict(sub_outcomes.most_common()),
        }

    verdict_mismatches = sorted(
        [
            {
                "key": r["key"],
                "tlc_rc": r.get("tlc_rc"),
                "tlc_verdict": r.get("tlc_verdict"),
                "tlc_states": r.get("tlc_states"),
                "spock_verdict": r.get("spock_verdict"),
                "spock_states": r.get("states"),
                "depth": r.get("depth"),
                "message": r.get("message") or "",
            }
            for r in records
            if r.get("outcome") == "verdict_mismatch"
        ],
        key=lambda x: x["key"],
    )

    count_mismatches = sorted(
        [
            {
                "key": r["key"],
                "tlc_states": r.get("tlc_states"),
                "spock_states": r.get("states"),
                "delta": (
                    (r["states"] - r["tlc_states"])
                    if (r.get("states") is not None and r.get("tlc_states") is not None)
                    else None
                ),
                "depth": r.get("depth"),
                "message": r.get("message") or "",
            }
            for r in records
            if r.get("outcome") == "count_mismatch"
        ],
        key=lambda x: x["key"],
    )

    tlc_no_spock_by_outcome = collections.Counter(
        r.get("outcome") or "none" for r in tlc_without_spock
    )

    no_tlc_summary = sorted(
        [
            {
                "key": r["key"],
                "tlc_rc": r.get("tlc_rc"),
                "tlc_states": r.get("tlc_states"),
                "spock_verdict": r.get("spock_verdict"),
                "spock_states": r.get("states"),
                "outcome": r.get("outcome"),
                "message": r.get("message") or "",
            }
            for r in no_tlc_rows
        ],
        key=lambda x: x["key"],
    )

    tlc_total = len(tlc_rows)
    spock_decided_total = len(spock_verdict_tlc_rows)

    return {
        "total_rows": total,
        "tlc_verdict_rows": tlc_total,
        "no_tlc_verdict_rows": len(no_tlc_rows),
        "parity_count": len(parity_rows),
        "parity_rate": round(len(parity_rows) / tlc_total, 6) if tlc_total else 0.0,
        "spock_decided_tlc_rows": spock_decided_total,
        "parity_rate_when_decided": (
            round(len(parity_rows) / spock_decided_total, 6) if spock_decided_total else 0.0
        ),
        "outcome_histogram": dict(outcome_counts.most_common()),
        "by_tlc_verdict": by_tlc_verdict,
        "migrate_error_clusters": build_clusters(
            records, "migrate_error", top_n=top_n, max_examples=max_examples
        ),
        "error_clusters": build_clusters(
            records, "error", top_n=top_n, max_examples=max_examples
        ),
        "verdict_mismatches": verdict_mismatches,
        "count_mismatches": count_mismatches,
        "tlc_verdict_without_spock_verdict": {
            "total": len(tlc_without_spock),
            "by_outcome": dict(tlc_no_spock_by_outcome.most_common()),
            "keys": sorted(r["key"] for r in tlc_without_spock),
        },
        "no_tlc_verdict_detail": no_tlc_summary,
    }


def print_report(summary: dict[str, Any], *, list_missing: bool) -> None:
    total = summary["total_rows"]
    tlc_total = summary["tlc_verdict_rows"]
    parity_count = summary["parity_count"]
    decided = summary["spock_decided_tlc_rows"]

    print("=== Parity Comparison Report ===")
    print(f"Total rows:               {total}")
    print(f"Rows with TLC verdict:    {tlc_total}")
    print(f"Rows without TLC verdict: {summary['no_tlc_verdict_rows']}")
    print(
        f"Overall parity rate:      {parity_count}/{tlc_total} "
        f"({100.0 * summary['parity_rate']:.2f}%)"
    )
    print(
        f"Parity when Spock decided:{parity_count:>5}/{decided} "
        f"({100.0 * summary['parity_rate_when_decided']:.2f}%)"
    )

    print("\n--- Outcome Histogram ---")
    for outcome, count in summary["outcome_histogram"].items():
        pct = 100.0 * count / total if total else 0.0
        print(f"  {outcome:<18} {count:>5}  ({pct:5.1f}%)")

    print("\n--- Breakdown by TLC Verdict ---")
    for verdict, stats in summary["by_tlc_verdict"].items():
        t = stats["total"]
        p = stats["parity"]
        pct = 100.0 * stats["parity_rate"]
        rest = ", ".join(f"{k}={v}" for k, v in stats["outcomes"].items() if k != "parity")
        print(f"  {verdict:<10} {p:>4}/{t:<4} ({pct:5.1f}%)  [{rest}]")

    print(f"\n--- Verdict Mismatches ({len(summary['verdict_mismatches'])}) ---")
    if not summary["verdict_mismatches"]:
        print("  (none)")
    for row in summary["verdict_mismatches"]:
        print(
            f"  {row['key']}\n"
            f"      TLC={row['tlc_verdict']} (rc={row['tlc_rc']}, states={row['tlc_states']})  "
            f"Spock={row['spock_verdict']} (states={row['spock_states']}, depth={row['depth']})"
        )
        if row["message"]:
            print(f"      msg: {row['message']}")

    print(f"\n--- Count Mismatches ({len(summary['count_mismatches'])}) ---")
    if not summary["count_mismatches"]:
        print("  (none)")
    for row in summary["count_mismatches"]:
        delta = row["delta"]
        delta_s = f"{delta:+d}" if isinstance(delta, int) else "?"
        print(
            f"  {row['key']}\n"
            f"      TLC states={row['tlc_states']}  Spock states={row['spock_states']} "
            f"(delta={delta_s}, depth={row['depth']})"
        )

    print(f"\n--- Top migrate_error Clusters ---")
    if not summary["migrate_error_clusters"]:
        print("  (none)")
    for c in summary["migrate_error_clusters"]:
        print(f"  {c['count']:>4}x  {c['message']}")
        for ex in c["examples"]:
            print(f"         e.g. {ex}")

    print(f"\n--- Top error Clusters ---")
    if not summary["error_clusters"]:
        print("  (none)")
    for c in summary["error_clusters"]:
        print(f"  {c['count']:>4}x  {c['message']}")
        for ex in c["examples"]:
            print(f"         e.g. {ex}")

    no_spock = summary["tlc_verdict_without_spock_verdict"]
    print(f"\n--- Rows with TLC Verdict but No Spock Verdict ({no_spock['total']}) ---")
    for outcome, count in no_spock["by_outcome"].items():
        print(f"  {outcome:<18} {count:>5}")
    if list_missing:
        for k in no_spock["keys"]:
            print(f"    {k}")

    print(f"\n--- Rows with No TLC Verdict ({len(summary['no_tlc_verdict_detail'])}) ---")
    for row in summary["no_tlc_verdict_detail"]:
        tlc_rc_s = str(row["tlc_rc"]) if row["tlc_rc"] is not None else "blank"
        print(
            f"  tlc_rc={tlc_rc_s:<5} outcome={row['outcome']:<14} "
            f"spock={row['spock_verdict'] or '-':<10} {row['key']}"
        )


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description="Analyze a `run_parity.py` JSONL results file.")
    ap.add_argument("jsonl", help="Path to results JSONL produced by `run_parity.py`")
    ap.add_argument("--top", type=int, default=25, help="Max clusters per error category (default: 25)")
    ap.add_argument("--examples", type=int, default=3, help="Example keys per cluster (default: 3)")
    ap.add_argument(
        "--list-missing",
        action="store_true",
        help="List every key with a TLC verdict but no Spock verdict",
    )
    ap.add_argument("--json", action="store_true", help="Emit machine-readable JSON summary")
    args = ap.parse_args(argv)

    path = Path(args.jsonl).expanduser().resolve()
    if not path.is_file():
        print(f"error: file not found: {path}", file=sys.stderr)
        return 2

    records = load_records(path)
    summary = analyze(records, top_n=args.top, max_examples=args.examples)

    if args.json:
        print(json.dumps(summary, indent=2))
    else:
        print_report(summary, list_missing=args.list_missing)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
