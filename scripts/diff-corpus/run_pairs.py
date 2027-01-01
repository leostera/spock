#!/usr/bin/env python3
"""Run the metamorphic/refactor fixture suite in `pairs/` against a `spock` binary (or stub).

Usage:
    scripts/diff-corpus/run_pairs.py --binary scripts/diff-corpus/stub_diff.py
    scripts/diff-corpus/run_pairs.py --binary target/release/spock [--strict] [--filter guard]

Python 3 standard library only.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

VALID_VERDICTS = {
    "identical",
    "bisimilar",
    "refines_a_b",
    "refines_b_a",
    "differs",
    "unknown",
    "error",
}

VERDICT_EXIT_CODE: dict[str, int] = {
    "identical": 0,
    "bisimilar": 0,
    "refines_a_b": 0,
    "refines_b_a": 0,
    "differs": 1,
    "unknown": 15,
    "error": 150,
}


def validate_contract_schema(obj: Any) -> list[str]:
    errs: list[str] = []
    if not isinstance(obj, dict):
        return [f"JSON line is not an object (got {type(obj).__name__})"]

    required_top = ("a", "b", "verdict", "structural", "behaviour", "witness", "notes")
    for k in required_top:
        if k not in obj:
            errs.append(f"missing top-level key `{k}`")

    for side in ("a", "b"):
        s = obj.get(side)
        if not isinstance(s, dict):
            errs.append(f"`{side}` must be an object")
        else:
            for fk in ("path", "cfg", "model"):
                if fk not in s:
                    errs.append(f"`{side}.{fk}` missing")

    verdict = obj.get("verdict")
    if verdict not in VALID_VERDICTS:
        errs.append(f"invalid verdict `{verdict}`")

    st = obj.get("structural")
    if not isinstance(st, dict):
        errs.append("`structural` must be an object")
    else:
        for sec, keys in (
            ("fields", ("added", "removed", "changed")),
            ("actions", ("added", "removed", "changed")),
            ("properties", ("added", "removed")),
            ("consts", ("added", "removed", "changed")),
        ):
            sub = st.get(sec)
            if not isinstance(sub, dict):
                errs.append(f"`structural.{sec}` must be an object")
            else:
                for sk in keys:
                    if not isinstance(sub.get(sk), list):
                        errs.append(f"`structural.{sec}.{sk}` must be a list")

    beh = obj.get("behaviour")
    if not isinstance(beh, dict):
        errs.append("`behaviour` must be an object")
    else:
        for side in ("a", "b"):
            sb = beh.get(side)
            if not isinstance(sb, dict):
                errs.append(f"`behaviour.{side}` must be an object")
            else:
                for bk in ("states", "depth", "deadlocks", "truncated"):
                    if bk not in sb:
                        errs.append(f"`behaviour.{side}.{bk}` missing")

    w = obj.get("witness")
    if w is not None:
        if not isinstance(w, dict):
            errs.append("`witness` must be null or an object")
        else:
            kind = w.get("kind")
            if kind == "trace":
                if w.get("side") not in ("a", "b"):
                    errs.append("trace witness `side` must be 'a' or 'b'")
                if not isinstance(w.get("trace"), list):
                    errs.append("trace witness `trace` must be a list")
            elif kind == "property":
                if w.get("side") not in ("a", "b"):
                    errs.append("property witness `side` must be 'a' or 'b'")
                if not isinstance(w.get("formula"), str):
                    errs.append("property witness `formula` must be a string")
            else:
                errs.append(f"unknown witness kind `{kind}`")

    if not isinstance(obj.get("notes"), list):
        errs.append("`notes` must be a list")

    return errs


def check_structural_expectations(structural: dict[str, Any], exp: dict[str, Any]) -> list[str]:
    errs: list[str] = []
    if exp.get("empty"):
        non_empty = []
        for sec, sub in structural.items():
            for k, v in sub.items():
                if v:
                    non_empty.append(f"{sec}.{k}={v}")
        if non_empty:
            errs.append(f"expected empty structural diff, got {', '.join(non_empty)}")

    if exp.get("properties_added_nonempty") and not structural["properties"]["added"]:
        errs.append("expected non-empty `structural.properties.added`")
    if exp.get("properties_removed_nonempty") and not structural["properties"]["removed"]:
        errs.append("expected non-empty `structural.properties.removed`")
    if exp.get("fields_added_nonempty") and not structural["fields"]["added"]:
        errs.append("expected non-empty `structural.fields.added`")
    if exp.get("fields_changed"):
        f = structural["fields"]
        if not (f["added"] or f["removed"] or f["changed"]):
            errs.append("expected structural diff in `fields`")
    if exp.get("consts_changed"):
        c = structural["consts"]
        if not (c["added"] or c["removed"] or c["changed"]):
            errs.append("expected structural diff in `consts`")
    if exp.get("actions_added_nonempty") and not structural["actions"]["added"]:
        errs.append("expected non-empty `structural.actions.added`")
    if exp.get("actions_removed_nonempty") and not structural["actions"]["removed"]:
        errs.append("expected non-empty `structural.actions.removed`")
    if exp.get("actions_changed"):
        a = structural["actions"]
        if not (a["added"] or a["removed"] or a["changed"]):
            errs.append("expected structural diff in `actions`")
    return errs


def run_one_pair(
    binary: str,
    pairs_dir: Path,
    pair: dict[str, Any],
    *,
    strict: bool,
    timeout: float,
) -> dict[str, Any]:
    base_path = pairs_dir / pair["base"]
    variant_path = pairs_dir / pair["variant"]
    extra_args = list(pair.get("extra_args", []))
    cmd = [binary, "diff", str(base_path), str(variant_path), "--json", *extra_args]

    t0 = time.monotonic()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {
            "id": pair["id"],
            "ok": False,
            "verdict": "timeout",
            "expected": pair["expected_verdict"],
            "rc": 124,
            "witness_kind": None,
            "ms": int((time.monotonic() - t0) * 1000),
            "errors": [f"timed out after {timeout}s"],
        }
    elapsed_ms = int((time.monotonic() - t0) * 1000)

    errors: list[str] = []
    lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
    if not lines:
        errors.append(
            f"no JSON lines on stdout (rc={proc.returncode}, stderr={proc.stderr.strip()[:200]!r})"
        )
        return {
            "id": pair["id"],
            "ok": False,
            "verdict": None,
            "expected": pair["expected_verdict"],
            "rc": proc.returncode,
            "witness_kind": None,
            "ms": elapsed_ms,
            "errors": errors,
        }

    parsed_records: list[dict[str, Any]] = []
    for idx, ln in enumerate(lines):
        try:
            obj = json.loads(ln)
        except json.JSONDecodeError as exc:
            errors.append(f"stdout line {idx + 1} invalid JSON: {exc}")
            continue
        errors.extend(validate_contract_schema(obj))
        if isinstance(obj, dict):
            parsed_records.append(obj)

    if not parsed_records:
        return {
            "id": pair["id"],
            "ok": False,
            "verdict": None,
            "expected": pair["expected_verdict"],
            "rc": proc.returncode,
            "witness_kind": None,
            "ms": elapsed_ms,
            "errors": errors,
        }

    # Select matching model if multiple models were emitted
    target_model = pair.get("model")
    rec = parsed_records[0]
    if target_model:
        for r in parsed_records:
            if r.get("a", {}).get("model") == target_model or r.get("b", {}).get("model") == target_model:
                rec = r
                break

    actual_verdict = rec.get("verdict")
    expected_verdict = pair["expected_verdict"]
    acceptable = [expected_verdict] if strict else list(pair.get("acceptable_verdicts", [expected_verdict]))

    if actual_verdict not in acceptable:
        errors.append(
            f"verdict `{actual_verdict}` not in expected {acceptable}"
        )

    if actual_verdict in VERDICT_EXIT_CODE:
        expected_rc = VERDICT_EXIT_CODE[actual_verdict]
        if proc.returncode != expected_rc:
            errors.append(
                f"exit code {proc.returncode} != contract exit code {expected_rc} for verdict `{actual_verdict}`"
            )

    witness = rec.get("witness")
    witness_kind = witness.get("kind") if isinstance(witness, dict) else None
    exp_wk = pair.get("expected_witness_kind")
    if exp_wk is None:
        if witness is not None and actual_verdict in ("identical", "bisimilar", "unknown"):
            errors.append(f"expected null witness for `{actual_verdict}`, got {witness_kind!r}")
    elif exp_wk == "trace":
        if witness_kind != "trace":
            errors.append(f"expected trace witness, got {witness_kind!r}")
        elif not witness.get("trace"):
            errors.append("trace witness has empty `trace` list")
    elif exp_wk == "property":
        if witness_kind != "property":
            errors.append(f"expected property witness, got {witness_kind!r}")

    if pair.get("expected_structural") and isinstance(rec.get("structural"), dict):
        errors.extend(check_structural_expectations(rec["structural"], pair["expected_structural"]))

    if pair.get("expected_truncated"):
        beh = rec.get("behaviour", {})
        trunc_a = beh.get("a", {}).get("truncated", False)
        trunc_b = beh.get("b", {}).get("truncated", False)
        if not (trunc_a or trunc_b):
            errors.append("expected `behaviour.{a,b}.truncated` to be true")

    if pair.get("expected_deadlocks_b_gt_zero"):
        dead_b = rec.get("behaviour", {}).get("b", {}).get("deadlocks", 0)
        if not (isinstance(dead_b, int) and dead_b > 0):
            errors.append(f"expected `behaviour.b.deadlocks > 0`, got {dead_b!r}")

    used_alt = actual_verdict != expected_verdict and actual_verdict in acceptable
    return {
        "id": pair["id"],
        "ok": len(errors) == 0,
        "verdict": actual_verdict,
        "expected": expected_verdict,
        "used_alt": used_alt,
        "rc": proc.returncode,
        "witness_kind": witness_kind,
        "ms": elapsed_ms,
        "errors": errors,
    }


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(
        description="Run `spock diff` fixture pairs and verify verdicts, exit codes, witnesses, and JSON schema."
    )
    ap.add_argument("--binary", required=True, help="Path to `spock` binary (or `stub_diff.py`)")
    ap.add_argument(
        "--pairs-file",
        default=str(Path(__file__).resolve().parent / "pairs" / "expectations.json"),
        help="Path to expectations.json",
    )
    ap.add_argument("--filter", default=None, help="Run only pairs whose id or category contains SUBSTR")
    ap.add_argument(
        "--strict",
        action="store_true",
        help="Require exact `expected_verdict` instead of allowing documented `acceptable_verdicts`",
    )
    ap.add_argument("--timeout", type=float, default=60.0, help="Per-pair timeout in seconds (default: 60)")
    ap.add_argument("--json", action="store_true", help="Emit JSON summary on stdout")
    args = ap.parse_args(argv)

    exp_path = Path(args.pairs_file).resolve()
    pairs_dir = exp_path.parent
    data = json.loads(exp_path.read_text(encoding="utf-8"))
    pairs = data.get("pairs", [])

    if args.filter:
        sub = args.filter.lower()
        pairs = [
            p for p in pairs
            if sub in p["id"].lower() or sub in p.get("category", "").lower()
        ]

    if not pairs:
        print("error: no fixture pairs matched", file=sys.stderr)
        return 2

    results: list[dict[str, Any]] = []
    for pair in pairs:
        res = run_one_pair(
            args.binary,
            pairs_dir,
            pair,
            strict=args.strict,
            timeout=args.timeout,
        )
        results.append(res)

    passed = sum(1 for r in results if r["ok"])
    failed = len(results) - passed

    if args.json:
        print(
            json.dumps(
                {
                    "binary": args.binary,
                    "strict": args.strict,
                    "total": len(results),
                    "passed": passed,
                    "failed": failed,
                    "results": results,
                },
                indent=2,
            )
        )
    else:
        print(f"Running {len(results)} fixture pairs against: {args.binary}")
        print(f"{'PAIR':<28} {'STATUS':<12} {'VERDICT':<13} {'RC':>3} {'WITNESS':<9} {'MS':>5}")
        print("-" * 76)
        for r in results:
            status = "PASS" if r["ok"] else "FAIL"
            if r["ok"] and r.get("used_alt"):
                status = "PASS (alt)"
            verdict_s = str(r["verdict"] or "-")
            wk_s = str(r["witness_kind"] or "-")
            print(f"{r['id']:<28} {status:<12} {verdict_s:<13} {r['rc']:>3} {wk_s:<9} {r['ms']:>5}")
            for err in r["errors"]:
                print(f"    ! {err}")
        print("-" * 76)
        print(f"Summary: {passed}/{len(results)} passed, {failed} failed")

    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
