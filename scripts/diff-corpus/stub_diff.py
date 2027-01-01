#!/usr/bin/env python3
"""Executable stub implementing the authoritative `spock diff` CLI and JSON contract.

Used to validate the `spock diff` fixture harness (`run_pairs.py`), git-mode
integration test (`git_mode_test.sh`), and corpus runner before the real
`spock diff` subcommand lands.

Python 3 standard library only.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

VERSION = "0.1.0"

VERDICT_EXIT_CODE: dict[str, int] = {
    "identical": 0,
    "bisimilar": 0,
    "refines_a_b": 0,
    "refines_b_a": 0,
    "differs": 1,
    "unknown": 15,
    "error": 150,
}

VERDICT_SEVERITY: dict[str, int] = {
    "identical": 0,
    "bisimilar": 1,
    "refines_a_b": 2,
    "refines_b_a": 2,
    "differs": 3,
    "unknown": 4,
    "error": 5,
}

TOP_HELP = """\
spock-diff-stub (test double for `spock diff`)

Usage: spock <COMMAND>

Commands:
  diff     Compare two specs/models or changed specs in git
  help     Print this message or the help of a subcommand

Options:
  -h, --help       Print help
  -V, --version    Print version
"""

DIFF_HELP = """\
Compare two specifications (or changed specs in git) structurally and behaviourally.

Usage: spock diff [OPTIONS] [ARGS...]

Arguments:
  [ARGS...]
          Pair mode: `A B` or `a.tla a.cfg b.spock`
          Git mode:  no positional arguments (diffs changed specs vs --base)

Options:
      --json              Emit one JSON object per model pair per line on stdout
      --base <REV>        Base git revision for git mode (default: HEAD)
      --model <NAME>      Compare only the named model
      --max-states <N>    Cap state exploration at N states per side
      --depth <K>         Cap exploration depth at K steps per side
      --structural        Run structural diff only
      --quiet             Suppress human-readable output
  -h, --help              Print help
"""


def strip_comments(src: str) -> str:
    src = re.sub(r"/\*.*?\*/", "", src, flags=re.DOTALL)
    src = re.sub(r"//[^\n]*", "", src)
    return src


def extract_brace_block(src: str, open_brace_idx: int) -> tuple[str, int]:
    """Given index of `{`, return (inner_text, close_brace_idx)."""
    depth = 0
    i = open_brace_idx
    n = len(src)
    while i < n:
        ch = src[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return src[open_brace_idx + 1 : i], i
        i += 1
    return src[open_brace_idx + 1 :], n - 1


def split_top_level_commas(text: str) -> list[str]:
    parts: list[str] = []
    depth_brace = 0
    depth_paren = 0
    depth_brack = 0
    start = 0
    for i, ch in enumerate(text):
        if ch == "{":
            depth_brace += 1
        elif ch == "}":
            depth_brace -= 1
        elif ch == "(":
            depth_paren += 1
        elif ch == ")":
            depth_paren -= 1
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            depth_brack -= 1
        elif ch == "," and depth_brace == 0 and depth_paren == 0 and depth_brack == 0:
            item = text[start:i].strip()
            if item:
                parts.append(item)
            start = i + 1
    tail = text[start:].strip()
    if tail:
        parts.append(tail)
    return parts


def parse_spock_summary(src: str) -> dict[str, Any]:
    """Lightweight regex-based structural extractor for `.spock` files."""
    clean = strip_comments(src)

    # Constants: `const NAME: Type = expr;` or `const NAME: Type;`
    consts: dict[str, str] = {}
    for m in re.finditer(r"\bconst\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*([^;]+);", clean):
        consts[m.group(1)] = re.sub(r"\s+", " ", m.group(2).strip())

    # Struct State fields (including `#ghost` fields)
    fields: dict[str, str] = {}
    m_state = re.search(r"\bstruct\s+State\s*\{", clean)
    if m_state:
        body, _ = extract_brace_block(clean, m_state.end() - 1)
        for item in split_top_level_commas(body):
            fm = re.match(r"^(#?[A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+)$", item, flags=re.DOTALL)
            if fm:
                fields[fm.group(1)] = re.sub(r"\s+", " ", fm.group(2).strip())

    # Actions inside `impl State { ... }` (or top-level `action`)
    actions: dict[str, dict[str, Any]] = {}
    for m_act in re.finditer(r"\baction\s+([A-Za-z_][A-Za-z0-9_]*)\s*\([^)]*\)(?:\s*->\s*[^{]+)?\{", clean):
        name = m_act.group(1)
        body, _ = extract_brace_block(clean, m_act.end() - 1)
        guards = [
            re.sub(r"\s+", " ", g.strip())
            for g in re.findall(r"\brequire\s+([^;]+);", body)
        ]
        arms: list[str] = []
        m_any = re.search(r"\bany\s*\{", body)
        if m_any:
            any_body, _ = extract_brace_block(body, m_any.end() - 1)
            arms = [re.sub(r"\s+", " ", a.strip()) for a in split_top_level_commas(any_body)]
        actions[name] = {
            "guards": guards,
            "arms": arms,
            "body": re.sub(r"\s+", " ", body.strip()),
        }

    # Models and declared properties (invariants, properties, step_properties)
    models: list[str] = []
    properties: list[str] = []
    for m_mod in re.finditer(r"\bmodel\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{", clean):
        models.append(m_mod.group(1))
        body, _ = extract_brace_block(clean, m_mod.end() - 1)
        for key in ("invariants", "properties", "step_properties"):
            pm = re.search(rf"\b{key}\s*=\s*\[([^\]]*)\]", body, flags=re.DOTALL)
            if pm:
                for p in split_top_level_commas(pm.group(1)):
                    properties.append(re.sub(r"\s+", " ", p.strip()))

    # Also capture properties in `spec` blocks if present
    for m_spec in re.finditer(r"\bspec\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{", clean):
        body, _ = extract_brace_block(clean, m_spec.end() - 1)
        for key in ("invariants", "properties", "step_properties"):
            pm = re.search(rf"\b{key}\s*=\s*\[([^\]]*)\]", body, flags=re.DOTALL)
            if pm:
                for p in split_top_level_commas(pm.group(1)):
                    item = re.sub(r"\s+", " ", p.strip())
                    if item not in properties:
                        properties.append(item)

    return {
        "consts": consts,
        "fields": fields,
        "actions": actions,
        "models": models,
        "properties": properties,
        "clean_no_props": re.sub(
            r"\b(?:invariants|properties|step_properties)\s*=\s*\[[^\]]*\]\s*;?",
            "",
            clean,
        ),
    }


def compute_structural_diff(parsed_a: dict[str, Any], parsed_b: dict[str, Any]) -> dict[str, Any]:
    fields_a: dict[str, str] = parsed_a["fields"]
    fields_b: dict[str, str] = parsed_b["fields"]
    fields_added = sorted(k for k in fields_b if k not in fields_a)
    fields_removed = sorted(k for k in fields_a if k not in fields_b)
    fields_changed = sorted(
        k for k in fields_a if k in fields_b and fields_a[k] != fields_b[k]
    )

    consts_a: dict[str, str] = parsed_a["consts"]
    consts_b: dict[str, str] = parsed_b["consts"]
    consts_added = sorted(k for k in consts_b if k not in consts_a)
    consts_removed = sorted(k for k in consts_a if k not in consts_b)
    consts_changed = sorted(
        k for k in consts_a if k in consts_b and consts_a[k] != consts_b[k]
    )

    props_a = set(parsed_a["properties"])
    props_b = set(parsed_b["properties"])
    props_added = sorted(props_b - props_a)
    props_removed = sorted(props_a - props_b)

    acts_a: dict[str, dict[str, Any]] = parsed_a["actions"]
    acts_b: dict[str, dict[str, Any]] = parsed_b["actions"]
    acts_added = sorted(k for k in acts_b if k not in acts_a)
    acts_removed = sorted(k for k in acts_a if k not in acts_b)
    acts_changed: list[dict[str, Any]] = []
    for name in sorted(k for k in acts_a if k in acts_b):
        aa = acts_a[name]
        ab = acts_b[name]
        arms_added = sorted(set(ab["arms"]) - set(aa["arms"]))
        arms_removed = sorted(set(aa["arms"]) - set(ab["arms"]))
        guard_changed: list[str] = []
        if aa["guards"] != ab["guards"]:
            guard_changed = sorted(
                (set(aa["guards"]) ^ set(ab["guards"]))
                or set(ab["guards"])
            )
        if arms_added or arms_removed or guard_changed or aa["body"] != ab["body"]:
            acts_changed.append(
                {
                    "name": name,
                    "arms_added": arms_added,
                    "arms_removed": arms_removed,
                    "guard_changed": guard_changed,
                }
            )

    return {
        "fields": {
            "added": fields_added,
            "removed": fields_removed,
            "changed": fields_changed,
        },
        "actions": {
            "added": acts_added,
            "removed": acts_removed,
            "changed": acts_changed,
        },
        "properties": {
            "added": props_added,
            "removed": props_removed,
        },
        "consts": {
            "added": consts_added,
            "removed": consts_removed,
            "changed": consts_changed,
        },
    }


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def load_fixture_index() -> tuple[dict[tuple[str, str], dict[str, Any]], dict[tuple[str, str], dict[str, Any]]]:
    """Load fixture expectations keyed by (resolved_a, resolved_b) and by (hash_a, hash_b)."""
    pairs_dir = Path(__file__).resolve().parent / "pairs"
    exp_path = pairs_dir / "expectations.json"
    by_paths: dict[tuple[str, str], dict[str, Any]] = {}
    by_hashes: dict[tuple[str, str], dict[str, Any]] = {}
    if not exp_path.is_file():
        return by_paths, by_hashes
    try:
        data = json.loads(exp_path.read_text(encoding="utf-8"))
    except Exception:
        return by_paths, by_hashes
    for entry in data.get("pairs", []):
        pa = (pairs_dir / entry["base"]).resolve()
        pb = (pairs_dir / entry["variant"]).resolve()
        by_paths[(str(pa), str(pb))] = entry
        if pa.is_file() and pb.is_file():
            ha = sha256_text(pa.read_text(encoding="utf-8"))
            hb = sha256_text(pb.read_text(encoding="utf-8"))
            by_hashes[(ha, hb)] = entry
    return by_paths, by_hashes


def infer_default_model(path: str, parsed: dict[str, Any]) -> str:
    if parsed["models"]:
        return parsed["models"][0]
    return Path(path).stem


def empty_structural() -> dict[str, Any]:
    return {
        "fields": {"added": [], "removed": [], "changed": []},
        "actions": {"added": [], "removed": [], "changed": []},
        "properties": {"added": [], "removed": []},
        "consts": {"added": [], "removed": [], "changed": []},
    }


def make_error_record(
    path_a: str,
    cfg_a: str | None,
    path_b: str,
    cfg_b: str | None,
    model_name: str,
    message: str,
) -> dict[str, Any]:
    return {
        "a": {"path": path_a, "cfg": cfg_a, "model": model_name},
        "b": {"path": path_b, "cfg": cfg_b, "model": model_name},
        "verdict": "error",
        "structural": empty_structural(),
        "behaviour": {
            "a": {"states": 0, "depth": 0, "deadlocks": 0, "truncated": False},
            "b": {"states": 0, "depth": 0, "deadlocks": 0, "truncated": False},
        },
        "witness": None,
        "notes": [message],
    }


def diff_pair_sources(
    path_a: str,
    cfg_a: str | None,
    src_a: str,
    path_b: str,
    cfg_b: str | None,
    src_b: str,
    *,
    by_paths: dict[tuple[str, str], dict[str, Any]],
    by_hashes: dict[tuple[str, str], dict[str, Any]],
    model_filter: str | None,
    max_states: int | None,
    max_depth: int | None,
    structural_only: bool,
) -> list[dict[str, Any]]:
    parsed_a = parse_spock_summary(src_a) if path_a.endswith(".spock") else {
        "consts": {}, "fields": {}, "actions": {}, "models": [], "properties": [], "clean_no_props": src_a,
    }
    parsed_b = parse_spock_summary(src_b) if path_b.endswith(".spock") else {
        "consts": {}, "fields": {}, "actions": {}, "models": [], "properties": [], "clean_no_props": src_b,
    }

    structural = compute_structural_diff(parsed_a, parsed_b)

    # Determine model list
    models_a = parsed_a["models"] or [infer_default_model(path_a, parsed_a)]
    models_b = parsed_b["models"] or [infer_default_model(path_b, parsed_b)]
    model_names: list[str] = []
    for m in models_a:
        if m not in model_names:
            model_names.append(m)
    for m in models_b:
        if m not in model_names:
            model_names.append(m)
    if model_filter is not None:
        if model_filter not in model_names:
            return [
                make_error_record(
                    path_a,
                    cfg_a,
                    path_b,
                    cfg_b,
                    model_filter,
                    f"model `{model_filter}` not found in inputs",
                )
            ]
        model_names = [model_filter]

    # Fixture lookup (by resolved path first, then by content hash)
    fixture: dict[str, Any] | None = None
    try:
        key_p = (str(Path(path_a).resolve()), str(Path(path_b).resolve()))
        fixture = by_paths.get(key_p)
    except Exception:
        fixture = None
    if fixture is None:
        fixture = by_hashes.get((sha256_text(src_a), sha256_text(src_b)))

    records: list[dict[str, Any]] = []
    for model_name in model_names:
        if fixture is not None:
            verdict = fixture["expected_verdict"]
            beh_a = dict(fixture["behaviour"]["a"])
            beh_b = dict(fixture["behaviour"]["b"])
            witness = fixture.get("witness")
            notes = list(fixture.get("notes", []))
            notes.append(f"stub fixture: {fixture['id']}")

            # Respect explicit `--max-states` / `--depth` overrides
            if max_states is not None and (beh_a["states"] > max_states or beh_b["states"] > max_states):
                beh_a["states"] = min(beh_a["states"], max_states)
                beh_b["states"] = min(beh_b["states"], max_states)
                beh_a["depth"] = min(beh_a["depth"], max_states)
                beh_b["depth"] = min(beh_b["depth"], max_states)
                beh_a["truncated"] = True
                beh_b["truncated"] = True
                verdict = "unknown"
                witness = None
                notes.append(f"truncated by --max-states {max_states}")
            elif max_depth is not None and (beh_a["depth"] > max_depth or beh_b["depth"] > max_depth):
                beh_a["depth"] = min(beh_a["depth"], max_depth)
                beh_b["depth"] = min(beh_b["depth"], max_depth)
                beh_a["truncated"] = True
                beh_b["truncated"] = True
                verdict = "unknown"
                witness = None
                notes.append(f"truncated by --depth {max_depth}")
        else:
            # Heuristic fallback for non-fixture inputs (e.g., git_mode_test.sh)
            norm_a = re.sub(r"\s+", " ", strip_comments(src_a).strip())
            norm_b = re.sub(r"\s+", " ", strip_comments(src_b).strip())
            norm_np_a = re.sub(r"\s+", " ", parsed_a["clean_no_props"].strip())
            norm_np_b = re.sub(r"\s+", " ", parsed_b["clean_no_props"].strip())

            beh_a = {"states": 4, "depth": 4, "deadlocks": 0, "truncated": False}
            beh_b = {"states": 4, "depth": 4, "deadlocks": 0, "truncated": False}
            witness = None
            notes = ["stub heuristic diff (non-fixture spec)"]

            if max_states is not None and max_states < 4:
                beh_a = {"states": max_states, "depth": max_states, "deadlocks": 0, "truncated": True}
                beh_b = {"states": max_states, "depth": max_states, "deadlocks": 0, "truncated": True}
                verdict = "unknown"
                notes.append(f"truncated by --max-states {max_states}")
            elif max_depth is not None and max_depth < 4:
                beh_a = {"states": max_depth, "depth": max_depth, "deadlocks": 0, "truncated": True}
                beh_b = {"states": max_depth, "depth": max_depth, "deadlocks": 0, "truncated": True}
                verdict = "unknown"
                notes.append(f"truncated by --depth {max_depth}")
            elif norm_a == norm_b:
                verdict = "identical"
            elif norm_np_a == norm_np_b:
                verdict = "identical"
                notes.append("only invariants/properties changed")
            elif (
                structural["fields"]["added"]
                and all(f.startswith("#") for f in structural["fields"]["added"])
                and not structural["fields"]["removed"]
                and not structural["fields"]["changed"]
                and not structural["actions"]["added"]
                and not structural["actions"]["removed"]
                and all(not c["guard_changed"] for c in structural["actions"]["changed"])
            ):
                verdict = "bisimilar"
                beh_b["states"] = 7
                beh_b["depth"] = 7
                notes.append("ghost field added")
            else:
                verdict = "differs"
                witness = {
                    "kind": "trace",
                    "side": "b",
                    "trace": [
                        f"{model_name}:init",
                        f"{model_name}:divergent_step",
                    ],
                }
                notes.append("behavioural change detected in stub heuristic")

        if structural_only:
            notes.append("--structural mode requested")

        records.append(
            {
                "a": {"path": path_a, "cfg": cfg_a, "model": model_name},
                "b": {"path": path_b, "cfg": cfg_b, "model": model_name},
                "verdict": verdict,
                "structural": structural,
                "behaviour": {"a": beh_a, "b": beh_b},
                "witness": witness,
                "notes": notes,
            }
        )
    return records


def run_git_mode(
    base_rev: str,
    *,
    by_paths: dict[tuple[str, str], dict[str, Any]],
    by_hashes: dict[tuple[str, str], dict[str, Any]],
    model_filter: str | None,
    max_states: int | None,
    max_depth: int | None,
    structural_only: bool,
) -> list[dict[str, Any]]:
    proc = subprocess.run(
        ["git", "diff", "--name-only", "--diff-filter=AM", base_rev],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        return [
            make_error_record(
                base_rev,
                None,
                ".",
                None,
                model_filter or "git",
                f"git diff failed: {proc.stderr.strip()}",
            )
        ]

    changed = [
        line.strip()
        for line in proc.stdout.splitlines()
        if line.strip().endswith((".spock", ".tla"))
    ]

    records: list[dict[str, Any]] = []
    for relpath in sorted(changed):
        show = subprocess.run(
            ["git", "show", f"{base_rev}:{relpath}"],
            capture_output=True,
            text=True,
        )
        if show.returncode != 0:
            # Newly added file in working tree with no base revision
            src_a = ""
        else:
            src_a = show.stdout

        p_b = Path(relpath)
        if not p_b.is_file():
            continue
        src_b = p_b.read_text(encoding="utf-8")

        records.extend(
            diff_pair_sources(
                f"{base_rev}:{relpath}",
                None,
                src_a,
                relpath,
                None,
                src_b,
                by_paths=by_paths,
                by_hashes=by_hashes,
                model_filter=model_filter,
                max_states=max_states,
                max_depth=max_depth,
                structural_only=structural_only,
            )
        )
    return records


def parse_diff_args(argv: list[str]) -> tuple[dict[str, Any], list[str]]:
    opts: dict[str, Any] = {
        "json": False,
        "base": "HEAD",
        "model": None,
        "max_states": None,
        "depth": None,
        "structural": False,
        "quiet": False,
        "help": False,
    }
    pos: list[str] = []
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg in ("-h", "--help"):
            opts["help"] = True
            i += 1
        elif arg == "--json":
            opts["json"] = True
            i += 1
        elif arg == "--structural":
            opts["structural"] = True
            i += 1
        elif arg == "--quiet":
            opts["quiet"] = True
            i += 1
        elif arg in ("--base", "--model", "--max-states", "--depth"):
            if i + 1 >= len(argv):
                raise ValueError(f"missing value for {arg}")
            val = argv[i + 1]
            if arg == "--base":
                opts["base"] = val
            elif arg == "--model":
                opts["model"] = val
            elif arg == "--max-states":
                opts["max_states"] = int(val)
            elif arg == "--depth":
                opts["depth"] = int(val)
            i += 2
        elif arg.startswith("--base="):
            opts["base"] = arg.split("=", 1)[1]
            i += 1
        elif arg.startswith("--model="):
            opts["model"] = arg.split("=", 1)[1]
            i += 1
        elif arg.startswith("--max-states="):
            opts["max_states"] = int(arg.split("=", 1)[1])
            i += 1
        elif arg.startswith("--depth="):
            opts["depth"] = int(arg.split("=", 1)[1])
            i += 1
        elif arg == "--":
            pos.extend(argv[i + 1 :])
            break
        elif arg.startswith("-"):
            raise ValueError(f"unrecognized option: {arg}")
        else:
            pos.append(arg)
            i += 1
    return opts, pos


def worst_exit_code(records: list[dict[str, Any]]) -> int:
    if not records:
        return 0
    worst = max(records, key=lambda r: VERDICT_SEVERITY.get(r["verdict"], 5))
    return VERDICT_EXIT_CODE.get(worst["verdict"], 150)


def main(argv: list[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print(TOP_HELP, end="")
        return 0
    if argv[0] in ("-V", "--version"):
        print(f"spock-diff-stub {VERSION}")
        return 0
    if argv[0] == "help":
        if len(argv) >= 2 and argv[1] == "diff":
            print(DIFF_HELP, end="")
            return 0
        print(TOP_HELP, end="")
        return 0

    if argv[0] != "diff":
        print(f"error: stub_diff.py only implements the `diff` subcommand (got `{argv[0]}`)", file=sys.stderr)
        return 2

    try:
        opts, pos = parse_diff_args(argv[1:])
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    if opts["help"]:
        print(DIFF_HELP, end="")
        return 0

    by_paths, by_hashes = load_fixture_index()

    if len(pos) == 0:
        records = run_git_mode(
            opts["base"],
            by_paths=by_paths,
            by_hashes=by_hashes,
            model_filter=opts["model"],
            max_states=opts["max_states"],
            max_depth=opts["depth"],
            structural_only=opts["structural"],
        )
    elif len(pos) in (2, 3):
        if len(pos) == 2:
            path_a, cfg_a, path_b, cfg_b = pos[0], None, pos[1], None
        else:
            path_a, cfg_a, path_b, cfg_b = pos[0], pos[1], pos[2], None

        missing = [p for p in (path_a, cfg_a, path_b) if p is not None and not os.path.isfile(p)]
        if missing:
            records = [
                make_error_record(
                    path_a,
                    cfg_a,
                    path_b,
                    cfg_b,
                    opts["model"] or Path(path_b).stem,
                    f"file not found: {', '.join(missing)}",
                )
            ]
        else:
            src_a = Path(path_a).read_text(encoding="utf-8", errors="replace")
            src_b = Path(path_b).read_text(encoding="utf-8", errors="replace")
            records = diff_pair_sources(
                path_a,
                cfg_a,
                src_a,
                path_b,
                cfg_b,
                src_b,
                by_paths=by_paths,
                by_hashes=by_hashes,
                model_filter=opts["model"],
                max_states=opts["max_states"],
                max_depth=opts["depth"],
                structural_only=opts["structural"],
            )
    else:
        print(
            "error: expected 0 positional args (git mode), 2 args (A B), or 3 args (a.tla a.cfg b.spock)",
            file=sys.stderr,
        )
        return 2

    if opts["json"]:
        for rec in records:
            print(json.dumps(rec, separators=(",", ":")))
    elif not opts["quiet"]:
        for rec in records:
            a = rec["a"]
            b = rec["b"]
            ba = rec["behaviour"]["a"]
            bb = rec["behaviour"]["b"]
            print(
                f"{a['model']}: {rec['verdict']} "
                f"(a={ba['states']} states, b={bb['states']} states)"
            )

    return worst_exit_code(records)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
