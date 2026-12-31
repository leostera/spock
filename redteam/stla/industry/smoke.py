"""Offline exact-search regressions against captured sTLA+ output."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import tempfile
from zipfile import ZipFile

from compare import CONFIRMED, REPLAYED, UNREDUCED, classify
from witness_constants import constant_extension
from controls import check_advisory, CONTROLS, pluscal_control, symmetry_control
from corpus import BASE, cases, read_manifest, stage
from declarations import declaration_control
from runner import execute, key
from replay import confirmed, replay_status


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--spock", type=Path, required=True)
    p.add_argument("--extended", action="store_true", help="include larger and repeated model variants")
    opts = p.parse_args()
    timeout = 240 if opts.extended else 20
    exe = opts.spock.resolve(strict=True)
    manifest = read_manifest()
    index = {key(c): c for c in cases(manifest)}
    metadata = json.loads((BASE / "regressions.json").read_text())
    if sha256((BASE / "models.json").read_bytes()).hexdigest() != metadata["corpus_sha256"]:
        raise ValueError("regression oracle belongs to another corpus")
    expected = {k: row for k, row in metadata["cases"].items() if opts.extended or not row.get("extended")}
    if not expected:
        raise ValueError("empty regression list")
    counts = Counter()
    with tempfile.TemporaryDirectory() as tmp, ZipFile(BASE / "oracles.zip") as oracles:
        root = Path(tmp)
        stage(manifest, [index[k] for k in expected], root)
        for k, oracle in expected.items():
            case = index[k]
            if any(case[f] != oracle[f] for f in ("project", "config", "module")):
                raise ValueError(f"wrong regression input {k}")
            m, _, output, code = execute(case, root, exe, "migrate", timeout, sandbox=False)
            status = "import-failed"
            if m == 0 and code:
                rc, _, log, _ = execute(
                    case, root, exe, "check", timeout, code, sandbox=False,
                    spock_gib=8 if opts.extended else 4,
                )
                config = (root / case["project"] / case["config"]).read_text(errors="replace")
                model = dict(
                    migration=output, code=code, config=config,
                    source=(root / case["project"] / case["module"]).read_text(errors="replace"),
                    extension=constant_extension(case, root),
                )
                reference = oracles.read(k + ".log").decode()
                result = classify(oracle["reference"], reference, rc, log, **model)
                status = result["status"]
                if (oracle["status"] == UNREDUCED.get(rc) and rc == oracle["reference"]
                        and result.get("witness_review") in ("configuration", "diagnostics")
                        and symmetry_control(case, root, exe, timeout, reference, log, model,
                                             captured=oracles.read(k + ".unreduced.log").decode(),
                                             expected=rc, spock_gib=8 if opts.extended else 4)):
                    status = UNREDUCED[rc]
                if oracle["status"] in REPLAYED and confirmed(
                    result, REPLAYED[oracle["status"]], oracles.read(k + ".replay.log").decode(), rc, log, **model,
                ):
                    status = replay_status(result)
                if (oracle["status"] == "controlled-pluscal" and pluscal_control(
                    case, root, exe, timeout, result, reference, model,
                    captured=oracles.read(f"{k}.pluscal.log").decode(),
                    spock_gib=8 if opts.extended else 4,
                )):
                    status = "controlled-pluscal"
                if (oracle["status"] == "controlled-declarations" and rc == oracle["reference"]
                        and declaration_control(
                            case, root, exe, timeout, reference, log, model, expected=rc,
                            captured=oracles.read(f"{k}.declarations.log").decode(),
                            spock_gib=8 if opts.extended else 4,
                        )):
                    status = "controlled-declarations"
                if (oracle["status"] in ("controlled-invariant", "controlled-deadlock")
                        and rc == oracle["reference"] == (11 if oracle["status"] == "controlled-deadlock" else 0)):
                    captured = {
                        name: oracles.read(f"{k}.{name}.log").decode() for name in CONTROLS
                    }
                    if check_advisory(
                        case, root, exe, timeout, result, reference, model,
                        captured=captured, spock_gib=8 if opts.extended else 4,
                        deadlock_check=log if rc == 11 else None,
                    ):
                        status = oracle["status"]
                output = log
            if status != oracle["status"] or status not in CONFIRMED:
                print(case["project"], case["config"], status, output[:450])
                counts["failed"] += 1
            else:
                counts[status] += 1
    print(dict(counts))
    return int(bool(counts["failed"]))


if __name__ == "__main__":
    raise SystemExit(main())
