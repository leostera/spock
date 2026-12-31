import json
import tempfile
from pathlib import Path
import unittest
from unittest.mock import patch

from zipfile import ZipFile

from compare import CONFIRMED, REPLAYED, UNREDUCED
from controls import CONTROLS
from corpus import BASE, cases, read_manifest, verify
from run import summarize
from runner import execute, key, populate, relative


class IndustryInputs(unittest.TestCase):
    def test_pinned_corpus(self):
        verify()
        manifest = read_manifest()
        rows = list(cases(manifest))
        self.assertEqual(len(manifest), 60)
        self.assertEqual(len(rows), 1714)
        self.assertEqual(len({key(c) for c in rows}), len(rows))
        self.assertEqual({c["project"] for c in rows}, manifest.keys())
        self.assertEqual(sum(manifest[c["project"]]["vendored"] for c in rows), 1230)

    def test_reference_selection_and_offline_oracles(self):
        manifest = read_manifest()
        index = {key(c): c for c in cases(manifest)}
        selected = (BASE / "reference-keys.txt").read_text().splitlines()
        self.assertEqual(len(selected), 1295)
        self.assertEqual(len(set(selected)), len(selected))
        self.assertLessEqual(set(selected), index.keys())
        regressions = json.loads((BASE / "regressions.json").read_text())["cases"]
        self.assertLessEqual(regressions.keys(), set(selected))
        self.assertTrue(any(row.get("extended") for row in regressions.values()))
        with ZipFile(BASE / "oracles.zip") as archive:
            expected = [k + ".log" for k in regressions]
            expected += [k + ".unreduced.log" for k, r in regressions.items()
                         if r["status"] in UNREDUCED.values()]
            expected += [k + ".pluscal.log" for k, r in regressions.items()
                         if r["status"] == "controlled-pluscal"]
            expected += [k + ".declarations.log" for k, r in regressions.items()
                         if r["status"] == "controlled-declarations"]
            expected += [k + ".replay.log" for k, r in regressions.items()
                         if r["status"] in REPLAYED]
            expected += [f"{k}.{control}.log" for k, r in regressions.items()
                         if r["status"] in ("controlled-invariant", "controlled-deadlock")
                         for control in CONTROLS]
            self.assertEqual(sorted(archive.namelist()), sorted(expected))
            self.assertIsNone(archive.testzip())
        for ident, row in regressions.items():
            case = index[ident]
            self.assertTrue(manifest[case["project"]]["vendored"])
            self.assertIn(row["status"], CONFIRMED)
            for field in ("project", "config", "module"):
                self.assertEqual(row[field], case[field])

    def test_unsafe_paths(self):
        for name in ("", ".", "../x", "/y", "a/../c", "a//b", "a\\b", "a/-arg"):
            with self.assertRaises(ValueError):
                relative(name)

    def test_rejects_modified_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "p").mkdir()
            (root / "p/File.tla").write_text("modified")
            case = dict(project="p", module="File.tla", config="File.cfg",
                        files={"File.tla": "wrong", "File.cfg": "wrong"})
            with self.assertRaisesRegex(ValueError, "mismatch"):
                populate(case, root, root)

    def test_both_checkers_get_the_same_budget(self):
        model = dict(module="M.tla", config="M.cfg")
        with patch("runner.populate"), patch("runner.invoke", return_value=(0, 5, "")) as call:
            for action, flag in (("reference", "-workers"), ("check", "--workers")):
                execute(model, Path("."), Path("/tool"), action, 30, "", workers=8)
                args = call.call_args.args[1]
                self.assertEqual(args[args.index(flag) + 1], "8")
            with self.assertRaises(ValueError):
                execute(model, Path("."), Path("/tool"), "check", 30, "", workers=0)

    def test_address_space_limit_is_explicit_and_positive(self):
        with patch("runner.populate"), patch("runner.invoke", return_value=(0, 5, "")) as call:
            for limit in (4, 8):
                execute({}, Path("."), Path("/tool"), "check", 30, "", spock_gib=limit)
                self.assertEqual(call.call_args.kwargs["spock_gib"], limit)
        for bad in (0, -1, True):
            with self.assertRaises(ValueError):
                execute({}, Path("."), Path("/tool"), "check", 30, "", spock_gib=bad)

    def test_performance_gate(self):
        good = dict(eligible=True, distinct=5, generated=8, depth=2,
                    reference_ns=15, check_ns=4, migrate_ns=3, end_to_end_ns=7)
        rows = [dict(good, check_ns=99), good, good, dict(good, check_ns=5)]
        self.assertEqual(summarize(rows)["check_ns"], dict(median=4, low=4, high=5))
        self.assertFalse(summarize(rows[1:]))
        self.assertFalse(summarize([dict(good, eligible=False), *rows[1:]]))
        self.assertFalse(summarize([*rows, dict(good, distinct=7)]))


if __name__ == "__main__":
    unittest.main()
