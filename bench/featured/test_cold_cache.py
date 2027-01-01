"""Offline tests for the cold-cache snapshot builder, using no installed checkers."""
import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import cold_cache


class ColdCacheTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.meta = dict(host="studio", os="Linux", workers="64", spock_sha256_16="0123456789abcdef")
        self.first = dict(self.meta, mode="first-launch-no-worker", case="two_phase_9")
        self.trials = [dict(trial=i, kind="first_launch_no_worker", wall_s=s, rc=0,
                            load_before=1.0, load_after=2.0)
                       for i, s in enumerate([0.001, 0.434002, 0.342176, 0.351222])]
        self.rows = [dict(case=name, generated=case["generated"], distinct=case["distinct"],
                          ok=True, rc=0, wall_s=s, load_before=0, load_after=4)
                     for name, case in cold_cache.CASES.items() for s in (0.01, 0.3, 0.2, 0.4)]

    def build(self, *extra):
        out = self.base / "snapshot.json"
        args = ["cold_cache.py", "--out", str(out), "--spock-version", "test"]
        for key, meta, rows in [
            ("cold", dict(self.meta, mode="cold-cache-fresh-dir-per-launch"), self.rows),
            ("warm", dict(self.meta, mode="warm-compiler-cache"), self.rows),
            ("first-launch", self.first, self.trials),
        ]:
            path = self.base / (key + ".jsonl")
            path.write_text("".join(json.dumps(r) + "\n" for r in [{"meta": meta}, *rows]))
            args.extend(["--" + key, "linux=" + str(path)])
        with patch.object(sys, "argv", [*args, *extra]), contextlib.redirect_stdout(io.StringIO()):
            cold_cache.main()
        return json.loads(out.read_text())["platforms"]["linux"]

    def test_minimum_of_last_three_not_median_or_global_minimum(self):
        self.trials.append(dict(kind="second_launch_worker_up", wall_s=0.0001))
        result = self.build()
        self.assertEqual(result["first_launch_samples_s"], [0.434002, 0.342176, 0.351222])
        self.assertEqual(result["first_launch_s"], 0.342176)
        self.assertEqual(set(result["warm_s"].values()), {0.2})
        self.assertEqual(result, self.build())

    def test_unguarded_load_or_invalid_times(self):
        for sample in (self.trials[-1], self.rows[-1]):
            for key in ("load_before", "load_after", "wall_s"):
                with patch.dict(sample), self.assertRaisesRegex(SystemExit, key):
                    del sample[key]
                    self.build()
                for bad in (None, -1, True, "1", float("nan"), float("inf"), 0 if key == "wall_s" else 4.01):
                    with self.subTest(key=key, bad=bad), patch.dict(sample, {key: bad}):
                        with self.assertRaisesRegex(SystemExit, key):
                            self.build()

    def test_metadata_and_binary_must_match(self):
        for meta in (self.first, self.meta):
            with patch.dict(meta), self.assertRaisesRegex(SystemExit, "spock_sha256_16"):
                del meta["spock_sha256_16"]
                self.build()
            for digest in (None, "123", "z" * 16, "1" * 17):
                with patch.dict(meta, spock_sha256_16=digest), self.assertRaisesRegex(SystemExit, "spock_sha256_16"):
                    self.build()
        for key, value in (("spock_sha256_16", "a" * 16), ("workers", "8"), ("host", "other"),
                           ("os", "Darwin"), ("case", "tcommit_14"), ("mode", "warm-compiler-cache")):
            with patch.dict(self.first, {key: value}), self.assertRaises(SystemExit):
                self.build()

    def test_failed_mismatched_or_insufficient_runs(self):
        for row, key in ((self.rows[0], "distinct"), (self.rows[0], "generated"),
                         (self.trials[0], "rc"), (self.trials[0], "trial")):
            with patch.dict(row, {key: 1}), self.assertRaises(SystemExit):
                self.build()
        for flag, value in (("--gate", "nan"), ("--samples", "0"), ("--samples", "5")):
            with self.assertRaises(SystemExit):
                self.build(flag, value)
        self.trials = self.trials[:2]
        with self.assertRaisesRegex(SystemExit, "need 3"):
            self.build()
