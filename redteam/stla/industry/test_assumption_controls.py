"""Zero states do not excuse a missing, reordered or ignored assumption."""
import json
import unittest

from assumption_controls import controls, mutations, verify
from compare import SUCCESS


class TestAssumptionControls(unittest.TestCase):
    def test_top_level_only_and_preserve_alignment(self):
        source = ("---- MODULE Example ----\nTHEOREM F == ASSUME NEW i PROVE i = i\n"
                  "ASSUME /\\ TRUE\n       /\\ TRUE\nASSUMPTION 2 = 2\n====\n")
        first, second = mutations(source, 2)
        self.assertEqual(first[0], 3)
        self.assertEqual(second[0], 5)
        self.assertIn("ASSUME ~(\n       /\\ TRUE\n       /\\ TRUE\n)", first[1])
        self.assertIn("ASSUMPTION ~(\n           2 = 2\n)", second[1])
        self.assertIn("ASSUMPTION 2 = 2", first[1])
        with self.assertRaises(ValueError):
            list(mutations(source, 1))
        with self.assertRaises(ValueError):
            list(mutations("====", 0))

    def test_aliases_are_checked_individually_with_two_configurations(self):
        source = "---- MODULE test65a ----\nCONSTANT c\nbar == c\nfoo == bar\n====\n"
        config = 'CONSTANT c = "a"\n'
        original, *rest = controls("test65a", source, config)
        self.assertEqual(original, (0, 0, 0, source, config))
        self.assertEqual(len(rest), 6)
        for offset, value in [(0, '"a"'), (3, '"b"')]:
            positive, first, second = rest[offset:offset + 3]
            self.assertEqual(positive[:3], (2, 0, 0))
            self.assertEqual(positive[4], f"CONSTANT c = {value}\n")
            self.assertIn(f"ASSUME bar = {value}\nASSUME foo = {value}", positive[3])
            self.assertEqual(first[:3], (2, 1, 5))
            self.assertEqual(second[:3], (2, 2, 6))
            self.assertEqual(first[4], positive[4])
            self.assertEqual(second[4], positive[4])
        with self.assertRaises(ValueError):
            list(controls("test65a", source, config.replace('"a"', '"b"')))

    def test_control_requires_the_exact_failed_assumption(self):
        code = "    assumptions = [assumption_1, assumption_2];"
        text = ("Error: Assumption line 5, col 8 to line 7, col 1 of module Example is false.\n"
                "Finished in 00s at (2026-12-30 00:00:00)\n")
        report = dict(outcome={"kind": "assumption", "name": "assumption_2"},
                      generated=0, distinct=0, depth=0, trace=[], unchecked=[], passed=False)

        def check(log=text, result=report, model=code):
            verify("Example", 2, 2, 5, (10, log), "", model, (10, json.dumps(result)))

        check()
        for wrong in [text.replace("line 5", "line 3"), text.replace("Example", "Other"),
                      text + "Error: another failure\n", text + SUCCESS]:
            with self.assertRaises(ValueError):
                check(log=wrong)
        for bad in [dict(outcome={"kind": "assumption", "name": "assumption_1"}),
                    dict(unchecked=["Inv"]), dict(passed=True), dict(trace=[{}])]:
            with self.assertRaises(ValueError):
                check(result=report | bad)
        with self.assertRaises(ValueError):
            check(model=code.replace("assumption_1, ", ""))
