"""An alternate lasso must preserve the temporal obligation and graph."""
import json
import unittest

from compare import REPLAYED, classify
from replay import LASSO_MODULE, LassoPath, _lasso_wrapper, confirmed, projection, replay_status
from test_compare_industry import failure
from test_temporal_witness import CODE, CONFIG, EDGE, LOOP, PROP

MODEL = dict(config=CONFIG, code=CODE)
MARKER = f"Semantic processing of module {LASSO_MODULE}\n"
OUTCOME = dict(kind="property", name="State::no_late_cas")


class LassoReplay(unittest.TestCase):
    def test_exact_closing_step_counts_and_entire_typed_trace(self):
        other = LOOP.replace("delta = 0", "delta = 1")
        check = failure(outcome=OUTCOME, back_to=1, back_step=EDGE)
        first = classify(13, other, 13, check, **MODEL)
        self.assertEqual(replay_status(first), "replayed-lasso")
        self.assertEqual(REPLAYED[replay_status(first)], 13)
        self.assertFalse(first["eligible"])
        self.assertTrue(confirmed(first, 13, MARKER + LOOP, 13, check, **MODEL))
        for bad in (
            LOOP, MARKER + other, MARKER + MARKER + LOOP,
            MARKER + LOOP.replace("Back to state 2", "Back to state 1"),
            MARKER + LOOP.replace("<Tick ", "<Other "),
            MARKER + LOOP.replace("7 states", "8 states"),
            MARKER + LOOP.replace("5 distinct", "4 distinct"),
            MARKER + LOOP.replace("0 states left", "1 states left"),
            MARKER + LOOP.replace("NoLateCAS", "Other"),
            MARKER + PROP, "Warning: unexpected\n" + MARKER + LOOP,
        ):
            self.assertFalse(confirmed(first, 13, bad, 13, check, **MODEL), bad)
        for reason in ("length", "closure", "state-schema", "diagnostics", "configuration"):
            self.assertIsNone(replay_status(first | dict(witness_review=reason)))
        for change in (dict(ref_queue=1), dict(ref_depth=5), dict(ref_generated=8)):
            self.assertFalse(confirmed(first | change, 13, MARKER + LOOP, 13, check, **MODEL))
        deferred = json.dumps(json.loads(check) | {"unchecked": ["Other"]})
        self.assertFalse(confirmed(first, 13, MARKER + LOOP, 13, deferred, **MODEL))
        self.assertFalse(confirmed(first, 12, MARKER + LOOP, 13, check, **MODEL))

    def test_stutter_replay_conjoins_visits_to_the_complete_original_specification(self):
        other = PROP.replace("delta = 0", "delta = 1")
        check = failure(outcome=OUTCOME, back_to=2)
        first = classify(13, other, 13, check, **MODEL)
        path = projection(first, check, other, **MODEL)
        self.assertIsInstance(path, LassoPath)
        self.assertEqual(path.loop, 2)
        body, config = _lasso_wrapper(CONFIG, path)
        self.assertEqual(body, "SpockWitnessSpec == Spec /\\ <>(" + path.states[1]
                         + " /\\ []<>" + path.states[2] + ")\n")
        self.assertEqual(config, CONFIG.replace(" Spec", " SpockWitnessSpec"))
        self.assertTrue(confirmed(first, 13, MARKER + PROP, 13, check, **MODEL))
        for extra in ("SPECIFICATION Other", "NEXT Step", "VIEW A", "CONSTRAINT C",
                      "SYMMETRY Sym", "CONSTANT Bound <- Bound2", "ALIAS Name"):
            self.assertIsNone(_lasso_wrapper(CONFIG + extra + "\n", path))
        self.assertIsNone(projection(first, check, other, **MODEL, source="SpockWitnessSpec == FALSE"))
        report = json.loads(check)
        report["trace"] *= 5
        self.assertIsNone(projection(first, json.dumps(report), other, **MODEL))

    def test_anonymous_atoms_are_named_only_after_type_validation(self):
        code = """type Actors;
struct State { ids: Map<Actors, Set<Actors>>, }
model probe {
    type Actors = {c1, c2};
}
"""
        config = CONFIG + "CONSTANT Actors = {c1, c2}\n"
        report = json.loads(failure(outcome=OUTCOME, back_to=2))
        for frame in report["trace"]:
            frame["state"] = {"ids": [["c1", ["c2"]]]}
        result = dict(status="same-failure-class-review", kind="property",
                      target_match=True, witness_review="state-value")
        path = projection(result, json.dumps(report), PROP, code=code, config=config)
        body, cfg = _lasso_wrapper(config, path)
        self.assertIn("ids[SpockWitnessValue0] = {SpockWitnessValue1}", body)
        self.assertIn("SpockWitnessValue0 = c1", cfg)
        self.assertIn("SpockWitnessValue1 = c2", cfg)
        self.assertNotIn("ids[c1]", body)
        for atom in ("absent", "c1\n====", False):
            report["trace"][1]["state"]["ids"][0][0] = atom
            self.assertIsNone(projection(result, json.dumps(report), PROP, code=code, config=config))
