"""A reduced actor deadlock needs matching counts and typed traces on both graphs."""
import json
import unittest
from unittest.mock import patch

from controls import symmetry_control
from test_wrapper_witness import CFG, CODE, PARENT, WRAPPER, logs


FULL_REF, FULL_LOG = logs()
REDUCED_REF = FULL_REF.replace("5 distinct", "4 distinct")
REDUCED_LOG = json.dumps(dict(json.loads(FULL_LOG), distinct=4))
MODEL = dict(
    code=CODE.removesuffix("}\n") + "    symmetry = [ACTOR];\n}\n",
    config=CFG.replace("SPECIFICATION", "SYMMETRY\n  Symmetry\nSPECIFICATION"),
    source=WRAPPER.replace("====", "Symmetry == Permutations(Clients)\n===="),
    migration="",
    extension=PARENT,
)


class FiniteSymmetryControl(unittest.TestCase):
    def check(self, *, model=MODEL, code=CODE, migration="", reference=REDUCED_REF,
              check=REDUCED_LOG, control=FULL_REF, full=FULL_LOG, exit_code=11,
              expected=11, live=False):
        replies = [(0, 0, migration, code)]
        if live:
            replies.append((11, 0, control, None))
        replies.append((exit_code, 0, full, None))
        with patch("controls._stage"), patch("controls.execute", side_effect=replies) as run:
            result = symmetry_control(None, None, "spock", 5, reference, check, model,
                                      expected=expected, spock_gib=6,
                                      **({"stla": "stla"} if live else {"captured": control}))
        if result:
            args, kwargs = run.call_args
            self.assertEqual(args[3], "check")
            self.assertTrue(kwargs["no_gpu"])
            self.assertEqual(kwargs["spock_gib"], 6)
            self.assertEqual(kwargs["sandbox"], live)
        return result

    def test_both_searches_match_independently(self):
        self.assertTrue(self.check(live=True))
        self.assertTrue(self.check())
        self.assertFalse(self.check(expected=12))
        self.assertFalse(self.check(exit_code=124))
        self.assertFalse(self.check(reference=FULL_REF))
        self.assertFalse(self.check(control=REDUCED_REF))
        self.assertFalse(self.check(check=FULL_LOG))
        self.assertFalse(self.check(full=REDUCED_LOG))
        self.assertFalse(self.check(control=FULL_REF.replace("7 states", "8 states")))
        self.assertFalse(self.check(reference=REDUCED_REF.replace("is 3.", "is 4.")))

    def test_all_four_typed_traces_are_required(self):
        self.assertFalse(self.check(reference=REDUCED_REF.replace("delta = 0", "delta = 1")))
        self.assertFalse(self.check(control=FULL_REF.replace("delta = 0", "delta = 1")))
        self.assertFalse(self.check(check=REDUCED_LOG.replace('"delta": 0', '"delta": 1')))
        self.assertFalse(self.check(full=FULL_LOG.replace('"delta": 0', '"delta": 1')))
        self.assertFalse(self.check(control="Warning: view\n" + FULL_REF))
        self.assertFalse(self.check(full=json.dumps(dict(json.loads(FULL_LOG), unchecked=["P"]))))

    def test_exact_domain_directive_and_uniform_binding(self):
        for field, old, new in (
            ("source", "Permutations(Clients)", "Permutations(Key)"),
            ("source", "Permutations(Clients)", "Other(Clients)"),
            ("config", "  Symmetry", "  Different"),
            ("config", "  Symmetry", "  Symmetry\nSYMMETRY Symmetry"),
            ("config", "b = b", "b = a"),
            ("code", "[ACTOR]", "[KEY]"),
            ("code", "    symmetry = [ACTOR];\n", ""),
        ):
            changed = MODEL[field].replace(old, new)
            self.assertFalse(self.check(model=MODEL | {field: changed}), (field, new))
        nonuniform = dict(MODEL, source=MODEL["source"].replace("b :> 1", "b :> 2"),
                          code=MODEL["code"].replace("b -> 1", "b -> 2"))
        self.assertFalse(self.check(model=nonuniform, code=CODE.replace("b -> 1", "b -> 2")))
        self.assertFalse(self.check(model=MODEL | {"extension": ""}))
        self.assertFalse(self.check(code=CODE + "\n"))
        self.assertFalse(self.check(migration="diagnostics: something changed"))
