"""An operator override cannot disappear from a symmetry control unverified."""
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from controls import symmetry_control
from test_compare_industry import SOURCE, TRACE, failure

PARENT = r"""---- MODULE Parent ----
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS Servers
Changes(S) ==
    S
Next == \E s \in Changes(Servers) : TRUE
====
"""
CHILD = r"""---- MODULE Child ----
EXTENDS Parent, TLC
Sym == Permutations(Servers)
Empty(S) == {}
Step == \E s \in Changes(Servers) : TRUE
====
"""
CONFIG = """SPECIFICATION Spec
CONSTANTS
  Servers = {s1, s2}
  Changes <- Empty
SYMMETRY Sym
INVARIANT NoLateCAS
"""
REDUCED = TRACE.replace("5 distinct", "4 distinct")


class EmptyOperatorControl(unittest.TestCase):
    def check(self, *, parent=PARENT, source=CHILD, config=CONFIG, original=REDUCED,
              control=TRACE, code=SOURCE, notes="", live=False):
        files = {"Parent.tla": parent, "Child.tla": source, "Child.cfg": config}
        case = dict(project="p", module="Child.tla", config="Child.cfg",
                    files={k: sha256(v.encode()).hexdigest() for k, v in files.items()})
        model = dict(code=SOURCE, migration="", config=config, source=source)
        stages = []

        def execute(derived, staging, tool, stage, seconds, **kwargs):
            folder = staging / "p"
            inline = not stages
            stages.append(stage)
            for name, original_text in files.items():
                expected = original_text.replace("SYMMETRY Sym", "")
                if inline:
                    expected = expected.replace("  Changes <- Empty", "").replace("Changes(Servers)", "{}")
                self.assertEqual((folder / name).read_text(), expected)
                self.assertEqual(derived["files"][name], sha256(expected.encode()).hexdigest())
            if inline:
                return 0, 0, notes, code
            if stage == "migrate":
                return 0, 0, "", SOURCE
            self.assertTrue(live)
            return 12, 0, control, None

        with tempfile.TemporaryDirectory() as tmp, patch("controls.execute", side_effect=execute):
            root = Path(tmp)
            (root / "p").mkdir()
            for name, data in files.items():
                (root / "p" / name).write_text(data)
            ok = symmetry_control(case, root, "spock", 1, original, failure(), model, expected=12,
                                  **({"stla": "stla"} if live else {"captured": control}))
            if ok:
                self.assertEqual(stages, ["migrate", "migrate"] + (["reference"] if live else []))
                self.assertEqual((root / "p/Parent.tla").read_text(), PARENT)
            return ok

    def test_both_migrations_and_the_two_complete_witnesses(self):
        self.assertTrue(self.check())
        self.assertTrue(self.check(live=True))
        self.assertFalse(self.check(code=SOURCE + "\n"))
        self.assertFalse(self.check(notes="diagnostics: changed"))
        self.assertFalse(self.check(original=REDUCED.replace("delta = 0", "delta = 1")))
        self.assertFalse(self.check(control=TRACE.replace("delta = 0", "delta = 1")))
        self.assertFalse(self.check(control=REDUCED))
        self.assertFalse(self.check(control=TRACE.replace("NoLateCAS", "Other")))

    def test_partial_or_unproven_overrides_are_rejected(self):
        for changes in (
            dict(source=CHILD.replace("== {}", "== {1}")),
            dict(source=CHILD.replace("== {}", "== {}\n    \\cup Servers")),
            dict(source=CHILD.replace("Parent, TLC", "Other, TLC")),
            dict(source=CHILD.replace("Changes(Servers)", "Changes(F(Servers))")),
            dict(source=CHILD.replace("Step ==", "Leak == Changes(Servers)\nStep ==")),
            dict(parent=PARENT.replace("Changes(S)", "Changes(S, T)")),
            dict(parent=PARENT.replace("Changes(S)", "Other(S)")),
            dict(parent=PARENT.replace("Changes(Servers)", "Changes(Unknown)")),
            dict(config=CONFIG.replace("Changes <- Empty", "Changes <- Other")),
            dict(config=CONFIG + "Another <- Empty\n"),
            dict(config=CONFIG + "SYMMETRY Other\n"),
            dict(config=CONFIG + "VIEW V\n"),
        ):
            self.assertFalse(self.check(**changes), changes)
