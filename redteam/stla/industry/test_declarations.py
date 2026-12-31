"""Controls for a child redeclaring every state variable in a direct parent."""
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from declarations import declaration_control
from test_controls import CLEAN, CONFIG, NEGATIVE, ORIGINAL, PROGRAM, VIOLATION

CHILD = """---- MODULE Child ----
EXTENDS Naturals, Parent

VARIABLES
    x

Init == x = 0
Next == UNCHANGED x
====
"""
PARENT = """---- MODULE Parent ----
VARIABLES
    x

Safe == x = 1
====
"""
NOTICE = (
    "Semantic processing of module Child\n*** Warnings: 1\n\n"
    "line 5, col 5 to line 5, col 5 of module Child\n\n"
    "Multiple declarations or definitions for symbol x.  \n"
    "This duplicates the one at line 3, col 5 to line 3, col 5 of module Parent.\n\n\n\n"
    "Linting of module Parent\n"
)
INITIAL = NEGATIVE.replace("SpockControl", "Safe")
FAIL = VIOLATION.replace("spock_control", "safe")


class Declarations(unittest.TestCase):
    def check(self, *, notice=NOTICE, source=CHILD, parent=PARENT, cfg=CONFIG, control=CLEAN,
              rerun=ORIGINAL, code=PROGRAM, notes="", ref=CLEAN, check=ORIGINAL, rc=0, live=False):
        files = {"Child.tla": source, "Parent.tla": parent, "Child.cfg": cfg}
        case = dict(project="p", module="Child.tla", config="Child.cfg",
                    files={k: sha256(v.encode()).hexdigest() for k, v in files.items()})
        model = dict(source=source, migration="", code=PROGRAM, config=cfg)

        def run(derived, staging, exe, stage, seconds, *args, **opts):
            self.assertEqual((staging / "p/Child.tla").read_text(),
                             CHILD.replace("VARIABLES\n    x\n\n", ""))
            self.assertEqual((staging / "p/Parent.tla").read_text(), PARENT)
            self.assertEqual((staging / "p/Child.cfg").read_text(), CONFIG)
            if stage == "reference":
                self.assertTrue(live)
                return rc, 1, control, None
            if stage == "migrate":
                return 0, 1, notes, code
            self.assertEqual(stage, "check")
            return rc, 1, rerun, None

        with tempfile.TemporaryDirectory() as tmp, patch("declarations.execute", side_effect=run):
            root = Path(tmp)
            (root / "p").mkdir()
            for name, value in files.items():
                (root / "p" / name).write_text(value)
            return declaration_control(case, root, "spock", 5, notice + ref, check, model, expected=rc,
                                       **({"stla": "stla"} if live else {"captured": control}))

    def test_both_declarations_and_warning_locations_must_agree(self):
        self.assertTrue(self.check())
        self.assertTrue(self.check(live=True))
        for changes in (
            dict(notice=NOTICE.replace("line 3", "line 4")),
            dict(notice=NOTICE.replace("symbol x", "symbol y")),
            dict(notice=NOTICE + "Warning: missing\n"),
            dict(parent=PARENT.replace("    x", "    y")),
            dict(source=CHILD.replace("    x", "    x,\n    y")),
            dict(source=CHILD.replace("Parent", "Other, Parent")),
            dict(cfg=CONFIG + "INVARIANT Other\n"),
            dict(code=PROGRAM + "\n"), dict(notes="diagnostics: changed"),
            dict(ref=CLEAN.replace("2 states", "3 states")),
            dict(control=CLEAN.replace("2 states", "3 states")),
            dict(control=NOTICE + CLEAN), dict(rerun=FAIL),
        ):
            self.assertFalse(self.check(**changes), changes)

    def test_initial_failures_match_the_complete_state_and_name(self):
        baseline = dict(ref=INITIAL, control=INITIAL, check=FAIL, rerun=FAIL, rc=12)
        self.assertTrue(self.check(**baseline))
        for changes in (
            dict(ref=INITIAL.replace("x = 0", "x = 1")),
            dict(control=INITIAL.replace("Safe", "Other")),
            dict(rerun=FAIL.replace('"x": 0', '"x": 1')),
            dict(check=FAIL.replace('"x": 0', '"x": false')),
        ):
            self.assertFalse(self.check(**(baseline | changes)), changes)
