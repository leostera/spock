"""Tagged messages with optional record or model-value payloads."""
import unittest

from compare import classify
from test_compare_industry import report

PARENT = """---- MODULE Parent ----
EXTENDS Naturals, FiniteSets, Sequences

CONSTANTS Servers, Values, Nil
Item(i, payload) == [type |-> "item", dst |-> i, payload |-> payload]
Reply(i, m) == [type |-> "reply", dst |-> m.src, lastIndex |-> Len(log[i])]
====
"""
CHILD = """---- MODULE Child ----
EXTENDS Parent, TLC
Change(n, flag) == [number |-> n, active |-> flag]
====
"""
CONFIG = """CONSTANTS
  Servers = {s1, s2}
  Values = {v1}
  Nil = Nil
SPECIFICATION Spec
INVARIANT Safe
"""
CODE = """type Servers;
type Values;

type Msg =
    | Item { dst: Servers, payload: Option<FieldVal> }
    | Reply {
        dst: Option<Servers>,
        last_index: Int
    }

type FieldVal =
    | VRec1 { val: Rec1 }
    | VValues { val: Values }

struct Rec1 { number: Int, active: Bool, }
struct State { msgs: Set<Msg>, }

model probe {
    type Servers = {s1, s2};
    type Values = {v1};
    invariants = [State::safe];
}
"""
MIGRATION = (
    '  - variant labels: [["FieldVal","VRec1",null],["FieldVal","VValues",null],'
    '["Msg","Item",["type","item",["dst","payload"]]],'
    '["Msg","Reply",["type","reply",["dst","lastIndex"]]]]\n'
    '  - sentinel collapse: lowered None sentinel to Option<T>\n  - sentinel name: Nil\n'
)
REFERENCE = """Computing initial states...
Error: Invariant Safe is violated by the initial state:
msgs = { [type |-> "reply", dst |-> Nil, lastIndex |-> 2],
  [type |-> "item", dst |-> s1, payload |-> Nil],
  [type |-> "item", dst |-> s1, payload |-> v1],
  [type |-> "item", dst |-> s2, payload |-> [number |-> 3, active |-> TRUE]] }

Finished in 00s at (2026-12-28 10:00:00)
"""
MESSAGES = [
    {"Item": {"dst": "s2", "payload": {"Some": {"VRec1": {"val": {"number": 3, "active": True}}}}}},
    {"Item": {"dst": "s1", "payload": {"Some": {"VValues": {"val": "v1"}}}}},
    {"Item": {"dst": "s1", "payload": "None"}},
    {"Reply": {"dst": "None", "last_index": 2}},
]
LOG = report(
    outcome={"kind": "invariant", "name": "State::safe"}, expected="ok", passed=False,
    expectation_matched=False, generated=1, distinct=1, depth=1,
    trace=[dict(action=None, args=[], state={"msgs": MESSAGES})],
)


class LiteralMessages(unittest.TestCase):
    def matches(self, ref=REFERENCE, log=LOG, **changes):
        model = dict(code=CODE, migration=MIGRATION, config=CONFIG, source=CHILD, extension=PARENT)
        row = classify(12, ref, 12, log, **(model | changes))
        self.assertFalse(row["eligible"])
        return row["status"] == "witness-match"

    def test_payloads_and_discriminants(self):
        self.assertTrue(self.matches())
        for old, new in (
            ("lastIndex", "last_index"), ("lastIndex", "other"),
            ('"item"', '"unknown"'), ("active |-> TRUE", "active |-> 1"),
            ("dst |-> Nil", "dst |-> s1"), ("payload |-> Nil", 'payload |-> "Nil"'),
        ):
            self.assertFalse(self.matches(ref=REFERENCE.replace(old, new)), new)
        for old, new in (
            ("VRec1", "VValues"), ("VValues", "VUnknown"), ("v1", "v2"),
            ('"None"', 'null'), ('"active": true', '"active": 1'),
        ):
            self.assertFalse(self.matches(log=LOG.replace(old, new)), new)

    def test_constructor_metadata_cannot_substitute_for_the_pinned_source(self):
        for changes in (
            dict(source=CHILD.replace("active", "enabled")), dict(extension=""),
            dict(extension=PARENT.replace('type |-> "item"', 'type |-> "wrong"')),
            dict(extension=PARENT.replace("dst |-> m.src", "other |-> m.src")),
            dict(extension=PARENT.replace("lastIndex", "last_index")),
            dict(code=CODE.replace("last_index: Int", "last_index: Bool")),
            dict(code=CODE.replace("payload: Option<FieldVal>", "payload: FieldVal")),
            dict(migration=MIGRATION.replace("lastIndex", "last_index")),
            dict(migration=MIGRATION.replace("VRec1", "VRec2")),
            dict(migration=MIGRATION + MIGRATION),
            dict(config=CONFIG.replace("{v1}", "{v1, Nil}"), code=CODE.replace("{v1}", "{v1, Nil}")),
        ):
            self.assertFalse(self.matches(**changes), changes)
