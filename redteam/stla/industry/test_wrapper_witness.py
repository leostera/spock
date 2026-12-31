"""Witness controls for wrappers assigning both atoms and a literal function."""
import json
import unittest

if __package__:
    from .test_compare_industry import CONFIG, SOURCE, TRACE, failure
    from .compare import classify
else:
    from test_compare_industry import CONFIG, SOURCE, TRACE, failure
    from compare import classify

WRAPPER = """---- MODULE Toy ----
EXTENDS Parent, TLC
CONSTANTS a, b
Key == {1, 2}
Clients == {a, b}
Assignment == a :> 1 @@ b :> 1
====
"""
PARENT = r"""---- MODULE Parent ----
EXTENDS Integers, Sequences
CONSTANTS KEY
CONSTANTS ACTOR
CONSTANTS PRIMARY
KeyWriteTypeInv ==
  key_write \in [KEY -> Seq([ts : Nat, type : {"write"}, start_ts : Nat] \union
                            [ts : Nat, type : {"rollback"}])]
====
"""
CFG = """CONSTANTS
  a = a
  b = b
  ACTOR <- Clients
  KEY <- Key
  PRIMARY <- Assignment
""" + CONFIG
DECL = """type ACTOR;
const KEY: Set<Int>;
const PRIMARY: Map<ACTOR, Int>;
type KeyWrite =
    | Write { ts: Nat, start_ts: Nat }
    | Rollback { ts: Nat }

"""
CODE = DECL + SOURCE.replace("history: Seq<Int>,", """
    actors: Set<ACTOR>,
    key_write: Map<Int, Seq<KeyWrite>>,""").replace("model probe { ", """model probe {
    type ACTOR = {a, b};
    const KEY = {1, 2};
    const PRIMARY = {a -> 1, b -> 1};
    """).replace("; }", ";\n}")
PRINTED = '<<<<[ts |-> 5, type |-> "write", start_ts |-> 2], [ts |-> 3, type |-> "rollback"]>>, <<>>>>'
VALUE = [[1, [{"Write": {"ts": 5, "start_ts": 2}}, {"Rollback": {"ts": 3}}]], [2, []]]


def logs():
    ref = TRACE.replace("Invariant NoLateCAS is violated", "Deadlock reached")
    trace = json.loads(failure())["trace"]
    for frame, prior in zip(trace, ("<<>>", "<<1, 2>>", "<<1, 2, 2>>"), strict=True):
        del frame["state"]["history"]
        frame["state"].update(actors=["a", "b"], key_write=VALUE)
        ref = ref.replace("history = " + prior + "\n", "actors = {b, a}\n/\\ key_write = " + PRINTED + "\n")
    return ref, failure(trace=trace, outcome={"kind": "deadlock"})


class WrapperWitnessTests(unittest.TestCase):
    def check(self, *, code=CODE, source=WRAPPER, extension=PARENT, config=CFG, change=None, valid=False):
        ref, log = logs()
        if change:
            ref = ref.replace(*change, 1)
        row = classify(11, ref, 11, log, code=code, source=source, extension=extension, config=config)
        self.assertEqual(row["status"], "witness-match" if valid else "same-failure-class-review", row)
        self.assertFalse(row["eligible"])

    def test_exact_constant_bindings(self):
        self.check(valid=True)
        self.check(extension="")
        self.check(extension=PARENT.replace("Parent", "Other"))
        self.check(extension=PARENT.replace("Integers", "Other"))
        self.check(source=WRAPPER.replace("b :> 1", "a :> 1"))
        self.check(source=WRAPPER.replace("b :> 1", "b :> 2"))
        self.check(config=CFG.replace("b = b", "b = a"))
        self.check(config=CFG.replace("PRIMARY <-", "KEY <-"))
        self.check(config=CFG.replace("Clients", "Assignment"))
        self.check(config=CFG + "SYMMETRY Symmetry\n")
        self.check(code=CODE.replace("{a, b}", "{a, x}"))
        self.check(code=CODE.replace("b -> 1", "b -> 2"))
        self.check(code=CODE.replace("{1, 2}", "{2}"))

    def test_discriminant_payload_and_every_state_must_match(self):
        self.check(extension=PARENT.replace('"write"', '"WRITE"'))
        self.check(extension=PARENT.replace('type : {"rollback"}', 'type : {"write"}'))
        self.check(extension=PARENT.replace("ts : Nat", "ts : Int"))
        self.check(code=CODE.replace("Rollback", "Skip"))
        self.check(code=CODE.replace("start_ts: Nat", "start_ts: Int"))
        self.check(change=('"write"', '"rollback"'))
        self.check(change=("type |->", "kind |->"))
        self.check(change=("start_ts |-> 2", "start_ts |-> 3"))
        self.check(change=("actors = {b, a}", "actors = {b, c}"))

    def test_signed_payload_storage_requires_checked_nat_bounds(self):
        config = CFG.replace("TypeOK", "TypeInvariant")
        parent = PARENT.replace("====", r"TypeInvariant == /\ KeyWriteTypeInv" + "\n====")
        code = CODE.replace(": Nat", ": Int").replace("State::no_late_cas", "State::type_invariant")
        code = code.replace("impl State {", """impl State {
    fn type_invariant(self) -> Bool {
        self.key_write_type_inv()
    }
    fn key_write_type_inv(self) -> Bool {
        ( self.key_write.keys() == KEY && all _k in KEY {
            ( all _e in self.key_write[_k].elements() { ( match _e {
                Write { ts, start_ts } => (ts >= 0) && (start_ts >= 0),
                Rollback { ts } => (ts >= 0)
            } ) } )
        } )
    }""")
        labels = ('  - variant labels: [["KeyWrite","Write",["type","write",["ts","start_ts"]]],'
                  '["KeyWrite","Rollback",["type","rollback",["ts"]]]]\n')
        ref, log = logs()

        def ok(src=code, cfg=config, extension=parent, meta=labels, printed=ref, check=log):
            row = classify(11, printed, 11, check, source=WRAPPER, code=src, config=cfg,
                           extension=extension, migration=meta)
            return row["status"] == "witness-match"

        self.assertTrue(ok())
        self.assertFalse(ok(cfg=CFG))
        self.assertFalse(ok(extension=PARENT))
        self.assertFalse(ok(meta=labels.replace("start_ts", "different")))
        for old, new in [
            ("State::type_invariant", "State::no_late_cas"),
            ("self.key_write_type_inv()", "true"),
            ("start_ts >= 0", "start_ts >= -1"),
            ("all _e", "any _e"),
            ("_k in KEY", "_k in {}"),
            ("ts: Int", "ts: Nat"),
        ]:
            self.assertFalse(ok(code.replace(old, new, 1)), old)
        # Both logs agree on the negative value. It is still outside Nat.
        self.assertFalse(ok(printed=ref.replace("ts |-> 5", "ts |-> -5"),
                            check=log.replace('"ts": 5', '"ts": -5')))

    def test_copied_tag_keeps_literal_and_exact_domain(self):
        decl = """type KeyWriteVal =
    | VKeyWrite { val: KeyWrite }
    | VKeyWriteRec2 { val: KeyWriteRec2 }

struct KeyWrite { ts: Nat, kind: String, start_ts: Nat, deleted: Bool }
struct KeyWriteRec2 { ts: Nat, kind: String, deleted: Bool }

"""
        code = CODE.replace(DECL[DECL.index("type KeyWrite"):], decl).replace("Seq<KeyWrite>", "Seq<KeyWriteVal>")
        parent = PARENT.replace("] ", ", deleted: BOOLEAN] ").replace("])", ", deleted: BOOLEAN])")
        ref, log = logs()
        # Both records have the same label. The second record intentionally
        # lacks start_ts, as after copying a tag during a logical deletion.
        copied = PRINTED.replace('"rollback"', '"write"').replace("]", ", deleted |-> TRUE]")
        ref = ref.replace(PRINTED, copied)
        trace = json.loads(log)["trace"]
        for frame in trace:
            frame["state"]["key_write"] = [[1, [
                {"VKeyWrite": {"val": {"ts": 5, "kind": "write", "start_ts": 2, "deleted": True}}},
                {"VKeyWriteRec2": {"val": {"ts": 3, "kind": "write", "deleted": True}}},
            ]], [2, []]]

        labels = ('  - variant labels: [["KeyWriteVal","VKeyWrite",null],'
                  '["KeyWriteVal","VKeyWriteRec2",null]]\n')

        def status(reference=ref, program=code, extension=parent, migration=labels):
            report = failure(trace=trace, outcome={"kind": "deadlock"})
            return classify(11, reference, 11, report, code=program, source=WRAPPER,
                            extension=extension, config=CFG, migration=migration)["status"]

        self.assertEqual(status(), "witness-match")
        review = "same-failure-class-review"
        self.assertEqual(status(ref.replace("type |->", "kind |->", 1)), review)
        self.assertEqual(status(ref.replace("deleted |-> TRUE", "deleted |-> FALSE", 1)), review)
        self.assertEqual(status(migration=""), review)
        self.assertEqual(status(migration=labels.replace("null", '"write"', 1)), review)
        self.assertEqual(status(program=code.replace("VKeyWriteRec2", "VRollback")), review)
        self.assertEqual(status(program=code.replace("deleted: Bool", "deleted: Int")), review)
        self.assertEqual(status(extension=parent.replace("start_ts : Nat, ", "")), review)
        data = trace[1]["state"]["key_write"][0][1][1]["VKeyWriteRec2"]["val"]
        data["kind"] = "rollback"
        self.assertEqual(status(), review)
        data.update(kind="write", start_ts=0)
        self.assertEqual(status(), review)
