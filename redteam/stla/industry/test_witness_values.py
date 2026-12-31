"""Concrete trace equality across the representations emitted by both tools."""
import json
import unittest

if __package__:
    from .test_compare_industry import CONFIG, SOURCE, TRACE, failure
    from .compare import classify
else:
    from test_compare_industry import CONFIG, SOURCE, TRACE, failure
    from compare import classify


class StructuredWitnessTests(unittest.TestCase):
    def check(self, ty, value, printed, *, declarations="", expected=True):
        trace = json.loads(failure())["trace"]
        for frame in trace:
            frame["state"]["history"] = value
        ref = TRACE
        for prior in ("<<>>", "<<1, 2>>", "<<1, 2, 2>>"):
            ref = ref.replace("history = " + prior + "\n", "history = " + printed + "\n")
        code = declarations + SOURCE.replace("history: Seq<Int>", f"history: {ty}")
        row = classify(12, ref, 12, failure(trace=trace), code=code, config=CONFIG)
        self.assertFalse(row["eligible"])
        self.assertEqual(row["status"], "witness-match" if expected else "same-failure-class-review", row)

    def test_mixed_frame_field_separates_labels_from_positions(self):
        decl = "type FieldVal =\n    | VInt { val: Int }\n    | VStr { val: String }\n\n"
        values = [{"VInt": {"val": 1}}, {"VStr": {"val": "1"}}]
        self.check("Seq<FieldVal>", values, '<<1, "1">>', declarations=decl)
        self.check("Seq<FieldVal>", values, '<<"1", 1>>', declarations=decl, expected=False)
        self.check("Seq<FieldVal>", values, '<<1, "1">>',
                   declarations=decl.replace("VStr", "VInt"), expected=False)

    def test_heterogeneous_tuple_keys_and_recursive_map_values(self):
        decl = """type ProductVal =
    | VInt { val: Int }
    | VStr { val: String }

type ConditionalVal =
    | VRec1 { val: Rec1 }
    | VInt { val: Int }

struct Rec1 { crc: ConditionalVal, key: ProductVal, }
"""
        ty = "Map<(String, ProductVal), ConditionalVal>"
        number = {"VInt": {"val": 7}}
        text = {"VStr": {"val": "7"}}
        item = {"VRec1": {"val": {"crc": number, "key": text}}}
        value = [[["k", number], item], [["k", text], number]]
        printed = '(<<"k","7">> :> 7 @@ <<"k",7>> :> [key |-> "7", crc |-> 7])'
        self.check(ty, value, printed, declarations=decl)
        for bad in (printed.replace('"7"', "7", 1), printed.replace("crc |-> 7", "crc |-> 8"),
                    printed.replace("key", "slot"), printed.replace('key |-> "7"', "key |-> 7")):
            self.check(ty, value, bad, declarations=decl, expected=False)
        for bad in ({"VStr": {"val": 7}}, {"VInt": {"val": True}}, {"VInt": {"val": 7, "x": 0}},
                    {"VInt": {"val": "7"}}, {"VUnknown": {"val": 7}}):
            self.check(ty, [[["k", bad], item], value[1]], printed, declarations=decl, expected=False)
        for bad in (decl.replace("VStr", "VInt"), decl.replace("VRec1", "VRec2"),
                    decl.replace("val: Int", "val: Bool"), decl + decl):
            self.check(ty, value, printed, declarations=bad, expected=False)

    def test_nested_sets_of_records_in_a_map_keep_keys_and_field_names(self):
        decl = "struct Entry { request_id: Int, labels: Set<String>, ready: Bool, }\n"
        ty = "Map<String, Set<Entry>>"
        label = "], @@ x |-> 8"
        value = [["x", []], ["Y", [dict(request_id=2, labels=[label, "a"], ready=False)]]]
        printed = '[ Y |-> {[labels |-> {"a", "], @@ x |-> 8"}, ready |-> FALSE,\n  requestID |-> 2]}, x |-> {} ]'
        self.check(ty, value, printed, declarations=decl)
        for old, new in (("Y |", "y |"), ("FALSE", "0"), ("requestID", "id"),
                         ("FALSE", "TRUE"), ("x |-> {}", "Y |-> {}"), ("x |-> {}", "x |-> {}, more |-> {}"),
                         ("8", "9"), ("2]", "2, requestID |-> 2]")):
            with self.subTest(old=old, new=new):
                self.check(ty, value, printed.replace(old, new, 1), declarations=decl, expected=False)
        self.check(ty, value + [["x", []]], printed, declarations=decl, expected=False)
        self.check(ty, value, printed, declarations=decl + decl, expected=False)

    def test_override_preserves_integer_and_string_payloads(self):
        declaration = "type OverrideValueVal =\n    | VInt { val: Int }\n    | VStr { val: String }\n\n"
        ty = "Map<Int, OverrideValueVal>"
        value = [[0, {"VInt": {"val": 42}}], [1, {"VStr": {"val": "42"}}]]
        printed = '(0 :> 42 @@ 1 :> "42")'
        self.check(ty, value, printed, declarations=declaration)
        for bad in (printed.replace('"42"', '42'), printed.replace("1 :>", "0 :>"),
                    printed.replace("42 @", '"42" @')):
            self.check(ty, value, bad, declarations=declaration, expected=False)
        self.check(ty, value, printed, declarations=declaration.replace("VInt", "VBool"), expected=False)

    def test_empty_function_has_no_keys_to_constrain(self):
        for key in ("String", "(String, Int)", "Bool", "Int"):
            ty = f"Map<{key}, Int>"
            self.check(ty, [], "<< >>")
            for wrong in ("<<1>>", "{}", "<<>> suffix", "<<"):
                self.check(ty, [], wrong, expected=False)
        self.check("Map<String, Int>", [["1", 1]], "<<1>>", expected=False)
        self.check("Map<String, Int>", [["1", 1]], "<<>>", expected=False)
        self.check("Map<Undefined, Int>", [], "<<>>", expected=False)

    def test_integer_map_keys_are_one_based_when_printed_as_tuples(self):
        decl = "type Pages = 1..=N;\n"
        ty = "Map<Pages, Seq<(Bool, Int)>>"
        value = [[2, []], [1, [[True, -1], [False, 5]]]]
        printed = "<< << <<TRUE, -1>>, <<FALSE, 5>> >>, <<>> >>"
        self.check(ty, value, printed, declarations=decl)
        for bad in ([[2, []], [0, value[1][1]]], [[2, []], [1, list(reversed(value[1][1]))]],
                    [[2, []], [1, [[1, -1], [False, 5]]]], [[1, []], [1, value[1][1]]], value[:1]):
            self.check(ty, bad, printed, declarations=decl, expected=False)
        self.check(ty, value, printed + " suffix", declarations=decl, expected=False)
        self.check(ty, value, printed, declarations=decl * 2, expected=False)
        self.check(ty, value, printed, declarations=decl + "type Pages;\n", expected=False)
        self.check("Seq<Seq<(Bool, Int)>>", value, printed, expected=False)

    def test_function_with_tuple_keys_and_nested_set_intervals(self):
        ty = "Map<(String, Int), Set<Int>>"
        value = [[["key", 0], [3, 1, 2]], [["key", 1], []]]
        printed = '(<<"key", 1>> :> {} @@\n  <<"key", 0>> :> 1..3)'
        self.check(ty, value, printed)
        for old, new in (("1..3", "1..10000000000000000"), ("1..3", "2..4"),
                         ("1..3", "{3, 1, 2, 1}"), ("@@", ","), ("0>>", "1>>"),
                         ("1..3", "1.3"), (":>", "|->"), ('"key"', "key")):
            with self.subTest(old=old):
                self.check(ty, value, printed.replace(old, new), expected=False)

    def test_unsupported_or_ambiguous_types_do_not_match_empty_values(self):
        for ty, decl in (("Set<Unknown>", ""), ("Set<(Int,)>", ""), ("Set<Set<Int>", ""),
                         ("Set<Bad>", "struct Bad { items: Set<Bad> }\n"),
                         ("Set<Thing>", "struct Thing { x: Int }\ntype Thing = 0..5;\n")):
            self.check(ty, [], "{}", declarations=decl, expected=False)


class EnumWitnessTests(unittest.TestCase):
    labels = {"Phase": [["idle", "Idle"], ["busy", "Busy"], ["done", "Done"]]}
    code = "type Phase =\n    | Idle\n    | Busy\n    | Done\n\n" + SOURCE.replace("phase: String", "phase: Phase")

    def check(self, *, labels=None, code=None, ref=TRACE, value="Busy", expected=False):
        frames = json.loads(failure())["trace"]
        for frame, label in zip(frames, ("Idle", value, "Done")):
            frame["state"]["phase"] = label
        if not isinstance(labels, str):
            labels = json.dumps(self.labels if labels is None else labels)
        log = ("optimizations:\n  - string-set enums: synthesized 1 compact unit enum(s)\n"
               "  - string-set labels: " + labels + "\n")
        row = classify(12, ref, 12, failure(trace=frames), code=code or self.code, config=CONFIG,
                       migration=log)
        self.assertFalse(row["eligible"])
        status = "witness-match" if expected else "same-failure-class-review"
        self.assertEqual(row["status"], status, row)

    def test_only_proven_constructor_pairs_preserve_the_original_string(self):
        self.check(expected=True)
        self.check(value="busy")
        self.check(value="Done")
        self.check(value={"Busy": None})
        self.check(ref=TRACE.replace('"busy"', '"Busy"'))
        self.check(ref=TRACE.replace('"busy"', "Busy"))
        self.check(code=self.code.replace("    | Busy", "    | Other"))
        self.check(code=self.code.replace("    | Done", "    | Done\n    | Extra"))
        self.check(code=self.code + "type Phase = | Another\n")
        self.check(code=self.code.replace("    | Busy", "    | Busy { n: Int }"))

    def test_collision_suffixes_reserve_literal_names_and_preserve_case(self):
        entries = [["Busy", "Busy"], ["Busy2", "Busy2"], ["busy", "Busy3"],
                   ["done", "Done"], ["idle", "Idle"]]
        code = ("type Phase = | Busy | Busy2 | Busy3 | Done | Idle\n\n"
                + SOURCE.replace("phase: String", "phase: Phase"))
        self.check(labels={"Phase": entries}, code=code, value="Busy3", expected=True)
        self.check(labels={"Phase": entries}, code=code, value="Busy")
        for updates in ({0: ["busy", "Busy"]}, {2: ["busy", "Busy4"]},
                        {0: ["busy", "Busy"], 2: ["Busy", "Busy3"]}):
            bad = [updates.get(i, pair) for i, pair in enumerate(entries)]
            self.check(labels={"Phase": bad}, code=code, value="Busy3")

    def test_incomplete_or_ambiguous_label_maps_cannot_certify_a_trace(self):
        entries = self.labels["Phase"]
        for labels in (
            {}, {"Phase": []}, {"Other": entries}, {"Phase": entries[:-1]},
            {"Phase": entries[::-1]}, {"Phase": entries + [["Busy", "Busy"]]},
            {"Phase": entries + [["busy", "Other"]]}, {"Phase": entries + [["x", "X"]]},
            {"Phase": [entries[0], ["busy", "Done"], entries[2]]},
            {"Phase": [entries[0], ["busy", []], entries[2]]},
            "{}", '{"Phase":[],' + json.dumps(self.labels)[1:],
            json.dumps(self.labels) + "\n  - string-set labels: {}",
            json.dumps(self.labels) + " trailing",
        ):
            with self.subTest(labels=labels):
                self.check(labels=labels)

    def test_field_renaming_is_consistent_and_collision_free(self):
        ref = TRACE.replace("phase =", "exists =")
        code = SOURCE.replace("phase: String", "exists_v: String")
        frames = json.loads(failure())["trace"]
        for frame in frames:
            frame["state"]["exists_v"] = frame["state"].pop("phase")
        for text, expected in (
            (ref, "witness-match"),
            (ref.replace("exists =", "exists_v =", 1), "same-failure-class-review"),
            (ref.replace("delta =", "exists_v ="), "same-failure-class-review"),
        ):
            row = classify(12, text, 12, failure(trace=frames), code=code, config=CONFIG)
            self.assertEqual(row["status"], expected)


class ModelValueTests(unittest.TestCase):
    def test_single_scalar_carrier_requires_exact_self_binding(self):
        code = "type ModelVal1;\nconst C: ModelVal1;\n\n" + SOURCE.replace(
            "phase: String", "phase: ModelVal1"
        ).replace("model probe { ", "model probe {\n    type ModelVal1 = {c};\n    const C = c;\n    ")
        code = code.replace("; }", ";\n}")
        cfg = CONFIG + "CONSTANT c = c\n"
        frames = json.loads(failure())["trace"]
        for frame in frames:
            frame["state"]["phase"] = "c"
        ref = TRACE.replace('"idle"', "c").replace('"busy"', "c").replace('"done"', "c")

        def verdict(program=code, config=cfg, log=ref):
            return classify(12, log, 12, failure(trace=frames), code=program,
                            config=config)["status"]

        self.assertEqual(verdict(), "witness-match")
        self.assertNotEqual(verdict(config=CONFIG), "witness-match")
        self.assertNotEqual(verdict(config=cfg.replace("c = c", "c = x")), "witness-match")
        self.assertNotEqual(verdict(code.replace("{c}", "{c, d}")), "witness-match")
        self.assertNotEqual(verdict(log=ref.replace("= c", '= "c"')), "witness-match")

        # An escaped spelling belongs to the generated program only.
        upper = code.replace("{c}", "{c_atom}").replace("C = c;", "C = c_atom;")
        config = cfg.replace("c = c", "C = C")
        printed = ref.replace("phase = c", "phase = C")
        for frame in frames:
            frame["state"]["phase"] = "c_atom"
        self.assertEqual(verdict(upper, config, printed), "witness-match")
        self.assertNotEqual(verdict(upper, cfg, printed), "witness-match")
        self.assertNotEqual(verdict(upper, config, ref), "witness-match")
        self.assertNotEqual(verdict(upper.replace("c_atom", "c_atom_"), config, printed), "witness-match")

    def test_tagged_sets_keep_source_labels_and_payload_domains(self):
        source = r"""---- MODULE Events ----
Messages ==
    [kind: {"state"}, refs: SUBSET Refs]
    \cup [kind: {"diff"}, joins: SUBSET Refs, leaves: SUBSET Refs]
====
"""
        code = """type Refs;

type Messages =
    | State { refs: Set<Refs> }
    | Diff { joins: Set<Refs>, leaves: Set<Refs> }

""" + SOURCE.replace("phase: String", "phase: Messages")
        code = code.replace("model probe { ", "model probe {\n    type Refs = {a, b};\n    ")
        code = code.replace("; }", ";\n}")
        config = CONFIG + "CONSTANT Refs = {a, b}\n"
        frames = json.loads(failure())["trace"]
        for frame in frames:
            frame["state"]["phase"] = {"Diff": {"joins": ["b"], "leaves": ["a"]}}
        text = '[leaves |-> {a}, kind |-> "diff", joins |-> {b}]'
        ref = TRACE.replace('"idle"', text).replace('"busy"', text).replace('"done"', text)

        def verdict(original=source, program=code, log=ref, cfg=config):
            return classify(12, log, 12, failure(trace=frames), code=program, config=cfg,
                            source=original)["status"]

        self.assertEqual(verdict(), "witness-match")
        for edit in (
            dict(original=source.replace('"diff"', '"other"')),
            dict(original=source.replace("SUBSET Refs", "SUBSET Other")),
            dict(original=source.replace("kind:", "type:")),
            dict(program=code.replace("| State", "| Other")),
            dict(cfg=config.replace("CONSTANT Refs", "Refs")),
            dict(log=ref.replace("kind |->", "type |->")),
            dict(log=ref.replace('"diff"', '"state"')),
            dict(log=ref.replace("{a}", "{b}")),
            dict(cfg=config.replace("a, b", "a, c")),
        ):
            self.assertEqual(verdict(**edit), "same-failure-class-review", edit)

    def test_atom_union_with_zero_is_typed_and_closed(self):
        source = """---- MODULE Sample ----
AbsentOrNode ==
    Nodes \\union { 0 }
====
"""
        declarations = """type Nodes;

type AbsentOrNodeVal =
    | VNodes { val: Nodes }
    | VInt { val: Int }

fn absent_or_node() -> Set<AbsentOrNodeVal> {
    ({VNodes { val: _v } for _v in {x for x: Nodes}} | {VInt { val: _v } for _v in {0}})
}

"""
        code = declarations + SOURCE.replace("phase: String", "phase: AbsentOrNodeVal")
        code = code.replace("model probe { ", "model probe {\n    type Nodes = {a, b};\n    ")
        code = code.replace("; }", ";\n}")
        config = CONFIG + "CONSTANT Nodes = {a, b}\n"
        ref = TRACE.replace('"idle"', '0').replace('"busy"', 'a').replace('"done"', 'b')

        def verdict(orig=source, program=code, cfg=config, initial=None, first="a"):
            frames = json.loads(failure())["trace"]
            frames[0]["state"]["phase"] = {"VInt": {"val": 0}} if initial is None else initial
            frames[1]["state"]["phase"] = {"VNodes": {"val": first}}
            frames[2]["state"]["phase"] = {"VNodes": {"val": "b"}}
            return classify(12, ref, 12, failure(trace=frames), code=program,
                            config=cfg, source=orig)["status"]

        self.assertEqual(verdict(), "witness-match")
        for change in (
            dict(orig=source.replace("0", "1")),
            dict(orig=source.replace("Nodes", "Other")),
            dict(program=code.replace("in {0}", "in {1}")),
            dict(program=code.replace("| VInt", "| VMaybe")),
            dict(cfg=CONFIG + "CONSTANT Nodes = {a, c}\n"),
            dict(first="b"),
            dict(initial={"VNodes": {"val": "0"}}),
            dict(initial={"VInt": {"val": False}}),
            dict(initial={"VInt": {"val": 1}}),
            dict(initial={"VInt": {"val": 0, "extra": True}}),
        ):
            self.assertEqual(verdict(**change), "same-failure-class-review", change)

    def test_escaped_scalar_in_shared_carrier_must_be_a_fresh_identity(self):
        definitions = """type Atom;
const NO_W: Atom;
const WORKERS: Set<Atom>;
"""
        model = """model probe {
    type Atom = {now_atom, w1, w2};
    const NO_W = now_atom;
    const WORKERS = {w1, w2};
    invariants = [State::no_late_cas];
}
"""
        code = definitions + SOURCE.split("model probe")[0].replace(
            "phase: String", "phase: Atom"
        ) + model
        cfg = CONFIG + "CONSTANTS\n    NoW = NoW\n    Workers = {w1, w2}\n"
        frames = json.loads(failure())["trace"]
        ref = TRACE
        for frame, atom in zip(frames, ("NoW", "w1", "w2")):
            ref = ref.replace('"' + frame["state"]["phase"] + '"', atom)
            frame["state"]["phase"] = "now_atom" if atom == "NoW" else atom
        check = failure(trace=frames)

        def verdict(text=code, config=cfg, trace=ref, report=check):
            return classify(12, trace, 12, report, code=text, config=config)["status"]

        self.assertEqual(verdict(), "witness-match")
        for change in (
            dict(text=code.replace("NO_W = now_atom", "NO_W = w1")),
            dict(text=code.replace("now_atom", "now_atom_"), report=check.replace("now_atom", "now_atom_")),
            dict(text=code.replace("{now_atom,", "{NoW,")),
            dict(config=cfg.replace("NoW = NoW", "NoW = w1")),
            dict(config=cfg + "    Other = now_atom\n"),
            dict(config=cfg + "    Other = NoW\n"),
            dict(config=cfg + "    Now = Now\n"),
            dict(trace=ref.replace("phase = NoW", 'phase = "NoW"')),
            dict(trace=ref.replace("phase = NoW", "phase = now_atom")),
            dict(report=check.replace("now_atom", "NoW")),
            dict(report=check.replace("now_atom", "w1")),
        ):
            self.assertEqual(verdict(**change), "same-failure-class-review", change)

    def test_pooled_bare_scalars_and_sets_need_exact_independent_bindings(self):
        definitions = """type OpsAtom;
const OWNER: OpsAtom;
const NONE: OpsAtom;
const OPS: Set<OpsAtom>;
"""
        model = """model probe {
    type OpsAtom = {a, b, Owner, None};
    const OWNER = Owner;
    const NONE = None;
    const OPS = {a, b};
    invariants = [State::no_late_cas];
}
"""
        code = definitions + SOURCE.split("model probe")[0].replace(
            "phase: String", "phase: OpsAtom"
        ) + model
        cfg = CONFIG + "CONSTANTS\n    Owner = Owner\n    None = None\n    Ops = {b, a}\n"
        frames = json.loads(failure())["trace"]
        ref = TRACE
        for frame, atom in zip(frames, ("a", "None", "Owner")):
            ref = ref.replace('"' + frame["state"]["phase"] + '"', atom)
            frame["state"]["phase"] = atom
        check = failure(trace=frames)

        def verdict(text=code, config=cfg, trace=ref):
            return classify(12, trace, 12, check, code=text, config=config)["status"]

        self.assertEqual(verdict(), "witness-match")
        for change in (
            dict(text=code.replace("OWNER = Owner", "OWNER = None")),
            dict(text=code.replace("b, Owner", "b, c, Owner")),
            dict(text=code.replace("OPS = {a, b}", "OPS = {a, None}")),
            dict(config=cfg.replace("Owner = Owner", "Owner = None")),
            dict(config=cfg.replace("None = None", '\\* None = None')),
            dict(config=cfg.replace("Ops = {b, a}", "Ops = {b, b, a}")),
            dict(config=cfg.replace("Ops = {b, a}", "Ops = {a, Owner}")),
            dict(config=cfg.replace("Ops =", "INVARIANT P\n    Ops =")),
            dict(config=cfg + "CONSTANT Ops = {a, b}\n"),
            dict(config=cfg + "CONSTANT Owner <- None\n"),
            dict(trace=ref.replace("phase = None", 'phase = "None"')),
        ):
            self.assertEqual(verdict(**change), "same-failure-class-review", change)

        # Aliases and overlapping subsets need the exact same spelling on
        # both sides and an independent identity for every shared atom.
        shared = "const FIRST: OpsAtom;\nconst EXTRA: Set<OpsAtom>;\n" + code.replace(
            "    const OWNER =", "    const FIRST = a;\n    const EXTRA = {a, b};\n    const OWNER ="
        )
        bound = cfg + "    First = a\n    Extra = {b, a}\n    a = a\n    b = b\n"
        self.assertEqual(verdict(shared, bound), "witness-match")
        for bad in ("    a = a\n", "    b = b\n", "    First = a\n", "    Extra = {b, a}\n"):
            self.assertEqual(verdict(shared, bound.replace(bad, "")), "same-failure-class-review")
        for old, new in (("FIRST = a", "FIRST = b"), ("EXTRA = {a, b}", "EXTRA = {b}")):
            self.assertEqual(verdict(shared.replace(old, new), bound), "same-failure-class-review")

    def check(self, *, ref=None, values=None, domain="n1, n2", cfg="n2, n1", expected=False):
        code = "type Nodes;\n" + SOURCE.replace("ids: Set<Int>", "ids: Set<Nodes>")
        code = code.replace("model probe { ", "model probe {\n    type Nodes = {" + domain + "};\n    ")
        code = code.replace("; }", ";\n}")
        trace = json.loads(failure())["trace"]
        trace[1]["state"]["ids"] = ["n2", "n1"] if values is None else values
        trace[2]["state"]["ids"] = ["n2"]
        ref = TRACE.replace("{1, 2}", ref or "{n1, n2}").replace("{2}", "{n2}")
        config = CONFIG + "CONSTANT Nodes = {" + cfg + "}\n"
        row = classify(12, ref, 12, failure(trace=trace), code=code, config=config)
        self.assertEqual(row["status"], "witness-match" if expected else "same-failure-class-review", row)

    def test_model_values_must_be_bare_members_of_both_domains(self):
        self.check(expected=True)
        self.check(ref='{"n1", "n2"}')
        self.check(ref="{n2, n3}", values=["n2", "n3"])
        self.check(ref="{n1, n1}", values=["n1", "n1"])
        self.check(ref="{n2, TRUE}", values=["n2", "TRUE"], domain="n2, TRUE", cfg="n2, TRUE")
        self.check(domain="n1,n2,n3")
        self.check(domain="n1,n2,n2")
        self.check(cfg="n1,n1")
        self.check(cfg='"n1","n2"')
        self.check(cfg="n1,n2}\nCONSTANT Nodes={n1,n2")


class ConstantWitnessTests(unittest.TestCase):
    source = """---- MODULE Toy ----
EXTENDS Base
Small == 2
----
MC_Inputs == <<"a", "b", "b">>
====
"""
    config = "CONSTANTS\nN <- Small\nInputs <- MC_Inputs\n" + CONFIG
    code = ("const N: Int;\nconst INPUTS: Seq<String>;\n" + SOURCE.replace(
        "probe { ", 'probe {\n    const N = 2;\n    const INPUTS = ["a", "b", "b"];\n    '
    ).replace("; }", ";\n}"))

    def check(self, source=None, code=None, config=None, expected=False):
        row = classify(12, TRACE, 12, failure(), code=code or self.code, config=config or self.config,
                       source=self.source if source is None else source)
        self.assertEqual(row["status"], "witness-match" if expected else "same-failure-class-review", row)

    def test_only_complete_literal_overrides_with_matching_bindings(self):
        self.check(expected=True)
        self.check(source="")
        self.check(config=self.config.replace("CONSTANTS", "PROPERTY"))
        self.check(config=self.config.replace("CONSTANTS", ""))
        self.check(source=self.source.replace("Small == 2", "====\\nSmall == 2").removesuffix("====\\n"))
        self.check(source=self.source.replace("Small == 2", "    Small == 2"))
        for replacement in ("Small == 3", "Small == 2\n+ 1", "Small == 2+0", "(* Small == 2\n----\n*)",
                            "Small == 2\nSmall == 2", "N == 7\nSmall == 2", "Small(x) == 2"):
            self.check(self.source.replace("Small == 2", replacement))
        self.check(code=self.code.replace("N: Int", "N: Bool"))
        self.check(code=self.code.replace('"a", "b"', '"b", "a"'))
        self.check(code=self.code.replace('"b", "b"', '"b"'))
        for cfg in ("N <- Wrong", "Small <- Another", "N = 2", "Unverified <- Small"):
            self.check(config=self.config + cfg + "\n")

    def test_literal_tuple_overrides_require_exact_arity_and_each_typed_slot(self):
        code = self.code.replace("Seq<String>", "(String, String, String)").replace(
            '["a", "b", "b"]', '("a", "b", "b")'
        )
        self.check(code=code, expected=True)
        self.check(code=code.replace("String, String, String", "String, Int, String"))
        self.check(code=code.replace('("a", "b", "b")', '("b", "a", "b")'))
        self.check(code=code.replace("String, String, String", "String, String"))

    def test_string_set_override_requires_bijective_label_provenance(self):
        code = EnumWitnessTests.code.replace("probe { ", "probe {\n    ").replace("; }", ";\n}")
        frames = json.loads(failure())["trace"]
        for frame in frames:
            frame["state"]["phase"] = frame["state"]["phase"].title()
        log = ("optimizations:\n  - string-set enums: synthesized 1 compact unit enum(s)\n"
               "  - string-set labels: " + json.dumps(EnumWitnessTests.labels) + "\n")
        for raw, ok in (('{"done", "idle", "busy"}', True), ('{"idle","idle","done"}', False),
                        ('{"done","busy","Idle"}', False), ('{"busy","idle"}', False)):
            row = classify(12, TRACE, 12, failure(trace=frames), code=code, migration=log,
                           config="CONSTANT\nphase <- Small\n" + CONFIG,
                           source="---- MODULE Toy ----\nSmall == " + raw + "\n====")
            self.assertEqual(row["status"], "witness-match" if ok else "same-failure-class-review", row)

class StructuralSumTests(unittest.TestCase):
    """Several nominal record sets can encode the same TLA+ value."""
    code = """type Packet =
    | VRequest { val: Request }
    | VReply { val: Reply }

struct Request { op: Int, src: Int }
struct Reply { op: 1..=N, src: Int }
""" + SOURCE.replace("history: Seq<Int>", "history: Set<Packet>")
    module = """---- MODULE Packets ----
Request ==
    [op: 0..N, src: Nodes]
Reply == [op: 1..N, src: Nodes]
====
"""
    entry = {"VRequest": {"val": {"op": 1, "src": 2}}}

    def check(self, data, *, module=None, code=None, valid=False):
        trace = json.loads(failure())["trace"]
        for frame in trace[1:]:
            frame["state"]["history"] = data
        ref = TRACE.replace("<<>>", "{}").replace("<<1, 2>>", "{[src |-> 2, op |-> 1]}")
        ref = ref.replace("<<1, 2, 2>>", "{[op |-> 1, src |-> 2]}")
        row = classify(12, ref, 12, failure(trace=trace), config=CONFIG,
                       code=code or self.code, source=self.module if module is None else module)
        self.assertEqual(row["status"], "witness-match" if valid else "same-failure-class-review", row)

    def test_wrappers_require_source_domains_equal_fields_and_exact_payloads(self):
        entry, reply = self.entry, {"VReply": self.entry["VRequest"]}
        self.check([entry], valid=True)
        self.check([reply], valid=True)
        for bad in (
            [entry, reply], [entry | reply], [{"VUnknown": entry["VRequest"]}],
            [{"VReply": {"val": {"op": 0, "src": 2}}}], [{"VRequest": {}}],
            [{"VRequest": {"val": {"op": True, "src": 2}}}],
            [{"VReply": entry["VRequest"] | {"tag": 1}}],
        ):
            self.check(bad)
        self.check([entry], module="")
        self.check([entry], module=self.module.replace("src: Nodes", "other: Nodes", 1))
        self.check([entry], code=self.code.replace("op: 1..=N", "op: Bool"))
        self.check([entry], code=self.code.replace("VReply", "Other"))
        self.check([entry], code=self.code.replace("VReply { val: Reply", "VRequest { val: Request"))
        self.check([entry], code=self.code.replace("src: Int", "src: Packet", 1))


class OptionalAtomTests(unittest.TestCase):
    module = """---- MODULE Pending ----
Statuses == {Idle, Busy}
====
"""
    log = ("optimizations:\n  - sentinel collapse: lowered None sentinel to Option<T>\n"
           "  - sentinel name: Nil\n")
    config = CONFIG + "CONSTANTS\nIdle = Idle\nBusy = Busy\nNil = Nil\n"
    code = (
        "type Statuses;\nconst IDLE: Statuses;\nconst BUSY: Statuses;\n"
        + SOURCE.replace("phase: String", "phase: Option<Statuses>").replace(
            "probe { ", "probe {\n    type Statuses = {Idle, Busy};\n"
            "    const IDLE = Idle;\n    const BUSY = Busy;\n    "
        ).replace("; }", ";\n}")
    )

    def check(self, first="None", *, config=None, code=None, module=None, log=None,
              values=("Idle", "Busy"), valid=False):
        trace = json.loads(failure())["trace"]
        for frame, value in zip(trace, (first, {"Some": values[0]}, {"Some": values[1]})):
            frame["state"]["phase"] = value
        ref = TRACE.replace('"idle"', "Nil").replace('"busy"', "Idle").replace('"done"', "Busy")
        row = classify(12, ref, 12, failure(trace=trace), config=config or self.config,
                       code=code or self.code, source=self.module if module is None else module,
                       migration=self.log if log is None else log)
        self.assertEqual(row["status"], "witness-match" if valid else "same-failure-class-review", row)

    def test_named_domain_verifies_each_generated_identity_and_complete_carrier(self):
        code = self.code.replace("Idle", "idle_atom").replace("Busy", "busy_atom")
        values = ("idle_atom", "busy_atom")
        self.check(code=code, values=values, valid=True)
        self.check(code=code)
        self.check(code=code, values=values[::-1])
        self.check(code=code, values=values, config=self.config.replace("Idle = Idle", "Idle = Busy"))
        self.check(code=code, values=values, module=self.module.replace("Idle, Busy", "Idle"))
        self.check(code=code.replace("BUSY = busy_atom", "BUSY = idle_atom"), values=values)
        self.check(code=code.replace("{idle_atom, busy_atom}", "{idle_atom, Busy}"), values=values)

    def test_omitted_scalars_must_be_declared_and_used_only_in_the_domain(self):
        code = self.code.replace("const IDLE: Statuses;\n", "").replace("    const IDLE = Idle;\n", "")
        module = """---- MODULE Pending ----
CONSTANTS Idle, Busy
Statuses == {Idle, Busy}
VARIABLES x, y
====
"""
        self.check(code=code, module=module, valid=True)
        self.check(code=code, module=module.replace("CONSTANTS Idle, Busy", "CONSTANT Busy"))
        self.check(code=code, module=module.replace("====", "First == Idle\n===="))
        self.check(code=code, module=module.replace("VARIABLES x", "\\cup {Extra}\nVARIABLES x"))
        self.check(code=code, module=module, config=self.config.replace("Idle = Idle", "Idle = Busy"))
        self.check(code=code.replace("type Statuses = {Idle, Busy}", "type Statuses = {Busy}"),
                   module=module)
        self.check(code="const IDLE: Statuses;\n" + code, module=module)

    def test_optional_record_fields_keep_enum_labels_and_numeric_bounds(self):
        code = """type Status =
    | Nil
    | Busy

type Partitions = 1..=NUM_TOPICS * MAX_PER_TOPIC;
struct Reply {
    error: Option<Status>, partition: Partitions, epoch: Option<0..=4 + 2 * MAX + EXTRA>,
}
""" + SOURCE.replace("phase: String", "phase: Option<Reply>")
        log = (self.log + '  - string-set enums: synthesized 1 compact unit enum(s)\n'
               '  - string-set labels: {"Status":[["Nil","Nil"],["Busy","Busy"]]}\n')
        ref = TRACE.replace('"idle"', 'Nil').replace(
            '"busy"', '[error |-> "Nil", partition |-> 3, epoch |-> 0]'
        ).replace('"done"', '[error |-> Nil, partition |-> 1, epoch |-> Nil]')
        frames = json.loads(failure())["trace"]
        for frame, value in zip(frames, (
            "None",
            {"Some": {"error": {"Some": "Nil"}, "partition": 3, "epoch": {"Some": 0}}},
            {"Some": {"error": "None", "partition": 1, "epoch": "None"}},
        )):
            frame["state"]["phase"] = value

        def verdict(trace=ref, text=code, report=log, config=self.config):
            return classify(12, trace, 12, failure(trace=frames), code=text, config=config,
                            migration=report)["status"]

        self.assertEqual(verdict(), "witness-match")
        for change in (
            dict(trace=ref.replace('"Nil"', 'Nil')),
            dict(trace=ref.replace("epoch |-> 0", "epoch |-> Nil")),
            dict(trace=ref.replace("partition |-> 1", "partition |-> 2")),
            dict(trace=ref.replace("error |-> Nil", 'error |-> "Nil"')),
            dict(text=code.replace(" * MAX_PER_TOPIC", " * ")),
            dict(text=code.replace("0..=4", "0..=4()")),
            dict(report=log.replace('["Nil","Nil"]', '["nil","Nil"]')),
            dict(config=self.config.replace("Nil = Nil", "Nil = Busy")),
        ):
            self.assertEqual(verdict(**change), "same-failure-class-review", change)

    def test_closed_override_cannot_change_pooled_atom_or_sentinel_identity(self):
        module = '---- MODULE Wrapped ----\nPair == <<"a", "b">>\n====\n'
        cfg = CONFIG + "CONSTANTS\nOrder <- Pair\nNil = Nil\nA = {t1, t2}\nB = {f1}\n"
        code = ("type Atom;\nconst A: Set<Atom>;\nconst B: Set<Atom>;\n"
                "const ORDER: (String, String);\n" + SOURCE.replace(
                    "phase: String", "phase: Option<Atom>").replace(
                    "probe { ", 'probe {\n    type Atom = {t1, t2, f1};\n'
                    '    const ORDER = ("a", "b");\n    const A = {t1, t2};\n'
                    '    const B = {f1};\n    ').replace("; }", ";\n}"))
        trace = json.loads(failure())["trace"]
        for frame, value in zip(trace, ("None", {"Some": "t2"}, {"Some": "f1"})):
            frame["state"]["phase"] = value
        ref = TRACE.replace('"idle"', 'Nil').replace('"busy"', 't2').replace('"done"', 'f1')

        def verdict(config=cfg, text=code):
            return classify(12, ref, 12, failure(trace=trace), config=config,
                            source=module, code=text, migration=self.log)["status"]

        self.assertEqual(verdict(), "witness-match")
        self.assertEqual(verdict(text=code.replace('("a", "b")', '("b", "a")')),
                         "same-failure-class-review")
        self.assertEqual(verdict(config=cfg + "Nil <- Pair\n"), "same-failure-class-review")
        self.assertEqual(verdict(config=cfg.replace("t1, t2", "t2, f1")), "same-failure-class-review")

    def test_optional_string_distinguishes_a_quoted_sentinel(self):
        trace = json.loads(failure())["trace"]
        for frame, value in zip(trace, ("None", {"Some": "Nil"}, {"Some": "done"})):
            frame["state"]["phase"] = value
        code = SOURCE.replace("phase: String", "phase: Option<String>")
        ref = TRACE.replace('"idle"', 'Nil').replace('"busy"', '"Nil"')
        for text, valid in ((ref, True), (ref.replace('"Nil"', 'Nil'), False)):
            row = classify(12, text, 12, failure(trace=trace), config=self.config,
                           source=self.module, code=code, migration=self.log)
            self.assertEqual(row["status"], "witness-match" if valid else "same-failure-class-review")

    def test_sentinel_and_all_atoms_require_exact_bindings(self):
        self.check(valid=True)
        for bad in (None, "Nil", {"Some": "Nil"}, {"Some": "Idle"}, {"None": "Nil"}):
            self.check(first=bad)
        self.check(log="")
        self.check(log=self.log * 2)
        self.check(log=self.log.replace("Nil", "Idle"))
        self.check(config=self.config.replace("Nil = Nil", "Nil = Other"))
        self.check(config=self.config.replace("Idle = Idle", "Idle = Busy"))
        self.check(config=self.config + "Nil = Nil\n")
        self.check(code=self.code.replace("const IDLE = Idle", "const IDLE = Busy"))
        self.check(code=self.code.replace("IDLE =", "X =").replace("BUSY =", "IDLE =").replace("X =", "BUSY ="))
        self.check(module=self.module.replace("Idle, Busy", "Busy, Idle, Idle"))
        self.check(module=self.module.replace("Idle, Busy", "Busy, Other"))
        self.check(config="(* Statuses = {Idle, Busy} *)\n" + CONFIG + "CONSTANT Nil = Nil")
        self.check(module=self.module.replace("Statuses", r"\* Statuses"))
        self.check(module=self.module.replace("====", "\\cup {Other}\n===="))


class ConditionalPayloadTests(unittest.TestCase):
    source = """---- MODULE Conditional ----
FreshContext(n) == [draw |-> n]
Value == [ext |-> IF Extended THEN FreshContext(7) ELSE FALSE,
          det |-> IF Extended THEN <<v.ext.ids, v.ext.armed>> ELSE <<>>]
====
"""
    code = """type ConditionalVal =
    | VRec5 { val: Rec5 }
    | VBool { val: Bool }

struct Rec5 { draw: Int }
struct Snapshot { ext: ConditionalVal, det: Option<(String, Set<Int>)> }

fn fresh_context(n: Int) -> ConditionalVal {
    (VRec5 { val: Rec5 { draw: n } })
}
fn snapshot() -> Snapshot {
    Snapshot {
        ext:
            if extended() {
                fresh_context(7)
            } else {
                (VBool { val: false })
            },
        det: if extended() { Some(("A", {2, 3})) } else { None },
    }
}
""" + SOURCE.replace("phase: String", "phase: Snapshot")
    value = {"ext": {"VRec5": {"val": {"draw": 7}}}, "det": {"Some": ["A", [3, 2]]}}
    printed = '[ext |-> [draw |-> 7], det |-> <<"A", {2, 3}>>]'

    def check(self, *, code=None, source=None, value=None, printed=None, valid=False):
        ref = TRACE
        frames = json.loads(failure())["trace"]
        for frame in frames:
            ref = ref.replace('phase = "' + frame["state"]["phase"] + '"',
                              "phase = " + (printed or self.printed))
            frame["state"]["phase"] = self.value
        frames[1]["state"]["phase"] = value or self.value
        row = classify(12, ref, 12, failure(trace=frames), config=CONFIG,
                       code=code or self.code, source=self.source if source is None else source)
        self.assertEqual(row["status"], "witness-match" if valid else "same-failure-class-review", row)

    def test_prove_record_and_tuple_wrappers_before_reading_the_payload(self):
        self.check(valid=True)
        for bad in (
            {"ext": {"VBool": {"val": False}}}, {"ext": {"VRec6": {"val": {"draw": 7}}}},
            {"ext": {"VRec5": {"val": {"draw": 8}}}}, {"ext": {"VRec5": {"draw": 7}}},
            {"ext": self.value["ext"] | {"VBool": {"val": True}}},
            {"det": "None"}, {"det": {"Some": ["A", [3, 3]]}}, {"det": {"Some": ["B", [2, 3]]}},
            {"det": {"Some": ["A", [2, 3], 1]}}, {"det": self.value["det"] | {"extra": 0}},
        ):
            self.check(value=self.value | bad)
        for old, new in (("draw", "Draw"), ("7", "8"), ("2, 3", "2")):
            self.check(printed=self.printed.replace(old, new))
        self.check(source="")
        for old, new in (
            ("ELSE FALSE", "ELSE TRUE"), ("ELSE <<>>", "ELSE <<0>>"),
            ("FreshContext(7)", "Other(7)"), ("v.ext.ids, ", ""),
            ("IF Extended", "IF Wrong"), ("det |->", r"\* det |->"),
            ("====", "Duplicate == [ext |-> FALSE]\n===="),
        ):
            self.check(source=self.source.replace(old, new))
        for old, new in (
            ("VBool { val: Bool", "VOther { val: Bool"), ("val: false", "val: true"),
            ("fn fresh_context", "fn other"), ("Some((", "Other(("),
            ("| VRec5", "| VRec6"), ("fresh_context(7)", "other(7)"),
        ):
            self.check(code=self.code.replace(old, new))


class PooledAtomTests(unittest.TestCase):
    source = r"""---- MODULE Broker ----
CONSTANTS Variants, Observations
Init ==
    /\ phase = [k \in Keys |-> "none"]
    /\ reports = [k \in Keys |-> "none"]
TypeOK ==
    /\ phase \in [Keys -> Variants \cup {"none"}]
    /\ reports \in [Keys -> Observations \cup {"none"}]
====
"""
    config = CONFIG + "CONSTANTS\n    Variants = {a, b}\n    Observations = {s, f}\n"
    code = """type Atom;
type Keys = 1..=1;
const VARIANTS: Set<Atom>;
const OBSERVATIONS: Set<Atom>;
const NONE: Atom;
""" + SOURCE.replace("phase: String", "phase: Map<Keys, Atom>, reports: Map<Keys, Atom>").replace(
        "impl State {", """impl State {
    action init() -> State {
        State {
            phase: {k -> NONE for k: Keys},
            reports: {k -> NONE for k: Keys},
        }
    }"""
    ).replace("model probe { ", """model probe {
    type Atom = {s, f, a, b, none_atom};
    const NONE = none_atom;
    const VARIANTS = {a, b};
    const OBSERVATIONS = {s, f};
    """).replace("; }", ";\n}")

    def check(self, *, first='"none"', second="a", code=None, source=None, config=None, valid=False):
        ref = TRACE
        frames = json.loads(failure())["trace"]
        for frame, literal, value in zip(frames, (first, second, "b"), ("none_atom", "a", "b")):
            state = frame["state"]
            ref = ref.replace('phase = "' + state["phase"] + '"',
                              'phase = <<' + literal + '>>\n/\\ reports = <<"none">>')
            state.update(phase=[[1, value]], reports=[[1, "none_atom"]])
        row = classify(12, ref, 12, failure(trace=frames), config=config or self.config,
                       code=code or self.code, source=self.source if source is None else source)
        self.assertEqual(row["status"], "witness-match" if valid else "same-failure-class-review", row)

    def test_bound_map_initializer_requires_the_same_sentinel_and_field(self):
        bindings = """        let phase: Map<Keys, Atom> = {k -> NONE for k: Keys};
        let reports: Map<Keys, Atom> = {k -> NONE for k: Keys};
        State {
            phase,
            reports,
        }"""
        inline = self.code[self.code.index("        State {"):self.code.index("\n    }")]
        code = self.code.replace(inline, bindings)
        self.check(code=code, valid=True)
        self.check(code=code, first="none_atom")
        for old, new in (
            ("-> NONE", "-> a"), ("k: Keys", "k: Other"),
            ("let phase: Map<Keys", "let phase: Map<Other"),
            ("phase,", "phase: reports,"), ("phase,", "reports,"),
            ("let phase:", "let phase: Atom = a;\n        let phase:"),
            ("action init()", "action other()"),
        ):
            with self.subTest(new=new):
                self.check(code=code.replace(old, new, 1))

    def test_quoted_sentinel_cannot_be_confused_with_bare_model_values(self):
        self.check(valid=True)
        self.check(first="none_atom")
        self.check(first="none")
        self.check(first='"NONE"')
        self.check(second='"a"')
        self.check(source="")
        self.check(source=self.source.replace('"none"', '"missing"', 1))
        self.check(source=self.source.replace("Variants \\cup", "Other \\cup"))
        self.check(config=self.config.replace("{s, f}", "{a, f}"))
        self.check(config=self.config + "    Other = {none_atom}\n")
        self.check(config=self.config.replace("{a, b}", '{"a", "b"}'))
        for old, new in (
            ("const NONE = none_atom", "const NONE = a"),
            ("const NONE: Atom", "const NONE: String"),
            ("{a, b}", "{s, f}"), ("s, f, a", "s, f, extra, a"),
            ("-> NONE", "-> a"), ("none_atom}", "none_atom, none_atom}"),
        ):
            self.check(code=self.code.replace(old, new))


class ExtendedLiteralTests(unittest.TestCase):
    wrapper = """---- MODULE Case ----
EXTENDS Parent
Kinds == <<"get", "put">>
====
"""
    parent = """---- MODULE Parent ----
EXTENDS Integers, TLC
CONSTANTS Workers, Commands
Owners == <<1, 1>>
Other == <<2, 1>>
====
"""
    cfg = CONFIG + "CONSTANTS\n  Commands <- Kinds\n  Workers <- Owners\n"
    code = ("const WORKERS: (Int, Int);\nconst COMMANDS: (String, String);\n"
            + SOURCE.replace("probe { ", 'probe {\n    const WORKERS = (1, 1);\n'
                                         '    const COMMANDS = ("get", "put");\n    ').replace("; }", ";\n}"))

    def check(self, *, extension=None, cfg=None, code=None, source=None, valid=False):
        row = classify(12, TRACE, 12, failure(), config=cfg or self.cfg, code=code or self.code,
                       source=source or self.wrapper, extension=self.parent if extension is None else extension)
        self.assertEqual(row["status"], "witness-match" if valid else "same-failure-class-review", row)

    def test_only_single_public_direct_literal_can_supply_an_override(self):
        self.check(valid=True)
        self.check(extension="")
        self.check(cfg=self.cfg + "  Owners <- Other\n")
        self.check(code=self.code.replace("(1, 1)", "(1, 2)"))
        for old, new in (
            ("MODULE Parent", "MODULE Other"), ("Integers", "CustomModule"),
            ("Workers", "OtherConstant"), ("Owners ==", "LOCAL\nOwners =="),
            ("Owners ==", "LOCAL Owners =="), ("Owners ==", "(*\nOwners =="),
            ("Owners ==", "INSTANCE Other\nOwners =="), ("Owners ==", "Test == LET\nOwners =="),
            ("Owners ==", "Owners(a) == a\nOwners =="), ("1, 1", "1, 2"),
            ("Other ==", "\\cup <<>>\nOther =="), ("Other ==", "Owners =="),
            ("Owners ==", "RECURSIVE Owners(_)\nOwners =="),
        ):
            self.check(extension=self.parent.replace(old, new))
        for extra in ("EXTENDS Other", "INSTANCE Parent", "Owners == <<1, 1>>", "LOCAL Owners == <<1, 1>>"):
            self.check(source=self.wrapper.replace("====", extra + "\n===="))
        self.check(source=self.wrapper.replace("EXTENDS Parent", "EXTENDS Parent, Other"))

    def test_dependency_source_is_restricted_to_the_pinned_group(self):
        from hashlib import sha256
        from pathlib import Path
        from tempfile import TemporaryDirectory
        if __package__:
            from .witness_constants import constant_extension
        else:
            from witness_constants import constant_extension
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "project").mkdir()
            case = dict(project="project", module="Case.tla", config="Case.cfg", files={})
            for file, text in [("Case.tla", self.wrapper), ("Case.cfg", self.cfg), ("Parent.tla", self.parent)]:
                (root / "project" / file).write_text(text)
                case["files"][file] = sha256(text.encode()).hexdigest()
            self.assertEqual(constant_extension(case, root), self.parent)
            for extra in ("nested/Parent.tla", "TLC.tla"):
                self.assertFalse(constant_extension(case | {"files": case["files"] | {extra: "x"}}, root))
            (root / "project" / "Parent.tla").write_text("different")
            with self.assertRaises(ValueError):
                constant_extension(case, root)
            del case["files"]["Parent.tla"]
            self.assertFalse(constant_extension(case, root))


class AnonymousMessageTests(unittest.TestCase):
    source = r"""---- MODULE Takeover ----
Send == messages' = messages \cup {[t |-> "renew", h |-> h, e |-> host[h].epoch, s |-> Clock(h)]}
Reply(ok) == [t |-> "lease", h |-> m.h, s |-> m.s, ok |-> ok]
====
"""
    code = """type DataMsgVal =
    | VRec10 { val: Rec10 }
    | VRec11 { val: Rec11 }

struct Rec10 { t: String, h: String, e: Int, s: Int }
struct Rec11 { t: String, h: String, s: Int, ok: Bool }

fn messages() -> Set<DataMsgVal> {
    {VRec10 { val: _v } for _v in {Rec10 { t: "renew", h: "A", e: 2, s: 1 }}}
    | {VRec11 { val: _v } for _v in {Rec11 { t: "lease", h: "A", s: 1, ok: true }}}
}
""" + SOURCE.replace("history: Seq<Int>", "history: Set<DataMsgVal>")
    renew = {"VRec10": {"val": {"t": "renew", "h": "A", "e": 2, "s": 1}}}
    lease = {"VRec11": {"val": {"t": "lease", "h": "A", "s": 1, "ok": True}}}
    first = '[h |-> "A", s |-> 1, e |-> 2, t |-> "renew"]'
    second = '[t |-> "lease", h |-> "A", s |-> 1, ok |-> TRUE]'

    def check(self, *, code=None, source=None, printed=None, item=None, valid=False):
        frames = json.loads(failure())["trace"]
        frames[1]["state"]["history"] = [item or self.renew]
        frames[2]["state"]["history"] = [self.lease, self.renew]
        ref = TRACE.replace("<<>>", "{}").replace("<<1, 2>>", "{" + (printed or self.first) + "}")
        ref = ref.replace("<<1, 2, 2>>", "{" + self.first + ", " + self.second + "}")
        row = classify(12, ref, 12, failure(trace=frames), code=code or self.code, config=CONFIG,
                       source=self.source if source is None else source)
        self.assertEqual(row["status"], "witness-match" if valid else "same-failure-class-review", row)

    def test_each_constructor_requires_matching_source_tag_shape_and_typed_payload(self):
        self.check(valid=True)
        self.check(source="")
        self.check(item={"VRec11": self.renew["VRec10"]})
        self.check(item=self.renew | self.lease)
        for change in ({"t": "lease"}, {"s": True}, {"extra": 1}, {"h": "B"}):
            self.check(item={"VRec10": {"val": self.renew["VRec10"]["val"] | change}})
        for old, new in (("renew", "lease"), ("h |", "H |"), ("e |-> 2", "e |-> 3"),
                         ("e |-> 2, ", ""), ("e |-> 2", "e |-> 2, e |-> 2")):
            self.check(printed=self.first.replace(old, new))
        for old, new in (("renew", "lease"), ("h |-> h", "h |-> h, h |-> h"),
                         ("Send ==", r"\* Send =="), ("e |->", "other |->"),
                         ('"renew"', "dynamic"), ("ok |->", "dynamic |->")):
            self.check(source=self.source.replace(old, new))
        for old, new in (("renew", "lease"), ("VRec11 { val: Rec11", "VRec10 { val: Rec10"),
                         ("| VRec11", "| VOther"), ("ok: Bool", "ok: Int"),
                         ("Rec10 { t:", "Rec11 { t:"), ("VRec10 { val: _v", "VRec11 { val: _v")):
            self.check(code=self.code.replace(old, new))


class QueueWitnessTests(unittest.TestCase):
    module = """---- MODULE Queues ----
CONSTANTS Sender, Readers, Pending
Tick == [t |-> "tick"]
Resume == [t |-> "resume"]
Start(i) == [t |-> "start", id |-> i]
====
"""
    code = """type Atom;
const SENDER: Atom;
const READERS: Set<Atom>;
const PENDING: Set<Atom>;

type UnionVal2 =
    | VRec1 { val: Rec1 }
    | VRec2 { val: Rec2 }

struct Rec1 { t: String, }
struct Rec2 { t: String, id: Atom, }
fn tick() -> Rec1 { Rec1 { t: "tick" } }
fn resume() -> Rec1 { Rec1 { t: "resume" } }
fn start(id: Atom) -> Rec2 { Rec2 { t: "start", id } }
""" + SOURCE.replace("history: Seq<Int>", "history: Set<UnionVal2>").replace(
        "probe { ", "probe {\n    type Atom = {p1, r1};\n    const SENDER = p1;\n"
        "    const READERS = {r1};\n    const PENDING = {};\n    "
    ).replace("; }", ";\n}")
    config = CONFIG + "CONSTANTS\nSender = p1\nReaders = {r1}\nPending = {}\n"

    def test_union_uses_tags_and_full_record_layouts(self):
        trace = json.loads(failure())["trace"]
        entries = [
            [],
            [{"VRec1": {"val": {"t": "tick"}}}],
            [{"VRec2": {"val": {"t": "start", "id": "p1"}}}],
        ]
        for frame, entry in zip(trace, entries):
            frame["state"]["history"] = entry
        ref = TRACE.replace('<<>>', '{}').replace('<<1, 2>>', '{[t |-> "tick"]}')
        ref = ref.replace('<<1, 2, 2>>', '{[t |-> "start", id |-> p1]}')

        def verdict(reference=ref, code=self.code, config=self.config, source=self.module):
            return classify(12, reference, 12, failure(trace=trace), code=code, config=config,
                            source=source)["status"]

        self.assertEqual(verdict(), "witness-match")
        for change in (
            dict(reference=ref.replace('"tick"', '"resume"')),
            dict(reference=ref.replace("id |-> p1", "id |-> r1")),
            dict(code=self.code.replace("SENDER = p1", "SENDER = r1")),
            dict(config=self.config.replace("Pending = {}", "Pending = {r1}")),
            dict(config=self.config + "p1 = p2\n"),
            dict(source=self.module.replace("Pending", "Pending, p1")),
            dict(source=self.module.replace("id |->", "name |->")),
            dict(source=self.module.replace('"resume"', '"other"')),
            dict(code=self.code.replace("VRec1", "VRec2")),
        ):
            self.assertEqual(verdict(**change), "same-failure-class-review", change)
        entries[2][0]["VRec2"]["val"]["t"] = "tick"
        self.assertEqual(verdict(ref.replace('"start"', '"tick"')), "same-failure-class-review")
