"""Compare exhaustive sTLA+ and Spock runs before including them in timings."""

import json
import math
import re

if __package__:
    from .witness_constants import _module_body, configuration_text, finite_binding, literal_overrides
    from .witness_values import Schema, enum_labels, same_value
else:
    from witness_constants import _module_body, configuration_text, finite_binding, literal_overrides
    from witness_values import Schema, enum_labels, same_value

EXIT = {"ok": 0, "deadlock": 11, "invariant": 12, "property": 13, "step_property": 13}
REPLAYED = {
    "replayed-witness": 12, "replayed-deadlock": 11, "replayed-lasso": 13,
    "replayed-early-witness": 11, "replayed-early-invariant": 12,
}
UNREDUCED = {11: "unreduced-deadlock", 12: "unreduced-invariant"}
CONFIRMED = ("clean-match", "witness-match", "early-witness", "controlled-invariant",
             "controlled-pluscal", "controlled-declarations", "controlled-deadlock", *UNREDUCED.values(), *REPLAYED)
SUCCESS = "Model checking completed. No error has been found."
NUMBER = r"(?:\d{1,3}(?:,\d{3})+|\d+)"
# Ignore TLC's periodic progress lines. Only the final summary measures the graph.
COUNTS = re.compile(
    rf"^({NUMBER}) states generated, ({NUMBER}) distinct states found, "
    rf"({NUMBER}) states left on queue\.$",
    re.MULTILINE,
)
DEPTH = re.compile(
    rf"^The depth of the complete state graph search is ({NUMBER})\.$", re.MULTILINE
)
# SANY emits a block headed "*** Warnings: N" for duplicate declarations.
# Runtime warnings typically use the singular "Warning:" form.
WARNING = re.compile(r"warnings?[ \t]*:", re.IGNORECASE)
LIMIT = re.compile(
    r"outofmemoryerror|out of (?:available )?memory|memory allocation .*failed|"
    r"stack overflow|stackoverflowerror|stopped after |timed out|timeout exceeded",
    re.IGNORECASE,
)


def _summary(text: str) -> dict:
    counts, depth = COUNTS.findall(text), DEPTH.findall(text)
    if len(counts) != 1 or len(depth) != 1:
        return {}
    values = (*counts[0], depth[0])
    if any(len(n) > 26 for n in values):
        return {}
    generated, distinct, queued, level = (int(n.replace(",", "")) for n in values)
    return dict(
        ref_generated=generated, ref_distinct=distinct, ref_depth=level, ref_queue=queued
    )


def _unique(items):
    result = dict(items)
    if len(items) != len(result):
        raise ValueError("duplicate report key")
    return result


def _invalid_number(value):
    raise ValueError(f"non-finite report number {value}")


def _json_documents(text: str):
    """Every JSON value in `text`, in order. Whitespace between values is ignored."""
    decoder = json.JSONDecoder(object_pairs_hook=_unique, parse_constant=_invalid_number)
    index, values, length = 0, [], len(text)
    while index < length:
        while index < length and text[index] in " \t\r\n":
            index += 1
        if index == length:
            break
        value, index = decoder.raw_decode(text, index)
        values.append(value)
    return values


def _stderr_note(value) -> bool:
    """A `--json` stderr note, not an actual report.

    `spock check --json` writes notes with exactly these fields. A report has
    `outcome` and must not be skipped, even if a later field is named `kind`.
    """
    if not isinstance(value, dict) or set(value) != {"version", "kind", "spec", "model", "message"}:
        return False
    model = value["model"]
    return (
        type(value["version"]) is int
        and value["version"] == 1
        and value["kind"] == "note"
        and isinstance(value["spec"], str)
        and isinstance(value["message"], str)
        and (model is None or isinstance(model, str))
    )


def load_check(check: str):
    """The one actual report in a `spock check --json` log.

    Stdout is the report. Stderr notes are separate JSON lines. Runners that
    merge the streams, including this harness, therefore pass JSON lines, not
    one JSON document. Notes anywhere in that stream are ignored. Zero reports,
    two reports, a diagnostic, or any other extra value is rejected.
    """
    reports = [doc for doc in _json_documents(check) if not _stderr_note(doc)]
    if len(reports) != 1:
        raise ValueError("expected one check report")
    return reports[0]


# Keep this recognizer deliberately narrow. JSON alone cannot distinguish
# sets, tuples, maps or enum labels, so use the generated State field types.
# A concrete path proves witness agreement, never exhaustive search parity.
FAILURE = re.compile(
    r"^Error: (?:Invariant ([A-Za-z_]\w*) is violated\.\n|Deadlock reached\.\n"
    r'("[^"\\\x00-\x1f]*"  (?:TRUE|FALSE)\n)?)'
    r"Error: The behavior up to this point is:\n",
    re.MULTILINE,
)
INITIAL_FAILURE = re.compile(
    r"^Error: Invariant ([A-Za-z_]\w*) is violated by the initial state:\n"
    r"(.+)\n\nFinished in \d+s at \(\d{4}-\d\d-\d\d \d\d:\d\d:\d\d\)\n?\Z",
    re.MULTILINE | re.DOTALL,
)
STEP_FAILURE = re.compile(
    r"^Error: Action property ([A-Za-z_]\w*) is violated\.\n"
    r"Error: The behavior up to this point is:\n",
    re.MULTILINE,
)
TEMPORAL_FAILURE = re.compile(
    r"^Error: Temporal property ([A-Za-z_]\w*) was violated\.\n\n"
    r"Error: The following behavior constitutes a counter-example:\n\n",
    re.MULTILINE,
)
CLOSURE = re.compile(
    r"^(?:State (\d+): Stuttering\n"
    r"|Back to state (\d+): <([A-Za-z_]\w*) line \d+, col \d+ to line \d+, "
    r"col \d+ of module \w+>\n\n)"
    r"Finished checking temporal properties in [^\n]+ at [^\n]+\n\Z",
    re.MULTILINE,
)
STATE = re.compile(
    r"^State (\d+): <(Initial predicate|[^\n]+ line \d+, col \d+ to line \d+, "
    r"col \d+ of module \w+)>$", re.MULTILINE
)


def _snake(name: str) -> str:
    # Match the importer's ASCII casing rules, including CASBeforeWrite.
    return re.sub(r"(?<=[a-z])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])", "_", name).lower()


# Keep in sync with spock_migrate::infer::escape_spock_keyword.
FIELD_KEYWORDS = {
    "in": "input", "as": "as_v", "self": "p", "type": "kind", "match": "matched", "let": "let_v",
    "fn": "fn_v", "action": "act", "model": "mdl", "spec": "spc", "struct": "strct",
    "impl": "imp", "trait": "trt", "const": "cst", "use": "used", "any": "any_v",
    "all": "all_v", "exists": "exists_v", "choose": "chosen", "require": "req",
    "if": "if_v", "else": "else_v", "for": "for_v", "true": "true_v", "false": "false_v",
    "init": "init_v",
}


def _field_name(name):
    # TLA+ permits identifiers that are keywords in Spock. Mirror the
    # importer's escaping and still require a one-to-one match in every state.
    key = _snake(name)
    return FIELD_KEYWORDS.get(key, key)


def _configured(target, config: str, code: str, source: str, labels, kind, extension, finite=None) -> bool:
    """Exclude projections, overrides, symmetry and ambiguous target names."""
    cfg = configuration_text(config)
    if not cfg.strip() or re.search(r"\b(?:SYMMETRY|VIEW|ALIAS)\b", cfg):
        return False
    if "<-" in cfg and finite is None and not literal_overrides(cfg, source, code, labels, extension):
        return False
    if re.search(r"\bsymmetry\b", code):
        return False
    if len(re.findall(r"^model\s+\w+\s*\{", code, re.MULTILINE)) != 1:
        return False
    model = re.search(r"^model probe \{(.*)\}\s*\Z", code, re.MULTILINE | re.DOTALL)
    if not model or re.search(r"\b(?:symmetry|view)\s*=", model[1]):
        return False
    if target is None:
        return not (
            re.search(r"\bCHECK_DEADLOCK\s+FALSE\b", cfg)
            or re.search(r"\bdeadlock\s*=\s*false\b", model[1])
        )

    # Only accept the ordinary ASCII case conversion, with a unique inverse
    # among the configured names. Do not guess at prefixed or renamed targets.
    name = _snake(target)
    names = re.findall(r"\b[A-Za-z_]\w*\b", cfg)
    if [n for n in names if _snake(n) == name] != [target]:
        return False
    directive, other = r"INVARIANTS?", r"PROPERT(?:Y|IES)"
    if kind in ("property", "step_property"):
        directive, other = other, directive
    declarations = re.split(
        rf"\b(?:INIT|NEXT|SPECIFICATION|CONSTANTS?|{other}|"
        r"CHECK_DEADLOCK|(?:ACTION_)?CONSTRAINTS?)\b", cfg
    )
    if not any(
        re.search(rf"\b{directive}\s+(?:\w+\s+)*{target}\b", d)
        for d in declarations
    ):
        return False
    section = {"property": "properties", "step_property": "step_properties"}.get(kind, "invariants")
    sections = re.findall(rf"\b{section}\s*=\s*\[([^\]]*)\]", model[1])
    if len(sections) != 1:
        return False
    entries = [i.strip() for i in sections[0].split(",")]
    return entries.count("State::" + name) == 1


def _compare_states(states, report, code, labels, config, source, migration, extension, finite) -> str | None:
    trace = report["trace"]
    try:
        schema = Schema(code, labels, config, source, migration, _snake, extension, finite)
        fields = schema.fields("State")
    except (ValueError, RecursionError):
        return "state-schema"
    if "back_step" in report and not schema.valid_transition(**report["back_step"]):
        return "closure"
    record_names = {}
    raw_names = None
    for i, (assignment, frame) in enumerate(zip(states, trace, strict=True)):
        if (
            not isinstance(frame, dict)
            or set(frame) != {"state", "action", "args"}
            or not isinstance(frame["args"], list)
            or (i == 0 and (frame["action"] is not None or frame["args"]))
            or (i and not schema.valid_transition(frame["action"], frame["args"]))
            or not isinstance(frame["state"], dict)
            or frame["state"].keys() != fields.keys()
        ):
            return "state-schema"
        # TLC indents wrapped record fields. Keep them with the assignment.
        lines = re.split(r"\n(?![ \t])", assignment.strip("\n"))
        seen = {}
        for line in lines:
            entry = re.fullmatch(r"(?:/\\ )?([A-Za-z_]\w*) = (.+)", line, re.DOTALL)
            if not entry:
                return "state-format"
            field = _field_name(entry[1])
            if field in seen or field not in fields:
                return "state-schema"
            seen[field] = entry[1]
            value, ty = frame["state"][field], fields[field]
            if not same_value(entry[2], value, ty, record_names, _field_name):
                return "state-value"
        if seen.keys() != fields.keys() or (raw_names is not None and raw_names != seen):
            return "state-schema"
        raw_names = seen
    return None


def _same_loop(report, closing):
    """TLC state numbers start at one, Spock's loop index starts at zero."""
    index = report.get("back_to")
    if closing is None or type(index) is not int or not 0 <= index < len(report["trace"]):
        return False
    if closing[1] is not None:
        return (
            index == len(report["trace"]) - 1
            and closing[1] == str(index + 2)
            and "back_step" not in report
        )
    return closing[2] == str(index + 1) and report.get("back_step") == {
        "action": "State::" + _snake(closing[3]), "args": [],
    }


def _separate_print_output(body, prefix, source, code):
    # TLC may re-evaluate Init while reconstructing the trace. Recognize
    # only an exact repetition of its literal Print output after the last
    # state. Never skip arbitrary text or lines within an assignment.
    states, sep, suffix = body.partition('\n\n"')
    if not sep:
        return body
    output = '"' + suffix
    line = re.match(r'("[^"\\\x00-\x1f]*")  (TRUE|FALSE)\n', output)
    if (not line or output != line[0] * (len(output) // len(line[0]))
            or prefix.count("Computing initial states...\n" + output + "Finished computing initial states: ") != 1):
        return body
    module = _module_body(source) or ""
    literal, value = re.escape(line[1]), line[2]
    if (not re.search(r"^EXTENDS[ \t]+TLC(?:, (?:Naturals|Integers|Sequences|FiniteSets))*[ \t]*$", module, re.MULTILINE)
            or len(re.findall(r"\bPrint\b", module)) != 1
            or not re.search(rf"\bPrint\(\s*{literal}\s*,\s*{value}\s*\)", module)):
        return body
    lowered = rf"^ +let _print_args = \({literal}, {value.lower()}\);\n +_print_args\.1$"
    if len(re.findall(lowered, code, re.MULTILINE)) != 1:
        return body
    return states + "\n\n"


def _witness(result, report, reference, migration, code, config, source, extension) -> str | None:
    """Return a reason for manual review, or None for an identical trace or lasso."""
    trace = report["trace"]
    result["trace_length"] = len(trace)
    kind = result["kind"]
    pattern = {"step_property": STEP_FAILURE, "property": TEMPORAL_FAILURE}.get(kind, FAILURE)
    header = pattern.search(reference)
    if header is None and kind in ("property", "step_property"):
        return "temporal"
    initial = INITIAL_FAILURE.search(reference) if kind == "invariant" else None
    if initial is not None:
        header = initial
    if header is None or len(re.findall(r"^Error:", reference, re.MULTILINE)) != (1 if initial else 2):
        return "failure-header"
    target = header[1]
    result["ref_target"] = target
    expected = {"kind": "deadlock"}
    if target:
        expected = {"kind": "invariant" if pattern is FAILURE else kind, "name": "State::" + _snake(target)}
    result["target_match"] = report["outcome"] == expected
    if not result["target_match"]:
        return "target"
    if (
        WARNING.search(reference)
        or "diagnostics:" in migration
        or "TODO" in code
        or SUCCESS in reference
        or "Exception " in reference
        or "\ufffd" in reference
    ):
        return "diagnostics"
    try:
        labels = enum_labels(migration, code, _unique)
    except (ValueError, RecursionError):
        return "diagnostics"
    finite = finite_binding(configuration_text(config), source, code, extension) if extension else None
    if not _configured(target, config, code, source, labels, kind, extension, finite):
        return "configuration"
    if (
        report.get("passed") is not False
        or report.get("expectation_matched") is not False
        or report.get("expected") != "ok"
        or (kind != "property" and ("back_to" in report or "back_step" in report))
        or (kind == "step_property" and len(trace) < 2)
    ):
        return "incomplete"
    if initial:
        # TLC stops before printing a graph summary. This path certifies one
        # initial state and supplies no graph metrics or timing baseline.
        if (
            reference.splitlines().count("Computing initial states...") != 1
            or reference.index("Computing initial states...") > initial.start()
            or COUNTS.search(reference) or DEPTH.search(reference)
            or len(trace) != 1
            or any(result[field] != 1 for field in ("depth", "generated", "distinct"))
        ):
            return "incomplete"
        result["ref_trace_length"] = 1
        return _compare_states([initial[2]], report, code, labels, config, source, migration, extension, finite)
    if "ref_depth" not in result or result["ref_queue"] > result["ref_distinct"]:
        return "incomplete"
    # A lasso can be longer than the search depth. Require the same
    # completed finite graph summary and verify the closing edge separately.
    if kind == "property" and (
        result["ref_queue"] != 0
        or result["depth"] < 1
        or any(result[k] != result["ref_" + k] for k in ("depth", "generated", "distinct"))
    ):
        return "incomplete"
    # In BFS an invariant fails on discovery. A deadlock fails on expansion,
    # by which time siblings may already have generated one more level.
    max_depth = len(trace) + (result["kind"] == "deadlock")
    for prefix in ("", "ref_"):
        level = result[prefix + "depth"]
        if kind != "property" and not len(trace) <= level <= max_depth:
            return "incomplete"
        if not level <= result[prefix + "distinct"] <= result[prefix + "generated"]:
            return "incomplete"
    summary = COUNTS.search(reference)
    depth = DEPTH.search(reference)
    if (
        reference[summary.end():depth.start()] != "\n"
        or not re.fullmatch(r"\nFinished in [^\n]+ at \([^\n]+\)\n?", reference[depth.end():])
    ):
        return "incomplete"
    body = reference[header.end():summary.start()]
    if kind in ("deadlock", "invariant"):
        states = _separate_print_output(body, reference[:header.start()], source, code)
        # TLC may also print while reconstructing the deadlock. Require
        # exactly the same authenticated output before and after the path.
        if kind == "deadlock" and header[2] and states + header[2] != body:
            return "failure-header"
        body = states
    if kind == "property":
        closing = CLOSURE.search(body)
        if not _same_loop(report, closing):
            return "closure"
        body = body[:closing.start()]
    headers = list(STATE.finditer(body))
    result["ref_trace_length"] = len(headers)
    if len(headers) != len(trace) or headers[0].start() != 0:
        return "length"
    states = []
    for i, ref in enumerate(headers):
        if ref[1] != str(i + 1) or (ref[2] == "Initial predicate") != (i == 0):
            return "numbering"
        end = headers[i + 1].start() if i + 1 < len(headers) else len(body)
        states.append(body[ref.end():end])
    return _compare_states(states, report, code, labels, config, source, migration, extension, finite)


def _deferred_properties(report, reference, code, config):
    """Identify the exact set that neither safety counterexample settles."""
    if report["outcome"]["kind"] not in ("invariant", "deadlock", "step_property"):
        return False
    # A temporal *branch* is not necessarily one property. Require the setup
    # notice before safety exploration, and no temporal checking or verdict.
    notices = re.findall(
        r"^Implied-temporal checking--satisfiability problem has [1-9]\d* branches\.$",
        reference, re.MULTILINE,
    )
    if len(notices) != 1 or reference.find(notices[0]) >= reference.find("\nError:"):
        return False
    rest = reference.replace(notices[0], "")
    if re.search(r"\b(?:temporal|liveness)\b", rest, re.IGNORECASE):
        return False

    # Compare all configured properties, including actions checked during BFS.
    # Reject name collisions or a partially migrated list. Only the Temporal
    # functions may appear in unchecked, never the failing action or invariant.
    cfg = configuration_text(config)
    sections = re.split(
        r"\b(PROPERT(?:Y|IES)|INIT|NEXT|SPECIFICATION|CONSTANTS?|INVARIANTS?|"
        r"CHECK_DEADLOCK|(?:ACTION_)?CONSTRAINTS?)\b", cfg
    )
    names = []
    for heading, body in zip(sections[1::2], sections[2::2]):
        if heading in ("PROPERTY", "PROPERTIES"):
            entries = body.split()
            if not entries or any(not re.fullmatch(r"[A-Za-z_]\w*", n) for n in entries):
                return False
            names.extend("State::" + _snake(n) for n in entries)
    if not names or len(set(names)) != len(names):
        return False
    # No other configured identifier may collapse onto a property name.
    identifiers = ["State::" + _snake(n) for n in re.findall(r"\b[A-Za-z_]\w*\b", cfg)]
    if any(identifiers.count(n) != 1 for n in names):
        return False
    model = re.search(r"^model probe \{(.*)\}\s*\Z", code, re.MULTILINE | re.DOTALL)
    if not model:
        return False
    declared = []
    for section in ("properties", "step_properties"):
        matches = re.findall(rf"\b{section}\s*=\s*\[([^\]]*)\];", model[1])
        if not matches and section == "step_properties":
            continue
        if len(matches) != 1:
            return False
        entries = [item.strip() for item in matches[0].strip().removesuffix(",").split(",")]
        if section == "properties":
            if report["unchecked"] != entries:
                return False
            for item in entries:
                if not re.fullmatch(r"State::[A-Za-z_]\w*", item):
                    return False
                name = item.removeprefix("State::")
                signature = rf"^    fn {name}\(\) -> Temporal \{{"
                if len(re.findall(signature, code, re.MULTILINE)) != 1:
                    return False
        declared.extend(entries)
    return sorted(declared) == sorted(names)


def classify(
    stla_exit: int,
    reference: str,
    spock_exit: int,
    check: str,
    *,
    migration: str = "",
    code: str = "",
    config: str = "",
    source: str = "",
    extension: str = "",
) -> dict:
    """Return a verdict and graph counts for one model named probe.

    `check` may be one JSON report or JSON lines: the report plus stderr notes
    from `spock check --json` (a GPU fallback or a cache hit). A note is not a
    second report. Call after successful import. Pass the importer log and
    generated source to quarantine diagnostics and placeholders. Both streams
    must be from the same
    configuration. Supply the original TLC config for finite trace checks.
    Provide the original module for literal constant overrides and
    constant_extension(case, root) for any pinned direct dependency.
    Only complete matching searches can enter timings.
    """
    reference = reference.replace("\r\n", "\n")
    result = _summary(reference)

    def verdict(status):
        return dict(result, status=status, eligible=status == "clean-match")

    if stla_exit in (1, 124, 125, 126, 127) or stla_exit < 0 or LIMIT.search(reference):
        return verdict("reference-incomplete")
    if spock_exit < 0 or spock_exit in (124, 125, 126, 127) or LIMIT.search(check):
        return verdict("check-incomplete")

    try:
        report = load_check(check)
    except (ValueError, RecursionError):
        return verdict("invalid-report")
    if (
        not isinstance(report, dict)
        or type(report.get("version")) is not int
        or report["version"] != 1
        or report.get("model") != "probe"
        or report.get("spec", "probe.spock") != "probe.spock"
        or type(report.get("seconds", 0)) not in (int, float)
        or not 0 <= report.get("seconds", 0) < math.inf
        or not isinstance(report.get("outcome"), dict)
    ):
        return verdict("invalid-report")
    outcome = report["outcome"]
    kind = outcome.get("kind")
    if not isinstance(kind, str):
        return verdict("invalid-report")
    result.update(kind=kind, target=outcome.get("name"))
    for field in ("distinct", "generated", "depth"):
        value = report.get(field)
        if type(value) is not int or value < 0:
            return verdict("invalid-report")
        result[field] = value

    if report.get("unchecked") != []:
        if (
            kind in EXIT and EXIT[kind] == spock_exit == stla_exit
            and isinstance(report.get("unchecked"), list) and report["unchecked"]
            and isinstance(report.get("trace"), list) and report["trace"]
            and _deferred_properties(report, reference, code, config)
        ):
            result["unchecked"] = report["unchecked"]
            reason = _witness(result, report, reference, migration, code, config, source, extension)
            if reason is None:
                return verdict("early-witness")
            result["witness_review"] = reason
        return verdict("unchecked")
    if kind == "error":
        return verdict("evaluation-error-review")
    if kind not in EXIT or spock_exit != EXIT[kind]:
        return verdict("unexpected-status")
    if stla_exit != 0:
        if kind == "ok":
            return verdict("unexpected-success")
        if stla_exit != spock_exit:
            return verdict("different-failure")
        if not isinstance(report.get("trace"), list) or not report["trace"]:
            return verdict("missing-witness")
        reason = _witness(result, report, reference, migration, code, config, source, extension)
        if reason is None:
            return verdict("witness-match")
        result["witness_review"] = reason
        return verdict("same-failure-class-review")

    if (
        reference.splitlines().count(SUCCESS) != 1
        or re.search(r"^Error:|^Exception ", reference, re.MULTILINE)
        or result.get("ref_queue") != 0
        or not re.search(
            r"\nFinished in \d+s at \(\d{4}-\d\d-\d\d \d\d:\d\d:\d\d\)\n?\Z", reference
        )
        or not (reference.index(SUCCESS) < COUNTS.search(reference).start()
                < DEPTH.search(reference).start())
    ):
        return verdict("reference-incomplete")
    if kind != "ok":
        return verdict("unexpected-violation")
    for field in ("distinct", "depth", "generated"):
        if result[field] != result["ref_" + field]:
            return verdict(field + "-difference")
    if (
        outcome != {"kind": "ok"}
        or "back_to" in report or "back_step" in report
        or report.get("passed") is not True
        or report.get("expectation_matched") is not True
        or report.get("expected") != "ok"
        or report.get("trace") != []
        or not 0 < result["depth"] <= result["distinct"] <= result["generated"]
    ):
        return verdict("incomplete")
    if WARNING.search(reference) or "diagnostics:" in migration or "TODO" in code:
        return verdict("warnings-review")
    return verdict("clean-match")
