"""Ask sTLA+ to reproduce a different counterexample.

Restrict safety paths with state or step filters. Temporal replay instead
conjoins a liveness requirement to the entire original specification.
Replays never earn timing credit or establish a successful search.
"""
from dataclasses import dataclass
import json
from pathlib import Path
import re
import tempfile

if __package__:
    from .deadlock_replay import CONFIG, DeadlockPath, parse_spec, restrict_initial, wrapper
    from .compare import _field_name, _snake, _unique, classify, load_check
    from .witness_values import Schema, enum_labels, from_json
    from .runner import invoke, populate
    from .witness_constants import configuration_text
else:
    from deadlock_replay import CONFIG, DeadlockPath, parse_spec, restrict_initial, wrapper
    from compare import _field_name, _snake, _unique, classify, load_check
    from witness_values import Schema, enum_labels, from_json
    from runner import invoke, populate
    from witness_constants import configuration_text

MODULE = "SpockWitnessReplay"
INITIAL_MODULE = "SpockInitialReplay"
LASSO_MODULE = "SpockWitnessLasso"
PREDICATE = "SpockWitnessFilter"
IDENT = r"[A-Za-z][A-Za-z0-9_]*"


def _names(names):
    groups = {}
    for name in names:
        groups.setdefault(_field_name(name), set()).add(name)
    return {n: next(iter(v)) for n, v in groups.items() if len(v) == 1}


def _literal(value, labels):
    if type(value) is bool:
        return "TRUE" if value else "FALSE"
    if type(value) is int and -(2**31) < value < 2**31:
        return str(value)
    if isinstance(value, str) and re.fullmatch(r"[a-zA-Z0-9 ._:/-]*", value):
        return '"' + value + '"'
    if type(value) is dict and value and value.keys() <= labels.keys():
        fields = []
        for name, item in value.items():
            text = _literal(item, {})
            if text is None:
                return None
            fields.append(f"{labels[name]} |-> {text}")
        return "[" + ", ".join(fields) + "]"
    return None


def _typed_literal(value, ty, labels, atoms=None):
    kind = ty[0]
    if kind == "atom" and atoms is not None:
        # Anonymous model values are not TLA+ names. Bind a fresh constant
        # in the replay module to the existing validated configuration value.
        atom = from_json(value, ty)
        if not re.fullmatch(IDENT, atom) or atom in ("TRUE", "FALSE"):
            return None
        return atoms.setdefault(atom, f"SpockWitnessValue{len(atoms)}")
    if kind in ("Bool", "Int", "Nat", "String"):
        return _literal(value, {})
    if kind in ("mixed", "shapes"):
        constructor, payload = next(iter(value.items()))
        return _typed_literal(payload["val"], ty[1][constructor], labels, atoms)
    if kind == "enum":
        # Constructor names need not have the spelling of the original strings.
        return _literal(json.loads(ty[1][value]), {})
    if kind in ("Set", "Seq", "tuple"):
        parts = []
        for i, item in enumerate(value):
            literal = _typed_literal(item, ty[i + 1 if kind == "tuple" else 1], labels, atoms)
            if literal is None:
                return None
            parts.append(literal)
        entries = ", ".join(parts)
        return "{" + entries + "}" if kind == "Set" else "<<" + entries + ">>"
    if kind == "record" and value and value.keys() <= labels.keys():
        fields = []
        for key, item in value.items():
            literal = _typed_literal(item, ty[2][key], labels, atoms)
            if literal is None:
                return None
            fields.append(f"{labels[key]} |-> {literal}")
        return "[" + ", ".join(fields) + "]"
    return None


def _project(name, value, ty, labels, schema, atoms=None):
    from_json(value, ty)  # Validate the exact JSON shape before rendering it.
    if ty[0] != "Map":
        text = _typed_literal(value, ty, labels, atoms)
        return f"({name} = {text})" if text is not None else None
    # Map values can have string, integer or tuple keys. Guard lookups by
    # exact domain equality so that unrelated states cannot cause errors.
    keys, checks = [], []
    for key, item in value:
        k = _typed_literal(key, ty[1], labels, atoms)
        # A bare model value is a usable TLA+ identifier only when
        # configured as its own constant, not just a domain element.
        if atoms is None and ty[1][0] == "atom" and re.fullmatch(IDENT, key):
            try:
                schema.require_identity(key)
            except ValueError:
                # Anonymous model values cannot appear as identifiers.
                # Project the set of record payloads, then require the
                # complete key/value association in the replayed trace.
                if ty[2][0] != "record" or name == "SpockReplayKey":
                    return None
                parts = [_typed_literal(v, ty[2], labels) for _, v in value]
                if not all(parts):
                    return None
                payloads = ", ".join(dict.fromkeys(parts))
                return (rf"({{{name}[SpockReplayKey] : SpockReplayKey \in DOMAIN {name}}}"
                        f" = {{{payloads}}})")
            k = key
        v = _typed_literal(item, ty[2], labels, atoms)
        if k is None or v is None:
            return None
        keys.append(k)
        checks.append(f"({name}[{k}] = {v})")
    domain = f"(DOMAIN {name} = {{" + ", ".join(keys) + "})"
    return "(" + " /\\ ".join([domain, *checks]) + ")"


@dataclass(frozen=True)
class LassoPath:
    states: list[str]
    atoms: dict[str, str]
    loop: int


def _lasso_wrapper(config, path):
    """Require a finite sequence of visits followed by a recurring loop state.

    Each added conjunct restricts behaviors of the original specification.
    Keep every transition, fairness clause and configured property intact.
    The verifier still checks the complete prefix, loop and closing step.
    """
    cfg = configuration_text(config)
    entry = re.compile(rf"^([ \t]*SPECIFICATION[ \t]+)({IDENT})[ \t]*$", re.M)
    match = entry.search(config)
    if (not match or entry.findall(config) != [match.groups()] or entry.findall(cfg) != [match.groups()]
            or len(re.findall(r"\b(?:INIT|NEXT|SPECIFICATION)\b", cfg)) != 1 or "<-" in cfg
            or re.search(r"\b(?:SpockWitness\w*|ALIAS|VIEW|SYMMETRY|(?:ACTION_)?CONSTRAINTS?)\b", cfg)):
        return None
    schedule = "[]<>" + path.states[-1]
    for state in reversed(path.states[1:path.loop]):
        schedule = f"<>({state} /\\ {schedule})"
    declarations = ""
    updated = entry.sub(r"\1SpockWitnessSpec", config)
    if path.atoms:
        declarations = "CONSTANTS " + ", ".join(path.atoms.values()) + "\n"
        updated += "\nCONSTANTS\n"
        updated += "".join(f"    {name} = {atom}\n" for atom, name in path.atoms.items())
    body = declarations + f"SpockWitnessSpec == {match[2]} /\\ {schedule}\n"
    return body, updated


def replay_status(result):
    if not result.get("target_match") or result.get("witness_review") not in ("state-value", "length"):
        return None
    if result.get("status") == "same-failure-class-review":
        if result.get("kind") == "property" and result["witness_review"] == "state-value":
            return "replayed-lasso"
        return {"invariant": "replayed-witness", "deadlock": "replayed-deadlock"}.get(result.get("kind"))
    if result.get("status") == "unchecked" and result.get("unchecked"):
        return {
            "deadlock": "replayed-early-witness", "invariant": "replayed-early-invariant",
        }.get(result.get("kind"))
    return None


def projection(result, check, reference, *, code="", migration="", config="", source="", extension=""):
    status = replay_status(result)
    if not status:
        return None
    lasso = status == "replayed-lasso"
    deadlock = result.get("kind") == "deadlock"
    fields = None
    try:
        report = load_check(check)
        if code:
            enums = enum_labels(migration, code, _unique)
            schema = Schema(code, enums, config, source, migration, _snake)
            fields = schema.fields("State")
    except (ValueError, RecursionError):
        return None
    if not isinstance(report, dict) or not isinstance(report.get("trace"), list):
        return None
    if deadlock and (not fields or report.get("outcome") != {"kind": "deadlock"}):
        return None
    if not 1 <= len(report["trace"]) <= 64:
        return None
    # Bound the size of the temporal tableau independently of safety replay.
    if lasso and (not fields or len(report["trace"]) > 12
                  or re.search(r"\b(?:SpockWitness\w*|TLCGet|TLCSet|RandomElement|RandomSubset|CHOOSE)\b", source)):
        return None
    atoms = {} if lasso else None
    names = _names(re.findall(rf"^(?:/\\ )?({IDENT}) = ", reference, re.MULTILINE))
    labels = _names(re.findall(rf"\b({IDENT}) +\|-> ", reference))
    states = []
    for frame in report["trace"]:
        if not isinstance(frame, dict) or not isinstance(frame.get("state"), dict):
            return None
        state = frame["state"]
        parts = []
        for v in sorted(names.keys() & state.keys()):
            if fields is not None:
                try:
                    clause = _project(names[v], state[v], fields[v], labels, schema, atoms)
                except (ValueError, KeyError, RecursionError):
                    return None
                if clause is not None:
                    parts.append(clause)
            else:
                literal = _literal(state[v], labels)
                if literal is not None:
                    parts.append(f"({names[v]} = {literal})")
        if not parts:
            return None
        states.append("(" + " /\\ ".join(parts) + ")")
    if lasso:
        loop = report.get("back_to")
        if type(loop) is not int or not 0 <= loop < len(states) or sum(map(len, states)) > 32768:
            return None
        return LassoPath(states, atoms, loop)
    path = "\n  \\/ ".join(dict.fromkeys(states))
    if len(path) > 131072:
        return None
    return DeadlockPath(path, states[-1]) if deadlock else path


def invariant_wrapper(source, config, predicate):
    """Conjoin a filter to original actions without introducing any edge."""
    parsed = parse_spec(source, config, invariant=True)
    if parsed is None or not isinstance(predicate, str):
        return None
    actions, fairness = parsed
    body = (
        f"SpockWitnessFilter ==\n  \\/ {predicate}\n"
        "SpockWitnessInit == Init /\\ SpockWitnessFilter\n"
        f"SpockWitnessStep == ({actions}) /\\ SpockWitnessFilter'\n"
        f"SpockWitnessSpec == SpockWitnessInit /\\ [][SpockWitnessStep]_vars{fairness}\n"
    )
    return body, CONFIG.sub(r"\1SpockWitnessSpec", config)


def replay(case, root, stla, seconds, predicate, dest, *, filter_steps=False):
    """Create the wrapper in a fresh directory with the pinned original inputs."""
    name = Path(case["module"]).stem
    if not re.fullmatch(IDENT, name):
        return None
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        populate(case, root, work)
        config = (work / Path(case["config"]).name).read_text()
        if re.search(r"\b(?:CONSTRAINTS?|ACTION_CONSTRAINTS?|VIEW|SYMMETRY|ALIAS)\b", config):
            return None
        if any(re.search(r"\b(?:SpockWitness\w*|SpockInitialReplay|TLCGet|TLCSet|RandomElement|RandomSubset)\b",
                         f.read_text(errors="replace")) for f in work.iterdir()):
            return None
        replay_name = LASSO_MODULE if isinstance(predicate, LassoPath) else MODULE
        module = f"---- MODULE {replay_name} ----\nEXTENDS {name}\n"
        if isinstance(predicate, LassoPath):
            wrapped = _lasso_wrapper(config, predicate)
            if not wrapped or filter_steps:
                return None
            body, cfg = wrapped
            module += body + "====\n"
        elif isinstance(predicate, DeadlockPath) or filter_steps:
            source = (work / Path(case["module"]).name).read_text()
            wrap = invariant_wrapper if filter_steps else wrapper
            wrapped = wrap(source, config, predicate)
            if wrapped is None and isinstance(predicate, DeadlockPath) and not filter_steps:
                wrapped = restrict_initial(config, predicate)
                replay_name = INITIAL_MODULE
                module = f"---- MODULE {replay_name} ----\nEXTENDS {name}\n"
            if wrapped is None:
                return None
            body, cfg = wrapped
            module += body + "====\n"
        else:
            module += f"{PREDICATE} ==\n  \\/ {predicate}\n====\n"
            cfg = f"{config}\nCONSTRAINT {PREDICATE}\n"
        for ext, text in [("tla", module), ("cfg", cfg)]:
            path = work / f"{replay_name}.{ext}"
            if path.exists():
                return None
            path.write_text(text)
            (dest / path.name).write_text(text)
        args = ["-Xmx4096m", "-Xss16m", "tlc", "-workers", "1", "-seed", "1",
                "-fp", "1", "-noTE", "-config", f"{replay_name}.cfg", f"{replay_name}.tla"]
        rc, _, log = invoke(stla, args, work, seconds, spock=False)
        (dest / "replay.log").write_text(log)
        return rc, log


def confirmed(original, replay_exit, replay_log, check_exit, check, **model):
    status = replay_status(original)
    if not status:
        return False
    if status == "replayed-lasso":
        if (replay_exit != 13 or check_exit != 13 or original.get("ref_queue") != 0
                or replay_log.splitlines().count(f"Semantic processing of module {LASSO_MODULE}") != 1):
            return False
        # Apply the same bounds and configuration exclusions to archived logs.
        path = projection(original, check, replay_log, **model)
        if not path or not _lasso_wrapper(model.get("config", ""), path):
            return False
    elif status in ("replayed-witness", "replayed-early-invariant"):
        if replay_exit != 12 or check_exit != 12:
            return False
    else:
        if replay_exit != 11 or check_exit != 11:
            return False
        lines = replay_log.splitlines()
        normal = lines.count(f"Semantic processing of module {MODULE}")
        initial = lines.count(f"Semantic processing of module {INITIAL_MODULE}")
        if normal + initial != 1:
            return False
        config = model.get("config", "")
        if initial:
            if restrict_initial(config, DeadlockPath("TRUE", "TRUE")) is None:
                return False
        elif parse_spec(model.get("source", ""), config) is None:
            return False
    second = classify(replay_exit, replay_log, check_exit, check, **model)
    if status == "replayed-lasso":
        for field in ("distinct", "generated", "depth", "trace_length"):
            if second.get(field) != original.get(field) or second.get(field) != original.get("ref_" + field):
                return False
    expected = "early-witness" if original.get("unchecked") else "witness-match"
    return (second["status"] == expected
            and second.get("unchecked") == original.get("unchecked")
            and second.get("ref_target") == original.get("ref_target"))
