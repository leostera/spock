"""Independent controls for warnings and reduced counterexamples."""

from hashlib import sha256
from pathlib import Path
import re
import tempfile

from compare import UNREDUCED, WARNING, _configured, _field_name, _unique, classify, load_check
from runner import execute, relative
from witness_constants import _BUILTINS, _module_body, configuration_text, finite_binding, named_literal
from witness_values import enum_labels

ADVISORY = re.compile(
    r"^Warning: The invariant ([A-Za-z_]\w*) is a constant-level formula "
    r"\(i\.e\., it contains no variables, primes, or temporal operators\) and evaluates to TRUE\. "
    r"To assert constant-level formulas in your spec, use ASSUME ConstInv\. "
    r"If you optionally want to give the assumption a name, write ASSUME YourAssumption == ConstInv "
    r"instead\. See https://explain\.tlapl\.us/assumptions-and-invariants for additional details\.\n"
    r"\(Use the -nowarning option to disable this warning\.\)\n",
    re.MULTILINE,
)
CONTROLS = {"positive": "=", "negative": "#"}


def _candidate(reference, model):
    notice = ADVISORY.search(reference)
    if (not notice or len(WARNING.findall(reference)) != 1
            or reference.find("Computing initial states...") < notice.end()):
        return None
    code, config, source = (model[k] for k in ("code", "config", "source"))
    migration = model["migration"]
    if (
        "diagnostics:" in migration or "TODO" in code or "<-" in configuration_text(config)
        or re.search(r"\b(?:SpockControl|spock_control)\b", source + config + code)
    ):
        return None
    target = notice[1]
    try:
        labels = enum_labels(migration, code, _unique)
    except (ValueError, RecursionError):
        return None
    if not _configured(target, config, code, source, labels, "invariant", ""):
        return None
    # Only replace an actual stand-alone invariant directive. Preserve every
    # other configured obligation, constant, action and bound verbatim.
    entry = rf"^([ \t]*INVARIANTS?\s+){target}[ \t]*$"
    if (len(re.findall(entry, config, re.MULTILINE)) != 1
            or len(re.findall(entry, configuration_text(config), re.MULTILINE)) != 1):
        return None
    field = re.search(r"^struct State \{\s+([A-Za-z_]\w*):", code, re.MULTILINE)
    if not field or _field_name(field[1]) != field[1]:
        return None
    return target, field[1], re.sub(entry, r"\1SpockControl", config, flags=re.MULTILINE)


def _variant(source, target, variable, operator):
    footer = re.search(r"^={4,}[ \t]*$", source, re.MULTILINE)
    if not footer:
        return None
    declaration = f"SpockControl == {target} /\\ ({variable} {operator} {variable})\n"
    return source[:footer.start()] + declaration + source[footer.start():]


def _stage(case, root, folder, source, config):
    derived = case | {"files": case["files"].copy()}
    for path, digest in case["files"].items():
        rel = relative(case["project"]) / relative(path)
        data = (root / rel).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"source mismatch for {path}")
        if path == case["module"]:
            data = source.encode()
        elif path == case["config"]:
            data = config.encode()
        out = folder / rel
        out.parent.mkdir(exist_ok=True, parents=True)
        out.write_bytes(data)
        derived["files"][path] = sha256(data).hexdigest()
    return derived


def check_advisory(case, root, spock, seconds, original, reference, model, *,
                   stla=None, dest=None, captured=None, spock_gib=4, deadlock_check=None):
    """Run live and save logs, or recheck both controls against archived logs."""
    positive = 0
    if deadlock_check is not None:
        if (original.get("status") != "same-failure-class-review"
                or original.get("kind") != "deadlock" or original.get("witness_review") != "diagnostics"
                or not _exact_deadlock(ADVISORY.sub("", reference, count=1), deadlock_check, model)):
            return None
        positive = 11
    elif original.get("status") != "warnings-review":
        return None
    candidate = _candidate(reference, model)
    if not candidate or (stla is None) == (captured is None):
        return None
    target, variable, config = candidate
    for label, operator in CONTROLS.items():
        source = _variant(model["source"], target, variable, operator)
        if source is None:
            return None
        with tempfile.TemporaryDirectory() as tmp:
            staging = Path(tmp)
            derived = _stage(case, root, staging, source, config)
            if stla is not None:
                rc, _, log, _ = execute(derived, staging, stla, "reference", seconds)
            else:
                rc, log = (positive if label == "positive" else 12), captured[label]
            # The archived regression suite alone uses the trusted local CLI.
            imp, _, migration, code = execute(
                derived, staging, spock, "migrate", seconds, sandbox=stla is not None,
            )
            if imp != 0 or not code:
                return None
            exit_code, _, check, _ = execute(
                derived, staging, spock, "check", seconds, code, spock_gib=spock_gib,
                sandbox=stla is not None,
            )
        if dest is not None:
            for suffix, text in (("tla", source), ("cfg", config), ("log", log),
                                 ("spock", code), ("migration", migration), ("check", check)):
                (dest / f"{label}.{suffix}").write_text(text)
        variant = dict(code=code, migration=migration, config=config, source=source)
        result = classify(rc, log, exit_code, check, **variant)
        if label == "positive":
            if rc != positive or exit_code != positive:
                return None
            if positive == 11:
                if (not _exact_deadlock(log, deadlock_check, variant)
                        or not _exact_deadlock(log, check, variant)):
                    return None
            elif result["status"] != "clean-match":
                return None
            if any(result[k] != original[k] for k in ("generated", "distinct", "depth")):
                return None
        elif (result["status"] != "witness-match" or result.get("ref_target") != "SpockControl"
              or result["trace_length"] != 1 or result["depth"] != 1):
            return None
    return target


SYMMETRY = re.compile(r"^[ \t]*SYMMETRY[ \t]+[a-zA-Z_]\w*[ \t]*$", re.MULTILINE)


def _unreduced(config):
    """Delete exactly one standalone directive. Reject ambiguous config text."""
    cfg = configuration_text(config)
    pattern = SYMMETRY
    if (not cfg or re.search(r"\b(?:VIEW|ALIAS)\b|<-", cfg)
            or len(re.findall(r"\bSYMMETRY\b", cfg)) != 1
            or len(pattern.findall(config)) != 1 or len(pattern.findall(cfg)) != 1):
        return None
    result = pattern.sub("", config)
    if re.search(r"\bSYMMETRY\b", configuration_text(result)):
        return None
    return result


def _empty_operator(case, root, spock, seconds, model, sandbox):
    """Confirm a single empty-set override by re-importing literal empty domains.

    Only direct calls to one imported unary operator as an existential
    domain may be replaced. Use the same complete pinned module group.
    """
    override = re.compile(r"^[ \t]*([A-Za-z]\w*)[ \t]+<-[ \t]+([A-Za-z]\w*)[ \t]*$", re.M)
    cfg = model["config"]
    pairs = override.findall(cfg)
    if (len(pairs) != 1 or override.findall(configuration_text(cfg)) != pairs
            or configuration_text(cfg).count("<-") != 1):
        return None
    config = SYMMETRY.sub("", cfg)
    plain = _unreduced(override.sub("", cfg))
    if not plain or override.sub("", config) != plain:
        return None
    name, target = pairs[0]
    source = model["source"]
    child = _module_body(source) or ""
    dependency = re.match(r"\s*EXTENDS (\w+), TLC\n", child)
    empty = rf"^{target}\([A-Za-z]\w*\) == \{{\}}\n(?=[A-Za-z]\w*(?:\([^\n()]*\))? ==)"
    if (not dependency or not re.search(empty, child, re.M)
            or len(re.findall(rf"\b{target}\b", child)) != 1):
        return None
    modules = [p for p in case["files"] if p.endswith(".tla")]
    imported = [p for p in modules if Path(p).stem == dependency[1]]
    if len(imported) != 1 or any(Path(p).stem in _BUILTINS for p in modules):
        return None
    call = re.compile(rf"(?<=\\in ){name}\(([A-Za-z]\w*)\)(?= :)")
    with tempfile.TemporaryDirectory() as tmp:
        staging = Path(tmp)
        derived = _stage(case, root, staging, source, cfg)
        if derived["files"] != case["files"]:
            return None
        folder = staging / case["project"]
        parent = (folder / imported[0]).read_text()
        body = _module_body(parent) or ""
        declaration = rf"^-{{4,}} MODULE {dependency[1]} -{{4,}}$"
        if (not re.search(declaration, parent, re.M)
                or not re.match(r"\s*EXTENDS Naturals, FiniteSets, Sequences\n", body)
                or len(re.findall(rf"^{name}\([A-Za-z]\w*\) ==\s*$", body, re.M)) != 1
                or re.search(r"\b(?:INSTANCE|LOCAL)\b", child + body)
                or len(re.findall(r"\bEXTENDS\b", child + body)) != 2):
            return None
        # Require every original call to appear in the simple quantified form.
        arguments = call.findall(child + body)
        quantified = re.findall(rf"\\E [A-Za-z]\w* \\in {name}\(([A-Za-z]\w*)\) :", child + body)
        if (not arguments or arguments != quantified or call.findall(source + parent) != arguments
                or len(re.findall(rf"\b{name}\b", child + body)) != len(arguments) + 1
                or any(not re.search(rf"^[ \t]*{arg} = \{{\w+(?:, \w+)*\}}$", plain, re.M)
                       for arg in set(arguments))):
            return None
        inline = dict(model, source=call.sub("{}", source), extension=call.sub("{}", parent), config=plain)
        for file, part in ((case["module"], "source"), (imported[0], "extension"), (case["config"], "config")):
            data = inline[part].encode()
            (folder / file).write_bytes(data)
            derived["files"][file] = sha256(data).hexdigest()
        rc, _, notes, code = execute(derived, staging, spock, "migrate", seconds, sandbox=sandbox)
        if rc or code != model["code"] or notes != model["migration"]:
            return None
    return config, inline


def _finite_symmetry_model(model):
    """Identify only a permutation of the complete literal actor domain.

    The wrapper assigns a uniform integer to each actor. Authenticate the
    finite assignments and the precise domain before stripping either
    directive for a second migration.
    """
    if not model.get("extension"):
        return None
    pattern = re.compile(r"^SYMMETRY(?:[ \t]+|\n[ \t]+)([A-Za-z_]\w*)[ \t]*\n", re.M)
    names = pattern.findall(model["config"])
    if len(names) != 1 or pattern.findall(configuration_text(model["config"])) != names:
        return None
    config = pattern.sub("", model["config"])
    cfg = configuration_text(config)
    plain = dict(model, config=config)
    mapping = re.compile(r"^    symmetry = \[([A-Z_]\w*)\];\n(?=^}\s*\Z)", re.M)
    domains = mapping.findall(model["code"])
    if len(domains) != 1:
        return None
    plain["code"] = mapping.sub("", model["code"])
    binding = finite_binding(cfg, model["source"], plain["code"], model["extension"],
                             uniform=True)
    if not binding or domains != [binding.domain] or len(binding.atoms) < 2:
        return None
    targets = re.findall(rf"\b{binding.domain}\s*<-\s*([A-Za-z]\w*)", cfg)
    symmetry = named_literal(model["source"], names[0])
    if len(targets) != 1 or symmetry != f"Permutations({targets[0]})":
        return None
    return plain


def _exact_deadlock(reference, check, model):
    result = classify(11, reference, 11, check, **model)
    return (result["status"] == "witness-match"
            and all(result[k] == result["ref_" + k] for k in ("distinct", "generated", "depth")))


def _finite_symmetry_control(case, root, spock, seconds, reference, check, model,
                             stla, dest, captured, spock_gib):
    plain = _finite_symmetry_model(model)
    if not plain or not _exact_deadlock(reference, check, plain):
        return False
    with tempfile.TemporaryDirectory() as tmp:
        staging = Path(tmp)
        derived = _stage(case, root, staging, model["source"], plain["config"])
        rc, _, notes, code = execute(
            derived, staging, spock, "migrate", seconds, sandbox=stla is not None,
        )
        if rc or code != plain["code"] or notes != plain["migration"]:
            return False
        if stla is not None:
            rc, _, captured, _ = execute(derived, staging, stla, "reference", seconds)
            if rc != 11:
                return False
        # The reduced witness must also match the concrete sTLA+ trace,
        # without requiring the reduced and unreduced graph sizes to agree.
        if classify(11, captured, 11, check, **plain)["status"] != "witness-match":
            return False
        rc, _, full, _ = execute(
            derived, staging, spock, "check", seconds, code,
            sandbox=stla is not None, spock_gib=spock_gib, no_gpu=True,
        )
    if rc != 11 or not _exact_deadlock(captured, full, plain):
        return False
    if load_check(check)["trace"] != load_check(full)["trace"]:
        return False
    if dest is not None:
        (dest / "unreduced.cfg").write_text(plain["config"])
        (dest / "unreduced.log").write_text(captured)
        (dest / "unreduced-check.log").write_text(full)
    return True


def symmetry_control(case, root, spock, seconds, reference, check, model, *,
                     stla=None, dest=None, captured=None, expected=11, spock_gib=4):
    """Require the same typed safety failure with and without state-space reduction.

    The caller has already checked both original exit codes. Re-import the
    unreduced configuration and demand identical Spock code except for an
    authenticated finite-domain symmetry directive. An entire second sTLA+
    search must agree, including the unreduced graph summary.
    """
    if (stla is None) == (captured is None) or expected not in UNREDUCED:
        return False
    config = _unreduced(model["config"])
    if config is None and expected == 11:
        return _finite_symmetry_control(
            case, root, spock, seconds, reference, check, model, stla, dest, captured, spock_gib,
        )
    inline = None
    if config is None:
        verified = _empty_operator(case, root, spock, seconds, model, stla is not None)
        if not verified:
            return False
        config, inline = verified
    # Removing the directive may remove a single notice that explains why
    # Spock already explored the full graph. Require every other byte of the
    # migration log to agree, including all enum and variant metadata.
    name = re.search(r"^[ \t]*SYMMETRY[ \t]+(\w+)", model["config"], re.M)[1]
    notice = (f"diagnostics:\n  - SYMMETRY {name} disabled: shared model-value type "
              "includes fixed atoms, exploring unreduced states\n")
    notes = model["migration"].replace(notice, "", 1)
    plain = inline or dict(model, config=config, migration=notes)
    if classify(expected, reference, expected, check, **plain)["status"] != "witness-match":
        return False
    with tempfile.TemporaryDirectory() as tmp:
        staging = Path(tmp)
        derived = _stage(case, root, staging, model["source"], config)
        rc, _, migration, code = execute(
            derived, staging, spock, "migrate", seconds, sandbox=stla is not None,
        )
        if rc != 0 or not code or code != model["code"] or migration != notes:
            return False
        if stla is not None:
            status, _, log, _ = execute(derived, staging, stla, "reference", seconds)
        else:
            status, log = expected, captured
    if dest is not None:
        (dest / "unreduced.cfg").write_text(config)
        (dest / "unreduced.log").write_text(log)
    result = classify(status, log, expected, check, **plain)
    return (status == expected and result["status"] == "witness-match"
            and all(result[k] == result["ref_" + k] for k in ("distinct", "generated", "depth")))


def _inert_algorithm(source):
    """Disable the PlusCal marker inside one comment. Keep all TLA+ bytes in place."""
    marker = b"(*--algorithm"
    if source.count(marker) != 1:
        return None
    start = source.index(marker)
    if start and source[start - 1:start] != b"\n":
        return None
    stop = source.find(b"*)", start)
    if stop < 0 or b"(*" in source[start + len(marker):stop]:
        return None
    begin = b"\\* BEGIN TRANSLATION"
    end = b"\\* END TRANSLATION"
    if (source.count(begin) != 1 or source.count(end) != 1
            or not source[stop + 2:].lstrip().startswith(begin) or source.index(end) < stop):
        return None
    return source.replace(marker, b"(*  algorithm")


def pluscal_control(case, root, spock, seconds, original, reference, model, *,
                    stla=None, dest=None, captured=None, workers=1, spock_gib=4):
    """Check a completed search against the exact same translated TLA+ without PlusCal parsing."""
    if ((stla is None) == (captured is None) or original["status"] != "warnings-review"
            or "diagnostics:" in model["migration"] or "TODO" in model["code"]):
        return False
    warning = re.search(
        r"^Parsing file /tmp/(\w+\.tla)\nWarning: symbols were renamed\.$", reference, re.M
    )
    if not warning or len(WARNING.findall(reference)) != 1:
        return False
    paths = [p for p in case["files"] if Path(p).name == warning[1]]
    if len(paths) != 1:
        return False
    path = paths[0]
    with tempfile.TemporaryDirectory() as tmp:
        staging = Path(tmp)
        derived = _stage(case, root, staging, model["source"], model["config"])
        if derived["files"] != case["files"]:
            return False
        file = staging / case["project"] / path
        variant = _inert_algorithm(file.read_bytes())
        if variant is None:
            return False
        file.write_bytes(variant)
        derived["files"][path] = sha256(variant).hexdigest()
        if stla is not None:
            rc, _, log, _ = execute(derived, staging, stla, "reference", seconds, workers=workers)
        else:
            rc, log = 0, captured
        if rc or WARNING.search(log) or f"Parsing file /tmp/{warning[1]}\n" not in log:
            return False
        imp, _, migration, code = execute(
            derived, staging, spock, "migrate", seconds, sandbox=stla is not None,
        )
        if imp or code != model["code"] or migration != model["migration"]:
            return False
        status, _, check, _ = execute(
            derived, staging, spock, "check", seconds, code, workers=workers,
            spock_gib=spock_gib, sandbox=stla is not None,
        )
    if dest is not None:
        (dest / "pluscal.log").write_text(log)
        (dest / "pluscal.check").write_text(check)
    result = classify(rc, log, status, check, **model)
    return (result["status"] == "clean-match"
            and all(result[k] == original[k] for k in ("generated", "distinct", "depth")))
