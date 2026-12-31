"""Check duplicate variable declarations from one direct EXTENDS dependency."""

from hashlib import sha256
from pathlib import Path
import re
import tempfile

from compare import WARNING, classify
from controls import _stage
from runner import execute

IDENT = r"[A-Za-z]\w*"
BUILTIN = r"(?:Naturals|Integers|FiniteSets|Sequences|TLC)"
VARIABLE = re.compile(rf"(?:    \\\* @type: {IDENT};\n)?    ({IDENT})(,?)\n")


def _variables(name, text, prefix=""):
    """Read a complete leading declaration block and its SANY source spans."""
    header = re.match(rf"-{{4,}} MODULE {name} -{{4,}}\n+{prefix}(VARIABLES\n)", text)
    if not header:
        return None
    start = header.start(1)
    pos = header.end()
    spans = {}
    while True:
        item = VARIABLE.match(text, pos)
        if not item or item[1] in spans:
            return None
        line = text.count("\n", 0, item.start(1)) + 1
        spans[item[1]] = f"line {line}, col 5 to line {line}, col {4 + len(item[1])} of module {name}"
        pos = item.end()
        if not item[2]:
            break
    if (not re.match(rf"\n+{IDENT} +==", text[pos:])
            or re.search(r"\b(?:MODULE|VARIABLES?|EXTENDS|INSTANCE|LOCAL)\b", text[pos:])):
        return None
    return spans, text[:start] + text[pos + 1:]


def _without_duplicates(case, staging, reference, source):
    imports = re.search(rf"^EXTENDS (?:{BUILTIN}, )*({IDENT})\n+", source, re.M)
    child = Path(case["module"]).stem
    if not imports or not re.fullmatch(IDENT, child):
        return None
    parent = imports[1]
    modules = [p for p in case["files"] if p.endswith(".tla")]
    if any(re.fullmatch(BUILTIN, Path(p).stem) for p in modules):
        return None
    files = [p for p in modules if Path(p).stem == parent]
    if len(files) != 1 or child == parent:
        return None
    imported = (staging / case["project"] / files[0]).read_text()
    local = _variables(child, source, re.escape(imports[0]))
    inherited = _variables(parent, imported)
    if not local or not inherited or list(local[0]) != list(inherited[0]):
        return None
    warning = f"*** Warnings: {len(local[0])}\n\n"
    for name, span in local[0].items():
        warning += (f"{span}\n\nMultiple declarations or definitions for symbol {name}.  \n"
                    f"This duplicates the one at {inherited[0][name]}.\n\n\n\n")
    block = f"Semantic processing of module {child}\n{warning}Linting of module {parent}\n"
    if reference.count(block) != 1:
        return None
    return local[1], reference.replace(warning, "", 1)


def declaration_control(case, root, spock, seconds, reference, check, model, *,
                        expected, stla=None, captured=None, dest=None, workers=1, spock_gib=4):
    """Verify a completed search or an initial invariant failure without redeclaration."""
    if (expected not in (0, 12) or (stla is None) == (captured is None)
            or "*** Warnings: " not in reference or len(WARNING.findall(reference)) != 1
            or not re.fullmatch(rf"INIT {IDENT}\nNEXT {IDENT}\nINVARIANT {IDENT}\n?", model["config"])):
        return False
    with tempfile.TemporaryDirectory() as tmp:
        staging = Path(tmp)
        derived = _stage(case, root, staging, model["source"], model["config"])
        if derived["files"] != case["files"]:
            return False
        variant = _without_duplicates(case, staging, reference, model["source"])
        if variant is None:
            return False
        source, original = variant
        grade = "clean-match" if expected == 0 else "witness-match"
        first = classify(expected, original, expected, check, **model)
        if first["status"] != grade or (expected == 12 and "ref_depth" in first):
            return False
        file = staging / case["project"] / case["module"]
        file.write_text(source)
        derived["files"][case["module"]] = sha256(file.read_bytes()).hexdigest()
        if stla is not None:
            rc, _, captured, _ = execute(derived, staging, stla, "reference", seconds, workers=workers)
            if rc != expected:
                return False
        if classify(expected, captured, expected, check, **model)["status"] != grade:
            return False
        rc, _, notes, code = execute(derived, staging, spock, "migrate", seconds, sandbox=stla is not None)
        if rc or not code or code != model["code"] or notes != model["migration"]:
            return False
        rc, _, rerun, _ = execute(
            derived, staging, spock, "check", seconds, code, sandbox=stla is not None,
            workers=workers, spock_gib=spock_gib,
        )
    if rc != expected or classify(expected, captured, rc, rerun, **dict(model, source=source))["status"] != grade:
        return False
    if dest is not None:
        (dest / "declarations.log").write_text(captured)
        (dest / "declarations.check").write_text(rerun)
    return True
