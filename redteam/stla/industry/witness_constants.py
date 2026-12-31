"""Check a narrow class of constant overrides against the original module."""
from hashlib import sha256
import json
from pathlib import Path
from typing import NamedTuple
import re


def configuration_text(config):
    """A license banner, comment or quoted string cannot supply bindings."""
    cfg = config.lstrip()
    if cfg.startswith("(*"):
        header, end, rest = cfg[2:].partition("*)")
        if not end or "(*" in header or not rest.startswith(("\n", "\r\n")):
            return ""
        cfg = rest
    cfg = re.sub(
        r'"(?:[^"\\\n]|\\[^\n])*"|\\\*[^\n]*',
        lambda m: "?" if m[0].startswith('"') else "",
        cfg,
    )
    if '"' in cfg or "(*" in cfg or "*)" in cfg:
        return ""
    return cfg


def _module_without_comments(source):
    # Blanking comments keeps separate tokens separate, including across lines.
    # Preserve string literals so comment syntax inside one cannot end the line.
    fragments = []
    depth = 0
    at = 0
    while at < len(source):
        if source.startswith("(*", at):
            depth += 1
            fragments.append(" ")
            at += 2
        elif depth and source.startswith("*)", at):
            depth -= 1
            at += 2
        elif depth:
            if source[at] == "\n":
                fragments.append("\n")
            at += 1
        elif source.startswith("\\*", at):
            end = source.find("\n", at)
            at = len(source) if end < 0 else end
        elif source[at] == '"':
            quoted = re.compile(r'"(?:[^"\\\n]|\\[^\n])*"').match(source, at)
            if not quoted:
                return ""
            fragments.append(quoted[0])
            at = quoted.end()
        else:
            fragments.append(source[at])
            at += 1
    return "" if depth else "".join(fragments)


def _literal(source, target):
    # Only top-level, single-line, nullary definitions. Guard against both
    # shadowing and a value continuing into the next line.
    definitions = list(re.finditer(rf"^{target}[ \t]*==", source, re.MULTILINE))
    if len(definitions) != 1:
        return None
    start = definitions[0].end()
    body, _, rest = source[start:].partition("\n")
    if not re.match(r"^(?:----|====|VARIABLES?\s+[A-Za-z_]|[A-Za-z_]\w*(?:\([^()\n]*\))?\s*==)", rest.lstrip("\n")):
        return None
    return body.strip()


def _matches(name, literal, code, model, labels):
    # Verify the exact optimized enum or the exact typed constant, including
    # the sequence order and duplicates when a tuple is stored as a sequence.
    # JSON and TLA+ escape syntaxes differ. Restrict the bridge to direct
    # literals rather than reinterpreting an escaped TLA+ expression.
    if "\\" in literal:
        return False
    try:
        if literal.startswith("{") and literal.endswith("}"):
            values = json.loads("[" + literal[1:-1] + "]")
            enum = name[0].upper() + name[1:]
            return (
                enum in labels and all(isinstance(v, str) for v in values)
                and len(values) == len(labels[enum])
                and set(values) == {json.loads(s) for s in labels[enum].values()}
            )
        if literal.startswith("<<") and literal.endswith(">>"):
            values = json.loads("[" + literal[2:-2] + "]")
            if not values:
                return False
            if all(type(v) is int for v in values):
                ty = "Seq<Int>"
            elif all(type(v) is str for v in values):
                ty = "Seq<String>"
            else:
                return False
            expected = json.dumps(values)
            if len(values) >= 2:
                # A fixed-length tuple is another exact representation of
                # the same TLA+ sequence. Check both arity and element types.
                elem = ty[4:-1]
                fixed = "(" + ", ".join([elem] * len(values)) + ")"
                if f"const {name.upper()}: {fixed};" in code:
                    ty = fixed
                    expected = "(" + expected[1:-1] + ")"
        elif re.fullmatch(r"-?(0|[1-9]\d*)", literal):
            ty, expected = "Int", literal
        else:
            return False
    except (ValueError, RecursionError):
        return False
    const = name.upper()
    return (
        re.findall(rf"^const {const}: ([^;\n]+);$", code, re.MULTILINE) == [ty]
        and re.findall(rf"^[ \t]+const {const} = ([^;\n]+);$", model, re.MULTILINE) == [expected]
    )


def _module_body(source):
    if not source or "\ufffd" in source:
        return None
    src = _module_without_comments(source)
    modules = list(re.finditer(r"^-{4,}\s*MODULE\s+\w+\s*-{4,}", src, re.MULTILINE))
    ends = list(re.finditer(r"^={4,}\s*$", src, re.MULTILINE))
    if len(modules) != 1 or len(ends) != 1:
        return None
    return src[modules[0].end():ends[0].end()]


def message_shapes(source):
    """Read simple [t |-> "tag", ...] literals, retaining original field names."""
    body = _module_body(source)
    if not body:
        return {}
    # Support simple values, calls and indexing, never nested records or
    # expressions with commas. Every occurrence must be unambiguous.
    start = r'\[\s*t\s*\|->\s*'
    identifier = r"[A-Za-z_][A-Za-z_0-9]*"
    value = rf'(?:{identifier}|\d+|"[A-Za-z0-9_]+")'
    postfix = rf'(?:\.{identifier}|\[{value}\]|\({identifier}\))'
    field = rf'\s*({identifier})\s*\|->\s*{value}{postfix}*(?:\s*\+\s*\d+)?\s*'
    shapes = {}
    for match in re.finditer(start, body):
        record = re.compile(r'"([A-Za-z0-9_]+)"\s*((?:,' + field + r')+)\]').match(body, match.end())
        if not record or record[1] in shapes:
            return {}
        fields = ["t", *re.findall(field, record[2])]
        if len(set(fields)) != len(fields):
            return {}
        shapes[record[1]] = frozenset(fields)
    return shapes


def atom_unions(source):
    """Recognize V \\cup {"s"} map values with a matching literal initializer."""
    body = _module_body(source)
    if not body:
        return []
    ident = r"[A-Za-z_][A-Za-z_0-9]*"
    unions = []
    for field, keys, domain, label in re.findall(
        rf'^[ \t]*/\\\s+({ident})\s+\\in\s+\[({ident})\s*->\s*({ident})'
        rf'\s+\\cup\s+\{{"([a-z][a-z0-9_]*)"\}}\][ \t]*$', body, re.MULTILINE
    ):
        initial = rf'^[ \t]*/\\\s+{field}\s*=\s*\[{ident}\s+\\in\s+{keys}\s*\|->\s*"{label}"\][ \t]*$'
        if len(re.findall(initial, body, re.MULTILINE)) != 1:
            return []
        unions.append((field, keys, domain, label))
    return unions


def conditional_fields(source):
    """Recognize direct record fields guarded by a simple Boolean operator.

    The absent branch is only provenance. This does not assign an encoding to
    None, or interpret an arbitrary sentinel as an empty tuple.
    """
    body = _module_body(source)
    if not body:
        return {}
    body = re.sub(r'"(?:[^"\\\n]|\\.)*"', '""', body)
    ident = r"[A-Za-z_][A-Za-z_0-9]*"
    fields = {}
    for match in re.finditer(
        rf"\b({ident})\s*\|->\s*IF\s+({ident})\s+THEN\s+"
        rf"(?:({ident})\([^;\n]*?\)\s+ELSE\s+FALSE|"
        rf"<<([^<>\n]+)>>\s+ELSE\s+<<\s*>>)\s*(?=,|\])", body
    ):
        key, guard, helper, items = match.groups()
        if key in fields or len(re.findall(rf"\b{key}\s*\|->", body)) != 1:
            fields[key] = None
            continue
        if items is not None:
            items = items.split(",")
            if not all(re.fullmatch(rf"\s*{ident}(?:\.{ident})*\s*", x) for x in items):
                continue
        fields[key] = (guard, helper, len(items) if items else 0)
    return fields


def domain_only_member(source, atom):
    """The sole use of this declared constant is the verified domain literal."""
    src = _module_body(source)
    if not src or len(re.findall(rf"\b{atom}\b", src)) != 2:
        return False
    declarations = re.findall(r"^CONSTANTS?[ \t]+([^\n]+)$", src, re.MULTILINE)
    return any(
        atom in [item.strip() for item in line.split(",")]
        and re.fullmatch(r"[A-Za-z_]\w*(?:[ \t]*,[ \t]*[A-Za-z_]\w*)*[ \t]*", line)
        for line in declarations
    )


def named_literal(source, name):
    """Read a simple domain from the body of exactly one top-level module."""
    src = _module_body(source)
    if not src:
        return None
    # Record sets and unions may start immediately below the definition line.
    src = re.sub(r"^[ \t]+$", "", src, flags=re.MULTILINE)
    start = r"\[|[A-Za-z_]\w*[ \t]+\\(?:union|cup)\b"
    src = re.sub(rf"^({name}[ \t]*==)[ \t]*\n[ \t]+(?={start})", r"\1 ", src, flags=re.MULTILINE)
    return _literal(src, name)


_BUILTINS = {"Naturals", "Integers", "Sequences", "FiniteSets", "TLC"}


def _wrapper_parent(body):
    # Only a single EXTENDS followed by simple literal tuple definitions.
    lines = [line.strip() for line in body.splitlines() if line.strip()]
    if len(lines) < 2 or not re.fullmatch(r"={4,}", lines[-1]):
        return None
    parent = re.fullmatch(r"EXTENDS\s+([A-Za-z]\w*)", lines[0])
    if not parent or parent[1] in _BUILTINS:
        return None
    seen = set()
    for line in lines[1:-1]:
        binding = re.fullmatch(r'([A-Za-z]\w*)\s*==\s*<<([a-zA-Z0-9_", ]+)>>', line)
        if not binding or binding[1] in seen:
            return None
        seen.add(binding[1])
    return parent[1]


def _finite_parent(body):
    lines = [line.strip() for line in body.splitlines() if line.strip()]
    if (len(lines) < 6 or not re.fullmatch(r"={4,}", lines[-1])
            or not re.fullmatch(r"CONSTANTS?\s+\w+(?:\s*,\s*\w+)*", lines[1])):
        return None
    parent = re.fullmatch(r"EXTENDS\s+([A-Za-z]\w*)\s*,\s*TLC", lines[0])
    if not parent or parent[1] in _BUILTINS:
        return None
    if not all(re.fullmatch(r"[A-Za-z]\w*\s*==\s*[\w{},:>@ ()]+", line) for line in lines[2:-1]):
        return None
    return parent[1]


class FiniteBinding(NamedTuple):
    domain: str
    atoms: frozenset
    integers: str


def finite_binding(cfg, source, code, extension, *, uniform=False):
    """A finite actor set, integer domain and an explicit total function.

    Restrict this to literal definitions in the wrapper and three declared
    constants in its directly pinned parent. Do not evaluate TLA+ operators.
    """
    body = _module_body(source)
    parent = _finite_parent(body or "")
    ext = _module_body(extension)
    if not parent or not ext or not re.search(
        rf"^-{{4,}}\s*MODULE\s+{parent}\s*-{{4,}}", _module_without_comments(extension), re.MULTILINE
    ):
        return None
    imports = re.match(r"\s*EXTENDS[ \t]+([A-Za-z0-9_, \t]+)\s+CONSTANTS?\b", ext)
    if (not imports or not {x.strip() for x in imports[1].split(",")} <= _BUILTINS
            or len(re.findall(r"\bCONSTANTS?\b", ext)) != 3 or re.search(r"\bINSTANCE\b", ext)):
        return None
    names = re.findall(r"^CONSTANTS?\s+([A-Z_]\w*)\s*$", ext, re.MULTILINE)
    # Every override must bind exactly one parent constant, with no aliases
    # or additional configuration commands between assignments.
    config = re.fullmatch(
        r"\s*CONSTANTS?\s+((?:[A-Za-z]\w*\s*=\s*[A-Za-z]\w*\s+)+)"
        r"((?:[A-Z_]\w*\s*<-\s*[A-Za-z]\w*\s+){3})"
        r"SPECIFICATION\s+\w+\s+INVARIANTS?\s+\w+(?:\s+\w+)*\s*", cfg
    )
    models = re.findall(r"^model probe \{\n(.*?)^\}", code, re.MULTILINE | re.DOTALL)
    if not config or len(models) != 1:
        return None
    bindings = re.findall(r"([A-Z_]\w*)\s*<-\s*([A-Za-z]\w*)", config[2])
    if len(set(names)) != 3 or sorted(n for n, _ in bindings) != sorted(names):
        return None
    identities = re.findall(r"([A-Za-z]\w*)\s*=\s*([A-Za-z]\w*)", config[1])
    if len(re.findall(r"^    (?:const|type)\b", models[0], re.MULTILINE)) != 3:
        return None
    actors = re.findall(r"^CONSTANTS?\s+([^\n]+)", body, re.MULTILINE)
    if len(actors) != 1:
        return None
    atoms = [s.strip() for s in actors[0].split(",")]
    if (len(atoms) != len(set(atoms)) or any(a in ("TRUE", "FALSE") for a in atoms)
            or sorted(identities) != sorted((a, a) for a in atoms)):
        return None
    values = {}
    for name, target in bindings:
        literal = _literal(body, target)
        if not literal or re.search(rf"\b{target}\b", ext):
            return None
        if re.fullmatch(r"\{[A-Za-z]\w*(?:,\s*[A-Za-z]\w*)*\}", literal):
            items = [a.strip() for a in literal[1:-1].split(",")]
            if sorted(items) != sorted(atoms):
                return None
            values["domain"] = name, "{" + ", ".join(items) + "}"
        elif re.fullmatch(r"\{\d+(?:,\s*\d+)*\}", literal):
            items = [a.strip() for a in literal[1:-1].split(",")]
            if len(items) != len(set(items)):
                return None
            values["ints"] = name, "{" + ", ".join(items) + "}"
        elif re.fullmatch(r"[A-Za-z]\w* :> \d+(?: @@ [A-Za-z]\w* :> \d+)*", literal):
            pairs = re.findall(r"([A-Za-z]\w*) :> (\d+)", literal)
            if sorted(a for a, _ in pairs) != sorted(atoms):
                return None
            if uniform and len({v for _, v in pairs}) != 1:
                return None
            values["mapping"] = name, "{" + ", ".join(f"{a} -> {v}" for a, v in pairs) + "}"
    if len(values) != 3:
        return None
    domain = values["domain"][0]
    for kind, (name, expected) in values.items():
        if kind == "domain":
            declaration, binding = f"type {name};", "type"
        else:
            ty = f"Map<{domain}, Int>" if kind == "mapping" else "Set<Int>"
            declaration, binding = f"const {name}: {ty};", "const"
        if re.findall(rf"^(?:type|const|struct) {name}\b[^\n]*", code, re.MULTILINE) != [declaration]:
            return None
        if re.findall(rf"^    {binding} {name} = ([^;\n]+);$", models[0], re.MULTILINE) != [expected]:
            return None
    return FiniteBinding(domain, frozenset(atoms), values["ints"][0])


def constant_extension(case, root):
    """Read only a direct, unambiguous dependency from the pinned file group."""
    def read(name):
        if name not in case["files"]:
            return ""
        relative = Path(case["project"]) / name
        if relative.is_absolute() or ".." in relative.parts:
            return ""
        content = (root / relative).read_bytes()
        if sha256(content).hexdigest() != case["files"][name]:
            raise ValueError(f"source mismatch for {relative}")
        return content.decode(errors="replace")

    if "<-" not in read(case["config"]):
        return ""
    body = _module_body(read(case["module"])) or ""
    parent = _wrapper_parent(body) or _finite_parent(body)
    if not parent:
        return ""
    files = [f for f in case["files"] if f.endswith(".tla")]
    if any(Path(f).stem in _BUILTINS for f in files):
        return ""
    matching = [f for f in files if Path(f).name == parent + ".tla"]
    return read(matching[0]) if len(matching) == 1 else ""


def _inherited_tuple(wrapper, extension, name, target):
    parent = _wrapper_parent(wrapper)
    body = _module_body(extension)
    if not parent or not body or re.search(rf"\b(?:{target}|{name})\b", wrapper):
        return None
    clean = _module_without_comments(extension)
    if not re.search(rf"^-{{4,}}\s*MODULE\s+{parent}\s*-{{4,}}", clean, re.MULTILINE):
        return None
    lines = body.strip().splitlines()
    imports = re.fullmatch(r"EXTENDS[ \t]+([A-Za-z0-9_, \t]+)", lines[0])
    if not imports or not {x.strip() for x in imports[1].split(",")} <= _BUILTINS:
        return None
    # Require the next declaration to be CONSTANTS. This excludes multiline
    # imports. Only a unique public, top-level operator can supply the value.
    rest = "\n".join(lines[1:]).lstrip()
    constants = re.match(r"CONSTANTS?\s+(\w+(?:\s*,\s*\w+)*)", rest)
    if not constants or name not in re.split(r"\s*,\s*", constants[1]):
        return None
    if re.search(r"\b(?:EXTENDS|INSTANCE|LOCAL|LET|THEOREM|ASSUMPTION)\b", rest):
        return None
    if len(re.findall(rf"\b{target}\b", rest)) != 1 or re.search(rf"^\s*{name}\s*==", rest, re.MULTILINE):
        return None
    value = _literal(body, target)
    return value if value and value.startswith("<<") and value.endswith(">>") else None


def literal_overrides(cfg, source, code, labels, extension=""):
    """Refuse operator overrides, module-qualified aliases and computed values."""
    src = _module_body(source)
    models = re.findall(r"^model probe \{\n(.*?)^\}", code, re.MULTILINE | re.DOTALL)
    if not src or len(models) != 1:
        return False
    overrides = list(re.finditer(
        r"^[ \t]*([A-Za-z]\w*)[ \t]*<-[ \t]*([A-Za-z]\w*)[ \t]*$", cfg, re.MULTILINE
    ))
    if len(overrides) != cfg.count("<-"):
        return False
    for binding in overrides:
        name, target = binding.groups()
        directives = re.findall(
            r"^[ \t]*(CONSTANTS?|INIT|NEXT|SPECIFICATION|INVARIANTS?|PROPERT(?:Y|IES)|"
            r"(?:ACTION_)?CONSTRAINTS?|CHECK_DEADLOCK)\b", cfg[:binding.start()], re.MULTILINE
        )
        if not directives or directives[-1] not in ("CONSTANT", "CONSTANTS"):
            return False
        if len(re.findall(rf"\b{name}\s*(?:<-|=)", cfg)) != 1:
            return False
        if re.search(rf"\b{target}\s*(?:<-|=)", cfg):
            return False
        if re.search(rf"^\s*{name}\s*==", src, re.MULTILINE):
            return False
        literal = _literal(src, target)
        if extension:
            if literal is None:
                literal = _inherited_tuple(src, extension, name, target)
            elif re.search(rf"\b{target}\b", _module_body(extension) or ""):
                return False
        if literal is None or not _matches(name, literal, code, models[0], labels):
            return False
    return True
