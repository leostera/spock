"""Compare TLC's printed values and Spock JSON using the generated State types.

TLC prints a function as a tuple or record when its domain permits it.
Spock reports maps as lists of pairs and sets, sequences and tuples as lists.
Only the field type tells us where order matters and where keys must be unique.
"""
from collections import Counter
from types import MappingProxyType
import json
import re

if __package__:
    from .pluscal_frames import DEFAULT, frames
    from .witness_constants import _module_body, atom_unions, conditional_fields, configuration_text, domain_only_member, literal_overrides, message_shapes, named_literal
else:
    from pluscal_frames import DEFAULT, frames
    from witness_constants import _module_body, atom_unions, conditional_fields, configuration_text, domain_only_member, literal_overrides, message_shapes, named_literal


IDENT = r"[A-Za-z_][A-Za-z_0-9]*"
BOUND = rf"(?:{IDENT}|\d+)"
RANGE = rf"[+-]?{BOUND} *\.\.=? *[+-]?{BOUND}(?: *[-+*] *{BOUND})*"
STRING = r'"[^"\\\x00-\x1f]*"'
INTEGER = r"-?(?:0|[1-9][0-9]*)"


class Unsupported(ValueError):
    """The representation cannot confirm this witness."""


class RenamedAtoms(frozenset):
    """A bare source domain whose JSON spellings are independently verified."""

    def __new__(cls, declared, renamed):
        decoded = {item: renamed.get(item, item) for item in declared}
        domain = super().__new__(cls, decoded.values())
        if len(domain) != len(decoded):
            raise Unsupported
        domain.decoded = MappingProxyType(decoded)
        return domain


class Reader:
    def __init__(self, text):
        self.text = text
        self.at = 0

    def skip(self):
        self.at = re.compile(r"[ \t\n]*").match(self.text, self.at).end()

    def take(self, token):
        self.skip()
        if self.text.startswith(token, self.at):
            self.at += len(token)
            return True
        return False

    def require(self, token):
        if not self.take(token):
            raise Unsupported

    def read(self, pattern):
        self.skip()
        match = re.compile(pattern).match(self.text, self.at)
        if not match:
            raise Unsupported
        self.at = match.end()
        return match[0]

    def done(self):
        self.skip()
        if self.at != len(self.text):
            raise Unsupported

    def items(self, end, read, separator=","):
        if self.take(end):
            return []
        result = [read()]
        while self.take(separator):
            result.append(read())
        self.require(end)
        return result


def _constructor(raw):
    # Independent check against the importer's ASCII to_variant_name.
    chunks = re.findall(r"[A-Za-z0-9]+", raw)
    name = "".join(part[0].upper() + part[1:] for part in chunks) or "Empty"
    return "M" + name if name[0].isdigit() else name


def _expected_names(literals):
    # Reproduce the importer independently of the metadata order. A real
    # literal like "Busy2" gets to reserve its spelling before any suffixes.
    reserved = {_constructor(raw) for raw in literals}
    names = {}
    next_suffix = {}
    for raw in sorted(literals):
        base = _constructor(raw)
        if base not in next_suffix:
            names[raw] = base
            next_suffix[base] = 2
        else:
            suffix = next_suffix[base]
            while f"{base}{suffix}" in reserved:
                suffix += 1
            names[raw] = f"{base}{suffix}"
            reserved.add(names[raw])
            next_suffix[base] = suffix + 1
    return names


def enum_labels(migration, code, unique_object):
    """Only accept one complete, bijective mapping per generated unit enum."""
    if "string-set enums:" not in migration and "string-set labels:" not in migration:
        return {}
    if migration.count("string-set enums:") != 1 or migration.count("string-set labels:") != 1:
        raise Unsupported
    pair = re.search(
        r"^  - string-set enums: synthesized ([1-9]\d*) compact unit enum\(s\)\n"
        r"  - string-set labels: (.+)$", migration, re.MULTILINE
    )
    if pair is None:
        raise Unsupported
    data = json.loads(pair[2], object_pairs_hook=unique_object)
    if not isinstance(data, dict) or len(data) != int(pair[1]):
        raise Unsupported
    labels = {}
    for name, entries in data.items():
        if not re.fullmatch(IDENT, name) or not isinstance(entries, list) or not entries:
            raise Unsupported
        if len(re.findall(rf"^(?:type|struct) {name}\b", code, re.MULTILINE)) != 1:
            raise Unsupported
        forward = {}
        literals = set()
        for entry in entries:
            if not isinstance(entry, list) or len(entry) != 2:
                raise Unsupported
            raw, ctor = entry
            if (
                not isinstance(raw, str)
                or not re.fullmatch(STRING, '"' + raw + '"')
                or not isinstance(ctor, str)
                or raw in literals
                or ctor in forward
            ):
                raise Unsupported
            literals.add(raw)
            forward[ctor] = '"' + raw + '"'
        expected = _expected_names(literals)
        if any(expected[raw] != ctor for raw, ctor in entries):
            raise Unsupported
        # The importer prints the same sequence of constructors in both outputs.
        declaration = rf"^type {name}\s*=" + "".join(rf"\s*\|\s*{ctor}" for ctor in forward)
        if not re.search(declaration + r"(?=\n\n|\n?\Z)", code, re.MULTILINE):
            raise Unsupported
        labels[name] = forward
    return labels



class Schema:
    def __init__(self, code, labels, config, source="", migration="", snake=None, extension="", finite=None):
        self.snake = snake
        self.source = source
        self.extension = extension
        self.finite = finite
        self.migration = migration
        self.labels = labels
        self.config = configuration_text(config)
        self.code = code
        self.records = {}
        self.active = set()
        self.actions = {}
        self.conditions = None
        self.mixed = {}
        self.frames = None
        self.domains = {}

    def valid_transition(self, action, args):
        # Multiple source branches can lower to one action. Verify its name,
        # arity and arguments against the generated Spock signature.
        if not isinstance(action, str) or not re.fullmatch(r"State::[A-Za-z_]\w*", action):
            return False
        try:
            if action not in self.actions:
                name = action.removeprefix("State::")
                signatures = re.findall(
                    rf"^    action {name}\s*\(([^{{}};]*)\)\s*->\s*State\b",
                    self.code, re.MULTILINE
                )
                if len(signatures) != 1:
                    return False
                src = Reader(signatures[0].strip().removesuffix(","))
                src.require("self")
                types = []
                while src.take(","):
                    src.read(IDENT)
                    src.require(":")
                    types.append(self.type(src))
                src.done()
                self.actions[action] = types
            types = self.actions[action]
            if len(types) != len(args):
                return False
            for value, ty in zip(args, types):
                from_json(value, ty)
            return True
        except (ValueError, RecursionError):
            return False

    def fields(self, name):
        if name in self.active:
            raise Unsupported
        if name in self.records:
            return self.records[name]
        if re.search(rf"^type {name}\b", self.code, re.MULTILINE):
            raise Unsupported
        declarations = re.findall(rf"^struct {name}\s*\{{([^{{}}]*)\}}", self.code, re.MULTILINE)
        if len(declarations) != 1:
            raise Unsupported
        self.active.add(name)
        fields = {}
        src = Reader(declarations[0].strip().removesuffix(","))
        while True:
            key = src.read(IDENT)
            if key in fields:
                raise Unsupported
            src.require(":")
            fields[key] = self.type(src, key)
            if not src.take(","):
                break
        src.done()
        self.active.remove(name)
        self.records[name] = fields
        return fields

    def atoms(self, name):
        # Each schema belongs to one import and configuration. Reuse only
        # successful proofs of a domain shared across fields or stack locals.
        if self.finite and name == self.finite.domain:
            return self.finite.atoms
        if name not in self.domains:
            self.domains[name] = self._atoms(name)
        return self.domains[name]

    def escaped_identity(self, value, encoded, renamed):
        # allocate_atom_names lowercases named uppercase model values and
        # adds _atom. Only accept the exact spelling of a fresh, unshared
        # self-binding. The keyword Self and suffixed collisions differ.
        self.require_identity(value)
        if (value == "Self" or not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", value)
                or encoded != value.lower() + "_atom" or encoded in renamed
                or re.search(rf"\b{encoded}\b", self.config)
                or len(re.findall(rf"\b{value}\b", self.config, re.IGNORECASE)) != 2):
            raise Unsupported
        renamed[encoded] = value

    def _atoms(self, name):
        # A bare TLA+ model value is not a quoted string. Require both a
        # matching configuration assignment and the emitted probe binding.
        declaration = rf"^type {name};$"
        if len(re.findall(declaration, self.code, re.MULTILINE)) != 1:
            raise Unsupported
        if len(re.findall(rf"^(?:type|struct) {name}\b", self.code, re.MULTILINE)) != 1:
            raise Unsupported
        models = re.findall(r"^model probe \{\n(.*?)^\}", self.code, re.MULTILINE | re.DOTALL)
        if len(models) != 1:
            raise Unsupported
        config = self.config
        if not config:
            raise Unsupported
        binding = rf"{name}\s*=\s*\{{([^{{}}]*)\}}"
        declared = re.findall(rf"^[ \t]+type {binding};$", models[0], re.MULTILINE)
        assigned = re.findall(rf"\b{binding}", config)
        if len(declared) != 1 or len(assigned) > 1:
            raise Unsupported
        if len(re.findall(rf"\b{name}\s*(?:=|<-)", config)) != len(assigned):
            raise Unsupported

        def domain(members):
            names = [s.strip() for s in members.split(",")]
            if any(not re.fullmatch(IDENT, s) or s in ("TRUE", "FALSE") for s in names):
                raise Unsupported
            return unique(names)

        if not assigned and name == "Atom" and re.search(r"^const \w+: Set<Atom>;", self.code, re.MULTILINE):
            return self.pooled_atoms(models[0], domain(declared[0]), domain)
        if not assigned and re.fullmatch(r"(?:ModelVal[0-9]+|[A-Za-z_]\w*Atom)", name):
            return self.combined_atoms(name, models[0], domain(declared[0]), domain)
        if not assigned:
            # Statuses == {Normal, ViewChange} is also a domain if each
            # identifier is separately configured as its own bare model value.
            literal = named_literal(self.source, name)
            if not self.snake or not literal or not re.fullmatch(r"\{[^{}]+\}", literal):
                raise Unsupported
            atoms = domain(literal[1:-1])
            renamed = {}
            for atom in atoms:
                self.require_identity(atom)
                const = self.snake(atom).upper()
                # Scalar bindings can be elided when the domain literal is
                # the atom's only source use. The full type binding and the
                # atom's config identity must still agree on both sides.
                if (not re.search(rf"\b{const}\b", self.code)
                        and domain_only_member(self.source, atom)):
                    continue
                if re.findall(rf"^const {const}: ({IDENT});$", self.code, re.MULTILINE) != [name]:
                    raise Unsupported
                bindings = re.findall(rf"^[ \t]+const {const} = ([^;]+);$", models[0], re.MULTILINE)
                if len(bindings) != 1:
                    raise Unsupported
                if bindings[0] != atom:
                    self.escaped_identity(atom, bindings[0], renamed)
            if renamed:
                carrier = domain(declared[0])
                if not renamed.keys() <= carrier:
                    raise Unsupported
                decoded = RenamedAtoms(carrier, renamed)
                if decoded != atoms:
                    raise Unsupported
                return decoded
        else:
            self.require_constant(name, re.search(rf"\b{binding}", config).start())
            atoms = domain(assigned[0])
        if atoms != domain(declared[0]):
            raise Unsupported
        return atoms

    def pooled_atoms(self, model, declared, domain):
        # The importer can pool several bare model-value domains together
        # with a disjoint string. Verify every binding on both sides before
        # converting the compiler-generated atom back to its quoted value.
        unions = atom_unions(self.source)
        if not unions:
            return self.combined_atoms("Atom", model, declared, domain)
        if not self.snake or "<-" in self.config:
            raise Unsupported
        members = {}
        literal = unions[0][3]
        symbol = literal.upper()
        encoded = literal + "_atom"
        if re.search(rf"\b(?:{encoded}|{symbol})\b", self.config, re.IGNORECASE):
            raise Unsupported

        def binding(const, ty):
            if re.findall(rf"^const {const}: ([^;]+);$", self.code, re.MULTILINE) != [ty]:
                raise Unsupported
            values = re.findall(rf"^[ \t]+const {const} = ([^;]+);$", model, re.MULTILINE)
            if len(values) != 1:
                raise Unsupported
            return values[0]

        if binding(symbol, "Atom") != encoded:
            raise Unsupported
        # Match the actual initial state, not a similarly shaped map in a
        # different action. The ordered emitter names each field before use.
        bodies = re.findall(r"^    action init\(\) -> State \{\n(.*?)^    \}$",
                            self.code, re.MULTILINE | re.DOTALL)
        if len(bodies) != 1 or bodies[0].count("        State {\n") != 1:
            raise Unsupported
        bindings, fields = bodies[0].split("        State {\n")
        seen = set()
        for field, keys, origin, label in unions:
            const = self.snake(origin).upper()
            if label != literal or const in seen:
                raise Unsupported
            seen.add(const)
            field = self.snake(field)
            value = rf"\{{({IDENT}) -> {symbol} for \1: {keys}\}}"
            if len(re.findall(rf"^            {field}(?:,|:)", fields, re.MULTILINE)) != 1:
                raise Unsupported
            if not re.search(rf"^            {field}: {value},$", fields, re.MULTILINE):
                bound = rf"^        let {field}: Map<{keys}, Atom> = {value};$"
                if (not re.search(rf"^            {field},$", fields, re.MULTILINE)
                        or not re.search(bound, bindings, re.MULTILINE)
                        or len(re.findall(rf"\blet\s+{field}\b", bindings)) != 1):
                    raise Unsupported
            assigned = re.findall(rf"^[ \t]+{origin}\s*=\s*\{{([^{{}}]*)\}}[ \t]*$", self.config, re.MULTILINE)
            if len(assigned) != 1 or len(re.findall(rf"\b{origin}\s*=", self.config)) != 1:
                raise Unsupported
            atoms = domain(assigned[0])
            values = re.fullmatch(r"\{([^{}]*)\}", binding(const, "Set<Atom>"))
            if not values or domain(values[1]) != atoms or members.keys() & atoms:
                raise Unsupported
            members.update({atom: atom for atom in atoms})
        if encoded in members or members.keys() | {encoded} != declared:
            raise Unsupported
        members[encoded] = '"' + literal + '"'
        return members

    def unverified_overrides(self):
        # Closed tuples and scalars cannot contribute any bare model value.
        # Verify their source, config and emitted binding before accepting
        # the independent atom domains or a sentinel identity.
        return "<-" in self.config and not literal_overrides(
            self.config, self.source, self.code, self.labels, self.extension
        )

    def combined_atoms(self, name, model, declared, domain):
        """Validate a generated domain shared by scalar and set constants."""
        if not self.snake or self.unverified_overrides():
            raise Unsupported
        sources = {}
        for item in re.finditer(
            rf"^[ \t]*(?:CONSTANTS?[ \t]+)?({IDENT})[ \t]*=[ \t]*(\{{[^{{}}\n]*\}}|{IDENT})[ \t]*$",
            self.config, re.MULTILINE,
        ):
            raw = item[1]
            symbol = self.snake(raw).upper()
            if symbol in sources:
                raise Unsupported
            sources[symbol] = item
        members = set()
        set_uses = Counter()
        renamed = {}
        shared = set()
        constants = re.findall(
            rf"^const ({IDENT}): ({name}|Set<{name}>);$", self.code, re.MULTILINE
        )
        for symbol, ty in constants:
            item = sources.get(symbol)
            if len(re.findall(rf"^const {symbol}:", self.code, re.MULTILINE)) != 1:
                raise Unsupported
            values = re.findall(rf"^    const {symbol} = ([^;\n]+);$", model, re.MULTILINE)
            if len(values) != 1:
                raise Unsupported
            if not item:
                # Unused aliases for subsets generated while pooling atoms
                # cannot supply any domain member. Require a closed subset
                # and no references outside the declaration and binding.
                subset = re.fullmatch(r"\{([^{}]*)\}", values[0])
                if (
                    ty != "Set<Atom>" or not subset or not domain(subset[1]) <= declared
                    or not re.fullmatch(r"(?:\w+_ATOM|MODEL_VAL\d+)", symbol)
                    or len(re.findall(rf"\b{symbol}\b", self.code)) != 2
                    or re.search(rf"\b{symbol}\b", self.config, re.IGNORECASE)
                ):
                    raise Unsupported
                continue
            raw, value = item.groups()
            if ty == name:
                # A scalar alias must have exactly the same model value
                # on both sides, with no other possible interpretation.
                if not re.fullmatch(IDENT, value):
                    raise Unsupported
                if values[0] != value:
                    if raw != value:
                        raise Unsupported
                    self.escaped_identity(value, values[0], renamed)
                self.require_constant(raw, item.start(1))
                # The cfg may introduce a fresh literal solely on the RHS.
                # It cannot be another constant or a member shared by sets.
                if raw == value or re.search(rf"\b{value}\s*=", self.config):
                    self.require_identity(value)
                elif (not _module_body(self.source)
                      or re.search(rf"\b{value}\b", _module_body(self.source))
                      or len(re.findall(rf"\b{value}\b", self.config)) != 1):
                    raise Unsupported
                atoms = {values[0]}
            else:
                self.require_constant(raw, item.start(1))
                generated = re.fullmatch(r"\{([^{}]*)\}", values[0])
                if not value.startswith("{") or not generated:
                    raise Unsupported
                if not value[1:-1].strip() and not generated[1].strip():
                    continue
                atoms = domain(value[1:-1])
                if atoms != domain(generated[1]):
                    raise Unsupported
                set_uses.update(atoms)
            shared.update(atoms & members)
            members.update(atoms)
        # A fresh model value may be shared solely by verified set
        # assignments. It cannot be used as an identifier in a replay.
        # Any other occurrence still needs its own identity binding.
        body = _module_body(self.source) if shared and name == "Atom" else None
        for atom in shared:
            token = rf"\b{atom}\b"
            if (body and not re.search(token, body)
                    and len(re.findall(token, self.config)) == set_uses[atom]):
                continue
            self.require_identity(atom)
        if members != declared:
            raise Unsupported
        if len(constants) < 2:
            # A single scalar self-binding is also a complete carrier.
            if (not re.fullmatch(r"ModelVal[0-9]+", name)
                    or len(constants) != 1 or constants[0][1] != name
                    or len(declared) != 1):
                raise Unsupported
            atom = next(iter(declared))
            atom = renamed.get(atom, atom)
            if sources[constants[0][0]].groups() != (atom, atom):
                raise Unsupported
            self.require_identity(atom)
        if renamed:
            return RenamedAtoms(declared, renamed)
        return declared

    def require_identity(self, atom):
        cfg = self.config
        if self.unverified_overrides() or atom in ("TRUE", "FALSE"):
            raise Unsupported
        binding = re.search(
            rf"^[ \t]*(?:CONSTANTS?[ \t]+)?({atom})[ \t]*=[ \t]*{atom}[ \t]*$", cfg, re.MULTILINE
        )
        if not binding:
            raise Unsupported
        self.require_constant(atom, binding.start(1))

    def require_constant(self, atom, pos):
        if len(re.findall(rf"\b{atom}\s*=", self.config)) != 1:
            raise Unsupported
        directives = re.findall(
            r"^[ \t]*(CONSTANTS?|INIT|NEXT|SPECIFICATION|INVARIANTS?|PROPERT(?:Y|IES)|"
            r"(?:ACTION_)?CONSTRAINTS?|CHECK_DEADLOCK)\b", self.config[:pos], re.MULTILINE
        )
        if not directives or directives[-1] not in ("CONSTANT", "CONSTANTS"):
            raise Unsupported

    def optional_value(self, inner):
        # No decoding of arbitrary None values: demand a single named
        # sentinel and a bare self-binding. Records and quoted enum
        # labels are disjoint from bare atoms by construction.
        atom_type = inner
        if inner[0] == "mixed":
            alternatives = list(inner[1].values())
            if sorted(t[0] for t in alternatives) != ["atom", "record"]:
                raise Unsupported
            atom_type = next(t for t in alternatives if t[0] == "atom")
        if atom_type[0] not in ("atom", "record", "enum", "Int", "String") or self.migration.count("sentinel name:") != 1:
            raise Unsupported
        label = re.search(
            rf"^  - sentinel collapse: lowered None sentinel to Option<T>\n"
            rf"  - sentinel name: ({IDENT})$", self.migration, re.MULTILINE
        )
        if not label or self.migration.count("sentinel collapse:") != 1:
            raise Unsupported
        if atom_type[0] == "atom" and label[1] in atom_type[1]:
            raise Unsupported
        self.require_identity(label[1])
        return ("optional", inner, label[1])

    def conditional(self, field):
        if field is None or not self.snake:
            raise Unsupported
        if self.conditions is None:
            self.conditions = conditional_fields(self.source)
        evidence = self.conditions.get(field)
        if not evidence:
            raise Unsupported
        guard, helper, arity = evidence
        start = rf"^ +{field}:\s*if {self.snake(guard)}\(\) \{{\s*"
        branch = (
            rf"{self.snake(helper)}\([^\n]*\)\s*\}} else \{{\s*\(VBool \{{ val: false \}}\)\s*\}}"
            if helper else r"Some\(\s*\("
        )
        if len(re.findall(start + branch, self.code, re.MULTILINE)) != 1:
            raise Unsupported
        return helper, arity

    def conditional_record(self, name, field, arms):
        # Only decode the record branch of a disjoint record/Boolean sum.
        # The helper must construct the same payload as the source branch.
        helper, _ = self.conditional(field)
        if not helper:
            raise Unsupported
        arm = re.fullmatch(
            r"    \| V(Rec[0-9]*) \{ val: \1 \}\n    \| VBool \{ val: Bool \}\n", arms
        )
        if not arm:
            raise Unsupported
        record = arm[1]
        helper = self.snake(helper)
        signature = rf"^fn {helper}\([^()\n]*\) -> {name} \{{\s*\(V{record} \{{\s*val:\s*{record} \{{"
        if len(re.findall(signature, self.code, re.MULTILINE)) != 1:
            raise Unsupported
        payload = ("record", record, self.fields(record))
        return ("wrapped", payload, frozenset({"V" + record}))

    def queue_sum(self, name, arms):
        # Several messages can share a layout, and separate queues can use
        # the same tag. Identify variants by both tag and complete field set.
        body = _module_body(self.source)
        if not body:
            raise Unsupported
        token = rf'(?:{IDENT}|\d+|{IDENT}\({IDENT}\))'
        pair = rf'\s*,\s*({IDENT})\s*\|->\s*{token}'
        literal = re.compile(r'\[\s*t\s*\|->\s*"(\w+)"((?:' + pair + r')*)\s*\]')
        shapes = set()
        for match in literal.finditer(body):
            keys = unique(["t", *re.findall(pair, match[2])])
            shapes.add((match[1], keys))
        variants, fields, allowed = {}, {}, set()
        for arm in arms.splitlines():
            decl = re.fullmatch(r"    \| V(Rec[0-9]+) \{ val: \1 \}", arm)
            if not decl or "V" + decl[1] in variants:
                raise Unsupported
            record = decl[1]
            payload = self.fields(record)
            keys = frozenset(payload)
            if payload.get("t") != ("String",) or any(key != self.snake(key) for key in keys):
                raise Unsupported
            for key, ty in payload.items():
                if fields.setdefault(key, ty) != ty:
                    raise Unsupported
            labels = set(re.findall(rf'\b{record}\s*\{{\s*t:\s*"(\w+)"', self.code))
            if not labels or any((label, keys) not in shapes for label in labels):
                raise Unsupported
            if any(k == keys for _, k in allowed):
                raise Unsupported
            allowed.update((tag, keys) for tag in labels)
            variants["V" + record] = (labels, ("record", record, payload))
        if len(variants) < 2:
            raise Unsupported
        return ("queue", variants, ("record", name, fields), allowed)

    def message_sum(self, name, arms):
        # Anonymous structs have no matching named domain in the module.
        # Tie each one to a unique original literal via the retained tag.
        shapes = message_shapes(self.source)
        variants = {}
        fields = {}
        if len(shapes) < 2 or len(set(shapes.values())) != len(shapes):
            raise Unsupported
        for arm in arms.splitlines():
            decl = re.fullmatch(r"    \| V(Rec[0-9]+) \{ val: \1 \}", arm)
            if not decl or "V" + decl[1] in variants:
                raise Unsupported
            record = decl[1]
            ctor = "V" + record
            payload = self.fields(record)
            prefix = rf"\b{ctor} \{{ val: (_v_*) \}} for \1 in \{{\s*{record} \{{\s*t: "
            tags = re.findall(prefix + r'"([A-Za-z0-9_]+)",', self.code)
            # One payload declaration plus one literal per construction.
            occurrences = re.findall(rf"\b{ctor}\s*\{{\s*val:", self.code)
            if not tags or len(tags) + 1 != len(occurrences):
                raise Unsupported
            tag = tags[0][1]
            if any(label != tag for _, label in tags) or shapes.get(tag) != payload.keys():
                raise Unsupported
            if payload.get("t") != ("String",):
                raise Unsupported
            for key, ty in payload.items():
                if ty[0] not in ("String", "Int", "Bool") or fields.setdefault(key, ty) != ty:
                    raise Unsupported
            variants[ctor] = (tag, ("record", record, payload))
        if unique([tag for tag, _ in variants.values()]) != shapes.keys():
            raise Unsupported
        return ("messages", variants, ("record", name, fields), shapes)

    def mixed_value(self, name, declaration):
        # Tuple components and map values can have disjoint concrete TLA+
        # kinds. Validate both generated wrappers before inspecting any value.
        # Restrict each kind to one constructor so the printed token is
        # unambiguous, including inside a record stored back into the map.
        arms = [line.strip() for line in declaration.splitlines()]
        if len(arms) != 2 or "| VInt { val: Int }" not in arms:
            raise Unsupported
        arms.remove("| VInt { val: Int }")
        variants = {"VInt": ("Int",)}
        if arms[0] == "| VStr { val: String }":
            variants["VStr"] = ("String",)
        else:
            record = re.fullmatch(r"\| V(Rec[0-9]+) \{ val: \1 \}", arms[0])
            if not record:
                raise Unsupported
            # References to the same sum from the record can only consume
            # another wrapper. No alias or unguarded type cycles are allowed.
            self.mixed[name] = variants
            try:
                variants["V" + record[1]] = ("record", record[1], self.fields(record[1]))
            finally:
                del self.mixed[name]
        return ("mixed", variants)

    def field_records(self, name, arms):
        # Anonymous records in a field can have disjoint shapes. Require
        # each complete shape to occur in the source, and never disambiguate
        # two variants by their constructor order or a partial field match.
        body = _module_body(self.source)
        if not body or not self.snake:
            raise Unsupported
        scalar = rf'(?:{IDENT}(?:\.{IDENT})*|\d+|"[A-Za-z0-9_]+")'
        entry = rf'{IDENT}\s*\|->\s*{scalar}'
        nested = rf'\[\s*{entry}(?:\s*,\s*{entry})*\s*\]'
        member = rf'({IDENT})\s*\|->\s*(?:{scalar}|{nested})'
        shapes = set()
        for literal in re.finditer(rf'\[\s*{member}(?:\s*,\s*{member})*\s*\]', body):
            keys = re.findall(member, literal[0])
            if len(keys) == len(set(keys)):
                shapes.add(frozenset(keys))
        variants, fields, allowed = {}, {}, set()
        for arm in arms.splitlines():
            decl = re.fullmatch(r"    \| V(Rec[0-9]+) \{ val: \1 \}", arm)
            if not decl:
                raise Unsupported
            record = decl[1]
            payload = self.fields(record)
            keys = frozenset(payload)
            if keys not in shapes or keys in allowed or fields.keys() & keys:
                raise Unsupported
            if any(self.snake(key) != key for key in keys):
                raise Unsupported
            allowed.add(keys)
            fields.update(payload)
            variants["V" + record] = ("record", record, payload)
        if len(variants) < 2:
            raise Unsupported
        return ("shapes", variants, ("record", name, fields), allowed, {k: k for k in fields})

    def disjoint_values(self, arms):
        """Recover a single record, integer and model-value union.

        Each alternative has a distinct printed token. Check the record
        domain in the module and the finite atoms in the configuration
        before erasing any generated wrapper.
        """
        record = re.fullmatch(
            rf"    \| V({IDENT}) \{{ val: \1 \}}\n"
            r"    \| VInt \{ val: Int \}\n    \| VAtom \{ val: Atom \}\n", arms
        )
        if not record or record[1] in ("Int", "Atom"):
            raise Unsupported
        name = record[1]
        literal = named_literal(self.source, name)
        if not literal or not re.fullmatch(r"\[[^\[\]]+\]", literal):
            raise Unsupported
        fields = self.fields(name)
        keys = []
        for member in literal[1:-1].split(","):
            entry = re.fullmatch(rf"\s*({IDENT})\s*:\s*(?:{IDENT}|\d+\.\.(?:{IDENT}|\d+))\s*", member)
            if not entry:
                raise Unsupported
            keys.append(entry[1])
        if unique(keys) != fields.keys():
            raise Unsupported
        atoms = self.atoms("Atom")
        if not isinstance(atoms, frozenset):
            raise Unsupported
        return ("mixed", {
            "V" + name: ("record", name, fields),
            "VInt": ("Int",),
            "VAtom": ("atom", atoms),
        })

    def atom_or_zero(self, name, arms):
        # Require the same disjoint domain on both sides. In particular,
        # an Int payload in the generated sum is only evidence for zero.
        if not self.snake or not name.endswith("Val") or "<-" in self.config:
            raise Unsupported
        origin = name.removesuffix("Val")
        source = named_literal(self.source, origin)
        match = re.fullmatch(rf"({IDENT})\s+\\(?:union|cup)\s+\{{\s*0\s*\}}", source or "")
        if not match:
            raise Unsupported
        atom = match[1]
        ctor = "V" + atom
        if ctor == "VInt" or arms != (
            f"    | {ctor} {{ val: {atom} }}\n    | VInt {{ val: Int }}\n"
        ):
            raise Unsupported
        helper = (
            f"fn {self.snake(origin)}() -> Set<{name}> {{\n"
            f"    ({{{ctor} {{ val: _v }} for _v in {{x for x: {atom}}}}}"
            " | {VInt { val: _v } for _v in {0}})\n}"
        )
        atoms = self.atoms(atom)
        if not isinstance(atoms, frozenset) or self.code.count(helper) != 1:
            raise Unsupported
        return ("atom_or_zero", ("atom", atoms), ctor)

    def subset_messages(self, name, arms):
        # Some protocols use a literal kind field and sets of configured
        # atoms. Match the source union exactly, including every payload.
        src = _module_body(self.source)
        if (not src or "<-" in self.config or
                len(re.findall(rf"^{name}\s*==", src, re.MULTILINE)) != 1):
            raise Unsupported
        definition = re.search(
            rf"^{name}\s*==\s*(\[[^\[\]]+\](?:\s*\\(?:cup|union)\s*\[[^\[\]]+\])+)"
            rf"\s*(?=^(?:{IDENT}(?:\([^\n()]*\))?\s*==|----|====))", src, re.MULTILINE,
        )
        if not definition:
            raise Unsupported
        fields, variants, expected = {"kind": ("String",)}, {}, ""
        for arm in re.split(r"\s*\\(?:cup|union)\s*", definition[1]):
            tag, *members = arm[1:-1].split(",")
            label = re.fullmatch(r'\s*kind\s*:\s*\{"([a-z][a-z0-9_]*)"\}\s*', tag)
            if not label or not members or _constructor(label[1]) in variants:
                raise Unsupported
            ctor = _constructor(label[1])
            payload, layout = {}, []
            for item in members:
                member = re.fullmatch(rf"\s*([a-z][a-z0-9_]*)\s*:\s*SUBSET\s+({IDENT})\s*", item)
                if not member or member[1] in {"kind", "type"} or member[1] in payload:
                    raise Unsupported
                key, domain = member.groups()
                atoms = self.atoms(domain)
                if not isinstance(atoms, frozenset):
                    raise Unsupported
                ty = ("Set", ("atom", atoms))
                if fields.setdefault(key, ty) != ty:
                    raise Unsupported
                payload[key] = ty
                layout.append(f"{key}: Set<{domain}>")
            variants[ctor] = (label[1], ("record", ctor, payload))
            expected += f"    | {ctor} {{ " + ", ".join(layout) + " }\n"
        if arms != expected:
            raise Unsupported
        return ("tagged", variants, ("record", name, fields), "kind")

    def checked_natural_payloads(self, name, field, variants):
        """Accept signed storage only with the complete checked Nat predicate.

        Keep the source Nat schema for every value in both traces. Require
        the declared invariant, its generated entry point and each match arm.
        """
        keys = self.finite.integers
        branches, metadata = [], []
        for ctor, (label, (_, _, payload)) in variants.items():
            if any(t != ("Nat",) for t in payload.values()):
                return False
            metadata.append([name, ctor, ["type", label, list(payload)]])
            tests = " && ".join(f"({k} >= 0)" for k in payload)
            branches.append(f"{ctor} {{ {', '.join(payload)} }} => {tests}")
        labels = re.findall(r"^  - variant labels: (.+)$", self.migration, re.M)
        if len(labels) != 1 or json.loads(labels[0]) != metadata:
            return False

        inv = name + "TypeInv"
        group = re.findall(
            r"^TypeInvariant[ \t]*==\s*((?:/\\\s*\w+\s+)+)(?=----|====|\w+\s*==)",
            _module_body(self.extension) or "", re.M,
        )
        configured = re.findall(r"\bINVARIANTS?\s+([\w\s]+)\Z", self.config)
        if len(group) != 1 or len(configured) != 1 or configured[0].split().count("TypeInvariant") != 1:
            return False
        names = re.findall(IDENT, group[0])
        if names.count(inv) != 1:
            return False

        model = self.code.split("\nmodel probe {")[-1]
        checks = re.findall(r"\binvariants\s*=\s*\[([^\]]*)\];", model)
        if len(checks) != 1 or [i.strip() for i in checks[0].split(",")].count("State::type_invariant") != 1:
            return False
        def method(n):
            bodies = re.findall(
                rf"^    fn {n}\(self\) -> Bool \{{\n(.*?)^    \}}$", self.code, re.M | re.S,
            )
            return " ".join(bodies[0].split()) if len(bodies) == 1 else ""

        calls = method("type_invariant").split(" && ")
        if len(names) != len(calls) or any(
            call != f"self.{self.snake(op)}()" and (op == inv or call != "true")
            for op, call in zip(names, calls)
        ):
            return False
        expected = (
            f"( self.{field}.keys() == {keys} && all _k in {keys} {{ "
            f"( all _e in self.{field}[_k].elements() {{ ( match _e {{ "
            + ", ".join(branches) + " } ) } ) } )"
        )
        return method(self.snake(inv)) == expected

    def tagged_record(self, name, arms):
        # Only a pinned parent can supply the original discriminant. Require
        # both record shapes, both literal tags and the precise payload types.
        base = name.removesuffix("Val")
        structural = base != name and arms.startswith(f"    | V{base} {{ val:")
        if not structural:
            base = name
        field = self.snake(base)
        shape = (
            rf"^{base}TypeInv\s*==\s*{field}\s*\\in\s*\[{self.finite.integers}\s*->\s*"
            r"Seq\((\[[^()\n]+\])\s+\\union\s+(\[[^()\n]+\])\)\s*\]\s*$"
        )
        matches = re.findall(shape, _module_body(self.extension) or "", re.MULTILINE)
        if (len(matches) != 1
                or self.code.count(f"\n    {field}: Map<Int, Seq<{name}>>,\n") != 1):
            raise Unsupported
        fields, payloads = {"kind": ("String",)}, {}
        for arm in matches[0]:
            label, payload = None, {}
            for entry in arm[1:-1].split(","):
                tag = re.fullmatch(r'type\s*:\s*\{"([a-z][a-z0-9_]*)"\}', entry.strip())
                if tag and label is None:
                    label = tag[1]
                    continue
                member = re.fullmatch(r"([a-z][a-z0-9_]*)\s*:\s*(Nat|Int|String|Bool|BOOLEAN)", entry.strip())
                if not member or member[1] in {"kind", "type"} or member[1] in payload:
                    raise Unsupported
                ty = ("Bool" if member[2] == "BOOLEAN" else member[2],)
                if fields.setdefault(member[1], ty) != ty:
                    raise Unsupported
                payload[member[1]] = ty
            if not label or not payload or _constructor(label) in payloads:
                raise Unsupported
            payloads[_constructor(label)] = (label, payload)
        if structural:
            return self.copied_tag_records(name, base, arms, fields, payloads)
        variants, expected = {}, ""
        for ctor, (label, payload) in payloads.items():
            expected += f"    | {ctor} {{ " + ", ".join(f"{k}: {v[0]}" for k, v in payload.items()) + " }\n"
            variants[ctor] = (label, ("record", ctor, payload))
        if arms != expected and not (
            arms == expected.replace(": Nat", ": Int")
            and self.checked_natural_payloads(name, field, variants)
        ):
            raise Unsupported
        return ("tagged", variants, ("record", name, fields), "type")

    def copied_tag_records(self, name, base, arms, fields, payloads):
        # A copied type is ordinary data, independent of the payload
        # shape. Decode the actual string instead of restoring a label
        # from the constructor, even for a failed invariant.
        records, allowed, expected = {}, set(), ""
        for record, (_, payload) in zip((base, base + "Rec2"), payloads.values(), strict=True):
            members = self.fields(record)
            keys = frozenset(members)
            if keys in allowed or members != {"kind": ("String",), **payload}:
                raise Unsupported
            allowed.add(keys)
            records["V" + record] = ("record", record, members)
            expected += f"    | V{record} {{ val: {record} }}\n"
        metadata = re.findall(r"^  - variant labels: (.+)$", self.migration, re.M)
        if (arms != expected or len(metadata) != 1
                or json.loads(metadata[0]) != [[name, ctor, None] for ctor in records]):
            raise Unsupported
        labels = {key: "type" if key == "kind" else key for key in fields}
        return ("shapes", records, ("record", name, fields), allowed, labels)

    def _labels_for(self, name):
        lines = re.findall(r"^  - variant labels: (.+)$", self.migration, re.M)
        if len(lines) != 1:
            raise Unsupported
        records = json.loads(lines[0])
        if not isinstance(records, list) or any(
            not isinstance(row, list) or len(row) != 3 for row in records
        ):
            raise Unsupported
        return [(ctor, descriptor) for ty, ctor, descriptor in records if ty == name]

    def record_and_atom(self, name, record, domain):
        """Require disjoint record and bare-atom alternatives and both original shapes."""
        if self._labels_for(name) != [("V" + record, None), ("V" + domain, None)]:
            raise Unsupported
        atoms = self.atoms(domain)
        fields = self.fields(record)
        if not isinstance(atoms, frozenset) or not fields or not self.snake:
            raise Unsupported
        member = rf"({IDENT})\s*\|->\s*{IDENT}"
        shape = rf"\[\s*{member}(?:\s*,\s*{member})*\s*\]"
        records = re.finditer(shape, _module_body(self.source) or "")
        if not any(re.findall(member, rec[0]) == list(fields) for rec in records):
            raise Unsupported
        return ("mixed", {"V" + record: ("record", record, fields),
                          "V" + domain: ("atom", atoms)})

    def literal_messages(self, name):
        """Authenticate every constructor against literal type tags in a pinned dependency."""
        body = _module_body(self.extension) or ""
        tagged = r'\[\s*type\s*\|->\s*"([a-z][a-z0-9_]*)"'
        # Small grammar for field selections, indexing and simple calls,
        # so a comma inside a function call cannot create a record field.
        value = rf"{IDENT}(?:\.{IDENT}|\[{IDENT}\])*(?:\s*\+\s*(?:{IDENT}|\d+))?"
        call = rf"{IDENT}\({value}(?:,\s*{value})*\)"
        member = rf",\s*({IDENT})\s*\|->\s*(?:{call}|{value})"
        shapes = {}
        records = list(re.finditer(rf"{tagged}(?:{member})+\s*\]", body))
        if not records or len(records) != len(re.findall(r"\[\s*type\s*\|->", body)):
            raise Unsupported
        for rec in records:
            keys = re.findall(member, rec[0])
            if shapes.setdefault(rec[1], keys) != keys:
                raise Unsupported
        declaration = re.search(rf"^type {name} =\n(.*?)\n\n", self.code, re.M | re.S)
        if not declaration or not self.snake:
            raise Unsupported
        src = Reader(declaration[1])
        variants, fields, labels = {}, {"kind": ("String",)}, {"kind": "type"}
        metadata = []
        while src.take("|"):
            ctor = src.read(IDENT)
            tags = [tag for tag in shapes if _constructor(tag) == ctor]
            if len(tags) != 1 or ctor in variants:
                raise Unsupported
            tag = tags[0]
            src.require("{")
            payload = {}
            for raw in shapes[tag]:
                if payload:
                    src.require(",")
                key = src.read(IDENT)
                if (key != self.snake(raw) or key in payload or key == "kind"
                        or labels.setdefault(key, raw) != raw):
                    raise Unsupported
                src.require(":")
                ty = self.type(src)
                prior = fields.setdefault(key, ty)
                # A destination may be optional only on one constructor.
                # JSON is still validated against that constructor's own
                # type. Both print the same bare atoms on present values.
                if prior != ty:
                    if ty[0] == "optional" and ty[1] == prior and prior[0] == "atom":
                        fields[key] = ty
                    elif prior[0] != "optional" or prior[1] != ty or ty[0] != "atom":
                        raise Unsupported
                payload[key] = ty
            src.require("}")
            variants[ctor] = (tag, ("record", ctor, payload))
            metadata.append((ctor, ["type", tag, shapes[tag]]))
        src.done()
        if len(variants) != len(shapes) or metadata != self._labels_for(name):
            raise Unsupported
        return ("tagged", variants, ("record", name, fields), labels)

    def record_sum(self, name, field):
        # Erase only the importer's VRecord { val: Record } wrapper, with
        # the same source record keys and generated field types on every arm.
        if name in self.active or len(re.findall(
            rf"^(?:type|struct) {name}\b", self.code, re.MULTILINE
        )) != 1:
            raise Unsupported
        self.active.add(name)
        if self.extension and not self.finite and name == "Msg":
            result = self.literal_messages(name)
            self.active.remove(name)
            return result
        definitions = re.findall(
            rf"^type {name} =\n((?:[ \t]+\|[^\n]+\n)+)\n", self.code, re.MULTILINE
        )
        if len(definitions) != 1:
            raise Unsupported
        if (re.fullmatch(r"ConditionalVal[0-9]*", name)
                and definitions[0] == "    | VInt { val: Int }\n    | VAtom { val: Atom }\n"):
            atoms = self.atoms("Atom")
            if not isinstance(atoms, frozenset):
                raise Unsupported
            self.active.remove(name)
            return ("mixed", {"VInt": ("Int",), "VAtom": ("atom", atoms)})
        if (re.fullmatch(r"(?:Conditional|Product|OverrideValue)Val[0-9]*", name)
                and "| VInt " in definitions[0]):
            result = self.mixed_value(name, definitions[0])
            self.active.remove(name)
            return result
        if re.fullmatch(r"FieldVal[0-9]*", name):
            # A bare TLA+ value and a quoted string may have identical
            # spelling. Validate the exact arm names and the configured
            # finite domain before interpreting any payload.
            scalar = re.fullmatch(
                r"    \| VStr \{ val: String \}\n"
                rf"    \| V({IDENT}) \{{ val: \1 \}}\n", definitions[0],
            )
            record_atom = re.fullmatch(
                r"    \| V(Rec[0-9]+) \{ val: \1 \}\n"
                rf"    \| V({IDENT}) \{{ val: \2 \}}\n", definitions[0],
            )
            if self.extension and not self.finite and record_atom:
                result = self.record_and_atom(name, *record_atom.groups())
            elif definitions[0] == "    | VInt { val: Int }\n    | VStr { val: String }\n":
                result = self.mixed_value(name, definitions[0])
            elif scalar:
                domain = scalar[1]
                atoms = self.atoms(domain)
                if domain in ("Str", "String") or not isinstance(atoms, frozenset):
                    raise Unsupported
                result = ("mixed", {"VStr": ("String",), "V" + domain: ("atom", atoms)})
            else:
                result = self.field_records(name, definitions[0])
            self.active.remove(name)
            return result
        if re.fullmatch(r"UnionVal[0-9]*", name) and "| VAtom " in definitions[0]:
            result = self.disjoint_values(definitions[0])
            self.active.remove(name)
            return result
        if ("Set<" in definitions[0]
                and re.search(rf"^{name}\s*==\s*\[\s*kind\s*:", self.source, re.MULTILINE)):
            result = self.subset_messages(name, definitions[0])
            self.active.remove(name)
            return result
        if self.finite and self.extension:
            result = self.tagged_record(name, definitions[0])
            self.active.remove(name)
            return result
        if "| VInt { val: Int }" in definitions[0]:
            result = self.atom_or_zero(name, definitions[0])
            self.active.remove(name)
            return result
        if re.fullmatch(r"ConditionalVal[0-9]*", name):
            result = self.conditional_record(name, field, definitions[0])
            self.active.remove(name)
            return result
        record = re.search(r"\| V(Rec[0-9]+) ", definitions[0])
        if (record and re.fullmatch(r"(?:UnionVal|DataMsgVal)[0-9]*", name)
                and re.search(r'\b' + record[1] + r'\s*\{\s*t:\s*"', self.code)
                and not message_shapes(self.source)):
            result = self.queue_sum(name, definitions[0])
            self.active.remove(name)
            return result
        if (record and re.fullmatch(r"DataMsgVal[0-9]*", name)
                and named_literal(self.source, record[1]) is None):
            result = self.message_sum(name, definitions[0])
            self.active.remove(name)
            return result
        constructors = set()
        fields = None
        for line in definitions[0].splitlines():
            arm = re.fullmatch(rf"\s+\| V({IDENT}) \{{ val: \1 \}}", line)
            if not arm or arm[1] in constructors:
                raise Unsupported
            constructors.add(arm[1])
            payload = self.fields(arm[1])
            source = named_literal(self.source, arm[1])
            if not source or not re.fullmatch(r"\[[^\[\]]+\]", source):
                raise Unsupported
            keys = []
            for field in source[1:-1].split(","):
                match = re.fullmatch(rf"\s*({IDENT})\s*:\s*(?:{IDENT}|\d+\.\.(?:{IDENT}|\d+))\s*", field)
                if not match:
                    raise Unsupported
                keys.append(match[1])
            if unique(keys) != payload.keys() or (fields is not None and fields != payload):
                raise Unsupported
            fields = payload
        if len(constructors) < 2:
            raise Unsupported
        self.active.remove(name)
        return ("wrapped", ("record", name, fields), frozenset("V" + c for c in constructors))

    def call_stack(self):
        if self.frames is None:
            self.require_identity(DEFAULT)
            marker = (
                "  - sentinel collapse: lowered None sentinel to Option<T>\n"
                f"  - sentinel name: {DEFAULT}\n"
            )
            if (self.migration.count("sentinel name:") != 1
                    or self.migration.count("sentinel collapse:") != 1 or marker not in self.migration):
                raise Unsupported
            self.frames = frames(self.source, self.code, self.snake, self.atoms)
        return self.frames

    def type(self, src, field=None):
        if src.take("("):
            types = src.items(")", lambda: self.type(src))
            if len(types) < 2:
                raise Unsupported
            return ("tuple", *types)
        if re.compile(RANGE).match(src.text, src.at):
            src.read(RANGE)
            return ("Int",)
        name = src.read(IDENT)
        if name in ("String", "Int", "Bool", "Nat"):
            return (name,)
        if name == "Option":
            src.require("<")
            inner = self.type(src)
            src.require(">")
            if (inner[0] in ("String", "Bool", "atom") and f"sentinel name: {DEFAULT}" in self.migration
                    and re.search(r"^type Msg =", self.code, re.MULTILINE)):
                # Only the original default-initialized locals may be absent.
                return ("pcal-option" if field in self.call_stack().defaults else "present", inner)
            if inner[0] == "tuple":
                helper, arity = self.conditional(field)
                if helper or arity != len(inner) - 1:
                    raise Unsupported
                return ("present", inner)
            return self.optional_value(inner)
        if name in ("Set", "Seq", "Map"):
            src.require("<")
            local = field if f"sentinel name: {DEFAULT}" in self.migration else None
            args = src.items(">", lambda: self.type(src, local))
            if len(args) != (2 if name == "Map" else 1):
                raise Unsupported
            return (name, *args)
        if name == "Msg" and field == "stack" and f"sentinel name: {DEFAULT}" in self.migration:
            return ("pcal-frame", self.call_stack())
        if name in self.labels:
            return ("enum", self.labels[name])
        # Named integer ranges retain their underlying numeric representation.
        aliases = re.findall(rf"^type {name}\s*=\s*([^;\n]+);", self.code, re.MULTILINE)
        if aliases:
            if (
                len(aliases) != 1 or not re.fullmatch(RANGE, aliases[0])
                or len(re.findall(rf"^(?:type|struct) {name}\b", self.code, re.MULTILINE)) != 1
            ):
                raise Unsupported
            return ("Int",)
        if re.search(rf"^type {name};$", self.code, re.MULTILINE):
            atoms = self.atoms(name)
            return ("pooled" if isinstance(atoms, dict) else "atom", atoms)
        if re.search(rf"^type {name} =\n", self.code, re.MULTILINE):
            if name in self.mixed:
                return ("mixed", self.mixed[name])
            return self.record_sum(name, field)
        return ("record", name, self.fields(name))


def unique(items):
    values = frozenset(items)
    if len(values) != len(items):
        raise Unsupported
    return values


def mapping(pairs):
    unique([key for key, _ in pairs])
    return frozenset(pairs)


def from_json(value, ty):
    kind = ty[0]
    if kind == "pcal-frame":
        if not isinstance(value, dict) or len(value) != 1:
            raise Unsupported
        tag, payload = next(iter(value.items()))
        stack = ty[1]
        if tag not in stack.variants or not isinstance(payload, dict):
            raise Unsupported
        if not isinstance(payload.get("pc"), str) or payload["pc"] not in stack.addresses[tag]:
            raise Unsupported
        fields = from_json(payload, ("record", tag, stack.variants[tag]))
        return fields | {("procedure", '"' + tag + '"')}
    if kind == "pcal-option" and value == "None":
        return DEFAULT
    if kind in ("optional", "present", "pcal-option"):
        if kind == "optional" and value == "None":
            return ty[2]
        if isinstance(value, dict) and value.keys() == {"Some"}:
            return from_json(value["Some"], ty[1])
        raise Unsupported
    if kind == "tagged":
        if not isinstance(value, dict) or len(value) != 1:
            raise Unsupported
        ctor, payload = next(iter(value.items()))
        if ctor not in ty[1]:
            raise Unsupported
        tag, record = ty[1][ctor]
        return from_json(payload, record) | {("kind", '"' + tag + '"')}
    if kind in ("wrapped", "messages", "mixed", "atom_or_zero", "queue", "shapes"):
        if not isinstance(value, dict) or len(value) != 1:
            raise Unsupported
        name, payload = next(iter(value.items()))
        if not isinstance(payload, dict) or payload.keys() != {"val"}:
            raise Unsupported
        if kind in ("mixed", "shapes"):
            if name not in ty[1]:
                raise Unsupported
            return from_json(payload["val"], ty[1][name])
        if kind == "atom_or_zero":
            if name == ty[2]:
                return from_json(payload["val"], ty[1])
            if name == "VInt" and type(payload["val"]) is int and payload["val"] == 0:
                return "0"
            raise Unsupported
        if kind == "queue":
            if name not in ty[1]:
                raise Unsupported
            labels, record = ty[1][name]
            result = from_json(payload["val"], record)
            if payload["val"]["t"] not in labels:
                raise Unsupported
            return result
        if kind == "messages":
            if name not in ty[1]:
                raise Unsupported
            tag, record = ty[1][name]
            result = from_json(payload["val"], record)
            if payload["val"]["t"] != tag:
                raise Unsupported
            return result
        if name not in ty[2]:
            raise Unsupported
        return from_json(payload["val"], ty[1])
    if kind == "atom" and isinstance(value, str):
        if isinstance(ty[1], RenamedAtoms):
            if value not in ty[1].decoded:
                raise Unsupported
            return ty[1].decoded[value]
        if value in ty[1]:
            return value
    if kind in ("enum", "pooled") and isinstance(value, str) and value in ty[1]:
        return ty[1][value]
    if kind == "Bool" and type(value) is bool:
        return "TRUE" if value else "FALSE"
    if kind == "String" and isinstance(value, str) and re.fullmatch(STRING, '"' + value + '"'):
        return '"' + value + '"'
    if type(value) is int and (kind == "Int" or (kind == "Nat" and value >= 0)):
        return str(value)
    if kind == "record" and isinstance(value, dict) and value.keys() == ty[2].keys():
        return frozenset((k, from_json(v, ty[2][k])) for k, v in value.items())
    if not isinstance(value, list):
        raise Unsupported
    if kind == "tuple" and len(value) == len(ty) - 1:
        return tuple(from_json(v, t) for v, t in zip(value, ty[1:]))
    if kind in ("Set", "Seq"):
        entries = [from_json(v, ty[1]) for v in value]
        return unique(entries) if kind == "Set" else tuple(entries)
    if kind == "Map":
        pairs = []
        for entry in value:
            if not isinstance(entry, list) or len(entry) != 2:
                raise Unsupported
            pairs.append((from_json(entry[0], ty[1]), from_json(entry[1], ty[2])))
        return mapping(pairs)
    raise Unsupported


class PrintedValue(Reader):
    def __init__(self, text, names, snake, budget):
        super().__init__(text)
        self.names = names
        self.snake = snake
        self.budget = budget

    def parse(self, ty):
        kind = ty[0]
        if kind == "Bool":
            return self.read("TRUE|FALSE")
        if kind == "mixed":
            self.skip()
            token = self.text[self.at:self.at + 1]
            expected = {'"': "String", "[": "record"}.get(token, "Int")
            if re.fullmatch(r"[A-Za-z_]", token):
                expected = "atom"
            for variant in ty[1].values():
                if variant[0] == expected:
                    return self.parse(variant)
            raise Unsupported
        if kind == "tagged":
            labels = ty[3] if isinstance(ty[3], dict) else {k: ty[3] if k == "kind" else k for k in ty[2][2]}
            self.names.setdefault(ty[2][1], labels)
            return self.parse(ty[2])
        if kind == "shapes":
            self.names.setdefault(ty[2][1], ty[4])
            record = self.parse(ty[2])
            if frozenset(dict(record)) not in ty[3]:
                raise Unsupported
            return record
        if kind == "queue":
            self.names.setdefault(ty[2][1], {key: key for key in ty[2][2]})
            record = self.parse(ty[2])
            fields = dict(record)
            if "t" not in fields or (fields["t"][1:-1], frozenset(fields)) not in ty[3]:
                raise Unsupported
            return record
        if kind == "messages":
            self.names.setdefault(ty[2][1], {key: key for key in ty[2][2]})
            record = self.parse(ty[2])
            fields = dict(record)
            if "t" not in fields or ty[3].get(fields["t"][1:-1]) != fields.keys():
                raise Unsupported
            return record
        if kind == "pcal-frame":
            self.names.setdefault("Msg", ty[1].labels)
            return self.parse(("record", "Msg", ty[1].types))
        if kind == "pcal-option":
            return DEFAULT if self.take(DEFAULT) else self.parse(ty[1])
        if kind == "present":
            return self.parse(ty[1])
        if kind == "wrapped":
            # The source declarations established these exact labels.
            self.names.setdefault(ty[1][1], {key: key for key in ty[1][2]})
            return self.parse(ty[1])
        if kind == "pooled":
            return self.read(STRING + "|" + IDENT)
        if kind == "atom_or_zero":
            return "0" if self.take("0") else self.parse(ty[1])
        if kind == "optional":
            if ty[1][0] == "atom":
                return self.read(IDENT)
            return ty[2] if self.take(ty[2]) else self.parse(ty[1])
        if kind == "atom":
            return self.read(IDENT)
        if kind in ("String", "enum"):
            return self.read(STRING)
        if kind in ("Int", "Nat"):
            return self.read(INTEGER)
        if kind == "Set":
            if self.take("{"):
                return unique(self.items("}", lambda: self.parse(ty[1])))
            if ty[1][0] not in ("Int", "Nat"):
                raise Unsupported
            lo = int(self.read(INTEGER))
            self.require("..")
            hi = int(self.read(INTEGER))
            # Do not expand a printed range beyond the number of values
            # available to match it in the report.
            self.budget -= hi - lo + 1
            if lo > hi or self.budget < 0:
                raise Unsupported
            return frozenset(str(i) for i in range(lo, hi + 1))
        if kind == "Seq":
            self.require("<<")
            return tuple(self.items(">>", lambda: self.parse(ty[1])))
        if kind == "tuple":
            self.require("<<")
            values = []
            for t in ty[1:]:
                if values:
                    self.require(",")
                values.append(self.parse(t))
            self.require(">>")
            return tuple(values)
        if kind == "record":
            self.require("[")
            names = self.names.setdefault(ty[1], {})

            def field():
                label = self.read(IDENT)
                key = self.snake(label)
                if key not in ty[2] or names.setdefault(key, label) != label:
                    raise Unsupported
                self.require("|->")
                return key, self.parse(ty[2][key])

            return mapping(self.items("]", field))
        if kind == "Map":
            return self.function(ty[1], ty[2])
        raise Unsupported

    def function(self, key, value):
        if self.take("<<"):
            # TLC prints the unique function on the empty domain as <<>>,
            # even for a partial map with noninteger keys.
            if self.take(">>"):
                return frozenset()
            if key[0] not in ("Int", "Nat"):
                raise Unsupported
            elems = self.items(">>", lambda: self.parse(value))
            return frozenset((str(i), v) for i, v in enumerate(elems, start=1))
        if self.take("["):
            def field():
                if key[0] not in ("String", "enum"):
                    raise Unsupported
                k = '"' + self.read(IDENT) + '"'
                self.require("|->")
                return k, self.parse(value)
            entries = self.items("]", field)
            if not entries:
                raise Unsupported
            return mapping(entries)

        self.require("(")

        def pair():
            k = self.parse(key)
            self.require(":>")
            return k, self.parse(value)

        entries = self.items(")", pair, "@@")
        if not entries:
            raise Unsupported
        return mapping(entries)


def _size(value):
    if isinstance(value, dict):
        return sum(_size(v) for v in value.values())
    if isinstance(value, list):
        return sum(_size(v) for v in value)
    return 1


def same_value(text, value, ty, names, snake):
    try:
        actual = from_json(value, ty)
        printed = PrintedValue(text, names, snake, _size(value) if ".." in text else 0)
        expected = printed.parse(ty)
        printed.done()
        return actual == expected
    except (ValueError, RecursionError):
        return False
