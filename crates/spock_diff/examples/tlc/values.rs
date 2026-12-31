//! Decode the finite TLA+ value subset in TLC's DOT labels. In TLA+, a sequence
//! is a function on 1..Len and a record is a function on string keys.
use std::collections::{BTreeMap, BTreeSet};

use serde::de::{self, Deserializer, MapAccess, Visitor};

use spock_diff::canonical::CanonicalValue as V;
use spock_ir::{Program, TypeDefKind, Value};
use spock_migrate::infer::to_snake;

pub type Strings = BTreeMap<String, BTreeMap<String, String>>;

// Decode as a stream of entries. Deserializing into a BTreeMap directly would
// silently overwrite a repeated enum name before we could reject it.
struct StringLabels;

impl<'de> Visitor<'de> for StringLabels {
    type Value = Strings;

    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("an object mapping enum types to string/constructor pairs")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut entries: A) -> Result<Strings, A::Error> {
        let mut labels = Strings::new();
        while let Some((name, pairs)) = entries.next_entry::<String, Vec<(String, String)>>()? {
            // A state bijection alone cannot detect two fields containing
            // distinct constructors that decode to the same string.
            let mut literals = BTreeSet::new();
            let mut constructors = BTreeMap::new();
            for (literal, ctor) in pairs {
                if !literals.insert(literal.clone()) || constructors.insert(ctor, literal).is_some()
                {
                    return Err(de::Error::custom("non-injective string-set labels"));
                }
            }
            if labels.insert(name, constructors).is_some() {
                return Err(de::Error::custom("duplicate enum type in string-set labels"));
            }
        }
        Ok(labels)
    }
}

// Model values and strings can have the same spelling in TLA+.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, serde::Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum RecordTag {
    Literal(String),
    ModelValue { atom: String },
}

impl RecordTag {
    pub fn name(&self) -> &str {
        match self {
            Self::Literal(s) | Self::ModelValue { atom: s } => s,
        }
    }

    pub fn value(&self) -> V {
        match self {
            Self::Literal(s) => V::String(s.clone()),
            Self::ModelValue { atom } => V::Atom(atom.clone()),
        }
    }
}

pub type RecordLabel = (String, RecordTag, Vec<String>);
pub type Variants = BTreeMap<String, BTreeMap<String, Option<RecordLabel>>>;

fn variant_labels(text: &str) -> Result<Variants, String> {
    let rows: Vec<(String, String, Option<RecordLabel>)> =
        serde_json::from_str(text).map_err(|e| e.to_string())?;
    let mut variants = Variants::new();
    let mut tags = BTreeSet::new();
    for (name, ctor, record) in rows {
        let ctors = variants.entry(name.clone()).or_default();
        if let Some(previous) = ctors.values().next()
            && previous.as_ref().map(|r| &r.0) != record.as_ref().map(|r| &r.0)
        {
            return Err("inconsistent variant discriminant".into());
        }
        if let Some((key, tag, fields)) = &record {
            let unique: BTreeSet<_> = fields.iter().map(|f| to_snake(f)).collect();
            if key.is_empty()
                || matches!(tag, RecordTag::ModelValue { atom } if atom.is_empty()
                    || atom.bytes().any(|b| !b.is_ascii_alphanumeric() && b!=b'_')
                    || atom.bytes().all(|b| b.is_ascii_digit() || b==b'_'))
                || fields.contains(key)
                || unique.len() != fields.len()
                || !tags.insert((
                    name,
                    tag.clone(),
                    (key == "mtype" && matches!(tag, RecordTag::ModelValue { .. }))
                        .then_some(unique),
                ))
            {
                return Err("ambiguous tagged record".into());
            }
        }
        if ctors.insert(ctor, record).is_some() {
            return Err("duplicate variant".into());
        }
    }
    Ok(variants)
}

// Atom discriminants are folded into constructors, so no separate
// constant need survive in the generated model. Require the configured
// identity, the declared constructor and an injective mapping.
pub fn validate_tags(
    variants: &Variants,
    config: impl FnOnce() -> Result<String, String>,
) -> Result<(), String> {
    use spock_migrate::cfg::{AssignKind, CfgVal, parse_cfg};
    let mut atoms = BTreeSet::new();
    let mut literal = false;
    use spock_migrate::infer::to_variant_name;
    for ctors in variants.values() {
        let mut layouts = BTreeMap::new();
        for (ctor, record) in ctors {
            match record {
                Some((key, RecordTag::ModelValue { atom }, fields)) => {
                    if !matches!(key.as_str(), "type" | "mtype") {
                        return Err("unknown model-value discriminant".into());
                    }
                    layouts.entry(atom).or_insert_with(Vec::new).push((ctor, key, fields));
                }
                Some((_, RecordTag::Literal(_), _)) => literal = true,
                None => {}
            }
        }
        for (atom, shapes) in layouts {
            if !atoms.insert(atom) || shapes.len() > 2 {
                return Err("ambiguous model-value variant".into());
            }
            for (ctor, key, fields) in &shapes {
                let mut expected = to_variant_name(atom);
                if let Some((_, _, other)) = shapes.iter().find(|(name, _, _)| name != ctor) {
                    // Two responses with the same tag must be distinguishable
                    // in both directions by their actual payload fields.
                    let Some(field) = fields.iter().find(|f| !other.contains(f)) else {
                        return Err("ambiguous response layout".into());
                    };
                    if *key != "mtype" {
                        return Err("duplicate model-value tag".into());
                    }
                    expected.push_str("With");
                    expected.push_str(&to_variant_name(field));
                }
                if **ctor != expected {
                    return Err("unconfirmed model-value constructor".into());
                }
            }
        }
    }
    if atoms.is_empty() {
        return Ok(());
    }
    if literal {
        return Err("mixed variant tag kinds".into());
    }
    let cfg = parse_cfg(&config()?)?;
    for atom in atoms {
        let mut bindings = cfg.constants.iter().filter(|c| &c.name == atom);
        let Some(c) = bindings.next() else { return Err("missing model-value tag".into()) };
        if bindings.next().is_some()
            || c.module.is_some()
            || !matches!(&c.kind,AssignKind::Value(CfgVal::ModelValue(v)) if v==atom)
        {
            return Err("unconfirmed model-value tag".into());
        }
    }
    Ok(())
}

pub fn metadata(log: &str) -> Result<(Strings, Option<&str>, Variants), String> {
    let mut variants = None;
    let mut strings = None;
    let mut atoms = None;
    let mut sentinel = None;
    for line in log.lines() {
        let header = line
            .strip_prefix("  - string-set labels: ")
            .map(|t| (t, &mut strings))
            .or_else(|| line.strip_prefix("  - string-atom labels: ").map(|t| (t, &mut atoms)));
        if let Some((text, slot)) = header {
            if slot.is_some() {
                return Err("duplicate string labels header".into());
            }
            let mut reader = serde_json::Deserializer::from_str(text);
            *slot = Some(reader.deserialize_map(StringLabels).map_err(|e| e.to_string())?);
            reader.end().map_err(|e| e.to_string())?;
        } else if let Some(text) = line.strip_prefix("  - variant labels: ") {
            if variants.replace(variant_labels(text)?).is_some() {
                return Err("duplicate variant labels header".into());
            }
        } else if let Some(name) = line.strip_prefix("  - sentinel name: ") {
            if sentinel.replace(name).is_some() {
                return Err("duplicate sentinel name header".into());
            }
            if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                return Err("invalid sentinel name".into());
            }
        }
    }
    let mut strings = strings.unwrap_or_default();
    for (ty, labels) in atoms.unwrap_or_default() {
        if strings.insert(ty, labels).is_some() {
            return Err("conflicting atom and enum labels".into());
        }
    }
    let variants = variants.unwrap_or_default();
    if variants.keys().any(|name| strings.contains_key(name)) {
        return Err("duplicate enum layout".into());
    }
    Ok((strings, sentinel, variants))
}

pub(super) fn map(mut entries: Vec<(V, V)>) -> Result<V, String> {
    entries.sort_unstable();
    if entries.windows(2).any(|w| w[0].0 == w[1].0) {
        return Err("duplicate function key".into());
    }
    Ok(V::Map(entries))
}

fn sequence(items: Vec<V>) -> V {
    V::Map(items.into_iter().enumerate().map(|(i, v)| (V::Int(i as i64 + 1), v)).collect())
}

// Keep string keys of maps literal. Only a Spock struct field was encoded
// as an identifier, so only that case may use the inverse of to_snake.
#[derive(Default)]
pub struct SourceNames {
    pub atoms: Strings,
    candidates: BTreeMap<String, Option<String>>,
    pub used: BTreeMap<String, String>,
}

impl SourceNames {
    // A model atom is distinct from a string with the same spelling. Use
    // the original configuration and the compiled constant binding together.
    // Guessing from an "_atom" suffix alone would corrupt literal atom names.
    pub fn bind_atoms(&mut self, p: &Program, cfg: &str, strings: &Strings) -> Result<(), String> {
        use spock_migrate::cfg::{AssignKind, CfgVal, parse_cfg};
        use spock_migrate::infer::to_const_name;
        fn includes(value: &CfgVal, atom: &str) -> bool {
            match value {
                CfgVal::ModelValue(s) => atom == s,
                CfgVal::Set(items) => items.iter().any(|v| includes(v, atom)),
                _ => false,
            }
        }
        let mut assigned = BTreeSet::new();
        let cfg = parse_cfg(cfg)?;
        for c in &cfg.constants {
            let AssignKind::Value(CfgVal::ModelValue(raw)) = &c.kind else { continue };
            if c.module.is_some() {
                continue;
            }
            let name = to_const_name(&c.name);
            let Some(binding) = p.consts.iter().find(|b| b.name == name) else { continue };
            let Some(spock_ir::ExprKind::Atom(id, index)) = binding.value.as_ref().map(|e| &e.kind)
            else {
                continue;
            };
            let ty = p.def(*id);
            let TypeDefKind::Atoms(domain) = &ty.kind else { continue };
            let atom = domain.get(*index as usize).ok_or("unknown constant atom")?;
            if !assigned.insert(name) {
                return Err("duplicate model-value binding".into());
            }
            if atom != raw {
                let prefix = format!("{}_atom", raw.to_lowercase());
                if !atom
                    .strip_prefix(&prefix)
                    .is_some_and(|suffix| suffix.bytes().all(|b| b == b'_'))
                    || strings.get(&ty.name).is_some_and(|m| m.contains_key(atom))
                    || domain.contains(raw)
                    || cfg
                        .constants
                        .iter()
                        .any(|c| matches!(&c.kind, AssignKind::Value(v) if includes(v,atom)))
                {
                    return Err("unconfirmed model-value renaming".into());
                }
            }
            let labels = self.atoms.entry(ty.name.clone()).or_default();
            if labels.insert(atom.clone(), raw.clone()).is_some_and(|old| old != *raw) {
                return Err("conflicting model-value labels".into());
            }
        }
        for labels in self.atoms.values_mut() {
            if labels.values().collect::<BTreeSet<_>>().len() != labels.len() {
                return Err("non-injective model-value labels".into());
            }
            labels.retain(|atom, raw| atom != raw);
        }
        self.atoms.retain(|_, labels| !labels.is_empty());
        Ok(())
    }

    pub fn observe(&mut self, value: &V) {
        match value {
            V::Map(entries) => {
                for (key, value) in entries {
                    if let V::String(source) = key {
                        let name = to_snake(source);
                        self.candidates
                            .entry(name)
                            .and_modify(|existing| {
                                if existing.as_ref() != Some(source) {
                                    *existing = None;
                                }
                            })
                            .or_insert_with(|| Some(source.clone()));
                    }
                    self.observe(key);
                    self.observe(value);
                }
            }
            V::Set(items) => {
                for item in items {
                    self.observe(item);
                }
            }
            _ => {}
        }
    }

    pub fn resolve(&mut self, name: &str) -> Result<String, String> {
        if self.candidates.is_empty() {
            return Ok(name.to_owned());
        }
        let candidate = self.candidates.get(name).ok_or("missing reference record field")?;
        let original = candidate.as_ref().ok_or("ambiguous reference record field")?;
        if original != name {
            if original.is_empty()
                || !original.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return Err("invalid reference record field".into());
            }
            self.used.insert(name.to_owned(), original.clone());
        }
        Ok(original.clone())
    }
}

pub fn translated(
    p: &Program,
    value: &Value,
    strings: &Strings,
    sentinel: Option<&str>,
    variants: &Variants,
    names: &mut SourceNames,
) -> Result<V, String> {
    let mut rec = |v| translated(p, v, strings, sentinel, variants, names);
    Ok(match value {
        Value::Bool(_) | Value::Int(_) | Value::String(_) => V::from_ir(p, value),
        Value::Atom(id, _) => {
            let V::Atom(atom) = V::from_ir(p, value) else { return Err("invalid atom".into()) };
            match strings.get(&p.def(*id).name).and_then(|labels| labels.get(&atom)) {
                Some(literal) => V::String(literal.clone()),
                None => V::Atom(
                    names
                        .atoms
                        .get(&p.def(*id).name)
                        .and_then(|labels| labels.get(&atom))
                        .cloned()
                        .unwrap_or(atom),
                ),
            }
        }
        Value::Set(xs) => {
            let mut set = xs.iter().map(rec).collect::<Result<Vec<_>, _>>()?;
            set.sort_unstable();
            if set.windows(2).any(|w| w[0] == w[1]) {
                return Err("non-injective set encoding".into());
            }
            V::Set(set)
        }
        Value::Map(items) => map(items
            .iter()
            .map(|(k, v)| Ok((rec(k)?, rec(v)?)))
            .collect::<Result<_, String>>()?)?,
        Value::Seq(xs) | Value::Tuple(xs) => {
            sequence(xs.iter().map(rec).collect::<Result<_, _>>()?)
        }
        Value::Struct(id, values) => {
            let TypeDefKind::Struct(fields) = &p.def(*id).kind else {
                return Err("unknown record".into());
            };
            if fields.len() != values.len() {
                return Err("invalid record".into());
            }
            let mut entries = Vec::new();
            for (f, v) in fields.iter().zip(values) {
                let key = V::String(names.resolve(&f.name)?);
                entries.push((key, translated(p, v, strings, sentinel, variants, names)?));
            }
            map(entries)?
        }
        Value::Ctor(id, i, args) if p.def(*id).name.starts_with("Option<") => {
            let TypeDefKind::Variant(cs) = &p.def(*id).kind else {
                return Err("invalid option".into());
            };
            let absent = V::Atom(sentinel.ok_or("missing sentinel metadata")?.to_owned());
            match (cs[*i as usize].name.as_str(), args.as_slice()) {
                ("None", []) => absent,
                ("Some", [v]) => {
                    let present = rec(v)?;
                    if present == absent {
                        return Err("ambiguous sentinel".into());
                    }
                    present
                }
                _ => return Err("unknown option layout".into()),
            }
        }
        Value::Ctor(id, i, args) if variants.contains_key(&p.def(*id).name) => {
            let def = p.def(*id);
            let TypeDefKind::Variant(cs) = &def.kind else { return Err("unknown variant".into()) };
            let ctor = &cs[*i as usize];
            let labels = &variants[&def.name];
            if labels.len() != cs.len() || ctor.fields.len() != args.len() {
                return Err("incomplete variant layout".into());
            }
            match labels.get(&ctor.name).ok_or("missing variant label")? {
                None if args.len() == 1 && ctor.fields[0].name == "val" => rec(&args[0])?,
                Some((key, tag, fields)) if fields.len() == args.len() => {
                    let mut entries = vec![(V::String(key.clone()), tag.value())];
                    for ((name, field), arg) in fields.iter().zip(&ctor.fields).zip(args) {
                        if to_snake(name) != field.name {
                            return Err("mismatched variant payload".into());
                        }
                        entries.push((V::String(name.clone()), rec(arg)?));
                    }
                    map(entries)?
                }
                _ => return Err("invalid variant payload".into()),
            }
        }
        Value::Ctor(id, i, args) if args.is_empty() => {
            let def = p.def(*id);
            let TypeDefKind::Variant(cs) = &def.kind else { return Err("unknown enum".into()) };
            let name = &cs[*i as usize].name;
            let Some(pairs) = strings.get(&def.name) else {
                return Err(format!("no string labels for {}", def.name));
            };
            let s = pairs.get(name).ok_or("missing enum label")?;
            V::String(s.clone())
        }
        _ => return Err("unsupported translated value".into()),
    })
}

struct Reader<'a>(&'a str);
impl<'a> Reader<'a> {
    fn take(&mut self, token: &str) -> bool {
        self.0 = self.0.trim_start();
        if let Some(tail) = self.0.strip_prefix(token) {
            self.0 = tail;
            true
        } else {
            false
        }
    }
    fn need(&mut self, token: &str) -> Result<(), String> {
        if self.take(token) { Ok(()) } else { Err(format!("expected {token} in TLC value")) }
    }
    fn word(&mut self) -> Result<&'a str, String> {
        self.0 = self.0.trim_start();
        let end =
            self.0.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(self.0.len());
        if end == 0 {
            return Err("expected TLC identifier".into());
        }
        let (s, rest) = self.0.split_at(end);
        self.0 = rest;
        Ok(s)
    }
    fn number(&mut self) -> Result<i64, String> {
        let minus = self.take("-");
        let v = self.word()?.parse::<i64>().map_err(|_| "invalid TLC integer")?;
        Ok(if minus { -v } else { v })
    }
    fn value(&mut self, depth: usize) -> Result<V, String> {
        if depth > 128 {
            return Err("TLC value nesting limit".into());
        }
        let tuple = self.take("<<");
        if tuple || self.take("{") {
            let end = if tuple { ">>" } else { "}" };
            let mut xs = Vec::new();
            if !self.take(end) {
                loop {
                    xs.push(self.value(depth + 1)?);
                    if self.take(end) {
                        break;
                    }
                    self.need(",")?;
                }
            }
            if tuple {
                return Ok(sequence(xs));
            }
            xs.sort_unstable();
            xs.dedup();
            return Ok(V::Set(xs));
        }
        let record = self.take("[");
        if record || self.take("(") {
            let end = if record { "]" } else { ")" };
            let mut items = Vec::new();
            if !self.take(end) {
                loop {
                    let key = if record {
                        V::String(self.word()?.into())
                    } else {
                        self.value(depth + 1)?
                    };
                    self.need(if record { "|->" } else { ":>" })?;
                    items.push((key, self.value(depth + 1)?));
                    if self.take(end) {
                        break;
                    }
                    self.need(if record { "," } else { "@@" })?;
                }
            }
            return map(items);
        }
        if self.0.starts_with('"') {
            let mut reader = serde_json::Deserializer::from_str(self.0).into_iter::<String>();
            let s = reader.next().ok_or("missing string")?.map_err(|_| "invalid TLC string")?;
            self.0 = &self.0[reader.byte_offset()..];
            return Ok(V::String(s));
        }
        if self.0.starts_with('-') || self.0.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            let n = self.number()?;
            return if self.take("..") {
                let last = self.number()?;
                if last.saturating_sub(n) > 100000 {
                    return Err("oversized TLC interval".into());
                }
                Ok(V::Set((n..=last).map(V::Int).collect()))
            } else {
                Ok(V::Int(n))
            };
        }
        Ok(match self.word()? {
            "TRUE" => V::Bool(true),
            "FALSE" => V::Bool(false),
            id => V::Atom(id.into()),
        })
    }
}

pub fn state(label: &str, fields: &[&str]) -> Result<Vec<V>, String> {
    let mut r = Reader(label);
    let mut out = vec![None; fields.len()];
    r.take("/\\");
    loop {
        let name = to_snake(r.word()?);
        let i = fields
            .iter()
            .position(|f| *f == name)
            .ok_or_else(|| format!("unmapped field {name}"))?;
        r.need("=")?;
        if out[i].replace(r.value(0)?).is_some() {
            return Err("duplicate field".into());
        }
        if r.0.trim().is_empty() {
            break;
        }
        r.need("/\\")?;
    }
    out.into_iter().collect::<Option<_>>().ok_or("missing field".into())
}
