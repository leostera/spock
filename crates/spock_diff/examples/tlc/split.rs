//! Reverse the importer's per-tag set optimization. Resolve the entire
//! layout from declared types before looking at either graph's values.
use super::values::{RecordLabel, RecordTag, Variants};
use spock_diff::canonical::CanonicalValue as V;
use spock_ir::{Program, Type, TypeDefKind, Value};
use spock_migrate::infer::{to_pascal, to_snake};
use std::collections::BTreeSet;

struct Bucket<'a> {
    index: usize,
    tag_key: &'a str,
    tag: &'a RecordTag,
    fields: &'a [String],
}

#[derive(Default)]
pub struct Layout<'a> {
    pub names: Vec<String>,
    ordinary: Vec<usize>,
    groups: Vec<Vec<Bucket<'a>>>,
}

fn bucket<'a>(
    p: &Program,
    var: &str,
    ty: &str,
    ctor: &str,
    record: &'a RecordLabel,
) -> Option<Bucket<'a>> {
    let (tag_key, tag, fields) = record;
    let field = to_snake(&format!("{var}_{}", tag.name()));
    let index = p.state_fields().iter().position(|f| f.name == field)?;
    let Type::Set(elem) = p.tys[p.state_fields()[index].ty.index()] else { return None };
    let Type::Def(id) = p.tys[elem.index()] else { return None };
    let TypeDefKind::Struct(payload) = &p.def(id).kind else { return None };
    if p.def(id).name != to_pascal(&format!("{ty}_{ctor}"))
        || fields.is_empty()
        || fields.len() != payload.len()
        || fields.iter().zip(payload).any(|(k, f)| to_snake(k) != f.name)
    {
        return None;
    }
    Some(Bucket { index, tag_key, tag, fields })
}

impl<'a> Layout<'a> {
    pub fn new(p: &Program, log: &str, variants: &'a Variants) -> Result<Self, String> {
        let mut result = Self::default();
        let mut used = BTreeSet::new();
        for line in log.lines() {
            let Some(text) = line.strip_prefix("  - tag-set splitting: split `") else { continue };
            let (var, count) = text.split_once("` into ").ok_or("malformed split header")?;
            let count: usize = count
                .strip_suffix(" per-tag sets")
                .and_then(|s| s.parse().ok())
                .ok_or("malformed split count")?;
            let mut candidates = variants.iter().filter_map(|(ty, ctors)| {
                if ctors.len() != count || count < 2 {
                    return None;
                }
                ctors
                    .iter()
                    .map(|(ctor, r)| bucket(p, var, ty, ctor, r.as_ref()?))
                    .collect::<Option<Vec<_>>>()
            });
            let group = candidates.next().ok_or("missing split record layout")?;
            if candidates.next().is_some() || group.iter().any(|b| !used.insert(b.index)) {
                return Err("ambiguous split record layout".into());
            }
            result.names.push(to_snake(var));
            result.groups.push(group);
        }
        for (i, f) in p.state_fields().iter().enumerate() {
            if !used.contains(&i) {
                result.names.push(f.name.clone());
                result.ordinary.push(i);
            }
        }
        if result.names.iter().collect::<BTreeSet<_>>().len() != result.names.len() {
            return Err("duplicate source variable".into());
        }
        Ok(result)
    }

    pub fn decode(
        &self,
        state: &[Value],
        mut decode: impl FnMut(&Value) -> Result<V, String>,
    ) -> Result<Vec<V>, String> {
        let mut values = Vec::with_capacity(self.names.len());
        for group in &self.groups {
            let mut records = Vec::new();
            for b in group {
                let Value::Set(items) = &state[b.index] else {
                    return Err("missing message bucket".into());
                };
                for item in items.iter() {
                    let Value::Struct(_, payload) = item else {
                        return Err("invalid bucket record".into());
                    };
                    if payload.len() != b.fields.len() {
                        return Err("incomplete bucket record".into());
                    }
                    let mut record = vec![(V::String(b.tag_key.into()), b.tag.value())];
                    for (key, v) in b.fields.iter().zip(payload) {
                        record.push((V::String(key.clone()), decode(v)?));
                    }
                    records.push(super::values::map(record)?);
                }
            }
            records.sort_unstable();
            if records.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err("duplicate decoded message".into());
            }
            values.push(V::Set(records));
        }
        for &i in &self.ordinary {
            values.push(decode(&state[i])?);
        }
        Ok(values)
    }
}
