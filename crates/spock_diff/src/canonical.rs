//! Program-independent canonical value representation and state projection.
//!
//! Because `spock_ir::Value` embeds program-local `TypeId`s and field/ctor indices, values from
//! two different compiled programs cannot be compared directly with `==`. This module normalizes
//! values by resolved names so cross-program comparison and label interning are exact.

use std::fmt::Write as _;

use rustc_hash::FxHashMap;
use spock_engine::ExploredGraph;
use spock_ir::{Program, TypeDefKind, Value, abstract_atom};

/// A program-independent canonical value for cross-program comparison.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CanonicalValue {
    Bool(bool),
    Int(i64),
    Atom(String),
    Struct(Vec<(String, CanonicalValue)>),
    Ctor(String, Vec<CanonicalValue>),
    Tuple(Vec<CanonicalValue>),
    Set(Vec<CanonicalValue>),
    Seq(Vec<CanonicalValue>),
    Map(Vec<(CanonicalValue, CanonicalValue)>),
    BitVec(String),
    Float(String),
    Rational(String),
    Char(char),
    String(String),
}

impl CanonicalValue {
    pub fn from_ir(program: &Program, val: &Value) -> Self {
        match val {
            Value::Bool(b) => Self::Bool(*b),
            Value::Int(n) => Self::Int(*n),
            Value::Atom(ty, idx) => {
                let def = program.def(*ty);
                let name = match &def.kind {
                    TypeDefKind::Atoms(atoms) => atoms
                        .get(*idx as usize)
                        .cloned()
                        .unwrap_or_else(|| format!("{}#{idx}", def.name)),
                    TypeDefKind::Abstract => abstract_atom(&def.name, *idx),
                    _ => format!("{}#{idx}", def.name),
                };
                Self::Atom(name)
            }
            Value::Struct(ty, values) => {
                let def = program.def(*ty);
                let mut pairs: Vec<(String, CanonicalValue)> = match &def.kind {
                    TypeDefKind::Struct(fields) => fields
                        .iter()
                        .zip(values)
                        .map(|(f, v)| (f.name.clone(), Self::from_ir(program, v)))
                        .collect(),
                    _ => values
                        .iter()
                        .enumerate()
                        .map(|(i, v)| (i.to_string(), Self::from_ir(program, v)))
                        .collect(),
                };
                pairs.sort_by(|a, b| a.0.cmp(&b.0));
                Self::Struct(pairs)
            }
            Value::Ctor(ty, idx, values) => {
                let def = program.def(*ty);
                let name = match &def.kind {
                    TypeDefKind::Variant(ctors) => ctors
                        .get(*idx as usize)
                        .map(|c| c.name.clone())
                        .unwrap_or_else(|| format!("{}#{idx}", def.name)),
                    _ => format!("{}#{idx}", def.name),
                };
                let args = values.iter().map(|v| Self::from_ir(program, v)).collect();
                Self::Ctor(name, args)
            }
            Value::Tuple(items) => {
                Self::Tuple(items.iter().map(|v| Self::from_ir(program, v)).collect())
            }
            Value::Set(items) => {
                let mut elems: Vec<CanonicalValue> =
                    items.iter().map(|v| Self::from_ir(program, v)).collect();
                elems.sort();
                elems.dedup();
                Self::Set(elems)
            }
            Value::Seq(items) => {
                Self::Seq(items.iter().map(|v| Self::from_ir(program, v)).collect())
            }
            Value::Map(pairs) => {
                let mut entries: Vec<(CanonicalValue, CanonicalValue)> = pairs
                    .iter()
                    .map(|(k, v)| (Self::from_ir(program, k), Self::from_ir(program, v)))
                    .collect();
                entries.sort_by(|a, b| a.0.cmp(&b.0));
                Self::Map(entries)
            }
            Value::BitVec(bv) => Self::BitVec(bv.to_string()),
            Value::Float(f) => Self::Float(f.to_string()),
            Value::Rational(r) => Self::Rational(r.to_string()),
            Value::Char(c) => Self::Char(*c),
            Value::String(s) => Self::String(s.clone()),
        }
    }
}

/// Formats a full decoded state as a compact human-readable Spock record, e.g. `{ x: 0, y: 1 }`.
pub fn format_state(program: &Program, values: &[Value]) -> String {
    let fields = program.state_fields();
    if fields.is_empty() {
        return "{}".to_owned();
    }
    let mut out = String::from("{ ");
    for (i, (field, val)) in fields.iter().zip(values).enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}: {}", field.name, val.show(program));
    }
    out.push_str(" }");
    out
}

/// Common non-ghost state fields shared by two programs, with each side's field indices in a
/// consistent sorted order by field name.
#[derive(Clone, Debug)]
pub struct CommonFields {
    pub names: Vec<String>,
    pub a_indices: Vec<usize>,
    pub b_indices: Vec<usize>,
    /// True iff both programs have the exact same set of non-ghost field names.
    pub exact_schema_match: bool,
    /// True iff A has strictly more non-ghost fields than B (so A may stutter on B's fields).
    pub a_has_extra_fields: bool,
    /// True iff B has strictly more non-ghost fields than A.
    pub b_has_extra_fields: bool,
}

impl CommonFields {
    pub fn compute(a: &Program, b: &Program) -> Self {
        let a_map: FxHashMap<&str, usize> = a
            .state_fields()
            .iter()
            .enumerate()
            .filter(|(_, f)| !f.is_ghost())
            .map(|(i, f)| (f.name.as_str(), i))
            .collect();
        let b_map: FxHashMap<&str, usize> = b
            .state_fields()
            .iter()
            .enumerate()
            .filter(|(_, f)| !f.is_ghost())
            .map(|(i, f)| (f.name.as_str(), i))
            .collect();

        let mut names: Vec<String> =
            a_map.keys().filter(|k| b_map.contains_key(*k)).map(|k| (*k).to_owned()).collect();
        names.sort();

        let a_indices: Vec<usize> = names.iter().map(|n| a_map[n.as_str()]).collect();
        let b_indices: Vec<usize> = names.iter().map(|n| b_map[n.as_str()]).collect();

        let exact_schema_match = names.len() == a_map.len() && names.len() == b_map.len();
        let a_has_extra_fields = a_map.len() > names.len();
        let b_has_extra_fields = b_map.len() > names.len();

        Self {
            names,
            a_indices,
            b_indices,
            exact_schema_match,
            a_has_extra_fields,
            b_has_extra_fields,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }
}

/// Projects both explored graphs onto their common fields, assigning dense `u32` label IDs
/// so equal observable state valuations have identical IDs across A and B.
pub struct ProjectedLabels {
    pub a_labels: Vec<u32>,
    pub b_labels: Vec<u32>,
    /// Human-readable Spock predicate string for each label ID (e.g. `x == 0 && y == 1`).
    pub label_predicates: Vec<String>,
}

pub fn project_labels(
    common: &CommonFields,
    prog_a: &Program,
    graph_a: &ExploredGraph,
    prog_b: &Program,
    graph_b: &ExploredGraph,
) -> ProjectedLabels {
    let mut table: FxHashMap<Vec<CanonicalValue>, u32> = FxHashMap::default();
    let mut label_predicates: Vec<String> = Vec::new();

    let mut intern =
        |prog: &Program, graph: &ExploredGraph, state_id: usize, indices: &[usize]| -> u32 {
            let values: Vec<Value> = indices
                .iter()
                .map(|&idx| {
                    graph
                        .decode_field(state_id, idx)
                        .expect("state_id and common field index are in bounds")
                })
                .collect();
            let key: Vec<CanonicalValue> =
                values.iter().map(|v| CanonicalValue::from_ir(prog, v)).collect();
            if let Some(&id) = table.get(&key) {
                return id;
            }
            let id = label_predicates.len() as u32;
            let pred = common
                .names
                .iter()
                .zip(&values)
                .map(|(name, val)| format!("{name} == {}", val.show(prog)))
                .collect::<Vec<_>>()
                .join(" && ");
            label_predicates.push(pred);
            table.insert(key, id);
            id
        };

    let a_labels = (0..graph_a.state_count())
        .map(|id| intern(prog_a, graph_a, id, &common.a_indices))
        .collect();
    let b_labels = (0..graph_b.state_count())
        .map(|id| intern(prog_b, graph_b, id, &common.b_indices))
        .collect();

    ProjectedLabels { a_labels, b_labels, label_predicates }
}
