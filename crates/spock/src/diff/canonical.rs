//! Program-independent canonical value representation and state projection.
//!
//! Because `spock_ir::Value` embeds program-local `TypeId`s and field/ctor indices, values from
//! two different compiled programs cannot be compared directly with `==`. This module normalizes
//! values by resolved names so cross-program comparison and label interning are exact.
//!
//! To keep peak RSS bounded on large graphs, [`project_labels`] never retains per-state
//! `Vec<CanonicalValue>` keys or eager predicate strings: it projects into a single reusable
//! scratch buffer, resolves hash collisions by lazily decoding only the stored representative
//! `(Side, state_id)` into a second reusable buffer, and formats HML predicate strings on demand
//! via [`ProjectedLabels::render_predicate`].

use std::{
    fmt::Write as _,
    hash::{Hash, Hasher},
};

use rustc_hash::{FxHashMap, FxHasher};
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

/// Which side of a diff owns a canonical label's representative state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    A,
    B,
}

/// Compact pointer to the first discovered state carrying a canonical observable valuation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LabelRep {
    pub side: Side,
    pub state_id: u32,
}

/// Projects both explored graphs onto their common fields, assigning dense `u32` label IDs
/// so equal observable state valuations have identical IDs across A and B.
///
/// Retains only compact `Vec<u32>` label maps and one [`LabelRep`] per distinct label; human-
/// readable HML predicate strings are formatted lazily on demand via [`Self::render_predicate`].
#[derive(Clone, Debug)]
pub struct ProjectedLabels {
    pub a_labels: Vec<u32>,
    pub b_labels: Vec<u32>,
    /// First discovered representative state for each dense label ID `0..reps.len()`.
    pub reps: Vec<LabelRep>,
}

impl ProjectedLabels {
    /// Number of distinct observable valuations discovered across side A and side B.
    pub fn label_count(&self) -> usize {
        self.reps.len()
    }

    /// Lazily formats the Spock predicate string for `label_id` (e.g. `x == 0 && y == 1`).
    pub fn render_predicate(
        &self,
        label_id: u32,
        common: &CommonFields,
        prog_a: &Program,
        graph_a: &ExploredGraph,
        prog_b: &Program,
        graph_b: &ExploredGraph,
    ) -> String {
        let Some(rep) = self.reps.get(label_id as usize) else {
            return format!("label#{label_id}");
        };
        let (prog, graph, indices) = match rep.side {
            Side::A => (prog_a, graph_a, common.a_indices.as_slice()),
            Side::B => (prog_b, graph_b, common.b_indices.as_slice()),
        };
        format_projected_predicate(common, prog, graph, rep.state_id as usize, indices)
    }

    /// Approximate heap bytes occupied by this projection (`a_labels`, `b_labels`, `reps`).
    pub fn compact_storage_bytes(&self) -> usize {
        self.a_labels.capacity() * std::mem::size_of::<u32>()
            + self.b_labels.capacity() * std::mem::size_of::<u32>()
            + self.reps.capacity() * std::mem::size_of::<LabelRep>()
    }
}

fn format_projected_predicate(
    common: &CommonFields,
    prog: &Program,
    graph: &ExploredGraph,
    state_id: usize,
    indices: &[usize],
) -> String {
    let mut out = String::new();
    for (i, (name, &idx)) in common.names.iter().zip(indices).enumerate() {
        if i > 0 {
            out.push_str(" && ");
        }
        if let Some(val) = graph.decode_field(state_id, idx) {
            let _ = write!(out, "{name} == {}", val.show(prog));
        }
    }
    out
}

fn project_state_into(
    prog: &Program,
    graph: &ExploredGraph,
    state_id: usize,
    indices: &[usize],
    out: &mut Vec<CanonicalValue>,
) {
    out.clear();
    for &idx in indices {
        let val = graph
            .decode_field(state_id, idx)
            .expect("state_id and common field index are in bounds");
        out.push(CanonicalValue::from_ir(prog, &val));
    }
}

#[inline]
fn hash_canonical(vals: &[CanonicalValue]) -> u64 {
    let mut hasher = FxHasher::default();
    vals.hash(&mut hasher);
    hasher.finish()
}

/// Compact open-addressing hash index over [`LabelRep`] entries.
///
/// Each occupied slot packs `(tag << 32) | label_id` where `tag = ((hash >> 32) as u32) | 1` is
/// always non-zero (`0` marks an empty slot). Bucket matches are ALWAYS verified by decoding the
/// stored representative and checking full `Vec<CanonicalValue>` equality.
struct LabelIndex {
    slots: Vec<u64>,
    len: usize,
}

impl LabelIndex {
    const INITIAL_CAPACITY: usize = 64;

    fn new() -> Self {
        Self { slots: vec![0; Self::INITIAL_CAPACITY], len: 0 }
    }

    #[inline]
    fn tag(hash: u64) -> u32 {
        ((hash >> 32) as u32) | 1
    }

    #[inline]
    fn pack(tag: u32, label_id: u32) -> u64 {
        (u64::from(tag) << 32) | u64::from(label_id)
    }

    fn grow(&mut self, rep_hashes: &[u64]) {
        let new_cap = self.slots.len() * 2;
        let mask = new_cap - 1;
        let mut new_slots = vec![0u64; new_cap];
        for &slot in &self.slots {
            if slot == 0 {
                continue;
            }
            let label_id = slot as u32;
            let h = rep_hashes[label_id as usize];
            let packed = Self::pack(Self::tag(h), label_id);
            let mut pos = (h as usize) & mask;
            while new_slots[pos] != 0 {
                pos = (pos + 1) & mask;
            }
            new_slots[pos] = packed;
        }
        self.slots = new_slots;
    }

    #[inline]
    fn insert_new(&mut self, label_id: u32, hash: u64, rep_hashes: &[u64]) {
        if (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow(rep_hashes);
        }
        let mask = self.slots.len() - 1;
        let packed = Self::pack(Self::tag(hash), label_id);
        let mut pos = (hash as usize) & mask;
        while self.slots[pos] != 0 {
            pos = (pos + 1) & mask;
        }
        self.slots[pos] = packed;
        self.len += 1;
    }
}

pub fn project_labels(
    common: &CommonFields,
    prog_a: &Program,
    graph_a: &ExploredGraph,
    prog_b: &Program,
    graph_b: &ExploredGraph,
) -> ProjectedLabels {
    project_labels_with_hash(common, prog_a, graph_a, prog_b, graph_b, hash_canonical)
}

pub(crate) fn project_labels_with_hash(
    common: &CommonFields,
    prog_a: &Program,
    graph_a: &ExploredGraph,
    prog_b: &Program,
    graph_b: &ExploredGraph,
    hash_fn: impl Fn(&[CanonicalValue]) -> u64,
) -> ProjectedLabels {
    let mut index = LabelIndex::new();
    let mut reps: Vec<LabelRep> = Vec::new();
    // Temporary 64-bit hashes per representative for fast table growth without re-decoding;
    // dropped before returning `ProjectedLabels`.
    let mut rep_hashes: Vec<u64> = Vec::new();

    let field_count = common.names.len();
    let mut cur_buf: Vec<CanonicalValue> = Vec::with_capacity(field_count);
    let mut rep_buf: Vec<CanonicalValue> = Vec::with_capacity(field_count);

    let mut intern = |side: Side, state_id: usize| -> u32 {
        let (prog, graph, indices) = match side {
            Side::A => (prog_a, graph_a, common.a_indices.as_slice()),
            Side::B => (prog_b, graph_b, common.b_indices.as_slice()),
        };
        project_state_into(prog, graph, state_id, indices, &mut cur_buf);
        let h = hash_fn(&cur_buf);
        let tag = LabelIndex::tag(h);
        let mask = index.slots.len() - 1;
        let mut pos = (h as usize) & mask;

        loop {
            let slot = index.slots[pos];
            if slot == 0 {
                let id = reps.len() as u32;
                reps.push(LabelRep { side, state_id: state_id as u32 });
                rep_hashes.push(h);
                index.insert_new(id, h, &rep_hashes);
                return id;
            }
            if (slot >> 32) as u32 == tag {
                let cand_id = slot as u32;
                if rep_hashes[cand_id as usize] == h {
                    let rep = reps[cand_id as usize];
                    let (r_prog, r_graph, r_indices) = match rep.side {
                        Side::A => (prog_a, graph_a, common.a_indices.as_slice()),
                        Side::B => (prog_b, graph_b, common.b_indices.as_slice()),
                    };
                    project_state_into(
                        r_prog,
                        r_graph,
                        rep.state_id as usize,
                        r_indices,
                        &mut rep_buf,
                    );
                    if rep_buf == cur_buf {
                        return cand_id;
                    }
                }
            }
            pos = (pos + 1) & mask;
        }
    };

    let mut a_labels = Vec::with_capacity(graph_a.state_count());
    for id in 0..graph_a.state_count() {
        a_labels.push(intern(Side::A, id));
    }
    let mut b_labels = Vec::with_capacity(graph_b.state_count());
    for id in 0..graph_b.state_count() {
        b_labels.push(intern(Side::B, id));
    }

    reps.shrink_to_fit();
    ProjectedLabels { a_labels, b_labels, reps }
}

#[cfg(test)]
mod tests {
    use spock_engine::{GraphOptions, explore_graph};

    use super::*;

    fn load_model(src: &str, model: &str) -> Program {
        spock_types::load("canon_unit.spock", src, Some(model))
            .unwrap_or_else(|d| panic!("{}", d.render("canon_unit.spock", src)))
    }

    fn eager_reference(
        common: &CommonFields,
        prog_a: &Program,
        graph_a: &ExploredGraph,
        prog_b: &Program,
        graph_b: &ExploredGraph,
    ) -> (Vec<u32>, Vec<u32>, Vec<String>) {
        let mut table: FxHashMap<Vec<CanonicalValue>, u32> = FxHashMap::default();
        let mut preds: Vec<String> = Vec::new();
        let mut intern =
            |prog: &Program, graph: &ExploredGraph, id: usize, idxs: &[usize]| -> u32 {
                let vals: Vec<Value> = idxs
                    .iter()
                    .map(|&f| graph.decode_field(id, f).expect("field in bounds"))
                    .collect();
                let key: Vec<CanonicalValue> =
                    vals.iter().map(|v| CanonicalValue::from_ir(prog, v)).collect();
                if let Some(&lbl) = table.get(&key) {
                    return lbl;
                }
                let lbl = preds.len() as u32;
                let pred = common
                    .names
                    .iter()
                    .zip(&vals)
                    .map(|(n, v)| format!("{n} == {}", v.show(prog)))
                    .collect::<Vec<_>>()
                    .join(" && ");
                preds.push(pred);
                table.insert(key, lbl);
                lbl
            };
        let a_labels = (0..graph_a.state_count())
            .map(|id| intern(prog_a, graph_a, id, &common.a_indices))
            .collect();
        let b_labels = (0..graph_b.state_count())
            .map(|id| intern(prog_b, graph_b, id, &common.b_indices))
            .collect();
        (a_labels, b_labels, preds)
    }

    #[test]
    fn forced_zero_hash_collision_matches_eager_reference_and_never_merges() {
        // 200 distinct states on side A and 220 states on side B (200 overlapping + 20 B-only),
        // crossing multiple LabelIndex growth thresholds (64 -> 128 -> 256 -> 512) under constant
        // hash 0.
        let src_a = r#"
struct State { y: Int, x: Int, extra_a: Bool }
impl State {
    action init() -> State { State { y: 0, x: 0, extra_a: false } }
    action next(self) -> State {
        any {
            {
                require self.x < 19;
                State { y: self.y, x: self.x + 1, extra_a: !self.extra_a }
            },
            {
                require self.y < 9;
                State { y: self.y + 1, x: self.x, extra_a: self.extra_a }
            },
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
        let src_b = r#"
struct State { x: Int, y: Int, extra_b: Int }
impl State {
    action init() -> State { State { x: 0, y: 0, extra_b: 1 } }
    action next(self) -> State {
        any {
            {
                require self.x < 21;
                State { x: self.x + 1, y: self.y, extra_b: (self.extra_b + 1) % 2 }
            },
            {
                require self.y < 9;
                State { x: self.x, y: self.y + 1, extra_b: self.extra_b }
            },
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
        let prog_a = load_model(src_a, "m");
        let prog_b = load_model(src_b, "m");
        let ga = explore_graph(&prog_a, &GraphOptions::default()).expect("explore A");
        let gb = explore_graph(&prog_b, &GraphOptions::default()).expect("explore B");
        let common = CommonFields::compute(&prog_a, &prog_b);

        let normal = project_labels(&common, &prog_a, &ga, &prog_b, &gb);
        let collided = project_labels_with_hash(&common, &prog_a, &ga, &prog_b, &gb, |_| 0);
        let (exp_a, exp_b, exp_preds) = eager_reference(&common, &prog_a, &ga, &prog_b, &gb);

        assert_eq!(normal.a_labels, exp_a);
        assert_eq!(normal.b_labels, exp_b);
        assert_eq!(normal.label_count(), 220);
        assert_eq!(collided.a_labels, exp_a);
        assert_eq!(collided.b_labels, exp_b);
        assert_eq!(collided.reps, normal.reps);

        for (lbl, expected_pred) in exp_preds.iter().enumerate() {
            assert_eq!(
                collided.render_predicate(lbl as u32, &common, &prog_a, &ga, &prog_b, &gb),
                *expected_pred
            );
        }
    }

    #[test]
    fn mutation_single_field_difference_never_collides_under_constant_hash() {
        let src_a = r#"
struct State { x: Int, tag: String }
impl State {
    action init() -> State { State { x: 1, tag: "alpha" } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }
"#;
        let src_b = r#"
struct State { x: Int, tag: String }
impl State {
    action init() -> State { State { x: 1, tag: "beta" } }
    action next(self) -> State { self }
}
model m { init = State::init; next = State::next; }
"#;
        let prog_a = load_model(src_a, "m");
        let prog_b = load_model(src_b, "m");
        let ga = explore_graph(&prog_a, &GraphOptions::default()).expect("explore A");
        let gb = explore_graph(&prog_b, &GraphOptions::default()).expect("explore B");
        let common = CommonFields::compute(&prog_a, &prog_b);

        let proj = project_labels_with_hash(&common, &prog_a, &ga, &prog_b, &gb, |_| 0);
        assert_eq!(proj.label_count(), 2);
        assert_ne!(proj.a_labels[0], proj.b_labels[0]);
        assert_eq!(
            proj.render_predicate(proj.a_labels[0], &common, &prog_a, &ga, &prog_b, &gb),
            "tag == \"alpha\" && x == 1"
        );
        assert_eq!(
            proj.render_predicate(proj.b_labels[0], &common, &prog_a, &ga, &prog_b, &gb),
            "tag == \"beta\" && x == 1"
        );
    }
}
