//! Exact rooted directed-graph isomorphism with independent bijection verification.
//!
//! Soundness contract: `IsoResult::Isomorphic` and `LabeledIsoResult::Isomorphic` are ONLY
//! returned after an explicit bijection `phi: S_A -> S_B` has been constructed and independently
//! verified to preserve vertex labels, initial states, and exact directed transitions.

use std::{
    collections::VecDeque,
    hash::{Hash as _, Hasher as _},
};

use rustc_hash::{FxHashMap, FxHasher};
use spock_engine::ExploredGraph;

/// Result of attempting to prove or disprove isomorphism between two complete transition systems.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IsoResult {
    /// Proven bijection preserving initial states and exact transitions.
    Isomorphic {
        /// True when the bijection also preserves exact state valuations field-for-field.
        exact_states: bool,
    },
    /// Determined non-isomorphic by sound structural/color invariants or exhausted
    /// individualization-refinement search. No separate certificate is carried; `spock diff`
    /// only uses this to add an `unknown` note when both graphs are complete.
    NotIsomorphic,
    /// Could not decide within the isomorphism search budget.
    Unknown(String),
}

/// Result of attempting to prove or disprove isomorphism between two labeled directed graphs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LabeledIsoResult {
    /// Proven bijection `phi: V_A -> V_B` preserving labels, initial flags, and directed edges.
    Isomorphic(Vec<u32>),
    /// Determined non-isomorphic by sound invariants or exhausted search (no separate
    /// certificate is carried).
    NotIsomorphic,
    /// Could not decide within the configured isomorphism budget.
    Unknown(String),
}

/// Checked resource limits for structural graph isomorphism search.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IsoBudget {
    /// Memory-guard upper bound on vertex count for general structural isomorphism.
    pub max_states: usize,
    /// Maximum search-tree nodes explored during individualization-refinement backtracking.
    pub max_search_nodes: usize,
    /// Maximum elementary refinement/probe work units (edge visits and partition updates).
    pub max_work_units: u64,
}

impl Default for IsoBudget {
    fn default() -> Self {
        Self { max_states: 1_000_000, max_search_nodes: 50_000, max_work_units: 100_000_000 }
    }
}

const MAX_AUT_GENERATORS: usize = 64;
const MAX_PROBES_PER_FRAME: usize = 4;
const MAX_TOTAL_PROBES: usize = 256;
const PROBE_MAX_NODES: usize = 32;
const PROBE_MAX_WORK: u64 = 500_000;

/// Compact CSR representation of a vertex-labeled rooted directed graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LabeledDigraph {
    offsets: Vec<usize>,
    targets: Vec<u32>,
    labels: Vec<u32>,
    is_init: Vec<bool>,
}

impl LabeledDigraph {
    /// Builds a labeled directed graph from per-vertex labels, initial flags, and adjacency lists.
    /// Outgoing neighbor lists are sorted and deduplicated so each edge `(u, v)` appears once.
    pub fn from_adj(labels: Vec<u32>, is_init: Vec<bool>, adj: &[Vec<u32>]) -> Self {
        let n = labels.len();
        assert_eq!(is_init.len(), n, "is_init length must match vertex count");
        assert_eq!(adj.len(), n, "adjacency length must match vertex count");
        let total_hint: usize = adj.iter().map(Vec::len).sum();
        let mut offsets = Vec::with_capacity(n + 1);
        let mut targets = Vec::with_capacity(total_hint);
        let mut scratch = Vec::new();
        offsets.push(0);
        for row in adj {
            scratch.clear();
            scratch.extend_from_slice(row);
            scratch.sort_unstable();
            scratch.dedup();
            for &v in &scratch {
                assert!((v as usize) < n, "edge target {v} out of range for {n} vertices");
            }
            targets.extend_from_slice(&scratch);
            offsets.push(targets.len());
        }
        Self { offsets, targets, labels, is_init }
    }

    /// Number of vertices in the graph.
    pub fn vertex_count(&self) -> usize {
        self.labels.len()
    }

    /// Total number of deduplicated directed edges.
    pub fn edge_count(&self) -> usize {
        self.targets.len()
    }

    /// Sorted, deduplicated outgoing neighbors of vertex `u`.
    pub fn successors(&self, u: usize) -> &[u32] {
        &self.targets[self.offsets[u]..self.offsets[u + 1]]
    }

    /// Label of vertex `u`.
    pub fn label(&self, u: usize) -> u32 {
        self.labels[u]
    }

    /// Whether vertex `u` is marked as an initial state.
    pub fn is_init(&self, u: usize) -> bool {
        self.is_init[u]
    }
}

/// Zero-copy read view over a rooted vertex-labeled directed graph.
trait DigraphView {
    fn len(&self) -> usize;
    fn edge_count(&self) -> usize;
    fn is_init(&self, u: usize) -> bool;
    fn label(&self, u: usize) -> u32;
    fn successors(&self, u: usize) -> &[u32];
}

impl DigraphView for ExploredGraph {
    fn len(&self) -> usize {
        self.state_count()
    }

    fn edge_count(&self) -> usize {
        ExploredGraph::edge_count(self)
    }

    fn is_init(&self, u: usize) -> bool {
        u < self.initial_count
    }

    fn label(&self, _u: usize) -> u32 {
        0
    }

    fn successors(&self, u: usize) -> &[u32] {
        ExploredGraph::successors(self, u)
    }
}

impl DigraphView for LabeledDigraph {
    fn len(&self) -> usize {
        self.labels.len()
    }

    fn edge_count(&self) -> usize {
        self.targets.len()
    }

    fn is_init(&self, u: usize) -> bool {
        self.is_init[u]
    }

    fn label(&self, u: usize) -> u32 {
        self.labels[u]
    }

    fn successors(&self, u: usize) -> &[u32] {
        LabeledDigraph::successors(self, u)
    }
}

/// Linear-time O(V + E) independent verifier for any `DigraphView` bijection.
fn verify_view_bijection<G: DigraphView>(a: &G, b: &G, phi: &[u32]) -> bool {
    let n = a.len();
    if n != b.len() || phi.len() != n {
        return false;
    }
    let mut seen_b = vec![false; n];
    for (u, &v) in phi.iter().enumerate() {
        let v_usize = v as usize;
        if v_usize >= n || seen_b[v_usize] {
            return false;
        }
        seen_b[v_usize] = true;
        if a.is_init(u) != b.is_init(v_usize) || a.label(u) != b.label(v_usize) {
            return false;
        }
    }
    let mut in_b = vec![false; n];
    for (u, &v) in phi.iter().enumerate() {
        let a_succs = a.successors(u);
        let b_succs = b.successors(v as usize);
        if a_succs.len() != b_succs.len() {
            return false;
        }
        for &w in b_succs {
            let wu = w as usize;
            if wu >= n || in_b[wu] {
                return false;
            }
            in_b[wu] = true;
        }
        for &x in a_succs {
            let xu = x as usize;
            if xu >= n {
                return false;
            }
            let mapped = phi[xu] as usize;
            if !in_b[mapped] {
                return false;
            }
            in_b[mapped] = false;
        }
    }
    true
}

/// Independently verifies that `phi` is a bijection `S_A -> S_B` preserving initial states and
/// exact outgoing transitions (including self-loops) in linear `O(V + E)` time.
pub fn verify_bijection(a: &ExploredGraph, b: &ExploredGraph, phi: &[u32]) -> bool {
    if a.initial_count != b.initial_count {
        return false;
    }
    verify_view_bijection(a, b, phi)
}

/// Independently verifies that `phi` is a bijection `V_A -> V_B` preserving vertex labels,
/// initial flags, and exact outgoing transitions in linear `O(V + E)` time.
pub fn verify_labeled_bijection(a: &LabeledDigraph, b: &LabeledDigraph, phi: &[u32]) -> bool {
    if a.edge_count() != b.edge_count() {
        return false;
    }
    verify_view_bijection(a, b, phi)
}

/// Fast-path O(V + E) check for an exact state-preserving bijection using projected labels
/// when both programs have identical state schemas (`exact_schema_match`).
pub fn try_exact_state_isomorphism(
    a: &ExploredGraph,
    b: &ExploredGraph,
    a_labels: &[u32],
    b_labels: &[u32],
) -> Option<Vec<u32>> {
    let n = a.state_count();
    if n != b.state_count() || a.initial_count != b.initial_count {
        return None;
    }
    if n == 0 {
        return Some(Vec::new());
    }
    let mut b_by_label: FxHashMap<u32, u32> = FxHashMap::default();
    b_by_label.reserve(n);
    for (idx, &lbl) in b_labels.iter().enumerate() {
        // If two distinct states share a label (e.g. only ghost fields differ), fall back to WL.
        if b_by_label.insert(lbl, idx as u32).is_some() {
            return None;
        }
    }
    let mut phi = Vec::with_capacity(n);
    for &lbl in a_labels {
        let &b_idx = b_by_label.get(&lbl)?;
        phi.push(b_idx);
    }
    if verify_bijection(a, b, &phi) { Some(phi) } else { None }
}

/// Checks whether two complete transition systems `a` and `b` are isomorphic up to renaming of
/// states/fields/values using twin/component reduction, incremental active-cell directed color
/// refinement, and verified orbit-pruned iterative backtracking.
pub fn check_isomorphism(
    a: &ExploredGraph,
    b: &ExploredGraph,
    exact_labels: Option<(&[u32], &[u32])>,
) -> IsoResult {
    check_isomorphism_with_budget(a, b, exact_labels, IsoBudget::default())
}

/// Same as [`check_isomorphism`], with explicit resource limits.
pub fn check_isomorphism_with_budget(
    a: &ExploredGraph,
    b: &ExploredGraph,
    exact_labels: Option<(&[u32], &[u32])>,
    budget: IsoBudget,
) -> IsoResult {
    let n = a.state_count();
    if n != b.state_count() || a.initial_count != b.initial_count || a.deadlocks != b.deadlocks {
        return IsoResult::NotIsomorphic;
    }
    if a.depth != b.depth {
        return IsoResult::NotIsomorphic;
    }
    if a.edge_count() != b.edge_count() {
        return IsoResult::NotIsomorphic;
    }
    if n == 0 {
        return IsoResult::Isomorphic { exact_states: true };
    }

    // Fast path: exact state-preserving bijection in O(V + E).
    if let Some((a_lbls, b_lbls)) = exact_labels
        && try_exact_state_isomorphism(a, b, a_lbls, b_lbls).is_some()
    {
        return IsoResult::Isomorphic { exact_states: true };
    }

    match solve_view_iso(a, b, budget) {
        LabeledIsoResult::Isomorphic(phi) => {
            if verify_bijection(a, b, &phi) {
                IsoResult::Isomorphic { exact_states: false }
            } else {
                IsoResult::Unknown("internal isomorphism verification failed".to_owned())
            }
        }
        LabeledIsoResult::NotIsomorphic => IsoResult::NotIsomorphic,
        LabeledIsoResult::Unknown(reason) => IsoResult::Unknown(reason),
    }
}

/// Checks whether two labeled directed graphs `a` and `b` are isomorphic.
pub fn check_labeled_isomorphism(a: &LabeledDigraph, b: &LabeledDigraph) -> LabeledIsoResult {
    check_labeled_isomorphism_with_budget(a, b, IsoBudget::default())
}

/// Same as [`check_labeled_isomorphism`], with explicit resource limits.
pub fn check_labeled_isomorphism_with_budget(
    a: &LabeledDigraph,
    b: &LabeledDigraph,
    budget: IsoBudget,
) -> LabeledIsoResult {
    match solve_view_iso(a, b, budget) {
        LabeledIsoResult::Isomorphic(phi) => {
            if verify_labeled_bijection(a, b, &phi) {
                LabeledIsoResult::Isomorphic(phi)
            } else {
                LabeledIsoResult::Unknown("internal isomorphism verification failed".to_owned())
            }
        }
        LabeledIsoResult::NotIsomorphic => LabeledIsoResult::NotIsomorphic,
        LabeledIsoResult::Unknown(reason) => LabeledIsoResult::Unknown(reason),
    }
}

/// Flat reverse-adjacency CSR built once in O(V + E) directly from a borrowed forward graph.
struct RevCsr {
    offsets: Vec<usize>,
    sources: Vec<u32>,
    has_self_loop: Vec<bool>,
}

impl RevCsr {
    fn build<G: DigraphView>(g: &G) -> Self {
        let n = g.len();
        let mut counts = vec![0usize; n];
        let mut has_self_loop = vec![false; n];
        let mut total_edges = 0usize;
        for (u, self_loop) in has_self_loop.iter_mut().enumerate() {
            let succs = g.successors(u);
            total_edges += succs.len();
            for &v in succs {
                let vu = v as usize;
                if vu == u {
                    *self_loop = true;
                }
                counts[vu] += 1;
            }
        }
        let mut offsets = Vec::with_capacity(n + 1);
        offsets.push(0);
        let mut acc = 0usize;
        for &c in &counts {
            acc += c;
            offsets.push(acc);
        }
        let mut cursor = offsets[..n].to_vec();
        let mut sources = vec![0u32; total_edges];
        for u in 0..n {
            for &v in g.successors(u) {
                let vu = v as usize;
                sources[cursor[vu]] = u as u32;
                cursor[vu] += 1;
            }
        }
        Self { offsets, sources, has_self_loop }
    }

    fn in_neighbors(&self, v: usize) -> &[u32] {
        &self.sources[self.offsets[v]..self.offsets[v + 1]]
    }

    fn in_degree(&self, v: usize) -> usize {
        self.offsets[v + 1] - self.offsets[v]
    }
}

struct GraphPair<'a, G> {
    ga: &'a G,
    rev_a: &'a RevCsr,
    gb: &'a G,
    rev_b: &'a RevCsr,
}

/// Zero-allocation sorted iterator over `N(u) ∪ {u}` given sorted deduplicated `slice`.
struct ClosedSliceIter<'a> {
    slice: &'a [u32],
    idx: usize,
    extra: Option<u32>,
}

impl<'a> ClosedSliceIter<'a> {
    fn new(slice: &'a [u32], self_v: u32, has_self: bool) -> Self {
        Self { slice, idx: 0, extra: if has_self { None } else { Some(self_v) } }
    }
}

impl Iterator for ClosedSliceIter<'_> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        if self.idx < self.slice.len() {
            let cur = self.slice[self.idx];
            if let Some(ex) = self.extra
                && ex < cur
            {
                self.extra = None;
                return Some(ex);
            }
            self.idx += 1;
            Some(cur)
        } else {
            self.extra.take()
        }
    }
}

fn open_slice_iter(slice: &[u32], self_v: u32) -> impl Iterator<Item = u32> + '_ {
    slice.iter().copied().filter(move |&w| w != self_v)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum TwinKind {
    Singleton,
    FalseTwin,
    TrueTwin,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct QuotientLabel {
    label: u32,
    is_init: bool,
    has_self_loop: bool,
    kind: TwinKind,
    size: u32,
}

struct TwinPartition {
    class_of: Vec<u32>,
    classes: Vec<Vec<u32>>,
    kinds: Vec<TwinKind>,
    reduced: bool,
}

fn hash_false_twin<G: DigraphView>(g: &G, rev: &RevCsr, u: usize) -> u64 {
    let mut h = FxHasher::default();
    let u32_id = u as u32;
    let has_loop = rev.has_self_loop[u];
    let out_s = g.successors(u);
    let in_s = rev.in_neighbors(u);
    g.label(u).hash(&mut h);
    g.is_init(u).hash(&mut h);
    has_loop.hash(&mut h);
    (out_s.len() - usize::from(has_loop)).hash(&mut h);
    (in_s.len() - usize::from(has_loop)).hash(&mut h);
    for w in open_slice_iter(out_s, u32_id) {
        w.hash(&mut h);
    }
    0x9e37_79b9_u32.hash(&mut h);
    for w in open_slice_iter(in_s, u32_id) {
        w.hash(&mut h);
    }
    h.finish()
}

fn are_false_twins<G: DigraphView>(g: &G, rev: &RevCsr, u: usize, v: usize) -> bool {
    let lu = rev.has_self_loop[u];
    let lv = rev.has_self_loop[v];
    if g.label(u) != g.label(v) || g.is_init(u) != g.is_init(v) || lu != lv {
        return false;
    }
    let out_u = g.successors(u);
    let out_v = g.successors(v);
    let in_u = rev.in_neighbors(u);
    let in_v = rev.in_neighbors(v);
    if out_u.len() != out_v.len() || in_u.len() != in_v.len() {
        return false;
    }
    open_slice_iter(out_u, u as u32).eq(open_slice_iter(out_v, v as u32))
        && open_slice_iter(in_u, u as u32).eq(open_slice_iter(in_v, v as u32))
}

fn hash_true_twin<G: DigraphView>(g: &G, rev: &RevCsr, u: usize) -> u64 {
    let mut h = FxHasher::default();
    let u32_id = u as u32;
    let has_loop = rev.has_self_loop[u];
    let out_s = g.successors(u);
    let in_s = rev.in_neighbors(u);
    g.label(u).hash(&mut h);
    g.is_init(u).hash(&mut h);
    has_loop.hash(&mut h);
    (out_s.len() + usize::from(!has_loop)).hash(&mut h);
    (in_s.len() + usize::from(!has_loop)).hash(&mut h);
    for w in ClosedSliceIter::new(out_s, u32_id, has_loop) {
        w.hash(&mut h);
    }
    0x85eb_ca6b_u32.hash(&mut h);
    for w in ClosedSliceIter::new(in_s, u32_id, has_loop) {
        w.hash(&mut h);
    }
    h.finish()
}

fn are_true_twins<G: DigraphView>(g: &G, rev: &RevCsr, u: usize, v: usize) -> bool {
    let lu = rev.has_self_loop[u];
    let lv = rev.has_self_loop[v];
    if g.label(u) != g.label(v) || g.is_init(u) != g.is_init(v) || lu != lv {
        return false;
    }
    let out_u = g.successors(u);
    let out_v = g.successors(v);
    let in_u = rev.in_neighbors(u);
    let in_v = rev.in_neighbors(v);
    if out_u.len() != out_v.len() || in_u.len() != in_v.len() {
        return false;
    }
    ClosedSliceIter::new(out_u, u as u32, lu).eq(ClosedSliceIter::new(out_v, v as u32, lv))
        && ClosedSliceIter::new(in_u, u as u32, lu).eq(ClosedSliceIter::new(in_v, v as u32, lv))
}

struct TwinBuilder {
    class_of: Vec<u32>,
    assigned: Vec<bool>,
    classes: Vec<Vec<u32>>,
    kinds: Vec<TwinKind>,
}

impl TwinBuilder {
    fn new(n: usize) -> Self {
        Self {
            class_of: vec![0; n],
            assigned: vec![false; n],
            classes: Vec::new(),
            kinds: Vec::new(),
        }
    }

    fn collect_groups(
        &mut self,
        n: usize,
        kind: TwinKind,
        hash_fn: impl Fn(usize) -> u64,
        eq_fn: impl Fn(usize, usize) -> bool,
    ) {
        let mut heads: FxHashMap<u64, u32> = FxHashMap::default();
        let mut next = vec![u32::MAX; n];
        for u in 0..n {
            if self.assigned[u] {
                continue;
            }
            let h = hash_fn(u);
            if let Some(&prev) = heads.get(&h) {
                next[u] = prev;
            }
            heads.insert(h, u as u32);
        }

        let mut bucket = Vec::new();
        let mut groups: Vec<Vec<u32>> = Vec::new();
        for &head in heads.values() {
            if next[head as usize] == u32::MAX {
                continue;
            }
            bucket.clear();
            let mut cur = head;
            while cur != u32::MAX {
                bucket.push(cur);
                cur = next[cur as usize];
            }
            groups.clear();
            for &u in &bucket {
                let mut placed = false;
                for grp in &mut groups {
                    if eq_fn(u as usize, grp[0] as usize) {
                        grp.push(u);
                        placed = true;
                        break;
                    }
                }
                if !placed {
                    groups.push(vec![u]);
                }
            }
            for grp in groups.drain(..) {
                if grp.len() >= 2 {
                    let cid = self.classes.len() as u32;
                    for &u in &grp {
                        self.assigned[u as usize] = true;
                        self.class_of[u as usize] = cid;
                    }
                    self.classes.push(grp);
                    self.kinds.push(kind);
                }
            }
        }
    }

    fn finish(mut self, n: usize) -> TwinPartition {
        if self.classes.is_empty() {
            return TwinPartition {
                class_of: Vec::new(),
                classes: Vec::new(),
                kinds: Vec::new(),
                reduced: false,
            };
        }
        for u in 0..n {
            if !self.assigned[u] {
                let cid = self.classes.len() as u32;
                self.class_of[u] = cid;
                self.classes.push(vec![u as u32]);
                self.kinds.push(TwinKind::Singleton);
            }
        }
        let reduced = self.classes.len() < n;
        TwinPartition { class_of: self.class_of, classes: self.classes, kinds: self.kinds, reduced }
    }
}

/// Partitions vertices into maximal interchangeable false-twin and true-twin modules in O(V + E).
fn find_twin_partition<G: DigraphView>(g: &G, rev: &RevCsr) -> TwinPartition {
    let n = g.len();
    let mut builder = TwinBuilder::new(n);
    builder.collect_groups(
        n,
        TwinKind::FalseTwin,
        |u| hash_false_twin(g, rev, u),
        |u, v| are_false_twins(g, rev, u, v),
    );
    builder.collect_groups(
        n,
        TwinKind::TrueTwin,
        |u| hash_true_twin(g, rev, u),
        |u, v| are_true_twins(g, rev, u, v),
    );
    builder.finish(n)
}

fn build_quotient_graph<G: DigraphView>(
    g: &G,
    rev: &RevCsr,
    part: &TwinPartition,
    labels: Vec<u32>,
) -> LabeledDigraph {
    let k = part.classes.len();
    let mut is_init = Vec::with_capacity(k);
    let mut adj = Vec::with_capacity(k);
    for (c, members) in part.classes.iter().enumerate() {
        let rep = members[0] as usize;
        is_init.push(g.is_init(rep));
        let mut row = Vec::new();
        for &v in g.successors(rep) {
            let dst = part.class_of[v as usize];
            if dst as usize != c {
                row.push(dst);
            }
        }
        if rev.has_self_loop[rep] {
            row.push(c as u32);
        }
        adj.push(row);
    }
    LabeledDigraph::from_adj(labels, is_init, &adj)
}

struct TwinLayer {
    part_a: TwinPartition,
    part_b: TwinPartition,
}

struct QuotientPair {
    qa: LabeledDigraph,
    qb: LabeledDigraph,
    layer: TwinLayer,
}

enum TwinStepResult {
    NoTwins,
    Mismatch,
    Reduced(Box<QuotientPair>),
}

fn try_twin_step<G: DigraphView>(pair: &GraphPair<'_, G>) -> TwinStepResult {
    let part_a = find_twin_partition(pair.ga, pair.rev_a);
    let part_b = find_twin_partition(pair.gb, pair.rev_b);
    match (part_a.reduced, part_b.reduced) {
        (false, false) => return TwinStepResult::NoTwins,
        (true, false) | (false, true) => return TwinStepResult::Mismatch,
        (true, true) => {
            if part_a.classes.len() != part_b.classes.len() {
                return TwinStepResult::Mismatch;
            }
        }
    }

    let k = part_a.classes.len();
    let mut label_map: FxHashMap<QuotientLabel, u32> = FxHashMap::default();
    let mut labels_a = Vec::with_capacity(k);
    let mut labels_b = Vec::with_capacity(k);
    let mut counts_a: Vec<u32> = Vec::new();
    let mut counts_b: Vec<u32> = Vec::new();

    for (c, members) in part_a.classes.iter().enumerate() {
        let rep = members[0] as usize;
        let q = QuotientLabel {
            label: pair.ga.label(rep),
            is_init: pair.ga.is_init(rep),
            has_self_loop: pair.rev_a.has_self_loop[rep],
            kind: part_a.kinds[c],
            size: members.len() as u32,
        };
        let id = *label_map.entry(q).or_insert_with(|| {
            let next_id = counts_a.len() as u32;
            counts_a.push(0);
            counts_b.push(0);
            next_id
        });
        labels_a.push(id);
        counts_a[id as usize] += 1;
    }

    for (c, members) in part_b.classes.iter().enumerate() {
        let rep = members[0] as usize;
        let q = QuotientLabel {
            label: pair.gb.label(rep),
            is_init: pair.gb.is_init(rep),
            has_self_loop: pair.rev_b.has_self_loop[rep],
            kind: part_b.kinds[c],
            size: members.len() as u32,
        };
        let Some(&id) = label_map.get(&q) else {
            return TwinStepResult::Mismatch;
        };
        labels_b.push(id);
        counts_b[id as usize] += 1;
    }

    if counts_a != counts_b {
        return TwinStepResult::Mismatch;
    }

    let qa = build_quotient_graph(pair.ga, pair.rev_a, &part_a, labels_a);
    let qb = build_quotient_graph(pair.gb, pair.rev_b, &part_b, labels_b);
    TwinStepResult::Reduced(Box::new(QuotientPair { qa, qb, layer: TwinLayer { part_a, part_b } }))
}

fn lift_twin_bijection(layer: &TwinLayer, phi_q: &[u32]) -> Vec<u32> {
    let n = layer.part_a.class_of.len();
    let mut phi = vec![0u32; n];
    for (ca, &cb) in phi_q.iter().enumerate() {
        let verts_a = &layer.part_a.classes[ca];
        let verts_b = &layer.part_b.classes[cb as usize];
        for (&u, &v) in verts_a.iter().zip(verts_b.iter()) {
            phi[u as usize] = v;
        }
    }
    phi
}

fn lift_all_twin_layers(layers: &[TwinLayer], mut phi: Vec<u32>) -> Vec<u32> {
    for layer in layers.iter().rev() {
        phi = lift_twin_bijection(layer, &phi);
    }
    phi
}

/// Shortest directed-path distance from the set of initial vertices (`u32::MAX` if unreachable).
fn bfs_dist_from_init<G: DigraphView>(g: &G) -> Vec<u32> {
    let n = g.len();
    let mut dist = vec![u32::MAX; n];
    let mut queue = VecDeque::new();
    for (u, d) in dist.iter_mut().enumerate() {
        if g.is_init(u) {
            *d = 0;
            queue.push_back(u as u32);
        }
    }
    while let Some(u) = queue.pop_front() {
        let next_d = dist[u as usize].saturating_add(1);
        for &v in g.successors(u as usize) {
            let vu = v as usize;
            if dist[vu] == u32::MAX {
                dist[vu] = next_d;
                queue.push_back(v);
            }
        }
    }
    dist
}

struct TarjanFrame {
    vertex: u32,
    edge_idx: usize,
}

struct TarjanState {
    index: Vec<u32>,
    lowlink: Vec<u32>,
    on_stack: Vec<bool>,
    tarjan_stack: Vec<u32>,
    call_stack: Vec<TarjanFrame>,
    scc_id: Vec<u32>,
    scc_sizes: Vec<u32>,
    next_index: u32,
}

impl TarjanState {
    fn new(n: usize) -> Self {
        Self {
            index: vec![u32::MAX; n],
            lowlink: vec![0u32; n],
            on_stack: vec![false; n],
            tarjan_stack: Vec::with_capacity(n),
            call_stack: Vec::new(),
            scc_id: vec![0u32; n],
            scc_sizes: Vec::new(),
            next_index: 0,
        }
    }

    fn push_vertex(&mut self, v: usize) {
        self.index[v] = self.next_index;
        self.lowlink[v] = self.next_index;
        self.next_index += 1;
        self.on_stack[v] = true;
        self.tarjan_stack.push(v as u32);
        self.call_stack.push(TarjanFrame { vertex: v as u32, edge_idx: 0 });
    }

    fn finish_vertex(&mut self, v: u32) {
        let vu = v as usize;
        if let Some(parent) = self.call_stack.last() {
            let pu = parent.vertex as usize;
            self.lowlink[pu] = self.lowlink[pu].min(self.lowlink[vu]);
        }
        if self.lowlink[vu] != self.index[vu] {
            return;
        }
        let cid = self.scc_sizes.len() as u32;
        let mut size = 0u32;
        while let Some(w) = self.tarjan_stack.pop() {
            self.on_stack[w as usize] = false;
            self.scc_id[w as usize] = cid;
            size += 1;
            if w == v {
                break;
            }
        }
        self.scc_sizes.push(size);
    }

    fn explore_from<G: DigraphView>(&mut self, g: &G, start: usize) {
        self.push_vertex(start);
        while let Some(top) = self.call_stack.last_mut() {
            let v = top.vertex;
            let vu = v as usize;
            let succs = g.successors(vu);
            if top.edge_idx < succs.len() {
                let w = succs[top.edge_idx] as usize;
                top.edge_idx += 1;
                if self.index[w] == u32::MAX {
                    self.push_vertex(w);
                } else if self.on_stack[w] {
                    self.lowlink[vu] = self.lowlink[vu].min(self.index[w]);
                }
            } else {
                self.call_stack.pop();
                self.finish_vertex(v);
            }
        }
    }
}

/// Iterative Tarjan SCC algorithm returning the size of each vertex's strongly connected
/// component in O(V + E) time without recursion.
fn tarjan_scc_sizes<G: DigraphView>(g: &G) -> Vec<u32> {
    let n = g.len();
    let mut state = TarjanState::new(n);
    for start in 0..n {
        if state.index[start] == u32::MAX {
            state.explore_from(g, start);
        }
    }
    state.scc_id.into_iter().map(|cid| state.scc_sizes[cid as usize]).collect()
}

/// Sound isomorphism-invariant initial vertex signature.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct InitialSig {
    label: u32,
    is_init: bool,
    has_self_loop: bool,
    out_degree: u32,
    in_degree: u32,
    dist_from_init: u32,
    scc_size: u32,
}

fn vertex_initial_sigs<G: DigraphView>(g: &G, rev: &RevCsr) -> Vec<InitialSig> {
    let n = g.len();
    let dist = bfs_dist_from_init(g);
    let scc = tarjan_scc_sizes(g);
    (0..n)
        .map(|u| InitialSig {
            label: g.label(u),
            is_init: g.is_init(u),
            has_self_loop: rev.has_self_loop[u],
            out_degree: g.successors(u).len() as u32,
            in_degree: rev.in_degree(u) as u32,
            dist_from_init: dist[u],
            scc_size: scc[u],
        })
        .collect()
}

struct InitialColors {
    a: Vec<u32>,
    b: Vec<u32>,
    num_colors: usize,
}

fn compute_initial_colors<G: DigraphView>(pair: &GraphPair<'_, G>) -> Option<InitialColors> {
    let sigs_a = vertex_initial_sigs(pair.ga, pair.rev_a);
    let sigs_b = vertex_initial_sigs(pair.gb, pair.rev_b);
    let n = sigs_a.len();

    let mut sig_map: FxHashMap<InitialSig, u32> = FxHashMap::default();
    let mut ca = vec![0u32; n];
    let mut cb = vec![0u32; n];
    let mut counts_a: Vec<u32> = Vec::new();
    let mut counts_b: Vec<u32> = Vec::new();

    for (u, &sig) in sigs_a.iter().enumerate() {
        let c = *sig_map.entry(sig).or_insert_with(|| {
            let id = counts_a.len() as u32;
            counts_a.push(0);
            counts_b.push(0);
            id
        });
        ca[u] = c;
        counts_a[c as usize] += 1;
    }

    for (v, &sig) in sigs_b.iter().enumerate() {
        let &c = sig_map.get(&sig)?;
        cb[v] = c;
        counts_b[c as usize] += 1;
    }

    if counts_a != counts_b {
        return None;
    }
    Some(InitialColors { a: ca, b: cb, num_colors: counts_a.len() })
}

/// Decomposes `g` into weakly connected components in O(V + E) time (iterative BFS).
fn weakly_connected_components<G: DigraphView>(g: &G, rev: &RevCsr) -> Vec<Vec<u32>> {
    let n = g.len();
    let mut visited = vec![false; n];
    let mut queue = VecDeque::new();
    let mut comps = Vec::new();

    for start in 0..n {
        if visited[start] {
            continue;
        }
        visited[start] = true;
        queue.push_back(start as u32);
        let mut comp = Vec::new();
        while let Some(u) = queue.pop_front() {
            comp.push(u);
            let uu = u as usize;
            for &v in g.successors(uu) {
                let vu = v as usize;
                if !visited[vu] {
                    visited[vu] = true;
                    queue.push_back(v);
                }
            }
            for &v in rev.in_neighbors(uu) {
                let vu = v as usize;
                if !visited[vu] {
                    visited[vu] = true;
                    queue.push_back(v);
                }
            }
        }
        comps.push(comp);
    }
    comps
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct SigCount {
    sig: InitialSig,
    count: u32,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct CompFingerprint {
    vertex_count: u32,
    edge_count: u32,
    init_count: u32,
    sig_hist: Vec<SigCount>,
}

struct ComponentData {
    orig_vertices: Vec<u32>,
    graph: LabeledDigraph,
    rev: RevCsr,
    fingerprint: CompFingerprint,
}

fn extract_components<G: DigraphView>(g: &G, raw_comps: Vec<Vec<u32>>) -> Vec<ComponentData> {
    let n = g.len();
    let mut local_id = vec![0u32; n];
    let mut result = Vec::with_capacity(raw_comps.len());

    for orig_vertices in raw_comps {
        let cn = orig_vertices.len();
        for (i, &u) in orig_vertices.iter().enumerate() {
            local_id[u as usize] = i as u32;
        }
        let mut labels = Vec::with_capacity(cn);
        let mut is_init = Vec::with_capacity(cn);
        let mut adj = Vec::with_capacity(cn);
        let mut init_count = 0u32;
        for &u in &orig_vertices {
            let uu = u as usize;
            labels.push(g.label(uu));
            let init = g.is_init(uu);
            is_init.push(init);
            if init {
                init_count += 1;
            }
            let row: Vec<u32> = g.successors(uu).iter().map(|&v| local_id[v as usize]).collect();
            adj.push(row);
        }
        let graph = LabeledDigraph::from_adj(labels, is_init, &adj);
        let comp_rev = RevCsr::build(&graph);
        let mut sigs = vertex_initial_sigs(&graph, &comp_rev);
        sigs.sort_unstable();
        let mut sig_hist: Vec<SigCount> = Vec::new();
        for sig in sigs {
            if let Some(last) = sig_hist.last_mut()
                && last.sig == sig
            {
                last.count += 1;
            } else {
                sig_hist.push(SigCount { sig, count: 1 });
            }
        }
        let fingerprint = CompFingerprint {
            vertex_count: cn as u32,
            edge_count: graph.edge_count() as u32,
            init_count,
            sig_hist,
        };
        result.push(ComponentData { orig_vertices, graph, rev: comp_rev, fingerprint });
    }
    result
}

struct CompMember {
    comp_idx: usize,
    iso: Vec<u32>,
}

struct CompClass {
    rep_a_idx: usize,
    members_a: Vec<CompMember>,
    matched_b: Vec<CompMember>,
}

fn cluster_a_components(
    comps_a: &[ComponentData],
    a_indices: &[usize],
    work: &mut WorkBudget,
) -> Result<Vec<CompClass>, LabeledIsoResult> {
    let mut classes: Vec<CompClass> = Vec::new();
    for &ai in a_indices {
        let ca = &comps_a[ai];
        let mut assigned = false;
        for cls in &mut classes {
            let rep = &comps_a[cls.rep_a_idx];
            let pair = GraphPair { ga: &ca.graph, rev_a: &ca.rev, gb: &rep.graph, rev_b: &rep.rev };
            match solve_connected(&pair, work) {
                LabeledIsoResult::Isomorphic(psi) => {
                    cls.members_a.push(CompMember { comp_idx: ai, iso: psi });
                    assigned = true;
                    break;
                }
                LabeledIsoResult::NotIsomorphic => {}
                LabeledIsoResult::Unknown(reason) => return Err(LabeledIsoResult::Unknown(reason)),
            }
        }
        if !assigned {
            let id_iso: Vec<u32> = (0..ca.graph.vertex_count() as u32).collect();
            classes.push(CompClass {
                rep_a_idx: ai,
                members_a: vec![CompMember { comp_idx: ai, iso: id_iso }],
                matched_b: Vec::new(),
            });
        }
    }
    Ok(classes)
}

fn solve_component_bucket(
    comps_a: &[ComponentData],
    comps_b: &[ComponentData],
    a_indices: &[usize],
    b_indices: &[usize],
    phi: &mut [u32],
    work: &mut WorkBudget,
) -> Result<(), LabeledIsoResult> {
    if a_indices.len() == 1 {
        let ca = &comps_a[a_indices[0]];
        let cb = &comps_b[b_indices[0]];
        let pair = GraphPair { ga: &ca.graph, rev_a: &ca.rev, gb: &cb.graph, rev_b: &cb.rev };
        match solve_connected(&pair, work) {
            LabeledIsoResult::Isomorphic(local_phi) => {
                for (u, &v) in local_phi.iter().enumerate() {
                    phi[ca.orig_vertices[u] as usize] = cb.orig_vertices[v as usize];
                }
                return Ok(());
            }
            LabeledIsoResult::NotIsomorphic => return Err(LabeledIsoResult::NotIsomorphic),
            LabeledIsoResult::Unknown(reason) => return Err(LabeledIsoResult::Unknown(reason)),
        }
    }

    let mut classes = cluster_a_components(comps_a, a_indices, work)?;

    for &bi in b_indices {
        let cb = &comps_b[bi];
        let mut matched = false;
        for cls in &mut classes {
            if cls.matched_b.len() >= cls.members_a.len() {
                continue;
            }
            let rep = &comps_a[cls.rep_a_idx];
            let pair = GraphPair { ga: &rep.graph, rev_a: &rep.rev, gb: &cb.graph, rev_b: &cb.rev };
            match solve_connected(&pair, work) {
                LabeledIsoResult::Isomorphic(psi) => {
                    cls.matched_b.push(CompMember { comp_idx: bi, iso: psi });
                    matched = true;
                    break;
                }
                LabeledIsoResult::NotIsomorphic => {}
                LabeledIsoResult::Unknown(reason) => return Err(LabeledIsoResult::Unknown(reason)),
            }
        }
        if !matched {
            return Err(LabeledIsoResult::NotIsomorphic);
        }
    }

    for cls in &classes {
        for (ma, mb) in cls.members_a.iter().zip(cls.matched_b.iter()) {
            let orig_a = &comps_a[ma.comp_idx].orig_vertices;
            let orig_b = &comps_b[mb.comp_idx].orig_vertices;
            for (u, &rep_u) in ma.iso.iter().enumerate() {
                let b_u = mb.iso[rep_u as usize] as usize;
                phi[orig_a[u] as usize] = orig_b[b_u];
            }
        }
    }
    Ok(())
}

fn solve_by_components<G: DigraphView>(
    pair: &GraphPair<'_, G>,
    work: &mut WorkBudget,
) -> LabeledIsoResult {
    let n = pair.ga.len();
    if !work.charge((n + pair.ga.edge_count()).max(1) as u64) {
        return LabeledIsoResult::Unknown(work.exceeded_reason());
    }

    let raw_a = weakly_connected_components(pair.ga, pair.rev_a);
    let raw_b = weakly_connected_components(pair.gb, pair.rev_b);
    if raw_a.len() != raw_b.len() {
        return LabeledIsoResult::NotIsomorphic;
    }
    if raw_a.len() <= 1 {
        return solve_connected(pair, work);
    }

    let comps_a = extract_components(pair.ga, raw_a);
    let comps_b = extract_components(pair.gb, raw_b);

    let mut buckets_a: FxHashMap<CompFingerprint, Vec<usize>> = FxHashMap::default();
    let mut buckets_b: FxHashMap<CompFingerprint, Vec<usize>> = FxHashMap::default();
    for (idx, c) in comps_a.iter().enumerate() {
        buckets_a.entry(c.fingerprint.clone()).or_default().push(idx);
    }
    for (idx, c) in comps_b.iter().enumerate() {
        buckets_b.entry(c.fingerprint.clone()).or_default().push(idx);
    }
    if buckets_a.len() != buckets_b.len() {
        return LabeledIsoResult::NotIsomorphic;
    }

    let mut bucket_pairs: Vec<(Vec<usize>, Vec<usize>)> = Vec::with_capacity(buckets_a.len());
    for (fp, a_indices) in buckets_a {
        let Some(b_indices) = buckets_b.remove(&fp) else {
            return LabeledIsoResult::NotIsomorphic;
        };
        if a_indices.len() != b_indices.len() {
            return LabeledIsoResult::NotIsomorphic;
        }
        bucket_pairs.push((a_indices, b_indices));
    }

    // Solve smaller component buckets first to reject mismatches quickly.
    bucket_pairs.sort_by_key(|(ai, _)| (ai.len(), comps_a[ai[0]].graph.vertex_count()));

    let mut phi = vec![0u32; n];
    for (a_indices, b_indices) in &bucket_pairs {
        if let Err(early) =
            solve_component_bucket(&comps_a, &comps_b, a_indices, b_indices, &mut phi, work)
        {
            return early;
        }
    }
    if verify_view_bijection(pair.ga, pair.gb, &phi) {
        LabeledIsoResult::Isomorphic(phi)
    } else {
        LabeledIsoResult::Unknown("internal component composition verification failed".to_owned())
    }
}

struct WorkBudget {
    max_search_nodes: usize,
    max_work_units: u64,
    nodes_visited: usize,
    work_units: u64,
    total_probes: usize,
}

impl WorkBudget {
    fn new(budget: IsoBudget) -> Self {
        Self {
            max_search_nodes: budget.max_search_nodes,
            max_work_units: budget.max_work_units,
            nodes_visited: 0,
            work_units: 0,
            total_probes: 0,
        }
    }

    fn charge(&mut self, units: u64) -> bool {
        self.work_units = self.work_units.saturating_add(units);
        self.work_units <= self.max_work_units
    }

    fn remaining_work(&self) -> u64 {
        self.max_work_units.saturating_sub(self.work_units)
    }

    fn visit_node(&mut self) -> bool {
        self.nodes_visited += 1;
        self.nodes_visited <= self.max_search_nodes
    }

    fn exceeded_reason(&self) -> String {
        if self.nodes_visited > self.max_search_nodes {
            format!("isomorphism backtracking exceeded {} search nodes", self.max_search_nodes)
        } else {
            format!("isomorphism refinement exceeded {} work units", self.max_work_units)
        }
    }
}

#[derive(Clone, Copy)]
struct SplitRecord {
    parent_cell: u32,
    old_len: u32,
    old_num_cells: u32,
}

#[derive(Clone, Copy)]
struct CountVertex {
    count: u32,
    vertex: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct CountRun {
    count: u32,
    len: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RefineOutcome {
    Equitable,
    Discrete,
    Mismatch,
    BudgetExceeded,
}

#[derive(Clone, Copy)]
enum RefineDir {
    /// Count outgoing edges from each vertex `u` into the active cell `C` (via `in_neighbors`).
    OutIntoActive,
    /// Count incoming edges to each vertex `u` from the active cell `C` (via `successors`).
    InFromActive,
}

/// Per-side vertex partition buffers and reusable refinement scratch.
struct SidePartition {
    order: Vec<u32>,
    pos: Vec<u32>,
    cell_of: Vec<u32>,
    count: Vec<u32>,
    touched: Vec<u32>,
    cell_hit: Vec<bool>,
    touched_cells: Vec<u32>,
    bucket_head: Vec<u32>,
    bucket_next: Vec<u32>,
    group_buf: Vec<CountVertex>,
}

impl SidePartition {
    fn from_colors(colors: &[u32], cell_start: &[u32]) -> Self {
        let n = colors.len();
        let mut cursor = cell_start.to_vec();
        let mut order = vec![0u32; n];
        let mut pos = vec![0u32; n];
        for (u, &c) in colors.iter().enumerate() {
            let slot = cursor[c as usize] as usize;
            cursor[c as usize] += 1;
            order[slot] = u as u32;
            pos[u] = slot as u32;
        }
        Self {
            order,
            pos,
            cell_of: colors.to_vec(),
            count: vec![0; n],
            touched: Vec::new(),
            cell_hit: vec![false; n],
            touched_cells: Vec::new(),
            bucket_head: vec![u32::MAX; n],
            bucket_next: vec![u32::MAX; n],
            group_buf: Vec::new(),
        }
    }

    fn clone_partition_state(&self) -> Self {
        let n = self.order.len();
        Self {
            order: self.order.clone(),
            pos: self.pos.clone(),
            cell_of: self.cell_of.clone(),
            count: vec![0; n],
            touched: Vec::new(),
            cell_hit: vec![false; n],
            touched_cells: Vec::new(),
            bucket_head: vec![u32::MAX; n],
            bucket_next: vec![u32::MAX; n],
            group_buf: Vec::new(),
        }
    }

    fn swap(&mut self, i: usize, j: usize) {
        if i == j {
            return;
        }
        let ui = self.order[i];
        let uj = self.order[j];
        self.order[i] = uj;
        self.order[j] = ui;
        self.pos[uj as usize] = i as u32;
        self.pos[ui as usize] = j as u32;
    }

    fn clear_scratch(&mut self) {
        for &u in &self.touched {
            self.count[u as usize] = 0;
        }
        for &cid in &self.touched_cells {
            let cu = cid as usize;
            self.cell_hit[cu] = false;
            self.bucket_head[cu] = u32::MAX;
        }
        self.touched.clear();
        self.touched_cells.clear();
    }

    fn accumulate_counts<G: DigraphView>(
        &mut self,
        g: &G,
        rev: &RevCsr,
        c_start: usize,
        c_len: usize,
        dir: RefineDir,
    ) -> u64 {
        let mut edge_ops = c_len as u64;
        for idx in c_start..c_start + c_len {
            let w = self.order[idx] as usize;
            let nbrs = match dir {
                RefineDir::OutIntoActive => rev.in_neighbors(w),
                RefineDir::InFromActive => g.successors(w),
            };
            edge_ops += nbrs.len() as u64;
            for &u in nbrs {
                let uu = u as usize;
                if self.count[uu] == 0 {
                    self.touched.push(u);
                    let cid = self.cell_of[uu] as usize;
                    if !self.cell_hit[cid] {
                        self.cell_hit[cid] = true;
                        self.touched_cells.push(cid as u32);
                    }
                    self.bucket_next[uu] = self.bucket_head[cid];
                    self.bucket_head[cid] = u;
                }
                self.count[uu] += 1;
            }
        }
        edge_ops
    }

    fn drain_bucket(&mut self, cid: usize) {
        self.group_buf.clear();
        let mut cur = self.bucket_head[cid];
        self.bucket_head[cid] = u32::MAX;
        while cur != u32::MAX {
            let u = cur as usize;
            self.group_buf.push(CountVertex { count: self.count[u], vertex: cur });
            cur = self.bucket_next[u];
        }
    }

    fn place_run(&mut self, buf_start: usize, buf_end: usize, write_end: usize, new_cid: u32) {
        let mut dst = write_end;
        for bi in buf_start..buf_end {
            dst -= 1;
            let u = self.group_buf[bi].vertex;
            let cur_pos = self.pos[u as usize] as usize;
            self.swap(cur_pos, dst);
            self.cell_of[u as usize] = new_cid;
        }
    }
}

/// Synchronized McKay/Paige-Tarjan ordered partition over graphs `A` and `B` with O(|touched|)
/// incremental active-cell splitting and O(|splits|) trail rollback.
struct CoupledPartition {
    n: usize,
    side_a: SidePartition,
    side_b: SidePartition,
    cell_start: Vec<u32>,
    cell_len: Vec<u32>,
    split_log: Vec<SplitRecord>,
    worklist: VecDeque<u32>,
    in_worklist: Vec<bool>,
    runs_a: Vec<CountRun>,
    runs_b: Vec<CountRun>,
}

impl CoupledPartition {
    fn from_initial_colors(init: &InitialColors) -> Self {
        let n = init.a.len();
        let mut cell_len = vec![0u32; init.num_colors];
        for &c in &init.a {
            cell_len[c as usize] += 1;
        }
        let mut cell_start = Vec::with_capacity(n);
        let mut acc = 0u32;
        for &len in &cell_len {
            cell_start.push(acc);
            acc += len;
        }
        let mut cell_len_vec = Vec::with_capacity(n);
        cell_len_vec.extend_from_slice(&cell_len);

        let side_a = SidePartition::from_colors(&init.a, &cell_start);
        let side_b = SidePartition::from_colors(&init.b, &cell_start);

        let mut worklist = VecDeque::with_capacity(init.num_colors);
        let mut in_worklist = vec![false; n];
        for (c, flag) in in_worklist.iter_mut().enumerate().take(init.num_colors) {
            worklist.push_back(c as u32);
            *flag = true;
        }

        Self {
            n,
            side_a,
            side_b,
            cell_start,
            cell_len: cell_len_vec,
            split_log: Vec::new(),
            worklist,
            in_worklist,
            runs_a: Vec::new(),
            runs_b: Vec::new(),
        }
    }

    /// Creates a self-automorphism probe partition with both sides initialized to `self.side_b`.
    fn clone_side_b_as_pair(&self) -> Self {
        let n = self.n;
        let mut cell_start = Vec::with_capacity(n);
        cell_start.extend_from_slice(&self.cell_start);
        let mut cell_len = Vec::with_capacity(n);
        cell_len.extend_from_slice(&self.cell_len);
        Self {
            n,
            side_a: self.side_b.clone_partition_state(),
            side_b: self.side_b.clone_partition_state(),
            cell_start,
            cell_len,
            split_log: Vec::new(),
            worklist: VecDeque::new(),
            in_worklist: vec![false; n],
            runs_a: Vec::new(),
            runs_b: Vec::new(),
        }
    }

    fn num_cells(&self) -> usize {
        self.cell_start.len()
    }

    fn checkpoint(&self) -> usize {
        self.split_log.len()
    }

    fn cell_slice_b(&self, cid: usize) -> &[u32] {
        let s = self.cell_start[cid] as usize;
        let l = self.cell_len[cid] as usize;
        &self.side_b.order[s..s + l]
    }

    fn enqueue(&mut self, cid: u32) {
        let idx = cid as usize;
        if !self.in_worklist[idx] {
            self.in_worklist[idx] = true;
            self.worklist.push_back(cid);
        }
    }

    fn clear_worklist(&mut self) {
        while let Some(c) = self.worklist.pop_front() {
            self.in_worklist[c as usize] = false;
        }
    }

    fn clear_pass_scratch(&mut self) {
        self.side_a.clear_scratch();
        self.side_b.clear_scratch();
    }

    /// Individualizes `u` in `A` and `w` in `B` out of `target_cell` into a fresh singleton cell
    /// and enqueues the singleton cell for incremental refinement.
    fn individualize(&mut self, target_cell: usize, u: u32, w: u32) {
        let start = self.cell_start[target_cell];
        let old_len = self.cell_len[target_cell];
        let tail = (start + old_len - 1) as usize;

        let pos_u = self.side_a.pos[u as usize] as usize;
        self.side_a.swap(pos_u, tail);
        let pos_w = self.side_b.pos[w as usize] as usize;
        self.side_b.swap(pos_w, tail);

        let old_num_cells = self.cell_start.len() as u32;
        self.split_log.push(SplitRecord {
            parent_cell: target_cell as u32,
            old_len,
            old_num_cells,
        });
        self.cell_len[target_cell] = old_len - 1;
        self.cell_start.push(tail as u32);
        self.cell_len.push(1);
        self.side_a.cell_of[u as usize] = old_num_cells;
        self.side_b.cell_of[w as usize] = old_num_cells;
        self.enqueue(old_num_cells);
    }

    /// Rolls back all splits recorded since `checkpoint` in O(vertices moved) time.
    fn rollback(&mut self, checkpoint: usize) {
        self.clear_worklist();
        while self.split_log.len() > checkpoint {
            let Some(rec) = self.split_log.pop() else {
                break;
            };
            let parent = rec.parent_cell as usize;
            let start = self.cell_start[parent] as usize;
            let cur_len = self.cell_len[parent] as usize;
            let old_len = rec.old_len as usize;
            for &u in &self.side_a.order[start + cur_len..start + old_len] {
                self.side_a.cell_of[u as usize] = rec.parent_cell;
            }
            for &v in &self.side_b.order[start + cur_len..start + old_len] {
                self.side_b.cell_of[v as usize] = rec.parent_cell;
            }
            self.cell_len[parent] = rec.old_len;
            self.cell_start.truncate(rec.old_num_cells as usize);
            self.cell_len.truncate(rec.old_num_cells as usize);
        }
    }

    /// Extracts the unique bijection `phi: V_A -> V_B` when `num_cells() == n`.
    fn extract_bijection(&self) -> Vec<u32> {
        let mut phi = vec![0u32; self.n];
        for c in 0..self.n {
            let slot = self.cell_start[c] as usize;
            let u = self.side_a.order[slot] as usize;
            let v = self.side_b.order[slot];
            phi[u] = v;
        }
        phi
    }

    /// Picks a smallest non-singleton cell, tie-breaking by highest total degree.
    fn pick_branch_cell<G: DigraphView>(&self, ga: &G, rev_a: &RevCsr) -> Option<usize> {
        let mut best: Option<(u32, usize, usize)> = None;
        for c in 0..self.num_cells() {
            let len = self.cell_len[c];
            if len <= 1 {
                continue;
            }
            let rep = self.side_a.order[self.cell_start[c] as usize] as usize;
            let deg = ga.successors(rep).len() + rev_a.in_degree(rep);
            let better = match best {
                None => true,
                Some((best_len, best_deg, _)) => {
                    len < best_len || (len == best_len && deg > best_deg)
                }
            };
            if better {
                best = Some((len, deg, c));
            }
        }
        best.map(|(_, _, c)| c)
    }

    /// Runs incremental active-cell directed color refinement until equitable, discrete,
    /// mismatched, or out of work budget.
    fn refine<G: DigraphView>(
        &mut self,
        pair: &GraphPair<'_, G>,
        work: &mut WorkBudget,
    ) -> RefineOutcome {
        let mut outcome = RefineOutcome::Equitable;
        while let Some(active) = self.worklist.pop_front() {
            self.in_worklist[active as usize] = false;
            if self.num_cells() == self.n {
                outcome = RefineOutcome::Discrete;
                break;
            }
            // Snapshot active cell's contiguous slice. Even if `active` splits during the
            // out-neighbor pass, its original vertex set remains intact inside
            // `[c_start .. c_start + c_len)` for the in-neighbor pass.
            let c_start = self.cell_start[active as usize] as usize;
            let c_len = self.cell_len[active as usize] as usize;

            for dir in [RefineDir::OutIntoActive, RefineDir::InFromActive] {
                let step = self.refine_direction(pair, c_start, c_len, dir, work);
                if !matches!(step, RefineOutcome::Equitable) {
                    outcome = step;
                    break;
                }
                if self.num_cells() == self.n {
                    outcome = RefineOutcome::Discrete;
                    break;
                }
            }
            if !matches!(outcome, RefineOutcome::Equitable) {
                break;
            }
        }
        if matches!(outcome, RefineOutcome::Equitable) && self.num_cells() == self.n {
            outcome = RefineOutcome::Discrete;
        }
        self.clear_worklist();
        outcome
    }

    fn refine_direction<G: DigraphView>(
        &mut self,
        pair: &GraphPair<'_, G>,
        c_start: usize,
        c_len: usize,
        dir: RefineDir,
        work: &mut WorkBudget,
    ) -> RefineOutcome {
        let ops_a = self.side_a.accumulate_counts(pair.ga, pair.rev_a, c_start, c_len, dir);
        let ops_b = self.side_b.accumulate_counts(pair.gb, pair.rev_b, c_start, c_len, dir);
        let outcome = if !work.charge((ops_a + ops_b).max(1)) {
            RefineOutcome::BudgetExceeded
        } else if self.side_a.touched.len() != self.side_b.touched.len()
            || self.side_a.touched_cells.len() != self.side_b.touched_cells.len()
        {
            RefineOutcome::Mismatch
        } else {
            self.side_a.touched_cells.sort_unstable();
            self.side_b.touched_cells.sort_unstable();
            if self.side_a.touched_cells != self.side_b.touched_cells {
                RefineOutcome::Mismatch
            } else {
                let mut ok = true;
                for ti in 0..self.side_a.touched_cells.len() {
                    let cid = self.side_a.touched_cells[ti] as usize;
                    if !self.split_touched_cell(cid) {
                        ok = false;
                        break;
                    }
                }
                if ok { RefineOutcome::Equitable } else { RefineOutcome::Mismatch }
            }
        };
        self.clear_pass_scratch();
        outcome
    }

    /// Validates degree-count agreement and performs an in-place O(|touched_in_cell|) split
    /// for a single touched cell `cid`. Returns `false` on histogram mismatch.
    fn split_touched_cell(&mut self, cid: usize) -> bool {
        let total_len = self.cell_len[cid];
        self.side_a.drain_bucket(cid);
        self.side_b.drain_bucket(cid);

        if self.side_a.group_buf.len() != self.side_b.group_buf.len() {
            return false;
        }
        let nz = self.side_a.group_buf.len() as u32;
        if total_len == 1 {
            return self.side_a.group_buf[0].count == self.side_b.group_buf[0].count;
        }

        let zero_count = total_len - nz;
        let first_a = self.side_a.group_buf[0].count;
        let first_b = self.side_b.group_buf[0].count;
        let uniform_a = self.side_a.group_buf.iter().all(|cv| cv.count == first_a);
        let uniform_b = self.side_b.group_buf.iter().all(|cv| cv.count == first_b);

        self.runs_a.clear();
        if uniform_a && uniform_b {
            if first_a != first_b {
                return false;
            }
            if zero_count == 0 {
                return true;
            }
            self.runs_a.push(CountRun { count: first_a, len: nz });
        } else {
            self.side_a.group_buf.sort_unstable_by_key(|cv| cv.count);
            self.side_b.group_buf.sort_unstable_by_key(|cv| cv.count);
            collect_runs(&self.side_a.group_buf, &mut self.runs_a);
            self.runs_b.clear();
            collect_runs(&self.side_b.group_buf, &mut self.runs_b);
            if self.runs_a != self.runs_b {
                return false;
            }
            if zero_count == 0 && self.runs_a.len() == 1 {
                return true;
            }
        }

        self.apply_cell_split(cid, total_len, zero_count);
        true
    }

    fn apply_cell_split(&mut self, cid: usize, total_len: u32, zero_count: u32) {
        let start = self.cell_start[cid];
        let old_num_cells = self.cell_start.len() as u32;
        let keep_len = if zero_count > 0 { zero_count } else { self.runs_a[0].len };
        let first_new_run = if zero_count > 0 { 0 } else { 1 };

        self.split_log.push(SplitRecord {
            parent_cell: cid as u32,
            old_len: total_len,
            old_num_cells,
        });
        self.cell_len[cid] = keep_len;

        let mut write = start + total_len;
        let mut buf_end = self.side_a.group_buf.len();
        for ri in (first_new_run..self.runs_a.len()).rev() {
            let rlen = self.runs_a[ri].len;
            let buf_start = buf_end - rlen as usize;
            let new_cid = self.cell_start.len() as u32;
            let new_start = write - rlen;

            self.side_a.place_run(buf_start, buf_end, write as usize, new_cid);
            self.side_b.place_run(buf_start, buf_end, write as usize, new_cid);

            self.cell_start.push(new_start);
            self.cell_len.push(rlen);
            write = new_start;
            buf_end = buf_start;
        }

        let new_num_cells = self.cell_start.len() as u32;
        if self.in_worklist[cid] {
            for nc in old_num_cells..new_num_cells {
                self.enqueue(nc);
            }
        } else {
            // Hopcroft smaller-half rule: enqueue all subcells except one largest subcell.
            let mut largest_cid = cid as u32;
            let mut largest_len = self.cell_len[cid];
            for nc in old_num_cells..new_num_cells {
                let len = self.cell_len[nc as usize];
                if len > largest_len {
                    largest_len = len;
                    largest_cid = nc;
                }
            }
            if largest_cid != cid as u32 {
                self.enqueue(cid as u32);
            }
            for nc in old_num_cells..new_num_cells {
                if nc != largest_cid {
                    self.enqueue(nc);
                }
            }
        }
    }
}

fn collect_runs(sorted: &[CountVertex], out: &mut Vec<CountRun>) {
    out.clear();
    let mut iter = sorted.iter();
    let Some(first) = iter.next() else {
        return;
    };
    let mut cur_k = first.count;
    let mut run_len = 1u32;
    for cv in iter {
        if cv.count == cur_k {
            run_len += 1;
        } else {
            out.push(CountRun { count: cur_k, len: run_len });
            cur_k = cv.count;
            run_len = 1;
        }
    }
    out.push(CountRun { count: cur_k, len: run_len });
}

struct SearchFrame {
    checkpoint: usize,
    u: u32,
    target_cell: usize,
    candidates: Vec<u32>,
    next_idx: usize,
    active_candidate: Option<u32>,
    failed: Vec<u32>,
    pruned: Vec<bool>,
    cand_index: FxHashMap<u32, usize>,
    probe_failures: usize,
}

impl SearchFrame {
    fn from_cell(part: &CoupledPartition, cell: usize) -> Self {
        let candidates = part.cell_slice_b(cell).to_vec();
        let len = candidates.len();
        Self {
            checkpoint: part.checkpoint(),
            u: part.side_a.order[part.cell_start[cell] as usize],
            target_cell: cell,
            candidates,
            next_idx: 0,
            active_candidate: None,
            failed: Vec::new(),
            pruned: vec![false; len],
            cand_index: FxHashMap::default(),
            probe_failures: 0,
        }
    }

    fn ensure_cand_index(&mut self) {
        if self.cand_index.is_empty() && !self.candidates.is_empty() {
            self.cand_index.reserve(self.candidates.len());
            for (idx, &w) in self.candidates.iter().enumerate() {
                self.cand_index.insert(w, idx);
            }
        }
    }
}

/// Independently verifies that `tau` is an automorphism of `g` fixing every vertex in `prefix`
/// pointwise and mapping `w_from -> w_to`.
fn verify_automorphism_fixing<G: DigraphView>(
    g: &G,
    tau: &[u32],
    prefix: &[u32],
    w_from: u32,
    w_to: u32,
) -> bool {
    if tau.len() != g.len() || tau[w_from as usize] != w_to {
        return false;
    }
    if !prefix.iter().all(|&p| tau[p as usize] == p) {
        return false;
    }
    verify_view_bijection(g, g, tau)
}

/// Propagates orbit pruning over `frame.candidates` from `frame.failed` using all verified
/// generators in `aut_b` that fix `prefix_b` pointwise.
fn propagate_orbits(aut_b: &[Vec<u32>], prefix_b: &[u32], frame: &mut SearchFrame) {
    if frame.failed.is_empty() || aut_b.is_empty() {
        return;
    }
    let fixing: Vec<&[u32]> = aut_b
        .iter()
        .filter(|tau| prefix_b.iter().all(|&p| tau[p as usize] == p))
        .map(Vec::as_slice)
        .collect();
    if fixing.is_empty() {
        return;
    }
    frame.ensure_cand_index();
    let mut queue = VecDeque::new();
    for &w in &frame.failed {
        if let Some(&idx) = frame.cand_index.get(&w) {
            frame.pruned[idx] = true;
            queue.push_back(w);
        }
    }
    while let Some(cur) = queue.pop_front() {
        for tau in &fixing {
            let next = tau[cur as usize];
            if let Some(&idx) = frame.cand_index.get(&next)
                && !frame.pruned[idx]
            {
                frame.pruned[idx] = true;
                queue.push_back(next);
            }
        }
    }
}

struct ProbeQuery<'a> {
    target_cell: usize,
    prefix_b: &'a [u32],
    w_from: u32,
    w_to: u32,
}

/// Bounded self-automorphism search on `gb` looking for a verified `tau ∈ Aut(gb)` that fixes
/// `prefix_b` pointwise and maps `w_from -> w_to`.
fn probe_automorphism<G: DigraphView>(
    pair: &GraphPair<'_, G>,
    part: &CoupledPartition,
    query: &ProbeQuery<'_>,
    outer_work: &mut WorkBudget,
) -> Option<Vec<u32>> {
    if outer_work.total_probes >= MAX_TOTAL_PROBES {
        return None;
    }
    let copy_cost = part.n.max(1) as u64;
    if outer_work.remaining_work() <= copy_cost {
        return None;
    }
    outer_work.total_probes += 1;
    let _ = outer_work.charge(copy_cost);

    let mut probe_part = part.clone_side_b_as_pair();
    probe_part.individualize(query.target_cell, query.w_from, query.w_to);
    let self_pair = GraphPair { ga: pair.gb, rev_a: pair.rev_b, gb: pair.gb, rev_b: pair.rev_b };
    let max_probe_work = outer_work.remaining_work().min(PROBE_MAX_WORK);
    let mut probe_work = WorkBudget::new(IsoBudget {
        max_states: part.n,
        max_search_nodes: PROBE_MAX_NODES,
        max_work_units: max_probe_work,
    });

    let res = search_iterative_core(&self_pair, &mut probe_part, &mut probe_work, false);
    let _ = outer_work.charge(probe_work.work_units);
    match res {
        LabeledIsoResult::Isomorphic(tau)
            if verify_automorphism_fixing(
                pair.gb,
                &tau,
                query.prefix_b,
                query.w_from,
                query.w_to,
            ) =>
        {
            Some(tau)
        }
        LabeledIsoResult::Isomorphic(_)
        | LabeledIsoResult::NotIsomorphic
        | LabeledIsoResult::Unknown(_) => None,
    }
}

/// Top-level solver: iterated interchangeable twin reduction -> WCC decomposition ->
/// active-cell refinement + verified orbit-pruned iterative IR search.
fn solve_view_iso<G: DigraphView>(ga: &G, gb: &G, budget: IsoBudget) -> LabeledIsoResult {
    let n = ga.len();
    if n != gb.len() || ga.edge_count() != gb.edge_count() {
        return LabeledIsoResult::NotIsomorphic;
    }
    if n == 0 {
        return LabeledIsoResult::Isomorphic(Vec::new());
    }
    if n > budget.max_states {
        return LabeledIsoResult::Unknown(format!(
            "state graph ({n} states) exceeds renaming-isomorphism limit ({})",
            budget.max_states
        ));
    }

    let mut work = WorkBudget::new(budget);
    let rev_a = RevCsr::build(ga);
    let rev_b = RevCsr::build(gb);
    let pair = GraphPair { ga, rev_a: &rev_a, gb, rev_b: &rev_b };
    if !work.charge((n + ga.edge_count()).max(1) as u64) {
        return LabeledIsoResult::Unknown(work.exceeded_reason());
    }

    let first_step = try_twin_step(&pair);
    match first_step {
        TwinStepResult::Mismatch => LabeledIsoResult::NotIsomorphic,
        TwinStepResult::NoTwins => solve_by_components(&pair, &mut work),
        TwinStepResult::Reduced(first_q) => solve_after_twin_reduction(*first_q, &mut work),
    }
}

fn solve_after_twin_reduction(first_q: QuotientPair, work: &mut WorkBudget) -> LabeledIsoResult {
    let mut cur_a = first_q.qa;
    let mut cur_b = first_q.qb;
    let mut layers = vec![first_q.layer];

    loop {
        if cur_a.edge_count() != cur_b.edge_count() {
            return LabeledIsoResult::NotIsomorphic;
        }
        if cur_a.vertex_count() == 1 {
            let lifted = lift_all_twin_layers(&layers, vec![0]);
            return LabeledIsoResult::Isomorphic(lifted);
        }
        if !work.charge((cur_a.vertex_count() + cur_a.edge_count()).max(1) as u64) {
            return LabeledIsoResult::Unknown(work.exceeded_reason());
        }
        let rev_a = RevCsr::build(&cur_a);
        let rev_b = RevCsr::build(&cur_b);
        let pair = GraphPair { ga: &cur_a, rev_a: &rev_a, gb: &cur_b, rev_b: &rev_b };
        match try_twin_step(&pair) {
            TwinStepResult::Mismatch => return LabeledIsoResult::NotIsomorphic,
            TwinStepResult::Reduced(next_q) => {
                cur_a = next_q.qa;
                cur_b = next_q.qb;
                layers.push(next_q.layer);
            }
            TwinStepResult::NoTwins => {
                return match solve_by_components(&pair, work) {
                    LabeledIsoResult::Isomorphic(phi_q) => {
                        LabeledIsoResult::Isomorphic(lift_all_twin_layers(&layers, phi_q))
                    }
                    LabeledIsoResult::NotIsomorphic => LabeledIsoResult::NotIsomorphic,
                    LabeledIsoResult::Unknown(reason) => LabeledIsoResult::Unknown(reason),
                };
            }
        }
    }
}

fn solve_connected<G: DigraphView>(
    pair: &GraphPair<'_, G>,
    work: &mut WorkBudget,
) -> LabeledIsoResult {
    let Some(init) = compute_initial_colors(pair) else {
        return LabeledIsoResult::NotIsomorphic;
    };
    let mut part = CoupledPartition::from_initial_colors(&init);
    search_iterative_core(pair, &mut part, work, true)
}

struct OrbitState {
    aut_b: Vec<Vec<u32>>,
    prefix_b: Vec<u32>,
    enabled: bool,
}

impl OrbitState {
    fn new(enabled: bool) -> Self {
        Self { aut_b: Vec::new(), prefix_b: Vec::new(), enabled }
    }

    fn try_prune_candidate<G: DigraphView>(
        &mut self,
        pair: &GraphPair<'_, G>,
        part: &CoupledPartition,
        frame: &mut SearchFrame,
        cand_idx: usize,
        work: &mut WorkBudget,
    ) -> bool {
        if frame.pruned[cand_idx] {
            return true;
        }
        if !self.enabled
            || frame.failed.is_empty()
            || frame.probe_failures >= MAX_PROBES_PER_FRAME
            || self.aut_b.len() >= MAX_AUT_GENERATORS
        {
            return false;
        }
        let w_to = frame.candidates[cand_idx];
        let probe_reps_start = frame.failed.len().saturating_sub(2);
        let mut found_tau: Option<Vec<u32>> = None;
        for &w_from in &frame.failed[probe_reps_start..] {
            let query = ProbeQuery {
                target_cell: frame.target_cell,
                prefix_b: &self.prefix_b,
                w_from,
                w_to,
            };
            if let Some(tau) = probe_automorphism(pair, part, &query, work) {
                found_tau = Some(tau);
                break;
            }
        }
        if let Some(tau) = found_tau {
            self.aut_b.push(tau);
            propagate_orbits(&self.aut_b, &self.prefix_b, frame);
            frame.pruned[cand_idx]
        } else {
            frame.probe_failures += 1;
            false
        }
    }
}

fn search_iterative_core<G: DigraphView>(
    pair: &GraphPair<'_, G>,
    part: &mut CoupledPartition,
    work: &mut WorkBudget,
    enable_orbit_pruning: bool,
) -> LabeledIsoResult {
    if !work.visit_node() {
        return LabeledIsoResult::Unknown(work.exceeded_reason());
    }
    match part.refine(pair, work) {
        RefineOutcome::Mismatch => return LabeledIsoResult::NotIsomorphic,
        RefineOutcome::BudgetExceeded => return LabeledIsoResult::Unknown(work.exceeded_reason()),
        RefineOutcome::Discrete => {
            let phi = part.extract_bijection();
            return if verify_view_bijection(pair.ga, pair.gb, &phi) {
                LabeledIsoResult::Isomorphic(phi)
            } else {
                LabeledIsoResult::NotIsomorphic
            };
        }
        RefineOutcome::Equitable => {}
    }

    let Some(root_cell) = part.pick_branch_cell(pair.ga, pair.rev_a) else {
        return LabeledIsoResult::Unknown("internal partition invariant violated".to_string());
    };
    let mut stack = vec![SearchFrame::from_cell(part, root_cell)];
    let mut orbits = OrbitState::new(enable_orbit_pruning);

    while let Some(frame) = stack.last_mut() {
        if let Some(failed_w) = frame.active_candidate.take() {
            part.rollback(frame.checkpoint);
            orbits.prefix_b.pop();
            if orbits.enabled {
                frame.failed.push(failed_w);
                propagate_orbits(&orbits.aut_b, &orbits.prefix_b, frame);
            }
        }

        let mut chosen: Option<u32> = None;
        while frame.next_idx < frame.candidates.len() {
            let idx = frame.next_idx;
            frame.next_idx += 1;
            if orbits.try_prune_candidate(pair, part, frame, idx, work) {
                continue;
            }
            chosen = Some(frame.candidates[idx]);
            break;
        }

        let Some(w) = chosen else {
            stack.pop();
            continue;
        };

        if !work.visit_node() {
            return LabeledIsoResult::Unknown(work.exceeded_reason());
        }

        frame.active_candidate = Some(w);
        orbits.prefix_b.push(w);
        part.individualize(frame.target_cell, frame.u, w);

        match part.refine(pair, work) {
            RefineOutcome::Mismatch => {}
            RefineOutcome::BudgetExceeded => {
                return LabeledIsoResult::Unknown(work.exceeded_reason());
            }
            RefineOutcome::Discrete => {
                let phi = part.extract_bijection();
                if verify_view_bijection(pair.ga, pair.gb, &phi) {
                    return LabeledIsoResult::Isomorphic(phi);
                }
            }
            RefineOutcome::Equitable => {
                let Some(next_cell) = part.pick_branch_cell(pair.ga, pair.rev_a) else {
                    return LabeledIsoResult::Unknown(
                        "internal partition invariant violated".to_string(),
                    );
                };
                stack.push(SearchFrame::from_cell(part, next_cell));
            }
        }
    }

    LabeledIsoResult::NotIsomorphic
}
