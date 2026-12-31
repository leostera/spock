//! Observable bisimulation, completed simulation (refinement), and Hennessy-Milner Logic
//! (HML) distinguishing formula synthesis with independent model-checking verification.

use std::collections::{BTreeSet, VecDeque};

use rustc_hash::{FxHashMap, FxHashSet};
use spock_engine::ExploredGraph;

/// Maximum combined state count `|S_A| + |S_B|` for Paige–Tarjan bisimulation refinement.
pub const MAX_BISIM_STATES: usize = 1_000_000;
/// Checked upper bound on Paige–Tarjan workspace memory (1 GiB) to prevent OOM on dense graphs.
const MAX_BISIM_WORKSPACE_BYTES: usize = 1024 * 1024 * 1024;
/// Approximate workspace bytes per state and per edge for Paige–Tarjan refinement.
const BISIM_BYTES_PER_STATE: usize = 128;
const BISIM_BYTES_PER_EDGE: usize = 16;

const MAX_SIM_PAIRS: usize = 500_000;
const MAX_HML_DEPTH: usize = 32;
const MAX_HML_NODES: usize = 256;
const NONE: u32 = u32::MAX;

/// Result of an observable bisimulation check on common state labels.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BisimResult {
    /// Proven bisimilar (blocks independently verified).
    Bisimilar,
    /// Proven non-bisimilar, with an optional independently verified distinguishing HML formula.
    NotBisimilar { distinguishing: Option<HmlWitness> },
    /// Exceeded bisimulation computation budget.
    Unknown(String),
}

/// Outcome of Paige–Tarjan bisimulation analysis that defers HML witness synthesis until needed.
#[derive(Debug)]
pub enum BisimOutcome {
    /// Independently verified observable bisimulation between `a` and `b`.
    Bisimilar,
    /// Independently verified non-bisimulation carrying the verified partition and compact
    /// `O(n)` split tree for lazy HML synthesis.
    NotBisimilar(Box<NonBisimAnalysis>),
    /// Exceeded state or memory budget, or internal verification failed.
    Unknown(String),
}

/// Verified coarsest strong-bisimulation partition and compact `O(n)` immutable split history
/// for a non-bisimilar pair `(a, b)`.
#[derive(Debug)]
pub struct NonBisimAnalysis {
    na: usize,
    nb: usize,
    block_of: Vec<u32>,
    num_blocks: usize,
    split_tree: SplitTree,
}

impl NonBisimAnalysis {
    /// Final strong-bisimulation block ID for every state in `A ⊔ B` (`0..na` for A,
    /// `na..na+nb` for B).
    pub fn block_of(&self) -> &[u32] {
        &self.block_of
    }

    /// Number of distinct strong-bisimulation blocks across `A ⊔ B`.
    pub fn num_blocks(&self) -> usize {
        self.num_blocks
    }

    /// Lazily reconstructs and independently verifies a distinguishing HML formula from the
    /// compact `O(n)` split tree.
    pub fn synthesize_hml_witness(
        &self,
        a: &ExploredGraph,
        b: &ExploredGraph,
        labels: Option<BisimLabels<'_>>,
    ) -> Option<HmlWitness> {
        if a.state_count() != self.na || b.state_count() != self.nb {
            return None;
        }
        let fallback_render = |id: u32| format!("label#{id}");
        let render_label: &dyn Fn(u32) -> String =
            labels.as_ref().map_or(&fallback_render, |l| l.render_label);
        let a_lbls = labels.as_ref().map(|l| l.a_labels);
        let b_lbls = labels.as_ref().map(|l| l.b_labels);
        if let Some(al) = a_lbls
            && al.len() != self.na
        {
            return None;
        }
        if let Some(bl) = b_lbls
            && bl.len() != self.nb
        {
            return None;
        }
        let view = DisjointUnionView::new(a, b, a_lbls, b_lbls);
        synthesize_hml_from_split_tree(&view, render_label, &self.block_of, &self.split_tree)
    }
}

/// An independently verified Hennessy-Milner Logic distinguishing formula.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HmlWitness {
    /// Side (`"a"` or `"b"`) that has an initial state satisfying `formula`, while the other
    /// side has NO initial state satisfying `formula`.
    pub side: &'static str,
    pub formula: String,
}

/// A Hennessy-Milner Logic formula over observable state labels (or unlabeled transitions).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HmlFormula {
    True,
    False,
    /// Observable state predicate (index into `label_predicates`).
    Label(u32),
    /// State has no outgoing transitions (`[] false`).
    Deadlock,
    Not(Box<HmlFormula>),
    And(Vec<HmlFormula>),
    /// `<> phi`: there exists a successor satisfying `phi`.
    Diamond(Box<HmlFormula>),
}

/// Observable state labels and lazy predicate renderer passed to [`check_bisimulation`].
pub struct BisimLabels<'a> {
    pub a_labels: &'a [u32],
    pub b_labels: &'a [u32],
    pub render_label: &'a (dyn Fn(u32) -> String + 'a),
}

impl HmlFormula {
    pub fn show(&self, label_predicates: &[String]) -> String {
        self.show_with(&|id| {
            label_predicates.get(id as usize).cloned().unwrap_or_else(|| format!("label#{id}"))
        })
    }

    pub fn show_with(&self, render_label: &dyn Fn(u32) -> String) -> String {
        match self {
            HmlFormula::True => "true".to_owned(),
            HmlFormula::False => "false".to_owned(),
            HmlFormula::Label(id) => render_label(*id),
            HmlFormula::Deadlock => "[] false".to_owned(),
            HmlFormula::Not(inner) => match inner.as_ref() {
                HmlFormula::Deadlock => "<> true".to_owned(),
                HmlFormula::Not(double) => double.show_with(render_label),
                other => format!("!({})", other.show_with(render_label)),
            },
            HmlFormula::And(items) => {
                if items.is_empty() {
                    return "true".to_owned();
                }
                if items.len() == 1 {
                    return items[0].show_with(render_label);
                }
                items
                    .iter()
                    .map(|f| format!("({})", f.show_with(render_label)))
                    .collect::<Vec<_>>()
                    .join(" && ")
            }
            HmlFormula::Diamond(inner) => match inner.as_ref() {
                HmlFormula::True => "<> true".to_owned(),
                HmlFormula::Deadlock => "<> ([] false)".to_owned(),
                other => format!("<> ({})", other.show_with(render_label)),
            },
        }
    }
}

/// Independently evaluates an HML formula on every state of `g`.
pub fn eval_hml(g: &ExploredGraph, labels: Option<&[u32]>, formula: &HmlFormula) -> Vec<bool> {
    let n = g.state_count();
    match formula {
        HmlFormula::True => vec![true; n],
        HmlFormula::False => vec![false; n],
        HmlFormula::Label(target) => match labels {
            Some(lbls) => lbls.iter().map(|&l| l == *target).collect(),
            None => vec![false; n],
        },
        HmlFormula::Deadlock => (0..n).map(|u| g.successors(u).is_empty()).collect(),
        HmlFormula::Not(inner) => eval_hml(g, labels, inner).into_iter().map(|b| !b).collect(),
        HmlFormula::And(items) => {
            let mut res = vec![true; n];
            for item in items {
                let sub = eval_hml(g, labels, item);
                for (r, s) in res.iter_mut().zip(sub) {
                    *r &= s;
                }
            }
            res
        }
        HmlFormula::Diamond(inner) => {
            let sub = eval_hml(g, labels, inner);
            (0..n).map(|u| g.successors(u).iter().any(|&v| sub[v as usize])).collect()
        }
    }
}

/// Independently verifies that `formula` distinguishes `a` and `b` at their initial states:
/// returns `Some("a")` if some initial state of `a` satisfies `formula` and NO initial state
/// of `b` does; `Some("b")` for the symmetric case; `None` if it does not distinguish them.
pub fn verify_hml_distinguisher(
    a: &ExploredGraph,
    b: &ExploredGraph,
    a_labels: Option<&[u32]>,
    b_labels: Option<&[u32]>,
    formula: &HmlFormula,
) -> Option<&'static str> {
    let sat_a = eval_hml(a, a_labels, formula);
    let sat_b = eval_hml(b, b_labels, formula);
    let a_init_sat = (0..a.initial_count).any(|i| sat_a[i]);
    let b_init_sat = (0..b.initial_count).any(|i| sat_b[i]);
    match (a_init_sat, b_init_sat) {
        (true, false) => Some("a"),
        (false, true) => Some("b"),
        _ => None,
    }
}

/// Zero-copy view of the disjoint union `S_A ⊔ S_B` borrowing `ExploredGraph::successors`.
struct DisjointUnionView<'a> {
    a: &'a ExploredGraph,
    b: &'a ExploredGraph,
    na: usize,
    nb: usize,
    a_labels: Option<&'a [u32]>,
    b_labels: Option<&'a [u32]>,
}

impl<'a> DisjointUnionView<'a> {
    fn new(
        a: &'a ExploredGraph,
        b: &'a ExploredGraph,
        a_labels: Option<&'a [u32]>,
        b_labels: Option<&'a [u32]>,
    ) -> Self {
        Self { a, b, na: a.state_count(), nb: b.state_count(), a_labels, b_labels }
    }

    fn total(&self) -> usize {
        self.na + self.nb
    }

    fn total_edges(&self) -> usize {
        self.a.edge_count() + self.b.edge_count()
    }

    fn succ_count(&self, u: usize) -> usize {
        if u < self.na { self.a.successors(u).len() } else { self.b.successors(u - self.na).len() }
    }

    fn is_dead(&self, u: usize) -> bool {
        self.succ_count(u) == 0
    }

    fn label(&self, u: usize) -> Option<u32> {
        if u < self.na {
            self.a_labels.map(|al| al[u])
        } else {
            self.b_labels.map(|bl| bl[u - self.na])
        }
    }

    fn for_each_succ(&self, u: usize, mut f: impl FnMut(u32)) {
        if u < self.na {
            for &v in self.a.successors(u) {
                f(v);
            }
        } else {
            let offset = self.na as u32;
            for &v in self.b.successors(u - self.na) {
                f(v + offset);
            }
        }
    }
}

/// Flat reverse CSR over `S_A ⊔ S_B` built once in `O(n + m)`.
struct ReverseCsr {
    head: Vec<u32>,
    src: Vec<u32>,
}

impl ReverseCsr {
    fn build(view: &DisjointUnionView<'_>) -> Self {
        let n = view.total();
        let m = view.total_edges();
        let mut head = vec![0u32; n + 1];
        for u in 0..view.na {
            for &v in view.a.successors(u) {
                head[v as usize + 1] += 1;
            }
        }
        let na = view.na;
        for u in 0..view.nb {
            for &v in view.b.successors(u) {
                head[na + v as usize + 1] += 1;
            }
        }
        for i in 0..n {
            head[i + 1] += head[i];
        }
        let mut cursor = head[..n].to_vec();
        let mut src = vec![0u32; m];
        for u in 0..view.na {
            let u32_id = u as u32;
            for &v in view.a.successors(u) {
                let slot = cursor[v as usize] as usize;
                src[slot] = u32_id;
                cursor[v as usize] += 1;
            }
        }
        for u in 0..view.nb {
            let u32_id = (na + u) as u32;
            for &v in view.b.successors(u) {
                let idx = na + v as usize;
                let slot = cursor[idx] as usize;
                src[slot] = u32_id;
                cursor[idx] += 1;
            }
        }
        Self { head, src }
    }

    fn in_edges(&self, v: usize) -> std::ops::Range<usize> {
        self.head[v] as usize..self.head[v + 1] as usize
    }
}

/// Compact immutable binary split-tree node (`<= 2n - 1` nodes total).
#[derive(Clone, Copy, Debug)]
struct SplitNode {
    parent: u32,
    created_step: u32,
    split_step: u32,
    pos_child: u32,
    neg_child: u32,
}

/// Compact `O(n)` immutable split history produced by Paige–Tarjan refinement.
#[derive(Debug)]
struct SplitTree {
    nodes: Vec<SplitNode>,
    /// Maps each final `P`-block ID (`0..num_blocks`) to its leaf `SplitNode` index.
    block_leaf: Vec<u32>,
}

#[derive(Clone, Copy, Debug)]
struct PBlock {
    start: u32,
    end: u32,
    x_block: u32,
    prev_in_x: u32,
    next_in_x: u32,
    split_node: u32,
}

impl PBlock {
    fn len(self) -> u32 {
        self.end - self.start
    }
}

#[derive(Clone, Copy, Debug)]
struct XBlock {
    head_p: u32,
    num_p: u32,
    in_queue: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SplitMode {
    None,
    ByB,
    BySPrime,
    ThreeWay,
}

struct PaigeTarjanOutput {
    block_of: Vec<u32>,
    num_blocks: usize,
    split_tree: SplitTree,
}

fn check_bisim_budget(total_states: usize, total_edges: usize) -> Result<(), String> {
    if total_states > MAX_BISIM_STATES {
        return Err(format!(
            "combined state space ({total_states} states) exceeds bisimulation limit ({MAX_BISIM_STATES})"
        ));
    }
    if total_states >= (u32::MAX as usize / 2) || total_edges >= (u32::MAX as usize) {
        return Err(format!(
            "combined graph ({total_states} states, {total_edges} edges) exceeds 32-bit index limit"
        ));
    }
    let est_bytes = total_states
        .checked_mul(BISIM_BYTES_PER_STATE)
        .and_then(|s| total_edges.checked_mul(BISIM_BYTES_PER_EDGE).and_then(|e| s.checked_add(e)));
    match est_bytes {
        Some(bytes) if bytes <= MAX_BISIM_WORKSPACE_BYTES => Ok(()),
        _ => Err(format!(
            "estimated bisimulation workspace for ({total_states} states, {total_edges} edges) exceeds memory budget ({} MiB)",
            MAX_BISIM_WORKSPACE_BYTES / (1024 * 1024)
        )),
    }
}

#[inline]
fn swap_order(order: &mut [u32], pos: &mut [u32], i: usize, j: usize) {
    if i == j {
        return;
    }
    let ui = order[i];
    let uj = order[j];
    order[i] = uj;
    order[j] = ui;
    pos[uj as usize] = i as u32;
    pos[ui as usize] = j as u32;
}

#[inline]
fn alloc_cid(counts: &mut Vec<u32>, free_cids: &mut Vec<u32>) -> u32 {
    if let Some(cid) = free_cids.pop() {
        counts[cid as usize] = 0;
        cid
    } else {
        let cid = counts.len() as u32;
        counts.push(0);
        cid
    }
}

fn link_p_block_into_x(
    p_blocks: &mut [PBlock],
    x_blocks: &mut [XBlock],
    compound_queue: &mut VecDeque<u32>,
    pid: u32,
    xid: u32,
) {
    let old_head = x_blocks[xid as usize].head_p;
    p_blocks[pid as usize].x_block = xid;
    p_blocks[pid as usize].prev_in_x = NONE;
    p_blocks[pid as usize].next_in_x = old_head;
    if old_head != NONE {
        p_blocks[old_head as usize].prev_in_x = pid;
    }
    x_blocks[xid as usize].head_p = pid;
    x_blocks[xid as usize].num_p += 1;
    if x_blocks[xid as usize].num_p >= 2 && !x_blocks[xid as usize].in_queue {
        x_blocks[xid as usize].in_queue = true;
        compound_queue.push_back(xid);
    }
}

fn create_split_children(
    split_nodes: &mut Vec<SplitNode>,
    parent_node: u32,
    step: u32,
) -> (u32, u32) {
    let pos_node = split_nodes.len() as u32;
    split_nodes.push(SplitNode {
        parent: parent_node,
        created_step: step,
        split_step: 0,
        pos_child: NONE,
        neg_child: NONE,
    });
    let neg_node = split_nodes.len() as u32;
    split_nodes.push(SplitNode {
        parent: parent_node,
        created_step: step,
        split_step: 0,
        pos_child: NONE,
        neg_child: NONE,
    });
    let p = &mut split_nodes[parent_node as usize];
    p.split_step = step;
    p.pos_child = pos_node;
    p.neg_child = neg_node;
    (pos_node, neg_node)
}

/// Classic `O((n + m) log n)` relational Paige–Tarjan partition refinement with Hopcroft
/// smaller-half compound-block splitting and compact `O(n)` immutable split history.
fn paige_tarjan_refine(view: &DisjointUnionView<'_>) -> PaigeTarjanOutput {
    let n = view.total();
    let rev = ReverseCsr::build(view);

    // 1. Initial partition P_0 by `(observable_label, is_deadlock)`.
    // Because P_0 separates live states from deadlocked states, P_0 is immediately stable
    // with respect to the single initial compound block X_0 = U.
    let mut init_map: FxHashMap<(Option<u32>, bool), u32> = FxHashMap::default();
    let mut init_block_of = vec![0u32; n];
    let mut init_sizes: Vec<u32> = Vec::new();
    for (u, slot) in init_block_of.iter_mut().enumerate() {
        let key = (view.label(u), view.is_dead(u));
        let bid = *init_map.entry(key).or_insert_with(|| {
            let id = init_sizes.len() as u32;
            init_sizes.push(0);
            id
        });
        *slot = bid;
        init_sizes[bid as usize] += 1;
    }

    let init_k = init_sizes.len();
    let mut order = vec![0u32; n];
    let mut pos = vec![0u32; n];
    let mut block_of = init_block_of;

    let mut p_blocks: Vec<PBlock> = Vec::with_capacity(init_k);
    let mut split_nodes: Vec<SplitNode> = Vec::with_capacity(init_k * 2);
    let mut write_cursor = vec![0u32; init_k];
    let mut offset = 0u32;
    for (bid, &sz) in init_sizes.iter().enumerate() {
        let start = offset;
        let end = offset + sz;
        offset = end;
        write_cursor[bid] = start;
        split_nodes.push(SplitNode {
            parent: NONE,
            created_step: 0,
            split_step: 0,
            pos_child: NONE,
            neg_child: NONE,
        });
        let prev = if bid == 0 { NONE } else { (bid - 1) as u32 };
        let next = if bid + 1 == init_k { NONE } else { (bid + 1) as u32 };
        p_blocks.push(PBlock {
            start,
            end,
            x_block: 0,
            prev_in_x: prev,
            next_in_x: next,
            split_node: bid as u32,
        });
    }
    for (u, &bid) in block_of.iter().enumerate() {
        let idx = write_cursor[bid as usize] as usize;
        order[idx] = u as u32;
        pos[u] = idx as u32;
        write_cursor[bid as usize] += 1;
    }

    // 2. Initial compound partition X_0 = { U } and per-edge counts `count(u, X_0) = outdeg(u)`.
    let mut x_blocks: Vec<XBlock> = Vec::with_capacity(init_k);
    let mut compound_queue: VecDeque<u32> = VecDeque::new();
    let init_compound = init_k >= 2;
    x_blocks.push(XBlock { head_p: 0, num_p: init_k as u32, in_queue: init_compound });
    if init_compound {
        compound_queue.push_back(0);
    }

    let mut counts: Vec<u32> = Vec::with_capacity(n);
    let mut free_cids: Vec<u32> = Vec::new();
    for u in 0..n {
        let deg = view.succ_count(u) as u32;
        counts.push(deg);
        if deg == 0 {
            free_cids.push(u as u32);
        }
    }
    let mut edge_count_idx: Vec<u32> = rev.src.clone();

    // Flat per-iteration scratch buffers (no allocations inside the refinement loop).
    let mut u_stamp = vec![0u32; n];
    let mut u_old_cid = vec![0u32; n];
    let mut u_new_cid = vec![0u32; n];
    let mut u_in_sprime = vec![false; n];
    let mut block_stamp = vec![0u32; n];
    let mut block_in_b = vec![0u32; n];
    let mut block_in_both = vec![0u32; n];
    let mut block_write_end = vec![0u32; n];
    let mut block_split_mode = vec![SplitMode::None; n];
    let mut touched_u: Vec<u32> = Vec::new();
    let mut touched_blocks: Vec<u32> = Vec::new();

    // 3. Main Paige–Tarjan refinement loop (at most `n - 1` iterations).
    let mut step = 0u32;
    while let Some(s_xid) = compound_queue.pop_front() {
        let s_idx = s_xid as usize;
        if x_blocks[s_idx].num_p < 2 {
            x_blocks[s_idx].in_queue = false;
            continue;
        }

        // Hopcroft smaller-half rule: pick the smaller of the first two P-blocks in S.
        let p1 = x_blocks[s_idx].head_p;
        let p2 = p_blocks[p1 as usize].next_in_x;
        let b_pid =
            if p_blocks[p1 as usize].len() <= p_blocks[p2 as usize].len() { p1 } else { p2 };

        // Unlink B from S -> S' = S \ B, and place B into a new simple X-block.
        let prev = p_blocks[b_pid as usize].prev_in_x;
        let next = p_blocks[b_pid as usize].next_in_x;
        if prev != NONE {
            p_blocks[prev as usize].next_in_x = next;
        } else {
            x_blocks[s_idx].head_p = next;
        }
        if next != NONE {
            p_blocks[next as usize].prev_in_x = prev;
        }
        x_blocks[s_idx].num_p -= 1;
        if x_blocks[s_idx].num_p >= 2 {
            compound_queue.push_back(s_xid);
        } else {
            x_blocks[s_idx].in_queue = false;
        }

        let b_xid = x_blocks.len() as u32;
        x_blocks.push(XBlock { head_p: b_pid, num_p: 1, in_queue: false });
        p_blocks[b_pid as usize].x_block = b_xid;
        p_blocks[b_pid as usize].prev_in_x = NONE;
        p_blocks[b_pid as usize].next_in_x = NONE;

        let b_start = p_blocks[b_pid as usize].start as usize;
        let b_end = p_blocks[b_pid as usize].end as usize;

        step += 1;
        touched_u.clear();
        touched_blocks.clear();

        // Pass 1: Scan incoming edges of B and update `(u, S)` -> `(u, B)` / `(u, S')` counts.
        for &v_u32 in &order[b_start..b_end] {
            for e in rev.in_edges(v_u32 as usize) {
                let u = rev.src[e] as usize;
                let old_cid = edge_count_idx[e];
                if u_stamp[u] != step {
                    u_stamp[u] = step;
                    touched_u.push(u as u32);
                    let new_cid = alloc_cid(&mut counts, &mut free_cids);
                    u_new_cid[u] = new_cid;
                    u_old_cid[u] = old_cid;
                    let d = block_of[u] as usize;
                    if block_stamp[d] != step {
                        block_stamp[d] = step;
                        block_in_b[d] = 0;
                        block_in_both[d] = 0;
                        touched_blocks.push(d as u32);
                    }
                    block_in_b[d] += 1;
                }
                counts[old_cid as usize] -= 1;
                let new_cid = u_new_cid[u];
                counts[new_cid as usize] += 1;
                edge_count_idx[e] = new_cid;
            }
        }

        // Pass 2a: Classify touched vertices into D_2 (edges to both B and S') vs D_3 (B only),
        // recycling exhausted counter slots.
        for &u_u32 in &touched_u {
            let u = u_u32 as usize;
            let old_cid = u_old_cid[u] as usize;
            let d = block_of[u] as usize;
            if counts[old_cid] > 0 {
                u_in_sprime[u] = true;
                block_in_both[d] += 1;
            } else {
                u_in_sprime[u] = false;
                free_cids.push(old_cid as u32);
            }
        }

        // Pass 2b: Decide split mode for each touched block.
        let mut any_step1 = false;
        let mut any_step2 = false;
        for &d_u32 in &touched_blocks {
            let d = d_u32 as usize;
            let d_len = p_blocks[d].len();
            let c_in = block_in_b[d];
            let c1 = d_len - c_in;
            let c2 = block_in_both[d];
            let c3 = c_in - c2;
            let mode = match (c1 > 0, c2 > 0, c3 > 0) {
                (true, true, true) => {
                    any_step1 = true;
                    any_step2 = true;
                    SplitMode::ThreeWay
                }
                (true, true, false) | (true, false, true) => {
                    any_step1 = true;
                    SplitMode::ByB
                }
                (false, true, true) => {
                    any_step2 = true;
                    SplitMode::BySPrime
                }
                _ => SplitMode::None,
            };
            block_split_mode[d] = mode;
            block_write_end[d] = p_blocks[d].end;
        }

        // Pass 2c: Move `D ∩ pre(B)` to the suffix of each splitting block (O(|touched_u|)).
        if any_step1 {
            for &u_u32 in &touched_u {
                let u = u_u32 as usize;
                let d = block_of[u] as usize;
                let mode = block_split_mode[d];
                if mode == SplitMode::ByB || mode == SplitMode::ThreeWay {
                    let target = block_write_end[d] - 1;
                    block_write_end[d] = target;
                    let cur_pos = pos[u] as usize;
                    swap_order(&mut order, &mut pos, cur_pos, target as usize);
                }
            }
        }

        // Pass 2d: Move `(D ∩ pre(B)) \ pre(S')` to the suffix of `D ∩ pre(B)`.
        if any_step2 {
            for &d_u32 in &touched_blocks {
                let d = d_u32 as usize;
                let mode = block_split_mode[d];
                if mode == SplitMode::BySPrime || mode == SplitMode::ThreeWay {
                    block_write_end[d] = p_blocks[d].end;
                }
            }
            for &u_u32 in &touched_u {
                let u = u_u32 as usize;
                let d = block_of[u] as usize;
                let mode = block_split_mode[d];
                if (mode == SplitMode::BySPrime || mode == SplitMode::ThreeWay) && !u_in_sprime[u] {
                    let target = block_write_end[d] - 1;
                    block_write_end[d] = target;
                    let cur_pos = pos[u] as usize;
                    swap_order(&mut order, &mut pos, cur_pos, target as usize);
                }
            }
        }

        // Pass 2e: Materialize subblocks, update `block_of` ONLY on touched subblocks, and
        // record immutable split-tree edges.
        for &d_u32 in &touched_blocks {
            let d = d_u32 as usize;
            let mode = block_split_mode[d];
            if mode == SplitMode::None {
                continue;
            }
            let d_start = p_blocks[d].start;
            let d_end = p_blocks[d].end;
            let xid = p_blocks[d].x_block;
            let old_node = p_blocks[d].split_node;
            let c_in = block_in_b[d];
            let c1 = (d_end - d_start) - c_in;
            let c2 = block_in_both[d];

            match mode {
                SplitMode::None => {}
                SplitMode::ByB => {
                    let (node_in, node_out) =
                        create_split_children(&mut split_nodes, old_node, step);
                    let mid = d_start + c1;
                    p_blocks[d].end = mid;
                    p_blocks[d].split_node = node_out;

                    let d_in = p_blocks.len() as u32;
                    p_blocks.push(PBlock {
                        start: mid,
                        end: d_end,
                        x_block: xid,
                        prev_in_x: NONE,
                        next_in_x: NONE,
                        split_node: node_in,
                    });
                    link_p_block_into_x(
                        &mut p_blocks,
                        &mut x_blocks,
                        &mut compound_queue,
                        d_in,
                        xid,
                    );
                    for &u_u32 in &order[mid as usize..d_end as usize] {
                        block_of[u_u32 as usize] = d_in;
                    }
                }
                SplitMode::BySPrime => {
                    let (node_2, node_3) = create_split_children(&mut split_nodes, old_node, step);
                    let mid = d_start + c2;
                    p_blocks[d].end = mid;
                    p_blocks[d].split_node = node_2;

                    let d_3 = p_blocks.len() as u32;
                    p_blocks.push(PBlock {
                        start: mid,
                        end: d_end,
                        x_block: xid,
                        prev_in_x: NONE,
                        next_in_x: NONE,
                        split_node: node_3,
                    });
                    link_p_block_into_x(
                        &mut p_blocks,
                        &mut x_blocks,
                        &mut compound_queue,
                        d_3,
                        xid,
                    );
                    for &u_u32 in &order[mid as usize..d_end as usize] {
                        block_of[u_u32 as usize] = d_3;
                    }
                }
                SplitMode::ThreeWay => {
                    let (node_in, node_out) =
                        create_split_children(&mut split_nodes, old_node, step);
                    let (node_2, node_3) = create_split_children(&mut split_nodes, node_in, step);
                    let mid1 = d_start + c1;
                    let mid2 = mid1 + c2;
                    p_blocks[d].end = mid1;
                    p_blocks[d].split_node = node_out;

                    let d_2 = p_blocks.len() as u32;
                    p_blocks.push(PBlock {
                        start: mid1,
                        end: mid2,
                        x_block: xid,
                        prev_in_x: NONE,
                        next_in_x: NONE,
                        split_node: node_2,
                    });
                    link_p_block_into_x(
                        &mut p_blocks,
                        &mut x_blocks,
                        &mut compound_queue,
                        d_2,
                        xid,
                    );
                    for &u_u32 in &order[mid1 as usize..mid2 as usize] {
                        block_of[u_u32 as usize] = d_2;
                    }

                    let d_3 = p_blocks.len() as u32;
                    p_blocks.push(PBlock {
                        start: mid2,
                        end: d_end,
                        x_block: xid,
                        prev_in_x: NONE,
                        next_in_x: NONE,
                        split_node: node_3,
                    });
                    link_p_block_into_x(
                        &mut p_blocks,
                        &mut x_blocks,
                        &mut compound_queue,
                        d_3,
                        xid,
                    );
                    for &u_u32 in &order[mid2 as usize..d_end as usize] {
                        block_of[u_u32 as usize] = d_3;
                    }
                }
            }
        }
    }

    let num_blocks = p_blocks.len();
    let block_leaf: Vec<u32> = p_blocks.iter().map(|b| b.split_node).collect();
    PaigeTarjanOutput {
        block_of,
        num_blocks,
        split_tree: SplitTree { nodes: split_nodes, block_leaf },
    }
}

/// Runs `O((n + m) log n)` Paige–Tarjan partition refinement on `S_A ⊔ S_B`, independently
/// verifies the resulting strong-bisimulation partition, and defers HML witness synthesis
/// until requested via [`NonBisimAnalysis::synthesize_hml_witness`].
pub fn analyze_bisimulation(
    a: &ExploredGraph,
    b: &ExploredGraph,
    labels: Option<(&[u32], &[u32])>,
) -> BisimOutcome {
    let na = a.state_count();
    let nb = b.state_count();
    let total = na + nb;
    if total == 0 {
        return BisimOutcome::Bisimilar;
    }
    if let Some((al, bl)) = labels
        && (al.len() != na || bl.len() != nb)
    {
        return BisimOutcome::Unknown("observable label length mismatch".to_owned());
    }
    let total_edges = a.edge_count() + b.edge_count();
    if let Err(reason) = check_bisim_budget(total, total_edges) {
        return BisimOutcome::Unknown(reason);
    }

    let view = DisjointUnionView::new(a, b, labels.map(|(al, _)| al), labels.map(|(_, bl)| bl));
    let output = paige_tarjan_refine(&view);

    // Independently verify that `output.block_of` is a valid strong bisimulation partition on
    // `A ⊔ B` (every block has uniform label, deadlock status, and successor-block set).
    if !verify_partition_is_bisimulation(&view, &output.block_of, output.num_blocks) {
        return BisimOutcome::Unknown(
            "internal bisimulation partition verification failed".to_owned(),
        );
    }

    let a_init_blocks: BTreeSet<u32> = (0..a.initial_count).map(|i| output.block_of[i]).collect();
    let b_init_blocks: BTreeSet<u32> =
        (0..b.initial_count).map(|i| output.block_of[na + i]).collect();

    if a_init_blocks == b_init_blocks {
        return BisimOutcome::Bisimilar;
    }

    BisimOutcome::NotBisimilar(Box::new(NonBisimAnalysis {
        na,
        nb,
        block_of: output.block_of,
        num_blocks: output.num_blocks,
        split_tree: output.split_tree,
    }))
}

/// Partition refinement (coarsest bisimulation) on the disjoint union `S_A ⊔ S_B`,
/// parameterized by optional observable state labels (`Some(BisimLabels)` when common fields
/// exist, or `None` for unlabeled deadlock-sensitive HML).
pub fn check_bisimulation(
    a: &ExploredGraph,
    b: &ExploredGraph,
    labels: Option<BisimLabels<'_>>,
) -> BisimResult {
    match analyze_bisimulation(a, b, labels.as_ref().map(|l| (l.a_labels, l.b_labels))) {
        BisimOutcome::Bisimilar => BisimResult::Bisimilar,
        BisimOutcome::NotBisimilar(analysis) => {
            let distinguishing = analysis.synthesize_hml_witness(a, b, labels);
            BisimResult::NotBisimilar { distinguishing }
        }
        BisimOutcome::Unknown(reason) => BisimResult::Unknown(reason),
    }
}

/// Independently verifies that `block_of` is a valid strong bisimulation partition on `A ⊔ B`:
/// every state in the same block has identical observable label, deadlock status, and exact
/// same set of successor block IDs.
fn verify_partition_is_bisimulation(
    view: &DisjointUnionView<'_>,
    block_of: &[u32],
    num_blocks: usize,
) -> bool {
    let total = view.total();
    if block_of.len() != total {
        return false;
    }
    struct BlockSig {
        label: Option<u32>,
        is_dead: bool,
        succ_blocks: Vec<u32>,
    }
    let mut block_sig: Vec<Option<BlockSig>> = (0..num_blocks).map(|_| None).collect();
    let mut succ_buf: Vec<u32> = Vec::new();
    for u in 0..total {
        let bid = block_of[u] as usize;
        if bid >= num_blocks {
            return false;
        }
        let lbl = view.label(u);
        let is_dead = view.is_dead(u);
        succ_buf.clear();
        view.for_each_succ(u, |v| {
            succ_buf.push(block_of[v as usize]);
        });
        succ_buf.sort_unstable();
        succ_buf.dedup();
        if let Some(existing) = &block_sig[bid] {
            if existing.label != lbl
                || existing.is_dead != is_dead
                || existing.succ_blocks.as_slice() != succ_buf.as_slice()
            {
                return false;
            }
        } else {
            block_sig[bid] = Some(BlockSig { label: lbl, is_dead, succ_blocks: succ_buf.clone() });
        }
    }
    true
}

/// Heavy-light decomposition built lazily on demand over the `O(n)` split forest for `O(log n)`
/// LCA and ancestor-before-step queries without recursion.
struct SplitTreeHld<'a> {
    nodes: &'a [SplitNode],
    depth: Vec<u32>,
    root_of: Vec<u32>,
    head: Vec<u32>,
    tin: Vec<u32>,
    tout: Vec<u32>,
    order_by_tin: Vec<u32>,
}

impl<'a> SplitTreeHld<'a> {
    fn build(nodes: &'a [SplitNode]) -> Self {
        let v = nodes.len();
        let mut depth = vec![0u32; v];
        let mut root_of = vec![0u32; v];
        let mut sub_size = vec![0u32; v];
        let mut heavy = vec![NONE; v];

        // Nodes are strictly append-only (parent index < child index).
        for i in 0..v {
            let p = nodes[i].parent;
            if p == NONE {
                depth[i] = 0;
                root_of[i] = i as u32;
            } else {
                depth[i] = depth[p as usize] + 1;
                root_of[i] = root_of[p as usize];
            }
        }
        for i in (0..v).rev() {
            sub_size[i] += 1;
            let p = nodes[i].parent;
            if p != NONE {
                let pu = p as usize;
                sub_size[pu] += sub_size[i];
                let cur_heavy = heavy[pu];
                if cur_heavy == NONE || sub_size[i] > sub_size[cur_heavy as usize] {
                    heavy[pu] = i as u32;
                }
            }
        }

        let mut head = vec![0u32; v];
        let mut tin = vec![0u32; v];
        let mut tout = vec![0u32; v];
        let mut order_by_tin = vec![0u32; v];
        let mut timer = 0u32;

        // Iterative DFS (no recursion -> safe on trees of depth up to 1_000_000).
        let mut stack: Vec<(u32, u32, bool)> = Vec::new();
        for r in 0..v {
            if nodes[r].parent != NONE {
                continue;
            }
            stack.push((r as u32, r as u32, true));
            while let Some((u, chain_head, entering)) = stack.pop() {
                let uu = u as usize;
                if !entering {
                    tout[uu] = timer;
                    continue;
                }
                head[uu] = chain_head;
                tin[uu] = timer;
                order_by_tin[timer as usize] = u;
                timer += 1;
                stack.push((u, chain_head, false));

                let pos_c = nodes[uu].pos_child;
                let neg_c = nodes[uu].neg_child;
                let h = heavy[uu];
                if pos_c != NONE && pos_c != h {
                    stack.push((pos_c, pos_c, true));
                }
                if neg_c != NONE && neg_c != h {
                    stack.push((neg_c, neg_c, true));
                }
                if h != NONE {
                    stack.push((h, chain_head, true));
                }
            }
        }

        Self { nodes, depth, root_of, head, tin, tout, order_by_tin }
    }

    fn is_ancestor(&self, anc: u32, node: u32) -> bool {
        let a = anc as usize;
        let b = node as usize;
        self.tin[a] <= self.tin[b] && self.tin[b] < self.tout[a]
    }

    fn lca(&self, mut a: u32, mut b: u32) -> Option<u32> {
        if self.root_of[a as usize] != self.root_of[b as usize] {
            return None;
        }
        while self.head[a as usize] != self.head[b as usize] {
            if self.depth[self.head[a as usize] as usize]
                > self.depth[self.head[b as usize] as usize]
            {
                a = self.nodes[self.head[a as usize] as usize].parent;
            } else {
                b = self.nodes[self.head[b as usize] as usize].parent;
            }
        }
        Some(if self.depth[a as usize] < self.depth[b as usize] { a } else { b })
    }

    /// Deepest ancestor `w` of `x` whose `created_step < step` (i.e. the unique block of `x`
    /// in the partition immediately prior to refinement iteration `step`).
    fn block_before_step(&self, mut x: u32, step: u32) -> u32 {
        while self.nodes[self.head[x as usize] as usize].created_step >= step {
            x = self.nodes[self.head[x as usize] as usize].parent;
        }
        let mut lo = self.tin[self.head[x as usize] as usize];
        let mut hi = self.tin[x as usize];
        while lo < hi {
            let mid = lo + (hi - lo).div_ceil(2);
            let candidate = self.order_by_tin[mid as usize] as usize;
            if self.nodes[candidate].created_step < step {
                lo = mid;
            } else {
                hi = mid - 1;
            }
        }
        self.order_by_tin[lo as usize]
    }
}

/// Synthesizes a distinguishing HML formula lazily from the compact `O(n)` split tree and
/// independently verifies it on both `a` and `b`.
fn synthesize_hml_from_split_tree(
    view: &DisjointUnionView<'_>,
    render_label: &dyn Fn(u32) -> String,
    final_blocks: &[u32],
    split_tree: &SplitTree,
) -> Option<HmlWitness> {
    let na = view.na;
    let a_init_blocks: FxHashSet<u32> =
        (0..view.a.initial_count).map(|i| final_blocks[i]).collect();
    let b_init_blocks: FxHashSet<u32> =
        (0..view.b.initial_count).map(|i| final_blocks[na + i]).collect();

    let (target_u, opponent_inits): (usize, Vec<usize>) = if let Some(i) =
        (0..view.a.initial_count).find(|&i| !b_init_blocks.contains(&final_blocks[i]))
    {
        (i, (0..view.b.initial_count).map(|j| na + j).collect())
    } else {
        let j =
            (0..view.b.initial_count).find(|&j| !a_init_blocks.contains(&final_blocks[na + j]))?;
        (na + j, (0..view.a.initial_count).collect())
    };

    let hld = SplitTreeHld::build(&split_tree.nodes);
    let mut node_budget = MAX_HML_NODES;
    let mut seen_opp_blocks = FxHashSet::default();
    let mut conjuncts: Vec<HmlFormula> = Vec::new();
    for opp in opponent_inits {
        let ob = final_blocks[opp];
        if !seen_opp_blocks.insert(ob) {
            continue;
        }
        let phi = distinguish_pair_hld(
            target_u,
            opp,
            view,
            final_blocks,
            split_tree,
            &hld,
            MAX_HML_DEPTH,
            &mut node_budget,
        )?;
        conjuncts.push(phi);
    }

    let formula = if conjuncts.is_empty() {
        HmlFormula::True
    } else if conjuncts.len() == 1 {
        conjuncts.remove(0)
    } else {
        HmlFormula::And(conjuncts)
    };

    // Independent model-checking verification on both graphs!
    let verified_side =
        verify_hml_distinguisher(view.a, view.b, view.a_labels, view.b_labels, &formula)?;
    Some(HmlWitness { side: verified_side, formula: formula.show_with(render_label) })
}

#[allow(clippy::too_many_arguments)]
fn distinguish_pair_hld(
    u: usize,
    v: usize,
    view: &DisjointUnionView<'_>,
    final_blocks: &[u32],
    split_tree: &SplitTree,
    hld: &SplitTreeHld<'_>,
    depth_left: usize,
    node_budget: &mut usize,
) -> Option<HmlFormula> {
    if depth_left == 0 || *node_budget == 0 {
        return None;
    }
    *node_budget -= 1;

    let leaf_u = split_tree.block_leaf[final_blocks[u] as usize];
    let leaf_v = split_tree.block_leaf[final_blocks[v] as usize];
    if leaf_u == leaf_v {
        return None;
    }

    // Different initial blocks (label or deadlock mismatch).
    let Some(anc) = hld.lca(leaf_u, leaf_v) else {
        let lu = view.label(u);
        let lv = view.label(v);
        if lu != lv {
            if let Some(l) = lu {
                return Some(HmlFormula::Label(l));
            }
            if let Some(l) = lv {
                return Some(HmlFormula::Not(Box::new(HmlFormula::Label(l))));
            }
        }
        return if view.is_dead(u) {
            Some(HmlFormula::Deadlock)
        } else {
            Some(HmlFormula::Not(Box::new(HmlFormula::Deadlock)))
        };
    };

    let split_node = split_tree.nodes[anc as usize];
    let step = split_node.split_step;
    if step == 0 {
        return None;
    }
    let u_in_pos = hld.is_ancestor(split_node.pos_child, leaf_u);
    let (u_side, v_side, negate) = if u_in_pos { (u, v, false) } else { (v, u, true) };

    let mut v_step_blocks: FxHashSet<u32> = FxHashSet::default();
    view.for_each_succ(v_side, |vp| {
        let leaf_vp = split_tree.block_leaf[final_blocks[vp as usize] as usize];
        v_step_blocks.insert(hld.block_before_step(leaf_vp, step));
    });

    // Pick a successor `u'` of `u_side` whose pre-step block is unreachable from `v_side`,
    // preferring the earliest-created block for shallower, cleaner formulas.
    let mut best_u_prime: Option<(u32, usize)> = None;
    view.for_each_succ(u_side, |up| {
        let leaf_up = split_tree.block_leaf[final_blocks[up as usize] as usize];
        let b_up = hld.block_before_step(leaf_up, step);
        if !v_step_blocks.contains(&b_up) {
            let score = split_tree.nodes[b_up as usize].created_step;
            match best_u_prime {
                None => best_u_prime = Some((score, up as usize)),
                Some((best_score, _)) if score < best_score => {
                    best_u_prime = Some((score, up as usize));
                }
                _ => {}
            }
        }
    });
    let (_, u_prime) = best_u_prime?;

    // Deduplicate successors of `v_side` by final strong-bisimulation block (sound because
    // strongly bisimilar states satisfy the exact same HML formulas).
    let mut seen_v_final = FxHashSet::default();
    let mut v_reps: Vec<usize> = Vec::new();
    view.for_each_succ(v_side, |vp| {
        let fb = final_blocks[vp as usize];
        if seen_v_final.insert(fb) {
            v_reps.push(vp as usize);
        }
    });

    let mut sub_conjuncts: Vec<HmlFormula> = Vec::with_capacity(v_reps.len());
    for v_prime in v_reps {
        let sub = distinguish_pair_hld(
            u_prime,
            v_prime,
            view,
            final_blocks,
            split_tree,
            hld,
            depth_left - 1,
            node_budget,
        )?;
        sub_conjuncts.push(sub);
    }

    let inner = if sub_conjuncts.is_empty() {
        HmlFormula::True
    } else if sub_conjuncts.len() == 1 {
        sub_conjuncts.remove(0)
    } else {
        HmlFormula::And(sub_conjuncts)
    };
    let modal = HmlFormula::Diamond(Box::new(inner));
    if negate { Some(HmlFormula::Not(Box::new(modal))) } else { Some(modal) }
}

/// Checks whether `src` is completed-simulated by `dst` (`src` refines `dst`), preserving
/// observable labels (`src_labels` / `dst_labels`) and deadlocks.
///
/// When `allow_stutter` is `true` (used when `src` has extra internal fields not present in
/// `dst`), a transition `s -> s'` in `src` that leaves the observable label unchanged
/// (`src_labels[s'] == src_labels[s]`) may be matched by `dst` stuttering at `t` (`t' = t`).
///
/// Returns `Some(true)` if a verified simulation relation exists, `Some(false)` if proven no
/// such simulation exists, or `None` if the candidate pair table exceeds `MAX_SIM_PAIRS`.
pub fn check_completed_simulation(
    src: &ExploredGraph,
    dst: &ExploredGraph,
    src_labels: &[u32],
    dst_labels: &[u32],
    allow_stutter: bool,
) -> Option<bool> {
    let ns = src.state_count();
    if src.initial_count == 0 {
        return Some(true);
    }
    if dst.initial_count == 0 {
        return Some(false);
    }

    // Group `dst` states by observable label for fast candidate enumeration.
    let mut dst_by_label: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for (t, &lbl) in dst_labels.iter().enumerate() {
        dst_by_label.entry(lbl).or_default().push(t as u32);
    }

    // Count candidate pairs `(s, t)` with matching label and deadlock preservation.
    let mut total_pairs = 0usize;
    let mut candidates: Vec<Vec<u32>> = Vec::with_capacity(ns);
    for (s, &src_lbl) in src_labels.iter().enumerate().take(ns) {
        let s_dead = src.successors(s).is_empty();
        let Some(ts) = dst_by_label.get(&src_lbl) else {
            // No matching state in `dst` for reachable state `s`.
            candidates.push(Vec::new());
            continue;
        };
        let matching: Vec<u32> = ts
            .iter()
            .copied()
            .filter(|&t| !s_dead || dst.successors(t as usize).is_empty())
            .collect();
        total_pairs += matching.len();
        if total_pairs > MAX_SIM_PAIRS {
            return None;
        }
        candidates.push(matching);
    }

    // Greatest fixpoint: retain `(s, t)` iff every transition `s -> s'` has a matching `t -> t'`
    // (or stutter `t` when `allow_stutter` and `src_labels[s'] == src_labels[s]`) with
    // `(s', t')` still in the relation.
    let mut rel: Vec<FxHashSet<u32>> =
        candidates.into_iter().map(|v| v.into_iter().collect()).collect();

    loop {
        let mut changed = false;
        for s in 0..ns {
            if rel[s].is_empty() {
                continue;
            }
            let s_succs = src.successors(s);
            let to_remove: Vec<u32> = rel[s]
                .iter()
                .copied()
                .filter(|&t| {
                    let t_succs = dst.successors(t as usize);
                    !s_succs.iter().all(|&s_next| {
                        let s_next_u = s_next as usize;
                        let matched_step =
                            t_succs.iter().any(|&t_next| rel[s_next_u].contains(&t_next));
                        if matched_step {
                            return true;
                        }
                        allow_stutter
                            && src_labels[s_next_u] == src_labels[s]
                            && rel[s_next_u].contains(&t)
                    })
                })
                .collect();
            if !to_remove.is_empty() {
                changed = true;
                for t in to_remove {
                    rel[s].remove(&t);
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Initial state coverage: every initial state of `src` must be simulated by some initial
    // state of `dst`.
    let dst_init_max = dst.initial_count as u32;
    let init_ok = (0..src.initial_count).all(|s0| rel[s0].iter().any(|&t0| t0 < dst_init_max));
    if !init_ok {
        return Some(false);
    }

    // Independently verify the fixpoint simulation relation!
    // Never assert non-simulation (`Some(false)`) if internal verification fails.
    if verify_simulation(src, dst, src_labels, dst_labels, allow_stutter, &rel) {
        Some(true)
    } else {
        None
    }
}

fn verify_simulation(
    src: &ExploredGraph,
    dst: &ExploredGraph,
    src_labels: &[u32],
    dst_labels: &[u32],
    allow_stutter: bool,
    rel: &[FxHashSet<u32>],
) -> bool {
    let dst_init_max = dst.initial_count as u32;
    if !(0..src.initial_count).all(|s0| rel[s0].iter().any(|&t0| t0 < dst_init_max)) {
        return false;
    }
    for (s, ts) in rel.iter().enumerate() {
        let s_succs = src.successors(s);
        let s_dead = s_succs.is_empty();
        for &t in ts {
            let t_u = t as usize;
            let t_succs = dst.successors(t_u);
            if src_labels[s] != dst_labels[t_u] {
                return false;
            }
            if s_dead && !t_succs.is_empty() {
                return false;
            }
            for &s_next in s_succs {
                let s_next_u = s_next as usize;
                let step_ok = t_succs.iter().any(|&t_next| rel[s_next_u].contains(&t_next));
                let stutter_ok = allow_stutter
                    && src_labels[s_next_u] == src_labels[s]
                    && rel[s_next_u].contains(&t);
                if !step_ok && !stutter_ok {
                    return false;
                }
            }
        }
    }
    true
}
