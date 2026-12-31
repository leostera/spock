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

/// Maximum demand-driven quotient pairs explored by the lazy watched-support simulation solver.
pub const MAX_SIM_PAIRS: usize = 10_000_000;
/// Checked upper bound on simulation solver workspace memory (1 GiB).
const MAX_SIM_WORKSPACE_BYTES: usize = 1024 * 1024 * 1024;
const SIM_BYTES_PER_PAIR: usize = 64;
const SIM_BYTES_PER_EDGE_WATCH: usize = 8;
const SIM_BYTES_PER_WATCHER: usize = 12;

const MAX_HML_DEPTH: usize = 32;
const MAX_HML_NODES: usize = 1024;
const NONE: u32 = u32::MAX;

/// Result of an observable bisimulation check on common state labels.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BisimResult {
    /// Proven bisimilar (blocks independently verified).
    Bisimilar,
    /// Non-bisimilar according to Paige–Tarjan partition refinement, with an optional
    /// independently verified distinguishing HML formula. When `distinguishing` is `None`,
    /// non-bisimilarity rests on the coarsest-partition property of Paige–Tarjan refinement,
    /// which is not independently checked here; `spock_diff` only acts on `Some(hml)`, so
    /// verdicts are unaffected.
    NotBisimilar { distinguishing: Option<HmlWitness> },
    /// Exceeded bisimulation computation budget.
    Unknown(String),
}

/// Outcome of Paige–Tarjan bisimulation analysis that defers HML witness synthesis until needed.
#[derive(Debug)]
pub enum BisimOutcome<'a> {
    /// Independently verified observable bisimulation between `a` and `b`.
    Bisimilar,
    /// Non-bisimilar outcome carrying the independently verified partition and compact
    /// `O(n)` split tree for lazy HML synthesis. With `distinguishing: None`, non-bisimilarity
    /// relies on Paige–Tarjan producing the coarsest partition (not independently checked);
    /// `spock_diff` only acts on a verified HML witness.
    NotBisimilar(Box<NonBisimAnalysis<'a>>),
    /// Exceeded state or memory budget, or internal verification failed.
    Unknown(String),
}

/// Verified coarsest strong-bisimulation partition and compact `O(n)` immutable split history
/// for a non-bisimilar pair `(a, b)`, bound to the exact [`DisjointUnionView`] it was verified on.
#[derive(Debug)]
pub struct NonBisimAnalysis<'a> {
    view: DisjointUnionView<'a>,
    block_of: Vec<u32>,
    num_blocks: usize,
    split_tree: SplitTree,
}

impl<'a> NonBisimAnalysis<'a> {
    /// Final strong-bisimulation block ID for every state in `A ⊔ B` (`0..na` for A,
    /// `na..na+nb` for B).
    pub fn block_of(&self) -> &[u32] {
        &self.block_of
    }

    /// Number of distinct strong-bisimulation blocks across `A ⊔ B`.
    pub fn num_blocks(&self) -> usize {
        self.num_blocks
    }

    /// Materializes the shared strong-bisimulation quotient pair `(Q_A, Q_B)` once from the
    /// already-verified partition so both simulation directions (`A ⊑ B` and `B ⊑ A`) reuse it.
    /// Returns `None` for unlabeled analyses so callers cannot silently attach detached labels.
    pub fn build_quotients(&self) -> Option<SharedQuotients> {
        let (a_labels, b_labels) = (self.view.a_labels?, self.view.b_labels?);
        let qa = QuotientGraph::from_verified_partition(
            self.view.a,
            a_labels,
            &self.block_of[..self.view.na],
            self.num_blocks,
        );
        let qb = QuotientGraph::from_verified_partition(
            self.view.b,
            b_labels,
            &self.block_of[self.view.na..],
            self.num_blocks,
        );
        Some(SharedQuotients { qa, qb })
    }

    /// Lazily reconstructs and independently verifies a distinguishing HML formula from the
    /// compact `O(n)` split tree using a custom label renderer.
    pub fn synthesize_hml_witness_with(
        &self,
        render_label: &dyn Fn(u32) -> String,
    ) -> Option<HmlWitness> {
        synthesize_hml_from_split_tree(&self.view, render_label, &self.block_of, &self.split_tree)
    }

    /// Lazily reconstructs and independently verifies a distinguishing HML formula from the
    /// compact `O(n)` split tree.
    pub fn synthesize_hml_witness(&self, preds: &[String]) -> Option<HmlWitness> {
        self.synthesize_hml_witness_with(&|id| {
            preds.get(id as usize).cloned().unwrap_or_else(|| format!("label#{id}"))
        })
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
#[derive(Clone, Copy)]
struct DisjointUnionView<'a> {
    a: &'a ExploredGraph,
    b: &'a ExploredGraph,
    na: usize,
    nb: usize,
    a_labels: Option<&'a [u32]>,
    b_labels: Option<&'a [u32]>,
}

impl std::fmt::Debug for DisjointUnionView<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DisjointUnionView")
            .field("na", &self.na)
            .field("nb", &self.nb)
            .field("labeled", &self.a_labels.is_some())
            .finish()
    }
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

const SPLIT_BY_B: u8 = 1;
const SPLIT_BY_SPRIME: u8 = 2;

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
    let mut block_split_flags = vec![0u8; n];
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

        // Pass 2b: Decide split flags for each touched block.
        let mut any_step1 = false;
        let mut any_step2 = false;
        for &d_u32 in &touched_blocks {
            let d = d_u32 as usize;
            let d_len = p_blocks[d].len();
            let c_in = block_in_b[d];
            let c1 = d_len - c_in;
            let c2 = block_in_both[d];
            let c3 = c_in - c2;
            let by_b = c1 > 0 && c_in > 0;
            let by_sprime = c2 > 0 && c3 > 0;
            any_step1 |= by_b;
            any_step2 |= by_sprime;
            block_split_flags[d] =
                (u8::from(by_b) * SPLIT_BY_B) | (u8::from(by_sprime) * SPLIT_BY_SPRIME);
            block_write_end[d] = p_blocks[d].end;
        }

        // Pass 2c: Move `D ∩ pre(B)` to the suffix of each splitting block (O(|touched_u|)).
        if any_step1 {
            for &u_u32 in &touched_u {
                let u = u_u32 as usize;
                let d = block_of[u] as usize;
                if (block_split_flags[d] & SPLIT_BY_B) != 0 {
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
                if (block_split_flags[d] & SPLIT_BY_SPRIME) != 0 {
                    block_write_end[d] = p_blocks[d].end;
                }
            }
            for &u_u32 in &touched_u {
                let u = u_u32 as usize;
                let d = block_of[u] as usize;
                if (block_split_flags[d] & SPLIT_BY_SPRIME) != 0 && !u_in_sprime[u] {
                    let target = block_write_end[d] - 1;
                    block_write_end[d] = target;
                    let cur_pos = pos[u] as usize;
                    swap_order(&mut order, &mut pos, cur_pos, target as usize);
                }
            }
        }

        // Pass 2e: Materialize subblocks, update `block_of` ONLY on touched subblocks, and
        // record immutable split-tree edges.
        let mut carve = |cur_blk: usize,
                         mid: u32,
                         new_end: u32,
                         parent_node: u32,
                         keep_first_on_left: bool,
                         xid: u32,
                         p_blocks: &mut Vec<PBlock>,
                         x_blocks: &mut [XBlock],
                         compound_queue: &mut VecDeque<u32>,
                         block_of: &mut [u32]|
         -> (usize, u32) {
            let (first, second) = create_split_children(&mut split_nodes, parent_node, step);
            let (left_node, right_node) =
                if keep_first_on_left { (first, second) } else { (second, first) };
            p_blocks[cur_blk].end = mid;
            p_blocks[cur_blk].split_node = left_node;

            let child = p_blocks.len() as u32;
            p_blocks.push(PBlock {
                start: mid,
                end: new_end,
                x_block: xid,
                prev_in_x: NONE,
                next_in_x: NONE,
                split_node: right_node,
            });
            link_p_block_into_x(p_blocks, x_blocks, compound_queue, child, xid);
            for &u_u32 in &order[mid as usize..new_end as usize] {
                block_of[u_u32 as usize] = child;
            }
            (child as usize, right_node)
        };

        for &d_u32 in &touched_blocks {
            let d = d_u32 as usize;
            let flags = block_split_flags[d];
            if flags == 0 {
                continue;
            }
            let by_b = (flags & SPLIT_BY_B) != 0;
            let by_sprime = (flags & SPLIT_BY_SPRIME) != 0;
            let d_start = p_blocks[d].start;
            let d_end = p_blocks[d].end;
            let xid = p_blocks[d].x_block;
            let old_node = p_blocks[d].split_node;
            let c_in = block_in_b[d];
            let c1 = (d_end - d_start) - c_in;
            let c2 = block_in_both[d];

            let mut cur_blk = d;
            let mut cur_start = d_start;
            let mut cur_node = old_node;
            if by_b {
                let mid1 = cur_start + c1;
                let end1 = if by_sprime { mid1 + c2 } else { d_end };
                (cur_blk, cur_node) = carve(
                    cur_blk,
                    mid1,
                    end1,
                    cur_node,
                    false,
                    xid,
                    &mut p_blocks,
                    &mut x_blocks,
                    &mut compound_queue,
                    &mut block_of,
                );
                cur_start = mid1;
            }
            if by_sprime {
                let mid2 = cur_start + c2;
                let _ = carve(
                    cur_blk,
                    mid2,
                    d_end,
                    cur_node,
                    true,
                    xid,
                    &mut p_blocks,
                    &mut x_blocks,
                    &mut compound_queue,
                    &mut block_of,
                );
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

/// Runs budget checks, `O((n + m) log n)` Paige–Tarjan refinement, and independent partition
/// verification for `view`.
fn refine_and_verify_partition(view: &DisjointUnionView<'_>) -> Result<PaigeTarjanOutput, String> {
    check_bisim_budget(view.total(), view.total_edges())?;
    let output = paige_tarjan_refine(view);
    // Independently verify that `output.block_of` is a valid strong bisimulation partition on
    // `A ⊔ B` (every block has uniform label, deadlock status, and successor-block set).
    if !verify_partition_is_bisimulation(view, &output.block_of, output.num_blocks) {
        return Err("internal bisimulation partition verification failed".to_owned());
    }
    Ok(output)
}

/// Runs `O((n + m) log n)` Paige–Tarjan partition refinement on `S_A ⊔ S_B`, independently
/// verifies the resulting strong-bisimulation partition, and defers HML witness synthesis
/// until requested via [`NonBisimAnalysis::synthesize_hml_witness`].
pub fn analyze_bisimulation<'a>(
    a: &'a ExploredGraph,
    b: &'a ExploredGraph,
    labels: Option<(&'a [u32], &'a [u32])>,
) -> BisimOutcome<'a> {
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

    let view = DisjointUnionView::new(a, b, labels.map(|(al, _)| al), labels.map(|(_, bl)| bl));
    let output = match refine_and_verify_partition(&view) {
        Ok(out) => out,
        Err(reason) => return BisimOutcome::Unknown(reason),
    };

    let a_init_blocks: BTreeSet<u32> = (0..a.initial_count).map(|i| output.block_of[i]).collect();
    let b_init_blocks: BTreeSet<u32> =
        (0..b.initial_count).map(|i| output.block_of[na + i]).collect();

    if a_init_blocks == b_init_blocks {
        return BisimOutcome::Bisimilar;
    }

    BisimOutcome::NotBisimilar(Box::new(NonBisimAnalysis {
        view,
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
            let fallback_render = |id: u32| format!("label#{id}");
            let render_label: &dyn Fn(u32) -> String =
                labels.as_ref().map_or(&fallback_render, |l| l.render_label);
            let distinguishing = analysis.synthesize_hml_witness_with(render_label);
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

struct HmlSynthCtx<'a> {
    view: &'a DisjointUnionView<'a>,
    final_blocks: &'a [u32],
    split_tree: &'a SplitTree,
    hld: SplitTreeHld<'a>,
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

    let ctx =
        HmlSynthCtx { view, final_blocks, split_tree, hld: SplitTreeHld::build(&split_tree.nodes) };

    // Deduplicate each side's initial states by final bisimulation block.
    let mut a_inits: Vec<usize> = Vec::new();
    let mut seen = FxHashSet::default();
    for (i, &fb) in final_blocks.iter().enumerate().take(view.a.initial_count) {
        if seen.insert(fb) {
            a_inits.push(i);
        }
    }
    seen.clear();
    let mut b_inits: Vec<usize> = Vec::new();
    for j in 0..view.b.initial_count {
        if seen.insert(final_blocks[na + j]) {
            b_inits.push(na + j);
        }
    }

    // Score each unmatched initial state by `(max_lca_split_step, same_root_opponents, side_pref)`
    // so we pick the shallowest, cleanest distinguishing witness across both sides.
    let score_candidate = |u: usize, opponents: &[usize]| -> (u32, usize) {
        let leaf_u = split_tree.block_leaf[final_blocks[u] as usize];
        let mut max_step = 0u32;
        let mut same_root = 0usize;
        for &opp in opponents {
            let leaf_opp = split_tree.block_leaf[final_blocks[opp] as usize];
            if let Some(anc) = ctx.hld.lca(leaf_u, leaf_opp) {
                same_root += 1;
                max_step = max_step.max(split_tree.nodes[anc as usize].split_step);
            }
        }
        (max_step, same_root)
    };

    struct BestTarget<'a> {
        key: (u32, usize, u8),
        target_u: usize,
        opponents: &'a [usize],
    }

    let mut best: Option<BestTarget<'_>> = None;
    for &i in &a_inits {
        if !b_init_blocks.contains(&final_blocks[i]) {
            let (ms, sr) = score_candidate(i, &b_inits);
            let key = (ms, sr, 0u8);
            if best.as_ref().is_none_or(|b| key < b.key) {
                best = Some(BestTarget { key, target_u: i, opponents: &b_inits });
            }
        }
    }
    for &j in &b_inits {
        if !a_init_blocks.contains(&final_blocks[j]) {
            let (ms, sr) = score_candidate(j, &a_inits);
            let key = (ms, sr, 1u8);
            if best.as_ref().is_none_or(|b| key < b.key) {
                best = Some(BestTarget { key, target_u: j, opponents: &a_inits });
            }
        }
    }

    let chosen = best?;
    let mut node_budget = MAX_HML_NODES;
    let formula = distinguish_against_set(
        chosen.target_u,
        chosen.opponents,
        &ctx,
        MAX_HML_DEPTH,
        &mut node_budget,
    )?;

    // Independent model-checking verification on both graphs!
    let verified_side =
        verify_hml_distinguisher(view.a, view.b, view.a_labels, view.b_labels, &formula)?;
    Some(HmlWitness { side: verified_side, formula: formula.show_with(render_label) })
}

/// Constructs an HML formula satisfied by `u` and falsified by every state in `opponents`,
/// batch-eliminating label and deadlock mismatches before descending the split tree.
fn distinguish_against_set(
    u: usize,
    opponents: &[usize],
    ctx: &HmlSynthCtx<'_>,
    depth_left: usize,
    node_budget: &mut usize,
) -> Option<HmlFormula> {
    if depth_left == 0 || *node_budget == 0 {
        return None;
    }
    let fb_u = ctx.final_blocks[u];
    let mut seen_fb = FxHashSet::default();
    let mut remaining: Vec<usize> = Vec::with_capacity(opponents.len());
    for &v in opponents {
        let fb_v = ctx.final_blocks[v];
        if fb_v == fb_u {
            return None;
        }
        if seen_fb.insert(fb_v) {
            remaining.push(v);
        }
    }
    if remaining.is_empty() {
        return Some(HmlFormula::True);
    }

    let mut conjuncts: Vec<HmlFormula> = Vec::new();
    let lu = ctx.view.label(u);
    if let Some(l) = lu
        && remaining.iter().any(|&v| ctx.view.label(v) != lu)
    {
        if *node_budget == 0 {
            return None;
        }
        *node_budget -= 1;
        conjuncts.push(HmlFormula::Label(l));
        remaining.retain(|&v| ctx.view.label(v) == lu);
    }

    let u_dead = ctx.view.is_dead(u);
    if remaining.iter().any(|&v| ctx.view.is_dead(v) != u_dead) {
        if *node_budget == 0 {
            return None;
        }
        *node_budget -= 1;
        conjuncts.push(if u_dead {
            HmlFormula::Deadlock
        } else {
            HmlFormula::Not(Box::new(HmlFormula::Deadlock))
        });
        remaining.retain(|&v| ctx.view.is_dead(v) == u_dead);
    }

    for v in remaining {
        let phi = distinguish_same_root_pair(u, v, ctx, depth_left, node_budget)?;
        if !conjuncts.contains(&phi) {
            conjuncts.push(phi);
        }
    }

    if conjuncts.is_empty() {
        Some(HmlFormula::True)
    } else if conjuncts.len() == 1 {
        Some(conjuncts.remove(0))
    } else {
        Some(HmlFormula::And(conjuncts))
    }
}

fn distinguish_same_root_pair(
    u: usize,
    v: usize,
    ctx: &HmlSynthCtx<'_>,
    depth_left: usize,
    node_budget: &mut usize,
) -> Option<HmlFormula> {
    if depth_left == 0 || *node_budget == 0 {
        return None;
    }
    *node_budget -= 1;

    let leaf_u = ctx.split_tree.block_leaf[ctx.final_blocks[u] as usize];
    let leaf_v = ctx.split_tree.block_leaf[ctx.final_blocks[v] as usize];
    let anc = ctx.hld.lca(leaf_u, leaf_v)?;

    let split_node = ctx.split_tree.nodes[anc as usize];
    let step = split_node.split_step;
    if step == 0 {
        return None;
    }
    let u_in_pos = ctx.hld.is_ancestor(split_node.pos_child, leaf_u);
    let (u_side, v_side, negate) = if u_in_pos { (u, v, false) } else { (v, u, true) };

    let mut v_step_blocks: FxHashSet<u32> = FxHashSet::default();
    let mut v_succs: Vec<usize> = Vec::new();
    ctx.view.for_each_succ(v_side, |vp| {
        let vpu = vp as usize;
        v_succs.push(vpu);
        let leaf_vp = ctx.split_tree.block_leaf[ctx.final_blocks[vpu] as usize];
        v_step_blocks.insert(ctx.hld.block_before_step(leaf_vp, step));
    });

    // Pick a successor `u'` of `u_side` whose pre-step block is unreachable from `v_side`,
    // preferring the earliest-created block for shallower, cleaner formulas.
    let mut best_u_prime: Option<(u32, usize)> = None;
    ctx.view.for_each_succ(u_side, |up| {
        let upu = up as usize;
        let leaf_up = ctx.split_tree.block_leaf[ctx.final_blocks[upu] as usize];
        let b_up = ctx.hld.block_before_step(leaf_up, step);
        if !v_step_blocks.contains(&b_up) {
            let score = ctx.split_tree.nodes[b_up as usize].created_step;
            match best_u_prime {
                None => best_u_prime = Some((score, upu)),
                Some((best_score, _)) if score < best_score => {
                    best_u_prime = Some((score, upu));
                }
                _ => {}
            }
        }
    });
    let (_, u_prime) = best_u_prime?;

    let inner = distinguish_against_set(u_prime, &v_succs, ctx, depth_left - 1, node_budget)?;
    let modal = HmlFormula::Diamond(Box::new(inner));
    if negate { Some(HmlFormula::Not(Box::new(modal))) } else { Some(modal) }
}

/// Flat CSR strong-bisimulation quotient graph over observable labels.
///
/// # Invariants for externally constructed values
///
/// The public fields are trusted by certificate verifiers and solvers: `head` must have
/// `labels.len() + 1` monotonically non-decreasing entries bounded by `succs.len()`, every
/// `succs` target must be `< labels.len()`, and `initial_count <= labels.len()`. A malformed
/// value built directly through the public fields can panic during indexing, but cannot
/// produce a wrong verdict: verifiers still validate certificate contents and return `None`
/// on any failure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientGraph {
    pub initial_count: usize,
    pub labels: Vec<u32>,
    pub head: Vec<u32>,
    pub succs: Vec<u32>,
    /// Global strong-bisimulation block ID per quotient state (empty for unquotiented graphs).
    /// Used only as a candidate-ordering hint; never trusted by certificate verifiers.
    pub global_block: Vec<u32>,
}

impl QuotientGraph {
    /// Builds a quotient graph directly from a raw `ExploredGraph` (1-to-1 identity quotient),
    /// returning `None` if `labels` is too short or the edge count exceeds `u32::MAX`.
    pub fn try_from_raw(g: &ExploredGraph, labels: &[u32]) -> Option<Self> {
        let n = g.state_count();
        let m = g.edge_count();
        if m > u32::MAX as usize || labels.len() < n {
            return None;
        }
        let mut head = Vec::with_capacity(n + 1);
        let mut succs = Vec::with_capacity(m);
        head.push(0);
        for u in 0..n {
            let mut row = g.successors(u).to_vec();
            row.sort_unstable();
            row.dedup();
            succs.extend_from_slice(&row);
            head.push(u32::try_from(succs.len()).ok()?);
        }
        Some(Self {
            initial_count: g.initial_count,
            labels: labels[..n].to_vec(),
            head,
            succs,
            global_block: Vec::new(),
        })
    }

    /// Builds a quotient graph directly from a raw `ExploredGraph` (1-to-1 identity quotient).
    pub fn from_raw(g: &ExploredGraph, labels: &[u32]) -> Self {
        let n = g.state_count();
        let m = g.edge_count();
        assert!(m <= u32::MAX as usize, "quotient edge count exceeds u32::MAX");
        assert!(labels.len() >= n, "label slice shorter than state count");
        let mut head = Vec::with_capacity(n + 1);
        let mut succs = Vec::with_capacity(m);
        head.push(0);
        for u in 0..n {
            let mut row = g.successors(u).to_vec();
            row.sort_unstable();
            row.dedup();
            succs.extend_from_slice(&row);
            assert!(succs.len() <= u32::MAX as usize, "quotient edge count exceeds u32::MAX");
            head.push(succs.len() as u32);
        }
        Self {
            initial_count: g.initial_count,
            labels: labels[..n].to_vec(),
            head,
            succs,
            global_block: Vec::new(),
        }
    }

    /// Builds a quotient graph from an already-verified strong-bisimulation partition
    /// `block_of` (`block_of.len() == g.state_count()`).
    fn from_verified_partition(
        g: &ExploredGraph,
        raw_labels: &[u32],
        block_of: &[u32],
        num_global_blocks: usize,
    ) -> Self {
        let n = g.state_count();
        let mut global_to_q = vec![NONE; num_global_blocks];
        let mut reps: Vec<usize> = Vec::new();
        let mut global_block: Vec<u32> = Vec::new();

        // Assign initial quotient states first (`0..initial_count`) to preserve the convention.
        for (u, &gb_u32) in block_of.iter().enumerate().take(g.initial_count) {
            let gb = gb_u32 as usize;
            if global_to_q[gb] == NONE {
                global_to_q[gb] = reps.len() as u32;
                reps.push(u);
                global_block.push(gb_u32);
            }
        }
        let initial_count = reps.len();
        for (u, &gb_u32) in block_of.iter().enumerate().take(n).skip(g.initial_count) {
            let gb = gb_u32 as usize;
            if global_to_q[gb] == NONE {
                global_to_q[gb] = reps.len() as u32;
                reps.push(u);
                global_block.push(gb_u32);
            }
        }

        let qn = reps.len();
        let mut labels = Vec::with_capacity(qn);
        let mut head = Vec::with_capacity(qn + 1);
        let mut succs: Vec<u32> = Vec::new();
        let mut row: Vec<u32> = Vec::new();
        head.push(0);

        for &rep in &reps {
            labels.push(raw_labels[rep]);
            row.clear();
            for &v in g.successors(rep) {
                let qv = global_to_q[block_of[v as usize] as usize];
                debug_assert_ne!(qv, NONE);
                row.push(qv);
            }
            row.sort_unstable();
            row.dedup();
            succs.extend_from_slice(&row);
            head.push(succs.len() as u32);
        }

        Self { initial_count, labels, head, succs, global_block }
    }

    pub fn state_count(&self) -> usize {
        self.labels.len()
    }

    pub fn successors(&self, q: usize) -> &[u32] {
        &self.succs[self.head[q] as usize..self.head[q + 1] as usize]
    }

    pub fn is_dead(&self, q: usize) -> bool {
        self.head[q] == self.head[q + 1]
    }
}

/// Shared verified strong-bisimulation quotients `(Q_A, Q_B)` computed once per diff pair.
#[derive(Clone, Debug)]
pub struct SharedQuotients {
    pub qa: QuotientGraph,
    pub qb: QuotientGraph,
}

/// Independently verifiable positive support certificate proving `src ⊑ dst`
/// (completed simulation, optionally permitting same-label stuttering).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PositiveSupportCert {
    /// For each initial state `a0 in 0..src.initial_count`, an initial witness `b0 < dst.initial_count`.
    pub init_witness: Vec<u32>,
    /// Support pairs `(a, b)` in the simulation relation.
    pub pairs: Vec<(u32, u32)>,
    /// CSR offsets into `step_witnesses` (length `pairs.len() + 1`).
    pub step_offsets: Vec<u32>,
    /// Witness targets `b'` matching each outgoing transition `a -> a'` of every pair `(a, b)`.
    pub step_witnesses: Vec<u32>,
}

/// One refuted pair in a negative rank certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NegativeRankEntry {
    pub a: u32,
    pub b: u32,
    pub rank: u32,
    pub bad_a_next: u32,
}

/// Independently verifiable negative rank certificate proving `¬(src ⊑ dst)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NegativeRankCert {
    /// Initial state of `src` that has no simulating initial state in `dst`.
    pub failing_init: u32,
    /// Refuted locally compatible pairs with strictly decreasing finite ranks.
    pub entries: Vec<NegativeRankEntry>,
}

/// Result of running the lazy watched-support completed simulation solver on quotient graphs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SimOutcome {
    Simulated(PositiveSupportCert),
    NotSimulated(NegativeRankCert),
    Undecided(String),
}

#[inline]
fn locally_compatible(src: &QuotientGraph, dst: &QuotientGraph, a: usize, b: usize) -> bool {
    src.labels[a] == dst.labels[b] && (!src.is_dead(a) || dst.is_dead(b))
}

/// Independently verifies a positive completed-simulation support certificate.
pub fn verify_positive_support_cert(
    src: &QuotientGraph,
    dst: &QuotientGraph,
    allow_stutter: bool,
    cert: &PositiveSupportCert,
) -> bool {
    let na = src.state_count();
    let nb = dst.state_count();
    if cert.init_witness.len() != src.initial_count {
        return false;
    }
    if cert.step_offsets.len() != cert.pairs.len() + 1 {
        return false;
    }
    if cert.step_offsets.first().copied() != Some(0)
        || cert.step_offsets.last().copied() != Some(cert.step_witnesses.len() as u32)
    {
        return false;
    }

    let mut support: FxHashSet<(u32, u32)> = FxHashSet::default();
    support.reserve(cert.pairs.len());
    for &(a, b) in &cert.pairs {
        if (a as usize) >= na || (b as usize) >= nb || !support.insert((a, b)) {
            return false;
        }
    }

    for (a0, &b0) in cert.init_witness.iter().enumerate() {
        if (b0 as usize) >= dst.initial_count || !support.contains(&(a0 as u32, b0)) {
            return false;
        }
    }

    for (idx, &(a, b)) in cert.pairs.iter().enumerate() {
        let au = a as usize;
        let bu = b as usize;
        if !locally_compatible(src, dst, au, bu) {
            return false;
        }
        let start = cert.step_offsets[idx] as usize;
        let end = cert.step_offsets[idx + 1] as usize;
        let a_succs = src.successors(au);
        if start > end || end > cert.step_witnesses.len() || (end - start) != a_succs.len() {
            return false;
        }
        let b_succs = dst.successors(bu);
        for (&a_next, &b_next) in a_succs.iter().zip(&cert.step_witnesses[start..end]) {
            if (b_next as usize) >= nb {
                return false;
            }
            let is_step = b_succs.contains(&b_next);
            let is_stutter =
                allow_stutter && b_next == b && src.labels[a_next as usize] == src.labels[au];
            if (!is_step && !is_stutter) || !support.contains(&(a_next, b_next)) {
                return false;
            }
        }
    }
    true
}

/// Independently verifies a negative rank certificate proving `¬(src ⊑ dst)`.
pub fn verify_negative_rank_cert(
    src: &QuotientGraph,
    dst: &QuotientGraph,
    allow_stutter: bool,
    cert: &NegativeRankCert,
) -> bool {
    let na = src.state_count();
    let nb = dst.state_count();
    let failing_a0 = cert.failing_init as usize;
    if failing_a0 >= src.initial_count {
        return false;
    }

    let mut rank_map: FxHashMap<(u32, u32), u32> = FxHashMap::default();
    rank_map.reserve(cert.entries.len());
    for entry in &cert.entries {
        if (entry.a as usize) >= na || (entry.b as usize) >= nb {
            return false;
        }
        if rank_map.insert((entry.a, entry.b), entry.rank).is_some() {
            return false;
        }
    }

    // Every locally compatible initial state of `dst` must be refuted in `rank_map`.
    for b0 in 0..dst.initial_count {
        if locally_compatible(src, dst, failing_a0, b0)
            && !rank_map.contains_key(&(cert.failing_init, b0 as u32))
        {
            return false;
        }
    }

    // Every refuted entry must cite a valid `src` transition whose every locally compatible
    // `dst` match (step or permitted stutter) is refuted with strictly smaller rank.
    for entry in &cert.entries {
        let au = entry.a as usize;
        let bu = entry.b as usize;
        let a_next = entry.bad_a_next;
        let a_next_u = a_next as usize;
        if a_next_u >= na || !src.successors(au).contains(&a_next) {
            return false;
        }
        for &b_next in dst.successors(bu) {
            if locally_compatible(src, dst, a_next_u, b_next as usize) {
                let Some(&child_rank) = rank_map.get(&(a_next, b_next)) else {
                    return false;
                };
                if child_rank >= entry.rank {
                    return false;
                }
            }
        }
        if allow_stutter
            && src.labels[a_next_u] == src.labels[au]
            && locally_compatible(src, dst, a_next_u, bu)
        {
            let Some(&child_rank) = rank_map.get(&(a_next, entry.b)) else {
                return false;
            };
            if child_rank >= entry.rank {
                return false;
            }
        }
    }
    true
}

#[derive(Clone, Copy)]
struct EdgeWatch {
    target_pair: u32,
    next_cand: u32,
}

#[derive(Clone, Copy)]
struct WatcherNode {
    /// Pair ID when `edge_idx != NONE`, or initial state `a0` when `edge_idx == NONE`.
    owner: u32,
    edge_idx: u32,
    next: u32,
}

enum WatchAdvance {
    Found,
    Exhausted,
    BudgetExceeded,
}

struct LazySimSolver<'a> {
    src: &'a QuotientGraph,
    dst: &'a QuotientGraph,
    allow_stutter: bool,
    dst_inits_by_label: FxHashMap<u32, Vec<u32>>,
    pair_to_id: FxHashMap<(u32, u32), u32>,
    pair_ab: Vec<(u32, u32)>,
    pair_rank: Vec<u32>,
    pair_refute_a_next: Vec<u32>,
    pair_edge_offset: Vec<u32>,
    edge_watches: Vec<EdgeWatch>,
    watcher_head: Vec<u32>,
    watcher_nodes: Vec<WatcherNode>,
    init_watch: Vec<u32>,
    init_cursor: Vec<u32>,
    init_hint: Vec<u32>,
    next_discover: usize,
    refute_queue: VecDeque<u32>,
}

impl<'a> LazySimSolver<'a> {
    fn new(src: &'a QuotientGraph, dst: &'a QuotientGraph, allow_stutter: bool) -> Self {
        let mut dst_inits_by_label: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        let mut dst_init_by_global: FxHashMap<u32, u32> = FxHashMap::default();
        for b0 in 0..dst.initial_count {
            dst_inits_by_label.entry(dst.labels[b0]).or_default().push(b0 as u32);
            if let Some(&gb) = dst.global_block.get(b0) {
                dst_init_by_global.entry(gb).or_insert(b0 as u32);
            }
        }
        let init_len = src.initial_count;
        let mut init_hint = vec![NONE; init_len];
        for (a0, slot) in init_hint.iter_mut().enumerate() {
            if let Some(&ga) = src.global_block.get(a0)
                && let Some(&b0) = dst_init_by_global.get(&ga)
                && locally_compatible(src, dst, a0, b0 as usize)
            {
                *slot = b0;
            }
        }
        Self {
            src,
            dst,
            allow_stutter,
            dst_inits_by_label,
            pair_to_id: FxHashMap::default(),
            pair_ab: Vec::new(),
            pair_rank: Vec::new(),
            pair_refute_a_next: Vec::new(),
            pair_edge_offset: Vec::new(),
            edge_watches: Vec::new(),
            watcher_head: Vec::new(),
            watcher_nodes: Vec::new(),
            init_watch: vec![NONE; init_len],
            init_cursor: vec![0; init_len],
            init_hint,
            next_discover: 0,
            refute_queue: VecDeque::new(),
        }
    }

    fn check_budget(&self) -> bool {
        if self.pair_ab.len() > MAX_SIM_PAIRS {
            return false;
        }
        let bytes = self
            .pair_ab
            .len()
            .checked_mul(SIM_BYTES_PER_PAIR)
            .and_then(|p| {
                self.edge_watches
                    .len()
                    .checked_mul(SIM_BYTES_PER_EDGE_WATCH)
                    .and_then(|e| p.checked_add(e))
            })
            .and_then(|pe| {
                self.watcher_nodes
                    .len()
                    .checked_mul(SIM_BYTES_PER_WATCHER)
                    .and_then(|w| pe.checked_add(w))
            });
        matches!(bytes, Some(b) if b <= MAX_SIM_WORKSPACE_BYTES)
    }

    fn ensure_pair(&mut self, a: u32, b: u32) -> Option<u32> {
        if let Some(&pid) = self.pair_to_id.get(&(a, b)) {
            return Some(pid);
        }
        if self.pair_ab.len() >= MAX_SIM_PAIRS || self.pair_ab.len() >= (NONE as usize) {
            return None;
        }
        let pid = self.pair_ab.len() as u32;
        self.pair_to_id.insert((a, b), pid);
        self.pair_ab.push((a, b));
        self.pair_rank.push(NONE);
        self.pair_refute_a_next.push(NONE);
        self.pair_edge_offset.push(NONE);
        self.watcher_head.push(NONE);
        if !self.check_budget() {
            return None;
        }
        Some(pid)
    }

    fn add_watcher(&mut self, target_pid: u32, owner: u32, edge_idx: u32) -> bool {
        if self.watcher_nodes.len() >= (NONE as usize) {
            return false;
        }
        let idx = self.watcher_nodes.len() as u32;
        let head = self.watcher_head[target_pid as usize];
        self.watcher_nodes.push(WatcherNode { owner, edge_idx, next: head });
        self.watcher_head[target_pid as usize] = idx;
        self.check_budget()
    }

    fn advance_init_watch(&mut self, a0: usize) -> WatchAdvance {
        let hint = self.init_hint[a0];
        let lbl = self.src.labels[a0];
        let bucket_len = self.dst_inits_by_label.get(&lbl).map_or(0, Vec::len);
        let has_hint = hint != NONE;
        let total_slots = bucket_len + usize::from(has_hint);

        while (self.init_cursor[a0] as usize) < total_slots {
            let slot = self.init_cursor[a0] as usize;
            self.init_cursor[a0] += 1;
            let b0 = if has_hint {
                if slot == 0 {
                    hint
                } else {
                    let cand = self.dst_inits_by_label[&lbl][slot - 1];
                    if cand == hint {
                        continue;
                    }
                    cand
                }
            } else {
                self.dst_inits_by_label[&lbl][slot]
            };
            if !locally_compatible(self.src, self.dst, a0, b0 as usize) {
                continue;
            }
            let Some(pid) = self.ensure_pair(a0 as u32, b0) else {
                return WatchAdvance::BudgetExceeded;
            };
            if self.pair_rank[pid as usize] != NONE {
                continue;
            }
            self.init_watch[a0] = pid;
            if !self.add_watcher(pid, a0 as u32, NONE) {
                return WatchAdvance::BudgetExceeded;
            }
            return WatchAdvance::Found;
        }
        WatchAdvance::Exhausted
    }

    fn advance_edge_watch(&mut self, pid: u32, e_idx: u32) -> WatchAdvance {
        let (a, b) = self.pair_ab[pid as usize];
        let a_next = self.src.successors(a as usize)[e_idx as usize];
        let b_succs = self.dst.successors(b as usize);
        let k = b_succs.len() as u32;
        let can_stutter =
            self.allow_stutter && self.src.labels[a_next as usize] == self.src.labels[a as usize];
        let total_cands = k + u32::from(can_stutter);
        let watch_slot = self.pair_edge_offset[pid as usize] as usize + e_idx as usize;

        while self.edge_watches[watch_slot].next_cand < total_cands {
            let c_idx = self.edge_watches[watch_slot].next_cand;
            self.edge_watches[watch_slot].next_cand = c_idx + 1;
            let b_next = if c_idx < k { b_succs[c_idx as usize] } else { b };
            if !locally_compatible(self.src, self.dst, a_next as usize, b_next as usize) {
                continue;
            }
            let Some(target_pid) = self.ensure_pair(a_next, b_next) else {
                return WatchAdvance::BudgetExceeded;
            };
            if self.pair_rank[target_pid as usize] != NONE {
                continue;
            }
            self.edge_watches[watch_slot].target_pair = target_pid;
            if !self.add_watcher(target_pid, pid, e_idx) {
                return WatchAdvance::BudgetExceeded;
            }
            return WatchAdvance::Found;
        }
        WatchAdvance::Exhausted
    }

    fn compute_refute_rank(&self, a: u32, a_next: u32, b: u32) -> Option<u32> {
        let mut max_child_rank: Option<u32> = None;
        for &b_next in self.dst.successors(b as usize) {
            if locally_compatible(self.src, self.dst, a_next as usize, b_next as usize) {
                let &child_pid = self.pair_to_id.get(&(a_next, b_next))?;
                let r = self.pair_rank[child_pid as usize];
                if r == NONE {
                    return None;
                }
                max_child_rank = Some(max_child_rank.map_or(r, |cur| cur.max(r)));
            }
        }
        if self.allow_stutter
            && self.src.labels[a_next as usize] == self.src.labels[a as usize]
            && locally_compatible(self.src, self.dst, a_next as usize, b as usize)
        {
            let &child_pid = self.pair_to_id.get(&(a_next, b))?;
            let r = self.pair_rank[child_pid as usize];
            if r == NONE {
                return None;
            }
            max_child_rank = Some(max_child_rank.map_or(r, |cur| cur.max(r)));
        }
        match max_child_rank {
            None => Some(0),
            Some(r) => r.checked_add(1).filter(|&next| next != NONE),
        }
    }

    fn refute_pair(&mut self, pid: u32, bad_a_next: u32) -> Result<(), String> {
        if self.pair_rank[pid as usize] != NONE {
            return Ok(());
        }
        let (a, b) = self.pair_ab[pid as usize];
        let Some(rank) = self.compute_refute_rank(a, bad_a_next, b) else {
            return Err("simulation negative rank overflow or missing child rank".to_owned());
        };
        self.pair_rank[pid as usize] = rank;
        self.pair_refute_a_next[pid as usize] = bad_a_next;
        self.refute_queue.push_back(pid);
        Ok(())
    }

    fn drain_refutations(&mut self) -> Result<Option<u32>, String> {
        while let Some(refuted_pid) = self.refute_queue.pop_front() {
            let mut cur = self.watcher_head[refuted_pid as usize];
            self.watcher_head[refuted_pid as usize] = NONE;
            while cur != NONE {
                let node = self.watcher_nodes[cur as usize];
                cur = node.next;
                if node.edge_idx == NONE {
                    let a0 = node.owner as usize;
                    if self.init_watch[a0] != refuted_pid {
                        continue;
                    }
                    match self.advance_init_watch(a0) {
                        WatchAdvance::Found => {}
                        WatchAdvance::Exhausted => return Ok(Some(a0 as u32)),
                        WatchAdvance::BudgetExceeded => {
                            return Err("simulation pair or memory budget exceeded".to_owned());
                        }
                    }
                } else {
                    let owner = node.owner;
                    if self.pair_rank[owner as usize] != NONE {
                        continue;
                    }
                    match self.advance_edge_watch(owner, node.edge_idx) {
                        WatchAdvance::Found => {}
                        WatchAdvance::Exhausted => {
                            let (a, _) = self.pair_ab[owner as usize];
                            let bad_a_next =
                                self.src.successors(a as usize)[node.edge_idx as usize];
                            self.refute_pair(owner, bad_a_next)?;
                        }
                        WatchAdvance::BudgetExceeded => {
                            return Err("simulation pair or memory budget exceeded".to_owned());
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    fn expand_pair(&mut self, pid: u32) -> Result<(), String> {
        if self.pair_rank[pid as usize] != NONE || self.pair_edge_offset[pid as usize] != NONE {
            return Ok(());
        }
        let (a, _) = self.pair_ab[pid as usize];
        let edge_count = self.src.successors(a as usize).len();
        let edge_offset = self.edge_watches.len() as u32;
        self.pair_edge_offset[pid as usize] = edge_offset;
        self.edge_watches.resize(
            self.edge_watches.len() + edge_count,
            EdgeWatch { target_pair: NONE, next_cand: 0 },
        );
        if !self.check_budget() {
            return Err("simulation pair or memory budget exceeded".to_owned());
        }
        for e_idx in 0..edge_count {
            match self.advance_edge_watch(pid, e_idx as u32) {
                WatchAdvance::Found => {}
                WatchAdvance::Exhausted => {
                    let bad_a_next = self.src.successors(a as usize)[e_idx];
                    self.refute_pair(pid, bad_a_next)?;
                    break;
                }
                WatchAdvance::BudgetExceeded => {
                    return Err("simulation pair or memory budget exceeded".to_owned());
                }
            }
        }
        Ok(())
    }

    fn extract_positive_cert(&self) -> PositiveSupportCert {
        let mut init_witness = Vec::with_capacity(self.src.initial_count);
        let mut visited: FxHashSet<u32> = FxHashSet::default();
        let mut stack: Vec<u32> = Vec::new();
        for &pid in &self.init_watch {
            let (_, b0) = self.pair_ab[pid as usize];
            init_witness.push(b0);
            if visited.insert(pid) {
                stack.push(pid);
            }
        }
        let mut pairs: Vec<(u32, u32)> = Vec::new();
        let mut step_offsets: Vec<u32> = Vec::new();
        let mut step_witnesses: Vec<u32> = Vec::new();
        step_offsets.push(0);

        while let Some(pid) = stack.pop() {
            let (a, b) = self.pair_ab[pid as usize];
            pairs.push((a, b));
            let offset = self.pair_edge_offset[pid as usize] as usize;
            let deg = self.src.successors(a as usize).len();
            for e_idx in 0..deg {
                let target_pid = self.edge_watches[offset + e_idx].target_pair;
                let (_, b_next) = self.pair_ab[target_pid as usize];
                step_witnesses.push(b_next);
                if visited.insert(target_pid) {
                    stack.push(target_pid);
                }
            }
            step_offsets.push(step_witnesses.len() as u32);
        }

        PositiveSupportCert { init_witness, pairs, step_offsets, step_witnesses }
    }

    fn extract_negative_cert(&self, failing_init: u32) -> NegativeRankCert {
        let mut visited: FxHashSet<u32> = FxHashSet::default();
        let mut stack: Vec<u32> = Vec::new();
        let a0 = failing_init as usize;
        for b0 in 0..self.dst.initial_count {
            if locally_compatible(self.src, self.dst, a0, b0)
                && let Some(&pid) = self.pair_to_id.get(&(failing_init, b0 as u32))
                && visited.insert(pid)
            {
                stack.push(pid);
            }
        }

        let mut entries: Vec<NegativeRankEntry> = Vec::new();
        while let Some(pid) = stack.pop() {
            let (a, b) = self.pair_ab[pid as usize];
            let rank = self.pair_rank[pid as usize];
            let bad_a_next = self.pair_refute_a_next[pid as usize];
            entries.push(NegativeRankEntry { a, b, rank, bad_a_next });

            for &b_next in self.dst.successors(b as usize) {
                if locally_compatible(self.src, self.dst, bad_a_next as usize, b_next as usize)
                    && let Some(&child_pid) = self.pair_to_id.get(&(bad_a_next, b_next))
                    && visited.insert(child_pid)
                {
                    stack.push(child_pid);
                }
            }
            if self.allow_stutter
                && self.src.labels[bad_a_next as usize] == self.src.labels[a as usize]
                && locally_compatible(self.src, self.dst, bad_a_next as usize, b as usize)
                && let Some(&child_pid) = self.pair_to_id.get(&(bad_a_next, b))
                && visited.insert(child_pid)
            {
                stack.push(child_pid);
            }
        }
        NegativeRankCert { failing_init, entries }
    }

    fn solve(mut self) -> SimOutcome {
        if self.src.initial_count == 0 {
            return SimOutcome::Simulated(PositiveSupportCert {
                init_witness: Vec::new(),
                pairs: Vec::new(),
                step_offsets: vec![0],
                step_witnesses: Vec::new(),
            });
        }
        if self.dst.initial_count == 0 {
            return SimOutcome::NotSimulated(NegativeRankCert {
                failing_init: 0,
                entries: Vec::new(),
            });
        }

        // Seed one watched initial pair per initial state of `src`.
        for a0 in 0..self.src.initial_count {
            match self.advance_init_watch(a0) {
                WatchAdvance::Found => {}
                WatchAdvance::Exhausted => {
                    return SimOutcome::NotSimulated(self.extract_negative_cert(a0 as u32));
                }
                WatchAdvance::BudgetExceeded => {
                    return SimOutcome::Undecided(
                        "simulation pair or memory budget exceeded".to_owned(),
                    );
                }
            }
        }

        // Demand-driven AND/OR expansion with eager refutation propagation.
        loop {
            match self.drain_refutations() {
                Ok(Some(failing_init)) => {
                    return SimOutcome::NotSimulated(self.extract_negative_cert(failing_init));
                }
                Ok(None) => {}
                Err(reason) => return SimOutcome::Undecided(reason),
            }
            if self.next_discover >= self.pair_ab.len() {
                break;
            }
            let pid = self.next_discover as u32;
            self.next_discover += 1;
            if let Err(reason) = self.expand_pair(pid) {
                return SimOutcome::Undecided(reason);
            }
        }

        SimOutcome::Simulated(self.extract_positive_cert())
    }
}

/// Runs the demand-driven lazy watched-support completed simulation solver on quotient graphs
/// and returns the raw positive or negative certificate.
pub fn solve_completed_simulation_quotient(
    src: &QuotientGraph,
    dst: &QuotientGraph,
    allow_stutter: bool,
) -> SimOutcome {
    LazySimSolver::new(src, dst, allow_stutter).solve()
}

/// Decides completed simulation `src ⊑ dst` over quotient graphs with independent verification
/// of BOTH positive support certificates and negative rank certificates.
///
/// Verification failure always returns `None` (`Undecided`), never an unverified verdict.
pub fn check_completed_simulation_quotient(
    src: &QuotientGraph,
    dst: &QuotientGraph,
    allow_stutter: bool,
) -> Option<bool> {
    verify_simulation_outcome(
        src,
        dst,
        allow_stutter,
        solve_completed_simulation_quotient(src, dst, allow_stutter),
    )
}

/// Independently verifies a raw solver outcome, returning `Some(true)` or `Some(false)` only
/// when the corresponding certificate passes verification, and `None` otherwise.
fn verify_simulation_outcome(
    src: &QuotientGraph,
    dst: &QuotientGraph,
    allow_stutter: bool,
    outcome: SimOutcome,
) -> Option<bool> {
    match outcome {
        SimOutcome::Simulated(cert) => {
            verify_positive_support_cert(src, dst, allow_stutter, &cert).then_some(true)
        }
        SimOutcome::NotSimulated(cert) => {
            verify_negative_rank_cert(src, dst, allow_stutter, &cert).then_some(false)
        }
        SimOutcome::Undecided(_) => None,
    }
}

/// Computes and independently verifies the shared strong-bisimulation quotient pair `(Q_A, Q_B)`
/// once via `O((n + m) log n)` Paige–Tarjan refinement.
pub fn compute_shared_quotients(
    a: &ExploredGraph,
    b: &ExploredGraph,
    a_labels: &[u32],
    b_labels: &[u32],
) -> Option<SharedQuotients> {
    let na = a.state_count();
    let nb = b.state_count();
    if a_labels.len() != na || b_labels.len() != nb {
        return None;
    }
    let total = na + nb;
    if total == 0 {
        return Some(SharedQuotients {
            qa: QuotientGraph::try_from_raw(a, a_labels)?,
            qb: QuotientGraph::try_from_raw(b, b_labels)?,
        });
    }
    let view = DisjointUnionView::new(a, b, Some(a_labels), Some(b_labels));
    let output = refine_and_verify_partition(&view).ok()?;
    let qa = QuotientGraph::from_verified_partition(
        a,
        a_labels,
        &output.block_of[..na],
        output.num_blocks,
    );
    let qb = QuotientGraph::from_verified_partition(
        b,
        b_labels,
        &output.block_of[na..],
        output.num_blocks,
    );
    Some(SharedQuotients { qa, qb })
}

/// Checks whether `src` is completed-simulated by `dst` (`src` refines `dst`), preserving
/// observable labels (`src_labels` / `dst_labels`) and deadlocks.
///
/// Computes and verifies the strong-bisimulation quotient first (falling back to the raw graphs
/// if the bisimulation state budget is exceeded), then runs the demand-driven lazy
/// watched-support solver and independently verifies either the positive support certificate
/// or the negative rank certificate.
///
/// Returns `Some(true)` if a verified simulation relation exists, `Some(false)` if a verified
/// negative rank certificate proves no simulation exists, or `None` if undecided or if any
/// internal certificate check fails.
pub fn check_completed_simulation(
    src: &ExploredGraph,
    dst: &ExploredGraph,
    src_labels: &[u32],
    dst_labels: &[u32],
    allow_stutter: bool,
) -> Option<bool> {
    if src_labels.len() != src.state_count() || dst_labels.len() != dst.state_count() {
        return None;
    }
    if src.initial_count == 0 {
        return Some(true);
    }
    if dst.initial_count == 0 {
        return Some(false);
    }

    match compute_shared_quotients(src, dst, src_labels, dst_labels) {
        Some(quots) => check_completed_simulation_quotient(&quots.qa, &quots.qb, allow_stutter),
        None => {
            let raw_src = QuotientGraph::try_from_raw(src, src_labels)?;
            let raw_dst = QuotientGraph::try_from_raw(dst, dst_labels)?;
            check_completed_simulation_quotient(&raw_src, &raw_dst, allow_stutter)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_test_graph(initial_count: usize, succs: Vec<Vec<u32>>) -> ExploredGraph {
        let n = succs.len();
        let deadlock_states: Vec<u32> = succs
            .iter()
            .enumerate()
            .filter_map(|(u, row)| row.is_empty().then_some(u as u32))
            .collect();
        ExploredGraph::from_topology(initial_count, vec![1; n], 1, deadlock_states, &succs)
    }

    #[test]
    fn three_way_split_preserves_block_ids_and_split_tree_parents() {
        // P_0 = {0, 1, 2} (live), P_1 = {3} (dead).
        // Step 1 picks B = {3}, S' = {0, 1, 2}:
        //   0 -> {0}    (D \ pre(B))               => c1 = 1
        //   1 -> {0, 3} (D ∩ pre(B) ∩ pre(S'))     => c2 = 1
        //   2 -> {3}    ((D ∩ pre(B)) \ pre(S'))   => c3 = 1
        let a = make_test_graph(1, vec![vec![0], vec![0, 3], vec![3], vec![]]);
        let b = make_test_graph(0, vec![]);
        let view = DisjointUnionView::new(&a, &b, None, None);
        let out = paige_tarjan_refine(&view);

        assert_eq!(out.num_blocks, 4);
        assert_eq!(out.block_of, vec![0, 2, 3, 1]);
        assert_eq!(out.split_tree.block_leaf, vec![3, 1, 4, 5]);

        let nodes = &out.split_tree.nodes;
        assert_eq!(nodes.len(), 6);
        assert_eq!((nodes[0].parent, nodes[0].pos_child, nodes[0].neg_child), (NONE, 2, 3));
        assert_eq!((nodes[1].parent, nodes[1].pos_child, nodes[1].neg_child), (NONE, NONE, NONE));
        assert_eq!((nodes[2].parent, nodes[2].pos_child, nodes[2].neg_child), (0, 4, 5));
        assert_eq!(nodes[3].parent, 0);
        assert_eq!(nodes[4].parent, 2);
        assert_eq!(nodes[5].parent, 2);
    }

    #[test]
    fn partition_verification_rejects_bad_successor_blocks_and_deadlock_mixing() {
        // Successor-block mismatch: 0 -> [2], 1 -> [2, 3], 2 and 3 dead. Grouping 0 and 1 in
        // block 0 (with 2 in block 1 and 3 in block 2) matches label and deadlock status but
        // gives state 0 successor blocks {1} and state 1 successor blocks {1, 2}.
        let a = make_test_graph(1, vec![vec![2], vec![2, 3], vec![], vec![]]);
        let empty = make_test_graph(0, vec![]);
        let view = DisjointUnionView::new(&a, &empty, None, None);
        assert!(!verify_partition_is_bisimulation(&view, &[0, 0, 1, 2], 3));

        // Deadlock mismatch: grouping live state 0 (0 -> 1) with dead state 1 in one block is
        // rejected. Note the explicit deadlock check is redundant with successor-block equality
        // (a state is dead iff it has no successor blocks), so this test also protects the
        // invariant if the successor-block check is ever relaxed.
        let b = make_test_graph(1, vec![vec![1], vec![]]);
        let view_b = DisjointUnionView::new(&b, &empty, None, None);
        assert!(!verify_partition_is_bisimulation(&view_b, &[0, 0], 1));
    }

    #[test]
    fn simulation_outcome_verification_rejects_corrupted_certificates() {
        let live = make_test_graph(1, vec![vec![1], vec![]]);
        let src = QuotientGraph::from_raw(&live, &[0, 0]);
        let dst = src.clone();

        let positive = solve_completed_simulation_quotient(&src, &dst, false);
        assert_eq!(verify_simulation_outcome(&src, &dst, false, positive.clone()), Some(true));
        let SimOutcome::Simulated(valid_pos) = positive else { panic!("expected Simulated") };
        let mut bad_pos = valid_pos.clone();
        bad_pos.init_witness.clear();
        assert_eq!(
            verify_simulation_outcome(&src, &dst, false, SimOutcome::Simulated(bad_pos)),
            None
        );
        let mut bad_pos2 = valid_pos;
        bad_pos2.step_witnesses.clear();
        assert_eq!(
            verify_simulation_outcome(&src, &dst, false, SimOutcome::Simulated(bad_pos2)),
            None
        );

        // Negative certificate path: chain 0->1->2 labels [0,1,2] is not simulated by the
        // 2-cycle 0->1->0 labels [0,1].
        let chain = make_test_graph(1, vec![vec![1], vec![2], vec![]]);
        let cycle = make_test_graph(1, vec![vec![1], vec![0]]);
        let nsrc = QuotientGraph::from_raw(&chain, &[0, 1, 2]);
        let ndst = QuotientGraph::from_raw(&cycle, &[0, 1]);
        let negative = solve_completed_simulation_quotient(&nsrc, &ndst, false);
        assert_eq!(verify_simulation_outcome(&nsrc, &ndst, false, negative.clone()), Some(false));
        let SimOutcome::NotSimulated(valid_neg) = negative else { panic!("expected NotSimulated") };
        let mut bad_neg = valid_neg;
        bad_neg.failing_init = 5;
        assert_eq!(
            verify_simulation_outcome(&nsrc, &ndst, false, SimOutcome::NotSimulated(bad_neg)),
            None
        );
    }
}
