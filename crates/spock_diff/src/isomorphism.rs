//! Exact rooted directed-graph isomorphism with independent bijection verification.
//!
//! Soundness contract: `IsoResult::Isomorphic` is ONLY returned after an explicit bijection
//! `phi: S_A -> S_B` has been constructed and independently verified to preserve initial states
//! and exact outgoing transitions.

use rustc_hash::FxHashMap;
use spock_engine::ExploredGraph;

/// Result of attempting to prove or disprove isomorphism between two complete transition systems.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IsoResult {
    /// Proven bijection preserving initial states and exact transitions.
    Isomorphic {
        /// True when the bijection also preserves exact state valuations field-for-field.
        exact_states: bool,
    },
    /// Mathematically proven non-isomorphic (different sizes, degree/color invariants, or
    /// exhausted individualization-refinement search).
    NotIsomorphic,
    /// Could not decide within the isomorphism search budget.
    Unknown(String),
}

const MAX_WL_STATES: usize = 100_000;
const MAX_SEARCH_NODES: usize = 10_000;

/// Independently verifies that `phi` is a bijection `S_A -> S_B` preserving initial states and
/// exact outgoing transitions (including self-loops).
pub fn verify_bijection(a: &ExploredGraph, b: &ExploredGraph, phi: &[u32]) -> bool {
    let n = a.state_count();
    if n != b.state_count() || phi.len() != n || a.initial_count != b.initial_count {
        return false;
    }
    let mut seen_b = vec![false; n];
    for (u, &v) in phi.iter().enumerate() {
        let v_usize = v as usize;
        if v_usize >= n || seen_b[v_usize] {
            return false;
        }
        seen_b[v_usize] = true;
        let a_init = u < a.initial_count;
        let b_init = v_usize < b.initial_count;
        if a_init != b_init {
            return false;
        }
    }
    let mut mapped_succs: Vec<u32> = Vec::new();
    for u in 0..n {
        let v = phi[u] as usize;
        let a_succs = a.successors(u);
        let b_succs = b.successors(v);
        if a_succs.len() != b_succs.len() {
            return false;
        }
        mapped_succs.clear();
        mapped_succs.extend(a_succs.iter().map(|&w| phi[w as usize]));
        mapped_succs.sort_unstable();
        if mapped_succs != b_succs {
            return false;
        }
    }
    true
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
/// states/fields/values using 1-WL color refinement + individualization-refinement backtracking.
pub fn check_isomorphism(
    a: &ExploredGraph,
    b: &ExploredGraph,
    exact_labels: Option<(&[u32], &[u32])>,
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

    if n > MAX_WL_STATES {
        return IsoResult::Unknown(format!(
            "state graph ({n} states) exceeds renaming-isomorphism limit ({MAX_WL_STATES})"
        ));
    }

    let ga = DiGraph::from_explored(a);
    let gb = DiGraph::from_explored(b);

    // Initial vertex coloring from isomorphism invariants:
    // (is_initial, bfs_depth, out_degree, in_degree, has_self_loop).
    let (colors_a, colors_b) = match initial_colors(&ga, &gb) {
        Some(pair) => pair,
        None => return IsoResult::NotIsomorphic,
    };

    let mut nodes_visited = 0usize;
    match search_iso(&ga, &gb, a, b, colors_a, colors_b, &mut nodes_visited) {
        SearchOutcome::Found(phi) => {
            debug_assert!(verify_bijection(a, b, &phi));
            IsoResult::Isomorphic { exact_states: false }
        }
        SearchOutcome::NotIso => IsoResult::NotIsomorphic,
        SearchOutcome::BudgetExceeded => IsoResult::Unknown(format!(
            "isomorphism backtracking exceeded {MAX_SEARCH_NODES} search nodes"
        )),
    }
}

struct DiGraph {
    n: usize,
    init_count: usize,
    depth: Vec<u32>,
    out_edges: Vec<Vec<u32>>,
    in_edges: Vec<Vec<u32>>,
    has_self_loop: Vec<bool>,
}

impl DiGraph {
    fn from_explored(g: &ExploredGraph) -> Self {
        let n = g.state_count();
        let mut in_edges = vec![Vec::new(); n];
        let mut out_edges = Vec::with_capacity(n);
        let mut has_self_loop = vec![false; n];
        for (u, self_loop) in has_self_loop.iter_mut().enumerate() {
            let succs = g.successors(u);
            for &v in succs {
                if v as usize == u {
                    *self_loop = true;
                }
                in_edges[v as usize].push(u as u32);
            }
            out_edges.push(succs.to_vec());
        }
        Self {
            n,
            init_count: g.initial_count,
            depth: (0..n).map(|u| g.depth_of(u)).collect(),
            out_edges,
            in_edges,
            has_self_loop,
        }
    }
}

fn initial_colors(ga: &DiGraph, gb: &DiGraph) -> Option<(Vec<u32>, Vec<u32>)> {
    let n = ga.n;
    let mut sig_map: FxHashMap<(bool, u32, usize, usize, bool), u32> = FxHashMap::default();
    let mut ca = vec![0u32; n];
    let mut cb = vec![0u32; n];
    let mut counts_a: Vec<usize> = Vec::new();
    let mut counts_b: Vec<usize> = Vec::new();

    for u in 0..n {
        let sig = (
            u < ga.init_count,
            ga.depth[u],
            ga.out_edges[u].len(),
            ga.in_edges[u].len(),
            ga.has_self_loop[u],
        );
        let c = *sig_map.entry(sig).or_insert_with(|| {
            let id = counts_a.len() as u32;
            counts_a.push(0);
            counts_b.push(0);
            id
        });
        ca[u] = c;
        counts_a[c as usize] += 1;
    }

    for v in 0..n {
        let sig = (
            v < gb.init_count,
            gb.depth[v],
            gb.out_edges[v].len(),
            gb.in_edges[v].len(),
            gb.has_self_loop[v],
        );
        let &c = sig_map.get(&sig)?;
        cb[v] = c;
        counts_b[c as usize] += 1;
    }

    if counts_a != counts_b {
        return None;
    }
    Some((ca, cb))
}

/// 1-WL color refinement until stabilization. Returns `None` if color class sizes diverge.
fn refine_wl(
    ga: &DiGraph,
    gb: &DiGraph,
    mut ca: Vec<u32>,
    mut cb: Vec<u32>,
) -> Option<(Vec<u32>, Vec<u32>, usize)> {
    let n = ga.n;
    let mut num_colors = ca.iter().copied().max().map_or(0, |m| m as usize + 1);
    let mut out_sig: Vec<u32> = Vec::new();
    let mut in_sig: Vec<u32> = Vec::new();

    loop {
        let mut sig_map: FxHashMap<(u32, Vec<u32>, Vec<u32>), u32> = FxHashMap::default();
        let mut next_a = vec![0u32; n];
        let mut next_b = vec![0u32; n];
        let mut counts_a: Vec<usize> = Vec::new();
        let mut counts_b: Vec<usize> = Vec::new();

        for u in 0..n {
            out_sig.clear();
            out_sig.extend(ga.out_edges[u].iter().map(|&w| ca[w as usize]));
            out_sig.sort_unstable();

            in_sig.clear();
            in_sig.extend(ga.in_edges[u].iter().map(|&w| ca[w as usize]));
            in_sig.sort_unstable();

            let key = (ca[u], out_sig.clone(), in_sig.clone());
            let c = *sig_map.entry(key).or_insert_with(|| {
                let id = counts_a.len() as u32;
                counts_a.push(0);
                counts_b.push(0);
                id
            });
            next_a[u] = c;
            counts_a[c as usize] += 1;
        }

        for v in 0..n {
            out_sig.clear();
            out_sig.extend(gb.out_edges[v].iter().map(|&w| cb[w as usize]));
            out_sig.sort_unstable();

            in_sig.clear();
            in_sig.extend(gb.in_edges[v].iter().map(|&w| cb[w as usize]));
            in_sig.sort_unstable();

            let key = (cb[v], out_sig.clone(), in_sig.clone());
            let &c = sig_map.get(&key)?;
            next_b[v] = c;
            counts_b[c as usize] += 1;
        }

        if counts_a != counts_b {
            return None;
        }

        let new_num_colors = counts_a.len();
        ca = next_a;
        cb = next_b;
        if new_num_colors == num_colors || new_num_colors == n {
            return Some((ca, cb, new_num_colors));
        }
        num_colors = new_num_colors;
    }
}

enum SearchOutcome {
    Found(Vec<u32>),
    NotIso,
    BudgetExceeded,
}

fn search_iso(
    ga: &DiGraph,
    gb: &DiGraph,
    raw_a: &ExploredGraph,
    raw_b: &ExploredGraph,
    ca: Vec<u32>,
    cb: Vec<u32>,
    nodes_visited: &mut usize,
) -> SearchOutcome {
    *nodes_visited += 1;
    if *nodes_visited > MAX_SEARCH_NODES {
        return SearchOutcome::BudgetExceeded;
    }

    let Some((ca, cb, num_colors)) = refine_wl(ga, gb, ca, cb) else {
        return SearchOutcome::NotIso;
    };

    let n = ga.n;
    if num_colors == n {
        // Discrete partition: construct unique candidate bijection and independently verify.
        let mut b_by_color = vec![0u32; n];
        for (v, &c) in cb.iter().enumerate() {
            b_by_color[c as usize] = v as u32;
        }
        let phi: Vec<u32> = ca.iter().map(|&c| b_by_color[c as usize]).collect();
        if verify_bijection(raw_a, raw_b, &phi) {
            return SearchOutcome::Found(phi);
        } else {
            return SearchOutcome::NotIso;
        }
    }

    // Pick a smallest non-singleton color class for individualization.
    let mut class_a: Vec<Vec<u32>> = vec![Vec::new(); num_colors];
    let mut class_b: Vec<Vec<u32>> = vec![Vec::new(); num_colors];
    for (u, &c) in ca.iter().enumerate() {
        class_a[c as usize].push(u as u32);
    }
    for (v, &c) in cb.iter().enumerate() {
        class_b[c as usize].push(v as u32);
    }

    let target_color = (0..num_colors)
        .filter(|&c| class_a[c].len() > 1)
        .min_by_key(|&c| class_a[c].len())
        .expect("non-discrete partition must have a class of size > 1");

    let u = class_a[target_color][0] as usize;
    let fresh_color = num_colors as u32;

    let mut hit_budget = false;
    for &v in &class_b[target_color] {
        let mut next_ca = ca.clone();
        let mut next_cb = cb.clone();
        next_ca[u] = fresh_color;
        next_cb[v as usize] = fresh_color;

        match search_iso(ga, gb, raw_a, raw_b, next_ca, next_cb, nodes_visited) {
            SearchOutcome::Found(phi) => return SearchOutcome::Found(phi),
            SearchOutcome::NotIso => {}
            SearchOutcome::BudgetExceeded => {
                hit_budget = true;
                break;
            }
        }
    }

    if hit_budget { SearchOutcome::BudgetExceeded } else { SearchOutcome::NotIso }
}
