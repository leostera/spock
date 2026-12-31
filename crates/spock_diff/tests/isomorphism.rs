use std::collections::{BTreeMap, VecDeque};

use spock_diff::{
    DiffOptions, SideInfo, Verdict, diff_programs, diff_programs_with_iso_budget,
    isomorphism::{
        IsoBudget, IsoResult, LabeledDigraph, LabeledIsoResult, check_isomorphism,
        check_labeled_isomorphism, check_labeled_isomorphism_with_budget, verify_bijection,
        verify_labeled_bijection,
    },
};
use spock_engine::ExploredGraph;
use spock_ir::Program;

/// Deterministic xorshift64 PRNG for reproducible permutation and PBT tests.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(if seed == 0 { 0x9e37_79b9_7f4a_7c15 } else { seed })
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn gen_range(&mut self, upper: usize) -> usize {
        if upper <= 1 {
            return 0;
        }
        (self.next_u64() as usize) % upper
    }

    fn random_perm(&mut self, n: usize) -> Vec<u32> {
        let mut p: Vec<u32> = (0..n as u32).collect();
        for i in (1..n).rev() {
            let j = self.gen_range(i + 1);
            p.swap(i, j);
        }
        p
    }
}

/// Applies vertex permutation `perm` (`old_u -> new_v = perm[old_u]`) to a `LabeledDigraph`.
fn permute_labeled(g: &LabeledDigraph, perm: &[u32]) -> LabeledDigraph {
    let n = g.vertex_count();
    let mut labels = vec![0u32; n];
    let mut is_init = vec![false; n];
    let mut adj = vec![Vec::new(); n];
    for (u, &nu) in perm.iter().enumerate() {
        let nuu = nu as usize;
        labels[nuu] = g.label(u);
        is_init[nuu] = g.is_init(u);
        adj[nuu] = g.successors(u).iter().map(|&w| perm[w as usize]).collect();
    }
    LabeledDigraph::from_adj(labels, is_init, &adj)
}

/// Builds a valid synthetic `ExploredGraph` (with exact BFS depths and deadlock counts)
/// from initial vertex count (`0..initial_count`) and adjacency lists.
fn build_explored(n: usize, initial_count: usize, adj: &[Vec<u32>]) -> ExploredGraph {
    let mut succs = Vec::with_capacity(n);
    let mut deadlocks = 0u64;
    let mut deadlock_states = Vec::new();
    for (u, row) in adj.iter().enumerate() {
        let mut sorted = row.clone();
        sorted.sort_unstable();
        sorted.dedup();
        if sorted.is_empty() {
            deadlocks += 1;
            deadlock_states.push(u as u32);
        }
        succs.push(sorted);
    }

    let mut state_depth = vec![0u32; n];
    let mut queue = VecDeque::new();
    for (u, d) in state_depth.iter_mut().enumerate().take(initial_count) {
        *d = 1;
        queue.push_back(u);
    }
    let mut max_depth = if initial_count > 0 { 1 } else { 0 };
    while let Some(u) = queue.pop_front() {
        let next_d = state_depth[u] + 1;
        for &v in &succs[u] {
            let vu = v as usize;
            if state_depth[vu] == 0 {
                state_depth[vu] = next_d;
                if next_d > max_depth {
                    max_depth = next_d;
                }
                queue.push_back(vu);
            }
        }
    }

    ExploredGraph {
        states: vec![Vec::new(); n],
        initial_count,
        state_depth,
        parent: vec![None; n],
        succs,
        depth: max_depth,
        complete_depth: max_depth,
        generated: adj.iter().map(|r| r.len() as u64).sum(),
        deadlocks,
        deadlock_states,
        truncated: false,
        truncation_reason: None,
        stopped_reason: None,
        assumptions_failed: Vec::new(),
        invariant_violations: BTreeMap::new(),
        type_violations: BTreeMap::new(),
        step_property_violations: BTreeMap::new(),
    }
}

/// Permutes an `ExploredGraph` keeping `0..initial_count` within `0..initial_count`.
fn permute_explored(g: &ExploredGraph, rng: &mut Rng) -> (ExploredGraph, Vec<u32>) {
    let n = g.state_count();
    let ic = g.initial_count;
    let mut perm: Vec<u32> = (0..n as u32).collect();
    for i in (1..ic).rev() {
        let j = rng.gen_range(i + 1);
        perm.swap(i, j);
    }
    for i in (ic + 1..n).rev() {
        let j = ic + rng.gen_range(i - ic + 1);
        perm.swap(i, j);
    }
    let mut adj = vec![Vec::new(); n];
    for (u, &nu) in perm.iter().enumerate() {
        adj[nu as usize] = g.successors(u).iter().map(|&w| perm[w as usize]).collect();
    }
    (build_explored(n, ic, &adj), perm)
}

fn assert_labeled_iso(a: &LabeledDigraph, b: &LabeledDigraph, ctx: &str) {
    match check_labeled_isomorphism(a, b) {
        LabeledIsoResult::Isomorphic(phi) => {
            assert!(verify_labeled_bijection(a, b, &phi), "{ctx}: returned invalid bijection");
        }
        other => panic!("{ctx}: expected Isomorphic, got {other:?}"),
    }
}

fn assert_labeled_not_iso(a: &LabeledDigraph, b: &LabeledDigraph, ctx: &str) {
    assert_eq!(
        check_labeled_isomorphism(a, b),
        LabeledIsoResult::NotIsomorphic,
        "{ctx}: expected NotIsomorphic"
    );
}

fn make_cycle_collection(lengths: &[usize]) -> LabeledDigraph {
    let n: usize = lengths.iter().sum();
    let mut adj = vec![Vec::new(); n];
    let mut offset = 0usize;
    for &len in lengths {
        for i in 0..len {
            let next = (i + 1) % len;
            adj[offset + i].push((offset + next) as u32);
        }
        offset += len;
    }
    LabeledDigraph::from_adj(vec![0; n], vec![false; n], &adj)
}

fn make_star(leaves: usize, bidirectional: bool) -> LabeledDigraph {
    let n = leaves + 1;
    let mut adj = vec![Vec::new(); n];
    for leaf in 1..n {
        adj[0].push(leaf as u32);
        if bidirectional {
            adj[leaf].push(0);
        }
    }
    let mut is_init = vec![false; n];
    is_init[0] = true;
    LabeledDigraph::from_adj(vec![0; n], is_init, &adj)
}

fn make_hypercube(dim: usize) -> LabeledDigraph {
    let n = 1usize << dim;
    let mut adj = vec![Vec::new(); n];
    for (u, row) in adj.iter_mut().enumerate() {
        for bit in 0..dim {
            row.push((u ^ (1 << bit)) as u32);
        }
    }
    LabeledDigraph::from_adj(vec![0; n], vec![false; n], &adj)
}

fn make_complete_bipartite(k: usize) -> LabeledDigraph {
    let n = 2 * k;
    let mut adj = vec![Vec::new(); n];
    for row in adj.iter_mut().take(k) {
        for v in k..n {
            row.push(v as u32);
        }
    }
    for row in adj.iter_mut().skip(k) {
        for u in 0..k {
            row.push(u as u32);
        }
    }
    LabeledDigraph::from_adj(vec![0; n], vec![false; n], &adj)
}

fn make_rook_4x4() -> LabeledDigraph {
    let n = 16;
    let mut adj = vec![Vec::new(); n];
    for r in 0..4usize {
        for c in 0..4usize {
            let u = r * 4 + c;
            for k in 0..4usize {
                if k != c {
                    adj[u].push((r * 4 + k) as u32);
                }
                if k != r {
                    adj[u].push((k * 4 + c) as u32);
                }
            }
        }
    }
    LabeledDigraph::from_adj(vec![0; n], vec![false; n], &adj)
}

fn make_shrikhande() -> LabeledDigraph {
    let n = 16;
    let diffs: [(usize, usize); 6] = [(0, 1), (0, 3), (1, 0), (3, 0), (1, 1), (3, 3)];
    let mut adj = vec![Vec::new(); n];
    for r in 0..4usize {
        for c in 0..4usize {
            let u = r * 4 + c;
            for &(dr, dc) in &diffs {
                let nr = (r + dr) % 4;
                let nc = (c + dc) % 4;
                adj[u].push((nr * 4 + nc) as u32);
            }
        }
    }
    LabeledDigraph::from_adj(vec![0; n], vec![false; n], &adj)
}

#[test]
fn symmetric_559_cycle_collection_iso_and_mutation() {
    let mut rng = Rng::new(117_559);

    // 43 identical 13-cycles = 559 states, randomly permuted.
    let equal_cycles = make_cycle_collection(&[13; 43]);
    assert_eq!(equal_cycles.vertex_count(), 559);
    let perm = rng.random_perm(559);
    let permuted = permute_labeled(&equal_cycles, &perm);
    assert_labeled_iso(&equal_cycles, &permuted, "43xC13 cycle collection");

    // Mixed-length cycle collection summing to 559 states.
    let mixed_lengths = [
        3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
        27, 28, 29, 30, 31, 32, 34,
    ];
    assert_eq!(mixed_lengths.iter().sum::<usize>(), 559);
    let mixed = make_cycle_collection(&mixed_lengths);
    let mixed_perm = permute_labeled(&mixed, &rng.random_perm(559));
    assert_labeled_iso(&mixed, &mixed_perm, "mixed 559 cycle collection");

    // Mutate two 13-cycles into 12 + 14 -> still 559 states and 559 edges, 1-regular,
    // immediately proved NotIsomorphic by Tarjan SCC sizes!
    let mut mutated_lengths = vec![13; 43];
    mutated_lengths[0] = 12;
    mutated_lengths[1] = 14;
    let mutated = make_cycle_collection(&mutated_lengths);
    assert_labeled_not_iso(&equal_cycles, &mutated, "559 cycle length mutation");

    // Also test through `ExploredGraph` (`check_isomorphism`) with a single root pointing to all 43 cycles.
    let mut adj = vec![Vec::new(); 559];
    let mut off = 1usize;
    for _ in 0..42 {
        adj[0].push(off as u32);
        for i in 0..13 {
            adj[off + i].push((off + (i + 1) % 13) as u32);
        }
        off += 13;
    }
    adj[0].push(off as u32);
    for i in 0..12 {
        adj[off + i].push((off + (i + 1) % 12) as u32);
    }
    let eg = build_explored(559, 1, &adj);
    let (eg_perm, _) = permute_explored(&eg, &mut rng);
    assert_eq!(
        check_isomorphism(&eg, &eg_perm, None),
        IsoResult::Isomorphic { exact_states: false }
    );
}

#[test]
fn symmetric_stars_up_to_100k_leaves() {
    let mut rng = Rng::new(117_100_000);

    for &(leaves, bidir) in &[(10_001, false), (10_001, true), (100_000, false)] {
        let star = make_star(leaves, bidir);
        let perm = rng.random_perm(star.vertex_count());
        let star_perm = permute_labeled(&star, &perm);
        assert_labeled_iso(&star, &star_perm, &format!("{leaves}-leaf star bidir={bidir}"));
    }

    // Perturbed 10,001-leaf star (one extra edge between two leaves) -> NotIsomorphic.
    let star_a = make_star(10_001, false);
    let mut adj_b: Vec<Vec<u32>> =
        (0..star_a.vertex_count()).map(|u| star_a.successors(u).to_vec()).collect();
    adj_b[1].push(2);
    let mut init_b = vec![false; star_a.vertex_count()];
    init_b[0] = true;
    let star_b = LabeledDigraph::from_adj(vec![0; star_a.vertex_count()], init_b, &adj_b);
    assert_labeled_not_iso(&star_a, &star_b, "perturbed 10k star");

    // `ExploredGraph` 10,001-leaf star through `check_isomorphism`.
    let n = 10_002;
    let mut adj = vec![Vec::new(); n];
    for leaf in 1..n {
        adj[0].push(leaf as u32);
    }
    let eg = build_explored(n, 1, &adj);
    let (eg_perm, _) = permute_explored(&eg, &mut rng);
    assert_eq!(
        check_isomorphism(&eg, &eg_perm, None),
        IsoResult::Isomorphic { exact_states: false }
    );
}

#[test]
fn symmetric_cycles_up_to_100k_without_stack_overflow() {
    let mut rng = Rng::new(117_000_100);

    for &n in &[100usize, 10_000, 100_000] {
        let cyc = make_cycle_collection(&[n]);
        let perm = rng.random_perm(n);
        let cyc_perm = permute_labeled(&cyc, &perm);
        assert_labeled_iso(&cyc, &cyc_perm, &format!("directed C_{n}"));
    }

    // 100,000-node cycle vs two 50,000-node cycles (same degree sequence, different SCC size).
    let c100k = make_cycle_collection(&[100_000]);
    let two_c50k = make_cycle_collection(&[50_000, 50_000]);
    assert_labeled_not_iso(&c100k, &two_c50k, "C_100000 vs 2xC_50000");

    // 100,000-node directed chain (stresses iterative Tarjan SCC & BFS without stack overflow).
    let n = 100_000;
    let mut adj = vec![Vec::new(); n];
    for (u, row) in adj.iter_mut().enumerate().take(n - 1) {
        row.push((u + 1) as u32);
    }
    let mut init = vec![false; n];
    init[0] = true;
    let chain = LabeledDigraph::from_adj(vec![0; n], init, &adj);
    let chain_perm = permute_labeled(&chain, &rng.random_perm(n));
    assert_labeled_iso(&chain, &chain_perm, "100k directed chain");
}

#[test]
fn symmetric_hypercubes_and_complete_bipartite() {
    let mut rng = Rng::new(117_008);

    for &dim in &[4usize, 5, 6, 8] {
        let q = make_hypercube(dim);
        let q_perm = permute_labeled(&q, &rng.random_perm(q.vertex_count()));
        assert_labeled_iso(&q, &q_perm, &format!("hypercube Q_{dim}"));
    }

    // Perturbed Q_6 (delete one undirected edge) -> NotIsomorphic.
    let q6 = make_hypercube(6);
    let mut adj_pert: Vec<Vec<u32>> =
        (0..q6.vertex_count()).map(|u| q6.successors(u).to_vec()).collect();
    adj_pert[0].retain(|&v| v != 1);
    adj_pert[1].retain(|&v| v != 0);
    let q6_pert = LabeledDigraph::from_adj(vec![0; 64], vec![false; 64], &adj_pert);
    assert_labeled_not_iso(&q6, &q6_pert, "Q_6 vs perturbed Q_6");

    // K_{50,50} (100 vertices, 5,000 directed edges) collapses via twin reduction in O(V + E).
    let k50 = make_complete_bipartite(50);
    let k50_perm = permute_labeled(&k50, &rng.random_perm(100));
    assert_labeled_iso(&k50, &k50_perm, "K_{50,50}");

    let mut adj_k50_pert: Vec<Vec<u32>> =
        (0..k50.vertex_count()).map(|u| k50.successors(u).to_vec()).collect();
    adj_k50_pert[0].retain(|&v| v != 50);
    let k50_pert = LabeledDigraph::from_adj(vec![0; 100], vec![false; 100], &adj_k50_pert);
    assert_labeled_not_iso(&k50, &k50_pert, "K_{50,50} vs 1-edge removed");
}

#[test]
fn strongly_regular_shrikhande_vs_rook_4x4_and_orbit_pruning() {
    let mut rng = Rng::new(16_622);
    let rook = make_rook_4x4();
    let shrikhande = make_shrikhande();

    // Both are 16-vertex, 6-regular strongly regular (16, 6, 2, 2).
    assert_eq!(rook.vertex_count(), 16);
    assert_eq!(shrikhande.vertex_count(), 16);
    assert_eq!(rook.edge_count(), 96);
    assert_eq!(shrikhande.edge_count(), 96);

    // Self-isomorphisms under permutation.
    let rook_p = permute_labeled(&rook, &rng.random_perm(16));
    let shri_p = permute_labeled(&shrikhande, &rng.random_perm(16));
    assert_labeled_iso(&rook, &rook_p, "Rook 4x4 self-iso");
    assert_labeled_iso(&shrikhande, &shri_p, "Shrikhande self-iso");

    // Non-isomorphic in both directions.
    assert_labeled_not_iso(&shrikhande, &rook, "Shrikhande vs Rook 4x4");
    assert_labeled_not_iso(&rook, &shrikhande, "Rook 4x4 vs Shrikhande");
    assert_labeled_not_iso(&shri_p, &rook_p, "permuted Shrikhande vs permuted Rook 4x4");

    // Orbit pruning must prove Shrikhande != Rook 4x4 in far fewer than the 96 unpruned nodes.
    let tight = IsoBudget { max_states: 16, max_search_nodes: 24, max_work_units: 1_000_000 };
    assert_eq!(
        check_labeled_isomorphism_with_budget(&shrikhande, &rook, tight),
        LabeledIsoResult::NotIsomorphic,
        "orbit pruning should decide Shrikhande vs Rook 4x4 within 24 search nodes"
    );
    assert_eq!(
        check_labeled_isomorphism_with_budget(&rook, &shrikhande, tight),
        LabeledIsoResult::NotIsomorphic,
        "orbit pruning should decide Rook 4x4 vs Shrikhande within 24 search nodes"
    );

    // Also verify budget exhaustion cleanly returns Unknown when node cap is 1.
    let tiny = IsoBudget { max_states: 16, max_search_nodes: 1, max_work_units: 1_000_000 };
    assert!(
        matches!(
            check_labeled_isomorphism_with_budget(&shrikhande, &rook, tiny),
            LabeledIsoResult::Unknown(_)
        ),
        "1-node budget on strongly regular pair must cleanly return Unknown"
    );

    // Also verify orbit pruning + WCC decomposition on 10xC_11 + Shrikhande vs 10xC_11 + Rook 4x4.
    let mut adj_comp_s = Vec::new();
    let mut adj_comp_r = Vec::new();
    for c in 0..10usize {
        let base = c * 11;
        for i in 0..11usize {
            let nxt = (base + (i + 1) % 11) as u32;
            adj_comp_s.push(vec![nxt]);
            adj_comp_r.push(vec![nxt]);
        }
    }
    let srg_base = 110u32;
    for u in 0..16usize {
        adj_comp_s.push(shrikhande.successors(u).iter().map(|&v| v + srg_base).collect());
        adj_comp_r.push(rook.successors(u).iter().map(|&v| v + srg_base).collect());
    }
    let total_n = 126;
    let comp_s = LabeledDigraph::from_adj(vec![0; total_n], vec![false; total_n], &adj_comp_s);
    let comp_r = LabeledDigraph::from_adj(vec![0; total_n], vec![false; total_n], &adj_comp_r);
    let comp_r_p = permute_labeled(&comp_r, &rng.random_perm(total_n));
    assert_labeled_not_iso(&comp_s, &comp_r_p, "10xC11+Shrikhande vs 10xC11+Rook");

    // Through `ExploredGraph` (`check_isomorphism`) with all states initial.
    let adj_r: Vec<Vec<u32>> = (0..16).map(|u| rook.successors(u).to_vec()).collect();
    let adj_s: Vec<Vec<u32>> = (0..16).map(|u| shrikhande.successors(u).to_vec()).collect();
    let eg_r = build_explored(16, 16, &adj_r);
    let eg_s = build_explored(16, 16, &adj_s);
    assert_eq!(check_isomorphism(&eg_s, &eg_r, None), IsoResult::NotIsomorphic);
}

/// Brute-force n! permutation oracle for small labeled directed graphs (n <= 7).
fn brute_force_iso(a: &LabeledDigraph, b: &LabeledDigraph) -> bool {
    let n = a.vertex_count();
    if n != b.vertex_count() || a.edge_count() != b.edge_count() {
        return false;
    }
    let mut perm: Vec<u32> = (0..n as u32).collect();
    loop {
        if verify_labeled_bijection(a, b, &perm) {
            return true;
        }
        if !next_permutation(&mut perm) {
            return false;
        }
    }
}

fn next_permutation(slice: &mut [u32]) -> bool {
    if slice.len() < 2 {
        return false;
    }
    let mut i = slice.len() - 2;
    while slice[i] >= slice[i + 1] {
        if i == 0 {
            return false;
        }
        i -= 1;
    }
    let mut j = slice.len() - 1;
    while slice[j] <= slice[i] {
        j -= 1;
    }
    slice.swap(i, j);
    slice[i + 1..].reverse();
    true
}

fn digraph_from_bitmask(
    n: usize,
    edge_mask: u32,
    label_mask: u32,
    init_mask: u32,
) -> LabeledDigraph {
    let mut labels = Vec::with_capacity(n);
    let mut is_init = Vec::with_capacity(n);
    let mut adj = vec![Vec::new(); n];
    for (u, row) in adj.iter_mut().enumerate().take(n) {
        labels.push((label_mask >> u) & 1);
        is_init.push(((init_mask >> u) & 1) != 0);
        for v in 0..n {
            let bit = u * n + v;
            if ((edge_mask >> bit) & 1) != 0 {
                row.push(v as u32);
            }
        }
    }
    LabeledDigraph::from_adj(labels, is_init, &adj)
}

fn canonical_mask(n: usize, edge_mask: u32, label_mask: u32, init_mask: u32) -> (u32, u32, u32) {
    let mut perm: Vec<u32> = (0..n as u32).collect();
    let mut best = (u32::MAX, u32::MAX, u32::MAX);
    loop {
        let mut pe = 0u32;
        let mut pl = 0u32;
        let mut pi = 0u32;
        for (u, &pu_u32) in perm.iter().enumerate().take(n) {
            let pu = pu_u32 as usize;
            if ((label_mask >> u) & 1) != 0 {
                pl |= 1 << pu;
            }
            if ((init_mask >> u) & 1) != 0 {
                pi |= 1 << pu;
            }
            for (v, &pv_u32) in perm.iter().enumerate().take(n) {
                if ((edge_mask >> (u * n + v)) & 1) != 0 {
                    let pv = pv_u32 as usize;
                    pe |= 1 << (pu * n + pv);
                }
            }
        }
        let cand = (pe, pl, pi);
        if cand < best {
            best = cand;
        }
        if !next_permutation(&mut perm) {
            break;
        }
    }
    best
}

#[test]
fn exhaustive_all_3_node_labeled_digraphs_vs_brute_force_oracle() {
    // Enumerate ALL 512 3-node edge graphs x ALL 8 binary label masks = 4,096 labeled digraphs!
    let mut classes: BTreeMap<(u32, u32, u32), Vec<(u32, u32)>> = BTreeMap::new();
    for edge_mask in 0..512u32 {
        for label_mask in 0..8u32 {
            let canon = canonical_mask(3, edge_mask, label_mask, 0);
            classes.entry(canon).or_default().push((edge_mask, label_mask));
        }
    }

    // 1. Every one of the 4,096 labeled 3-node digraphs must be proved Isomorphic to its canonical rep.
    let mut reps: Vec<(u32, u32, LabeledDigraph)> = Vec::with_capacity(classes.len());
    for members in classes.values() {
        let (rep_e, rep_l) = members[0];
        let rep_g = digraph_from_bitmask(3, rep_e, rep_l, 0);
        for &(em, lm) in members {
            let g = digraph_from_bitmask(3, em, lm, 0);
            assert_labeled_iso(&rep_g, &g, &format!("3-node positive em={em} lm={lm}"));
        }
        reps.push((rep_e, rep_l, rep_g));
    }

    // 2. Bucket distinct canonical reps by (edge_count, label_ones) and verify EVERY pair
    //    within each bucket matches the brute-force 3! oracle (0 false positives, 0 Unknown).
    let mut buckets: BTreeMap<(u32, u32), Vec<usize>> = BTreeMap::new();
    for (idx, &(em, lm, _)) in reps.iter().enumerate() {
        buckets.entry((em.count_ones(), lm.count_ones())).or_default().push(idx);
    }
    let mut neg_pairs_checked = 0usize;
    for indices in buckets.values() {
        for i in 0..indices.len() {
            for j in (i + 1)..indices.len() {
                let ga = &reps[indices[i]].2;
                let gb = &reps[indices[j]].2;
                assert!(!brute_force_iso(ga, gb), "canonical reps must be non-isomorphic");
                assert_labeled_not_iso(ga, gb, "3-node distinct canonical reps");
                neg_pairs_checked += 1;
            }
        }
    }
    assert!(neg_pairs_checked > 5_000, "expected thousands of 3-node negative pairs");

    // 3. Also test ALL 512 3-node digraphs with non-trivial init masks against brute-force oracle.
    let mut init_classes: BTreeMap<(u32, u32, u32), (u32, u32)> = BTreeMap::new();
    for edge_mask in 0..512u32 {
        for init_mask in [0u32, 1, 3, 5, 7] {
            let canon = canonical_mask(3, edge_mask, 0, init_mask);
            let g = digraph_from_bitmask(3, edge_mask, 0, init_mask);
            if let Some(&(re, ri)) = init_classes.get(&canon) {
                let rep = digraph_from_bitmask(3, re, 0, ri);
                assert_labeled_iso(&rep, &g, "3-node init positive");
            } else {
                init_classes.insert(canon, (edge_mask, init_mask));
            }
        }
    }
}

#[test]
fn exhaustive_all_4_node_digraph_classes_vs_brute_force_oracle() {
    // Enumerate ALL 2^16 = 65,536 4-node directed graphs (including self-loops), grouping
    // into all 3,044 exact isomorphism classes via 4! canonicalization.
    let mut classes: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for edge_mask in 0..65_536u32 {
        let (canon_e, _, _) = canonical_mask(4, edge_mask, 0, 0);
        classes.entry(canon_e).or_default().push(edge_mask);
    }
    assert_eq!(classes.len(), 3_044, "exact number of 4-node digraphs with loops is 3044");

    let mut rng = Rng::new(4_000_004);
    let mut reps: Vec<(u32, LabeledDigraph)> = Vec::with_capacity(classes.len());
    for (&canon_e, members) in &classes {
        let rep = digraph_from_bitmask(4, canon_e, 0, 0);
        // Check against a distinct member in the same class (or a random permutation if size 1).
        let other = if members.len() > 1 {
            digraph_from_bitmask(4, members[members.len() - 1], 0, 0)
        } else {
            permute_labeled(&rep, &rng.random_perm(4))
        };
        assert_labeled_iso(&rep, &other, &format!("4-node class canon={canon_e}"));
        reps.push((canon_e, rep));
    }

    // Group all 3,044 distinct classes by (edge_count, self_loop_count, sorted (out_deg, in_deg))
    // so we exhaustively check EVERY non-isomorphic pair that shares identical degree sequences!
    #[derive(PartialEq, Eq, PartialOrd, Ord)]
    struct DegBucketKey {
        edges: u32,
        loops: u32,
        deg_seq: Vec<(usize, usize)>,
    }
    let mut deg_buckets: BTreeMap<DegBucketKey, Vec<usize>> = BTreeMap::new();
    for (idx, (em, g)) in reps.iter().enumerate() {
        let mut loops = 0u32;
        let mut in_deg = [0usize; 4];
        for u in 0..4 {
            for &v in g.successors(u) {
                if v as usize == u {
                    loops += 1;
                }
                in_deg[v as usize] += 1;
            }
        }
        let mut deg_seq: Vec<(usize, usize)> =
            (0..4).map(|u| (g.successors(u).len(), in_deg[u])).collect();
        deg_seq.sort_unstable();
        deg_buckets
            .entry(DegBucketKey { edges: em.count_ones(), loops, deg_seq })
            .or_default()
            .push(idx);
    }

    let mut hard_neg_checked = 0usize;
    for indices in deg_buckets.values() {
        for i in 0..indices.len() {
            for j in (i + 1)..indices.len() {
                let ga = &reps[indices[i]].1;
                let gb = &reps[indices[j]].1;
                assert!(!brute_force_iso(ga, gb), "4-node bucket reps must be non-isomorphic");
                assert_labeled_not_iso(ga, gb, "4-node same-degree distinct classes");
                hard_neg_checked += 1;
            }
        }
    }
    assert_eq!(
        hard_neg_checked, 2_684,
        "expected all 2,684 same-degree 4-node distinct-class pairs to be checked"
    );

    // Also test 4-node labeled + multi-init graphs across 500 diverse pairs vs 4! oracle.
    let mut labeled_4_checked = 0usize;
    for idx in 0..500usize {
        let em1 = (rng.next_u64() as u32) & 0xffff;
        let lm1 = (rng.next_u64() as u32) & 0xf;
        let im1 = (rng.next_u64() as u32) & 0xf;
        let g1 = digraph_from_bitmask(4, em1, lm1, im1);
        let g2 = if idx % 2 == 0 {
            permute_labeled(&g1, &rng.random_perm(4))
        } else {
            let em2 = em1 ^ (1u32 << (rng.gen_range(16)));
            let lm2 = if idx % 4 == 1 { lm1 ^ (1u32 << rng.gen_range(4)) } else { lm1 };
            let im2 = if idx % 6 == 3 { im1 ^ (1u32 << rng.gen_range(4)) } else { im1 };
            digraph_from_bitmask(4, em2, lm2, im2)
        };
        let truth = brute_force_iso(&g1, &g2);
        match check_labeled_isomorphism(&g1, &g2) {
            LabeledIsoResult::Isomorphic(phi) => {
                assert!(truth, "4-node labeled idx={idx}: false positive");
                assert!(verify_labeled_bijection(&g1, &g2, &phi));
            }
            LabeledIsoResult::NotIsomorphic => {
                assert!(!truth, "4-node labeled idx={idx}: false negative");
            }
            LabeledIsoResult::Unknown(r) => panic!("4-node labeled idx={idx}: Unknown {r}"),
        }
        labeled_4_checked += 1;
    }
    assert_eq!(labeled_4_checked, 500);
}

fn gen_random_digraph(rng: &mut Rng, case_id: usize) -> LabeledDigraph {
    match case_id % 6 {
        // 0: Sparse Erdos-Renyi with self-loops, multi-init, varied labels.
        0 => {
            let n = 5 + rng.gen_range(26);
            let p_num = 1 + rng.gen_range(4);
            let num_labels = 1 + rng.gen_range(4);
            let labels = (0..n).map(|_| rng.gen_range(num_labels) as u32).collect();
            let is_init = (0..n).map(|_| rng.gen_range(4) == 0).collect();
            let mut adj = vec![Vec::new(); n];
            for row in &mut adj {
                for v in 0..n {
                    if rng.gen_range(20) < p_num {
                        row.push(v as u32);
                    }
                }
            }
            LabeledDigraph::from_adj(labels, is_init, &adj)
        }
        // 1: Dense digraph.
        1 => {
            let n = 5 + rng.gen_range(16);
            let p_num = 10 + rng.gen_range(9);
            let labels = (0..n).map(|_| rng.gen_range(3) as u32).collect();
            let is_init = (0..n).map(|_| rng.gen_range(3) == 0).collect();
            let mut adj = vec![Vec::new(); n];
            for row in &mut adj {
                for v in 0..n {
                    if rng.gen_range(20) < p_num {
                        row.push(v as u32);
                    }
                }
            }
            LabeledDigraph::from_adj(labels, is_init, &adj)
        }
        // 2: Multi-component digraph with repeated and distinct components.
        2 => {
            let num_comps = 2 + rng.gen_range(6);
            let mut labels = Vec::new();
            let mut is_init = Vec::new();
            let mut adj = Vec::new();
            for c in 0..num_comps {
                let cn = 3 + (c % 3) + rng.gen_range(3);
                let base = labels.len();
                for _ in 0..cn {
                    labels.push(rng.gen_range(2) as u32);
                    is_init.push(rng.gen_range(4) == 0);
                    adj.push(Vec::new());
                }
                for i in 0..cn {
                    adj[base + i].push((base + (i + 1) % cn) as u32);
                    if rng.gen_range(3) == 0 {
                        adj[base + i].push((base + rng.gen_range(cn)) as u32);
                    }
                }
            }
            LabeledDigraph::from_adj(labels, is_init, &adj)
        }
        // 3: Twin-rich graph (mix of false-twin and true-twin clusters).
        3 => {
            let clusters = 2 + rng.gen_range(5);
            let mut sizes = Vec::with_capacity(clusters);
            let mut kinds = Vec::with_capacity(clusters);
            let mut cluster_labels = Vec::with_capacity(clusters);
            let mut cluster_inits = Vec::with_capacity(clusters);
            let mut cluster_loops = Vec::with_capacity(clusters);
            for _ in 0..clusters {
                sizes.push(1 + rng.gen_range(5));
                kinds.push(rng.gen_range(2) == 0);
                cluster_labels.push(rng.gen_range(3) as u32);
                cluster_inits.push(rng.gen_range(3) == 0);
                cluster_loops.push(rng.gen_range(3) == 0);
            }
            let mut offsets = Vec::with_capacity(clusters + 1);
            offsets.push(0usize);
            for &s in &sizes {
                offsets.push(offsets[offsets.len() - 1] + s);
            }
            let n = offsets[clusters];
            let mut labels = Vec::with_capacity(n);
            let mut is_init = Vec::with_capacity(n);
            let mut adj = vec![Vec::new(); n];
            for c in 0..clusters {
                let start = offsets[c];
                let end = offsets[c + 1];
                for (u, row) in adj.iter_mut().enumerate().take(end).skip(start) {
                    labels.push(cluster_labels[c]);
                    is_init.push(cluster_inits[c]);
                    if cluster_loops[c] {
                        row.push(u as u32);
                    }
                    if kinds[c] {
                        for v in start..end {
                            if v != u {
                                row.push(v as u32);
                            }
                        }
                    }
                }
            }
            for c1 in 0..clusters {
                for c2 in 0..clusters {
                    if c1 != c2 && rng.gen_range(3) == 0 {
                        for row in adj.iter_mut().take(offsets[c1 + 1]).skip(offsets[c1]) {
                            for v in offsets[c2]..offsets[c2 + 1] {
                                row.push(v as u32);
                            }
                        }
                    }
                }
            }
            LabeledDigraph::from_adj(labels, is_init, &adj)
        }
        // 4: Cycle collections with occasional self-loops and chords.
        4 => {
            let num_cycles = 2 + rng.gen_range(5);
            let mut lengths = Vec::with_capacity(num_cycles);
            for _ in 0..num_cycles {
                lengths.push(2 + rng.gen_range(7));
            }
            let base = make_cycle_collection(&lengths);
            let n = base.vertex_count();
            let mut adj: Vec<Vec<u32>> = (0..n).map(|u| base.successors(u).to_vec()).collect();
            for (u, row) in adj.iter_mut().enumerate() {
                if rng.gen_range(5) == 0 {
                    row.push(u as u32);
                }
            }
            let labels = (0..n).map(|_| rng.gen_range(2) as u32).collect();
            let is_init = (0..n).map(|_| rng.gen_range(5) == 0).collect();
            LabeledDigraph::from_adj(labels, is_init, &adj)
        }
        // 5: Small n in 5..=7 random digraphs (suitable for brute-force n! oracle cross-check).
        _ => {
            let n = 5 + rng.gen_range(3);
            let labels = (0..n).map(|_| rng.gen_range(2) as u32).collect();
            let is_init = (0..n).map(|_| rng.gen_range(3) == 0).collect();
            let mut adj = vec![Vec::new(); n];
            for row in &mut adj {
                for v in 0..n {
                    if rng.gen_range(3) == 0 {
                        row.push(v as u32);
                    }
                }
            }
            LabeledDigraph::from_adj(labels, is_init, &adj)
        }
    }
}

#[test]
fn randomized_permutation_and_mutation_pbt_240_graphs() {
    let mut rng = Rng::new(2026_1230);
    let mut oracle_cross_checks = 0usize;

    for case_id in 0..240usize {
        let g = gen_random_digraph(&mut rng, case_id);
        let n = g.vertex_count();

        // 1. Random permutation MUST always be proven Isomorphic with verified bijection.
        let perm = rng.random_perm(n);
        let g_perm = permute_labeled(&g, &perm);
        assert_labeled_iso(&g, &g_perm, &format!("PBT case {case_id} perm"));

        // 2. 1-edge add/remove mutation changes edge count -> MUST be NotIsomorphic.
        let u = rng.gen_range(n);
        let v = rng.gen_range(n) as u32;
        let mut adj_edge: Vec<Vec<u32>> = (0..n).map(|x| g.successors(x).to_vec()).collect();
        if let Some(pos) = adj_edge[u].iter().position(|&w| w == v) {
            adj_edge[u].remove(pos);
        } else {
            adj_edge[u].push(v);
        }
        let labels: Vec<u32> = (0..n).map(|x| g.label(x)).collect();
        let inits: Vec<bool> = (0..n).map(|x| g.is_init(x)).collect();
        let g_edge_mut = LabeledDigraph::from_adj(labels.clone(), inits.clone(), &adj_edge);
        assert_labeled_not_iso(&g, &g_edge_mut, &format!("PBT case {case_id} 1-edge mut"));

        // 3. 1-init toggle mutation changes init count -> MUST be NotIsomorphic.
        let mut inits_mut = inits.clone();
        inits_mut[u] = !inits_mut[u];
        let adj_orig: Vec<Vec<u32>> = (0..n).map(|x| g.successors(x).to_vec()).collect();
        let g_init_mut = LabeledDigraph::from_adj(labels.clone(), inits_mut, &adj_orig);
        assert_labeled_not_iso(&g, &g_init_mut, &format!("PBT case {case_id} 1-init mut"));

        // 4. 1-label mutation to a fresh label -> MUST be NotIsomorphic.
        let mut labels_mut = labels.clone();
        labels_mut[u] = 999;
        let g_lbl_mut = LabeledDigraph::from_adj(labels_mut, inits.clone(), &adj_orig);
        assert_labeled_not_iso(&g, &g_lbl_mut, &format!("PBT case {case_id} 1-label mut"));

        // 5. Same-edge-count rewire mutation (for small n <= 7, cross-check against n! oracle!).
        if n <= 7 && g.edge_count() > 0 && g.edge_count() < n * n {
            let mut adj_rewire = adj_orig.clone();
            if let Some(src_u) = (0..n).find(|&x| !adj_rewire[x].is_empty())
                && let Some(dst_u) = (0..n).find(|&x| adj_rewire[x].len() < n)
                && let Some(missing_v) = (0..n as u32).find(|v| !adj_rewire[dst_u].contains(v))
            {
                adj_rewire[src_u].pop();
                adj_rewire[dst_u].push(missing_v);
                let g_rewire = LabeledDigraph::from_adj(labels, inits, &adj_rewire);
                let truth = brute_force_iso(&g, &g_rewire);
                match check_labeled_isomorphism(&g, &g_rewire) {
                    LabeledIsoResult::Isomorphic(phi) => {
                        assert!(truth, "PBT case {case_id}: false positive on rewire");
                        assert!(verify_labeled_bijection(&g, &g_rewire, &phi));
                    }
                    LabeledIsoResult::NotIsomorphic => {
                        assert!(!truth, "PBT case {case_id}: false negative on rewire");
                    }
                    LabeledIsoResult::Unknown(r) => {
                        panic!("PBT case {case_id}: unexpected Unknown on n={n}: {r}");
                    }
                }
                oracle_cross_checks += 1;
            }
        }
    }
    assert!(oracle_cross_checks >= 35, "expected >=35 small-n rewire oracle cross-checks");
}

#[test]
fn corrupted_bijection_mutations_are_all_rejected() {
    // Base graph: 0(init, lbl=10) -> 1(lbl=20) -> 2(lbl=30) -> 0, plus self-loop 1 -> 1.
    let adj_a = vec![vec![1], vec![1, 2], vec![0]];
    let ga_l = LabeledDigraph::from_adj(vec![10, 20, 30], vec![true, false, false], &adj_a);
    let perm = vec![2u32, 0, 1];
    let gb_l = permute_labeled(&ga_l, &perm);
    assert!(verify_labeled_bijection(&ga_l, &gb_l, &perm));

    // Also build ExploredGraph version (keeping init at 0, permuting non-inits 1 <-> 2).
    let eg_a = build_explored(3, 1, &adj_a);
    let eg_perm = vec![0u32, 2, 1];
    let eg_b = build_explored(3, 1, &[vec![2], vec![0], vec![1, 2]]);
    assert!(verify_bijection(&eg_a, &eg_b, &eg_perm));

    // 1. Duplicate target in phi.
    assert!(!verify_labeled_bijection(&ga_l, &gb_l, &[2, 2, 1]));
    assert!(!verify_bijection(&eg_a, &eg_b, &[0, 2, 2]));

    // 2. Out-of-bounds target in phi.
    assert!(!verify_labeled_bijection(&ga_l, &gb_l, &[3, 0, 1]));
    assert!(!verify_bijection(&eg_a, &eg_b, &[0, 2, 99]));

    // 3. Wrong phi length (too short / too long).
    assert!(!verify_labeled_bijection(&ga_l, &gb_l, &[2, 0]));
    assert!(!verify_labeled_bijection(&ga_l, &gb_l, &[2, 0, 1, 0]));
    assert!(!verify_bijection(&eg_a, &eg_b, &[0, 2]));

    // 4. Wrong initial state mapping (swap init with non-init).
    assert!(!verify_bijection(&eg_a, &eg_b, &[2, 0, 1]));
    let gb_bad_init = LabeledDigraph::from_adj(
        vec![20, 30, 10],
        vec![true, false, false],
        &[vec![0, 1], vec![2], vec![0]],
    );
    assert!(!verify_labeled_bijection(&ga_l, &gb_bad_init, &perm));

    // 5. Wrong vertex label.
    let gb_bad_lbl = LabeledDigraph::from_adj(
        vec![20, 999, 10],
        vec![false, false, true],
        &[vec![0, 1], vec![2], vec![0]],
    );
    assert!(!verify_labeled_bijection(&ga_l, &gb_bad_lbl, &perm));

    // 6. Missing edge in B (drop edge 0 -> 1 in B, which is perm(1) -> perm(2)).
    let gb_missing_edge = LabeledDigraph::from_adj(
        vec![20, 30, 10],
        vec![false, false, true],
        &[vec![0], vec![2], vec![0]],
    );
    assert!(!verify_labeled_bijection(&ga_l, &gb_missing_edge, &perm));
    let eg_b_missing = build_explored(3, 1, &[vec![2], vec![0], vec![2]]);
    assert!(!verify_bijection(&eg_a, &eg_b_missing, &eg_perm));

    // 7. Extra edge in B.
    let gb_extra_edge = LabeledDigraph::from_adj(
        vec![20, 30, 10],
        vec![false, false, true],
        &[vec![0, 1, 2], vec![2], vec![0]],
    );
    assert!(!verify_labeled_bijection(&ga_l, &gb_extra_edge, &perm));
    let eg_b_extra = build_explored(3, 1, &[vec![1, 2], vec![0], vec![1, 2]]);
    assert!(!verify_bijection(&eg_a, &eg_b_extra, &eg_perm));

    // 8. Missing self-loop (replaced by another edge so degree stays identical!).
    let gb_no_loop = LabeledDigraph::from_adj(
        vec![20, 30, 10],
        vec![false, false, true],
        &[vec![1, 2], vec![2], vec![0]],
    );
    assert!(!verify_labeled_bijection(&ga_l, &gb_no_loop, &perm));
    let eg_b_no_loop = build_explored(3, 1, &[vec![2], vec![0], vec![0, 1]]);
    assert!(!verify_bijection(&eg_a, &eg_b_no_loop, &eg_perm));

    // 9. Swapped two non-twin non-init vertices in phi.
    assert!(!verify_bijection(&eg_a, &eg_b, &[0, 1, 2]));
}

fn lower_spock_model(src: &str) -> Program {
    let file = spock_syntax::parse(src).expect("valid test spock spec");
    spock_types::lower(&file, "test.spock", Some("m")).expect("typecheck and lower test spock spec")
}

#[test]
fn lib_distinguishes_undecided_iso_from_proven_non_isomorphic() {
    let spec_a = r#"
struct A { a: 0..=4 }
impl A {
    action init() -> A { A { a: 0 } }
    action next(self) -> A {
        if self.a < 4 { A { a: self.a + 1 } } else { A { a: 0 } }
    }
}
model m { init = A::init; next = A::next; }
"#;
    let spec_b_same = r#"
struct B { b: 0..=4 }
impl B {
    action init() -> B { B { b: 0 } }
    action next(self) -> B {
        if self.b < 4 { B { b: self.b + 1 } } else { B { b: 0 } }
    }
}
model m { init = B::init; next = B::next; }
"#;
    // Non-isomorphic 5-state deadlock-free graph with identical depth (5) and init count (1):
    // adds a shortcut edge `b == 2 -> b == 0` so no structural trace or unlabeled HML witness applies.
    let spec_b_diff = r#"
struct B { b: 0..=4 }
impl B {
    action init() -> B { B { b: 0 } }
    action next(self) -> B {
        any {
            {
                if self.b < 4 { B { b: self.b + 1 } } else { B { b: 0 } }
            },
            {
                require self.b == 2;
                B { b: 0 }
            },
        }
    }
}
model m { init = B::init; next = B::next; }
"#;

    let prog_a = lower_spock_model(spec_a);
    let prog_b_same = lower_spock_model(spec_b_same);
    let prog_b_diff = lower_spock_model(spec_b_diff);
    let info_a = SideInfo { path: "a.spock".into(), cfg: None, model: Some("m".into()) };
    let info_b = SideInfo { path: "b.spock".into(), cfg: None, model: Some("m".into()) };

    // 1. Force IsoResult::Unknown via tight IsoBudget -> MUST NOT claim non-isomorphic!
    let tiny_budget = IsoBudget { max_states: 2, max_search_nodes: 10, max_work_units: 1_000 };
    let rep_unknown = diff_programs_with_iso_budget(
        info_a.clone(),
        &prog_a,
        info_b.clone(),
        &prog_b_same,
        &DiffOptions::default(),
        tiny_budget,
    );
    assert_eq!(rep_unknown.verdict, Verdict::Unknown);
    assert!(
        rep_unknown.notes.iter().any(|n| n.contains("isomorphism undecided:")),
        "expected undecided reason note, got {:?}",
        rep_unknown.notes
    );
    assert!(
        rep_unknown
            .notes
            .iter()
            .any(|n| n.contains("isomorphism could not be decided within budget")),
        "expected undecided fallback note, got {:?}",
        rep_unknown.notes
    );
    assert!(
        !rep_unknown.notes.iter().any(|n| n.contains("non-isomorphic")),
        "IsoResult::Unknown must NEVER be reported as non-isomorphic: {:?}",
        rep_unknown.notes
    );

    // 2. Genuinely proven NotIsomorphic without field mapping -> reports non-isomorphic accurately.
    let rep_not_iso = diff_programs(info_a, &prog_a, info_b, &prog_b_diff, &DiffOptions::default());
    assert_eq!(rep_not_iso.verdict, Verdict::Unknown);
    assert!(
        rep_not_iso.notes.iter().any(|n| n.contains("transition systems are non-isomorphic")),
        "expected proven non-isomorphic note, got {:?}",
        rep_not_iso.notes
    );
    assert!(
        !rep_not_iso.notes.iter().any(|n| n.contains("isomorphism undecided")),
        "proven NotIsomorphic should not report undecided: {:?}",
        rep_not_iso.notes
    );
}
