//! Exhaustive small-digraph oracle tests, randomized bisimulation & stuttering PBT,
//! corrupted-certificate mutation tests, regression tests, and 1M-state scale tests
//! for `spock_diff::bisim`.

use spock_diff::bisim::{
    BisimLabels, BisimOutcome, BisimResult, HmlFormula, MAX_BISIM_STATES, NegativeRankCert,
    PositiveSupportCert, QuotientGraph, SimOutcome, analyze_bisimulation, check_bisimulation,
    check_completed_simulation, check_completed_simulation_quotient, compute_shared_quotients,
    solve_completed_simulation_quotient, verify_hml_distinguisher, verify_negative_rank_cert,
    verify_positive_support_cert,
};
use spock_engine::ExploredGraph;

/// Builds a synthetic `ExploredGraph` directly from an adjacency list and `initial_count`.
fn make_graph(initial_count: usize, mut succs: Vec<Vec<u32>>) -> ExploredGraph {
    let n = succs.len();
    let mut deadlock_states = Vec::new();
    for (u, row) in succs.iter_mut().enumerate() {
        row.sort_unstable();
        row.dedup();
        if row.is_empty() {
            deadlock_states.push(u as u32);
        }
    }
    ExploredGraph::from_topology(
        initial_count,
        vec![1; n],
        u32::from(n > 0),
        deadlock_states,
        &succs,
    )
}

fn check_bisim_preds(
    a: &ExploredGraph,
    b: &ExploredGraph,
    a_labels: &[u32],
    b_labels: &[u32],
    preds: &[String],
) -> BisimResult {
    let render_label =
        |id: u32| preds.get(id as usize).cloned().unwrap_or_else(|| format!("label#{id}"));
    check_bisimulation(a, b, Some(BisimLabels { a_labels, b_labels, render_label: &render_label }))
}

/// Independent brute-force greatest-fixpoint (GFP) oracle for strong observable bisimulation
/// on `S_A ⊔ S_B`.
fn oracle_bisimilar(
    a: &ExploredGraph,
    b: &ExploredGraph,
    labels: Option<(&[u32], &[u32])>,
) -> bool {
    let na = a.state_count();
    let nb = b.state_count();
    let n = na + nb;
    if n == 0 {
        return true;
    }
    let lbl = |u: usize| -> Option<u32> {
        labels.map(|(al, bl)| if u < na { al[u] } else { bl[u - na] })
    };
    let succs = |u: usize| -> Vec<usize> {
        if u < na {
            a.successors(u).iter().map(|&v| v as usize).collect()
        } else {
            b.successors(u - na).iter().map(|&v| na + v as usize).collect()
        }
    };
    let adj: Vec<Vec<usize>> = (0..n).map(succs).collect();
    let mut rel = vec![vec![false; n]; n];
    for u in 0..n {
        for v in 0..n {
            rel[u][v] = lbl(u) == lbl(v) && adj[u].is_empty() == adj[v].is_empty();
        }
    }
    loop {
        let mut changed = false;
        let prev = rel.clone();
        for u in 0..n {
            for v in 0..n {
                if !prev[u][v] {
                    continue;
                }
                let fwd = adj[u].iter().all(|&up| adj[v].iter().any(|&vp| prev[up][vp]));
                let bwd = adj[v].iter().all(|&vp| adj[u].iter().any(|&up| prev[up][vp]));
                if !fwd || !bwd {
                    rel[u][v] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let a_covered = (0..a.initial_count).all(|i| (0..b.initial_count).any(|j| rel[i][na + j]));
    let b_covered = (0..b.initial_count).all(|j| (0..a.initial_count).any(|i| rel[i][na + j]));
    a_covered && b_covered
}

/// Independent brute-force greatest-fixpoint (GFP) oracle for completed simulation
/// (`allow_stutter = false` or `true`).
fn oracle_completed_sim(
    src: &ExploredGraph,
    dst: &ExploredGraph,
    src_labels: &[u32],
    dst_labels: &[u32],
    allow_stutter: bool,
) -> bool {
    let ns = src.state_count();
    let nd = dst.state_count();
    if src.initial_count == 0 {
        return true;
    }
    if dst.initial_count == 0 {
        return false;
    }
    let mut rel = vec![vec![false; nd]; ns];
    for s in 0..ns {
        let s_dead = src.successors(s).is_empty();
        for t in 0..nd {
            let t_dead = dst.successors(t).is_empty();
            rel[s][t] = src_labels[s] == dst_labels[t] && (!s_dead || t_dead);
        }
    }
    loop {
        let mut changed = false;
        let prev = rel.clone();
        for s in 0..ns {
            for t in 0..nd {
                if !prev[s][t] {
                    continue;
                }
                let ok = src.successors(s).iter().all(|&s_next| {
                    let sn = s_next as usize;
                    let step = dst.successors(t).iter().any(|&t_next| prev[sn][t_next as usize]);
                    let stutter = allow_stutter && src_labels[sn] == src_labels[s] && prev[sn][t];
                    step || stutter
                });
                if !ok {
                    rel[s][t] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    (0..src.initial_count).all(|s0| (0..dst.initial_count).any(|t0| rel[s0][t0]))
}

/// Deterministic XorShift64 PRNG so tests are 100% reproducible without external crates.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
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
        (self.next_u64() as usize) % upper
    }

    fn gen_bool(&mut self, num: usize, den: usize) -> bool {
        self.gen_range(den) < num
    }
}

fn digraph_from_mask(n: usize, init_count: usize, mask: u64) -> ExploredGraph {
    let mut succs = vec![Vec::new(); n];
    for (u, row) in succs.iter_mut().enumerate() {
        for v in 0..n {
            let bit = u * n + v;
            if ((mask >> bit) & 1) != 0 {
                row.push(v as u32);
            }
        }
    }
    make_graph(init_count, succs)
}

fn random_labeled_graph(rng: &mut Rng, n: usize, max_labels: u32) -> (ExploredGraph, Vec<u32>) {
    let init_count = 1 + rng.gen_range(n);
    let edge_prob_num = rng.gen_range(5); // 0..=4 out of 6
    let mut succs = vec![Vec::new(); n];
    for row in &mut succs {
        for v in 0..n {
            if rng.gen_bool(edge_prob_num, 6) {
                row.push(v as u32);
            }
        }
    }
    let labels: Vec<u32> = (0..n).map(|_| rng.gen_range(max_labels as usize) as u32).collect();
    (make_graph(init_count, succs), labels)
}

fn assert_pair_matches_oracles(
    a: &ExploredGraph,
    b: &ExploredGraph,
    al: &[u32],
    bl: &[u32],
    preds: &[String],
    check_unlabeled: bool,
) {
    // 1. Labeled bisimulation + verified HML witness.
    let expected_bisim = oracle_bisimilar(a, b, Some((al, bl)));
    match check_bisim_preds(a, b, al, bl, preds) {
        BisimResult::Bisimilar => {
            assert!(expected_bisim, "FP: Paige-Tarjan reported Bisimilar but oracle says false");
        }
        BisimResult::NotBisimilar { distinguishing } => {
            assert!(!expected_bisim, "FN: Paige-Tarjan reported NotBisimilar but oracle says true");
            assert!(
                distinguishing.is_some(),
                "expected verified HML witness for small non-bisimilar graphs"
            );
        }
        BisimResult::Unknown(reason) => {
            panic!("unexpected Unknown on small graph: {reason}");
        }
    }

    // 2. Unlabeled bisimulation + verified HML witness.
    if check_unlabeled {
        let expected_unlabeled = oracle_bisimilar(a, b, None);
        match check_bisimulation(a, b, None) {
            BisimResult::Bisimilar => {
                assert!(expected_unlabeled, "FP on unlabeled bisimulation");
            }
            BisimResult::NotBisimilar { distinguishing } => {
                assert!(!expected_unlabeled, "FN on unlabeled bisimulation");
                assert!(
                    distinguishing.is_some(),
                    "expected verified unlabeled HML witness for small non-bisimilar graphs"
                );
            }
            BisimResult::Unknown(reason) => {
                panic!("unexpected Unknown on unlabeled small graph: {reason}");
            }
        }
    }

    // 3. Strict and stuttering completed simulation via shared verified quotient.
    let quots = compute_shared_quotients(a, b, al, bl).expect("shared quotients within budget");
    for allow_stutter in [false, true] {
        let expected_sim = oracle_completed_sim(a, b, al, bl, allow_stutter);
        let actual_sim = check_completed_simulation_quotient(&quots.qa, &quots.qb, allow_stutter)
            .expect("simulation must not be undecided on small graphs");
        assert_eq!(
            actual_sim, expected_sim,
            "simulation mismatch (allow_stutter={allow_stutter}): actual={actual_sim}, expected={expected_sim}"
        );

        // Also assert the standalone entry point agrees identically.
        let standalone = check_completed_simulation(a, b, al, bl, allow_stutter)
            .expect("standalone simulation must not be undecided on small graphs");
        assert_eq!(standalone, expected_sim);
    }
}

#[test]
fn exhaustive_2_state_digraph_oracle_zero_fp_fn_unknown() {
    // All 16 2-state digraphs x 2 labelings x 2 initial counts = 64 LTSs -> 4,096 ordered pairs!
    let labelings: [[u32; 2]; 2] = [[0, 0], [0, 1]];
    let mut systems: Vec<(ExploredGraph, Vec<u32>)> = Vec::new();
    for mask in 0u64..16 {
        for &init_count in &[1usize, 2usize] {
            for &lbl in &labelings {
                systems.push((digraph_from_mask(2, init_count, mask), lbl.to_vec()));
            }
        }
    }
    let preds = vec!["x == 0".to_owned(), "x == 1".to_owned()];
    assert_eq!(systems.len(), 64);

    for (a, al) in &systems {
        for (b, bl) in &systems {
            assert_pair_matches_oracles(a, b, al, bl, &preds, true);
        }
    }
}

#[test]
fn exhaustive_3_state_and_4_state_digraph_oracle() {
    let preds =
        vec!["x == 0".to_owned(), "x == 1".to_owned(), "x == 2".to_owned(), "x == 3".to_owned()];

    // All 512 3-state digraphs tested against 12 diverse 2- and 3-state reference targets
    // (6,144 ordered pairs) with varying labels and initial counts.
    let mut targets: Vec<(ExploredGraph, Vec<u32>)> = Vec::new();
    let target_specs: [(usize, usize, u64, &[u32]); 12] = [
        (2, 1, 0b0000, &[0, 0]),           // deadlock
        (2, 1, 0b1001, &[0, 0]),           // self-loops
        (2, 1, 0b0110, &[0, 1]),           // 2-cycle
        (2, 2, 0b1110, &[0, 1]),           // multi-init branching
        (3, 1, 0b001_100_010, &[0, 1, 2]), // 3-cycle
        (3, 1, 0b000_100_010, &[0, 0, 1]), // chain with stutter + deadlock
        (3, 1, 0b000_000_110, &[0, 1, 1]), // fork into deadlocks
        (3, 1, 0b111_111_111, &[0, 0, 0]), // complete 3-clique
        (3, 2, 0b100_010_011, &[0, 0, 1]), // multi-init nondet
        (3, 1, 0b001_001_110, &[0, 1, 0]), // diamond branching
        (3, 3, 0b000_001_010, &[0, 1, 2]), // 3 inits
        (3, 1, 0b010_100_001, &[0, 0, 0]), // self-loop + 2-cycle
    ];
    for &(n, init_c, mask, lbls) in &target_specs {
        targets.push((digraph_from_mask(n, init_c, mask), lbls.to_vec()));
    }

    let three_labelings: [[u32; 3]; 3] = [[0, 0, 0], [0, 0, 1], [0, 1, 2]];
    for mask in 0u64..512 {
        let init_c = 1 + ((mask as usize) % 3);
        let lbl = three_labelings[(mask as usize) % three_labelings.len()];
        let g = digraph_from_mask(3, init_c, mask);
        for (tgt, tgt_l) in &targets {
            assert_pair_matches_oracles(&g, tgt, &lbl, tgt_l, &preds, false);
        }
    }

    // 1,500 random 4-state labeled digraph pairs across all densities and label counts 1..=4.
    let mut rng = Rng::new(0x0004_57A7_E04A_C1E1);
    for case in 0..1_500 {
        let max_lbl = 1 + (case % 4) as u32;
        let (a, al) = random_labeled_graph(&mut rng, 4, max_lbl);
        let (b, bl) = random_labeled_graph(&mut rng, 4, max_lbl);
        assert_pair_matches_oracles(&a, &b, &al, &bl, &preds, case % 5 == 0);
    }
}

#[test]
fn pbt_bisimilar_state_splitting_stutter_insertion_and_hml_witnesses() {
    let mut rng = Rng::new(0xB151_A110_5707_7E21);
    let preds: Vec<String> = (0..6).map(|i| format!("x == {i}")).collect();

    // 1. 150 random bisimilar state-splitting transformations (5..=18 states -> 2x states).
    for _ in 0..150 {
        let n = 5 + rng.gen_range(14);
        let max_lbl = 2 + (rng.gen_range(4) as u32);
        let (g, gl) = random_labeled_graph(&mut rng, n, max_lbl);

        // Clone every state `u` into two bisimilar twins `2*u` and `2*u + 1`, putting all
        // initial states' twins into `0..2*init_count`.
        let mut split_succs = vec![Vec::new(); 2 * n];
        let mut split_labels = vec![0u32; 2 * n];
        for u in 0..n {
            split_labels[2 * u] = gl[u];
            split_labels[2 * u + 1] = gl[u];
            for &v in g.successors(u) {
                let vu = v as usize;
                // Twin 0 picks either twin of v (or both); twin 1 independently picks either/both!
                let pick0 = rng.gen_range(3);
                if pick0 == 0 || pick0 == 2 {
                    split_succs[2 * u].push((2 * vu) as u32);
                }
                if pick0 == 1 || pick0 == 2 {
                    split_succs[2 * u].push((2 * vu + 1) as u32);
                }
                let pick1 = rng.gen_range(3);
                if pick1 == 0 || pick1 == 2 {
                    split_succs[2 * u + 1].push((2 * vu) as u32);
                }
                if pick1 == 1 || pick1 == 2 {
                    split_succs[2 * u + 1].push((2 * vu + 1) as u32);
                }
            }
        }
        let g_split = make_graph(2 * g.initial_count, split_succs);

        assert_eq!(
            check_bisim_preds(&g, &g_split, &gl, &split_labels, &preds),
            BisimResult::Bisimilar
        );
        assert_eq!(check_completed_simulation(&g, &g_split, &gl, &split_labels, false), Some(true));
        assert_eq!(check_completed_simulation(&g_split, &g, &split_labels, &gl, false), Some(true));
        let quots = compute_shared_quotients(&g, &g_split, &gl, &split_labels)
            .expect("quotients for bisimilar split");
        assert_eq!(quots.qa.state_count(), quots.qb.state_count());
    }

    // 2. 150 random stutter-chain insertion transformations: adding internal same-label
    //    stuttering steps must preserve `g_stut ⊑_stutter g` (allow_stutter = true)!
    for _ in 0..150 {
        let n = 4 + rng.gen_range(10);
        let max_lbl = 2 + (rng.gen_range(4) as u32);
        let (g, gl) = random_labeled_graph(&mut rng, n, max_lbl);

        // Insert a same-label intermediate stutter state on random outgoing edges of live states.
        let mut stut_succs: Vec<Vec<u32>> = (0..n).map(|u| g.successors(u).to_vec()).collect();
        let mut stut_labels = gl.clone();
        for u in 0..n {
            if stut_succs[u].is_empty() {
                continue;
            }
            if rng.gen_bool(1, 2) {
                let idx = rng.gen_range(stut_succs[u].len());
                let target = stut_succs[u][idx];
                let mid = stut_succs.len() as u32;
                stut_succs[u][idx] = mid;
                stut_labels.push(gl[u]);
                stut_succs.push(vec![target]);
            }
            // Optionally add a self-loop stutter on live states.
            if rng.gen_bool(1, 3) {
                stut_succs[u].push(u as u32);
            }
        }
        let g_stut = make_graph(g.initial_count, stut_succs);

        assert_eq!(
            check_completed_simulation(&g_stut, &g, &stut_labels, &gl, true),
            Some(true),
            "stutter-inserted graph must refine original under allow_stutter=true"
        );
        // Cross-check BOTH directions & BOTH stutter flags against brute-force GFP oracle!
        for allow_stutter in [false, true] {
            let exp_fwd = oracle_completed_sim(&g_stut, &g, &stut_labels, &gl, allow_stutter);
            let act_fwd = check_completed_simulation(&g_stut, &g, &stut_labels, &gl, allow_stutter)
                .expect("stutter fwd decided");
            assert_eq!(act_fwd, exp_fwd);

            let exp_rev = oracle_completed_sim(&g, &g_stut, &gl, &stut_labels, allow_stutter);
            let act_rev = check_completed_simulation(&g, &g_stut, &gl, &stut_labels, allow_stutter)
                .expect("stutter rev decided");
            assert_eq!(act_rev, exp_rev);
        }
    }

    // 3. 200 random larger digraph pairs (8..=20 states) cross-checked against brute-force GFP.
    for _ in 0..200 {
        let na = 8 + rng.gen_range(13);
        let nb = 8 + rng.gen_range(13);
        let max_lbl = 2 + (rng.gen_range(3) as u32);
        let (a, al) = random_labeled_graph(&mut rng, na, max_lbl);
        let (b, bl) = random_labeled_graph(&mut rng, nb, max_lbl);

        let exp_bisim = oracle_bisimilar(&a, &b, Some((&al, &bl)));
        match check_bisim_preds(&a, &b, &al, &bl, &preds) {
            BisimResult::Bisimilar => assert!(exp_bisim),
            BisimResult::NotBisimilar { distinguishing } => {
                assert!(!exp_bisim);
                assert!(distinguishing.is_some(), "expected verified HML witness");
            }
            BisimResult::Unknown(r) => panic!("unexpected Unknown: {r}"),
        }

        for allow_stutter in [false, true] {
            let exp_sim = oracle_completed_sim(&a, &b, &al, &bl, allow_stutter);
            let act_sim = check_completed_simulation(&a, &b, &al, &bl, allow_stutter)
                .expect("random pair simulation decided");
            assert_eq!(act_sim, exp_sim);
        }
    }
}

#[test]
fn corrupted_positive_support_certificate_mutations_are_all_rejected() {
    // Concrete A: 0 -> 1 -> 0 (labels [0, 1])
    // Abstract B: 0 -> 1, 0 -> 2, 1 -> 0, 2 -> 0 (labels [0, 1, 2])
    let a = make_graph(1, vec![vec![1], vec![0]]);
    let b = make_graph(1, vec![vec![1, 2], vec![0], vec![0]]);
    let qa = QuotientGraph::from_raw(&a, &[0, 1]);
    let qb = QuotientGraph::from_raw(&b, &[0, 1, 2]);

    let valid = match solve_completed_simulation_quotient(&qa, &qb, false) {
        SimOutcome::Simulated(cert) => cert,
        other => panic!("expected positive support cert, got {other:?}"),
    };
    assert!(verify_positive_support_cert(&qa, &qb, false, &valid));

    // Mutation 1: missing initial witness.
    let mut m1 = valid.clone();
    m1.init_witness.clear();
    assert!(!verify_positive_support_cert(&qa, &qb, false, &m1));

    // Mutation 2: initial witness out of initial_count bounds.
    let mut m2 = valid.clone();
    m2.init_witness[0] = 1;
    assert!(!verify_positive_support_cert(&qa, &qb, false, &m2));

    // Mutation 3: missing pair from support set (dangling target).
    let mut m3 = valid.clone();
    m3.pairs.pop();
    m3.step_offsets.pop();
    if let Some(&last_off) = m3.step_offsets.last() {
        m3.step_witnesses.truncate(last_off as usize);
    }
    assert!(!verify_positive_support_cert(&qa, &qb, false, &m3));

    // Mutation 4: wrong label pair.
    let wrong_lbl_cert = PositiveSupportCert {
        init_witness: vec![0],
        pairs: vec![(0, 0), (1, 2)],
        step_offsets: vec![0, 1, 2],
        step_witnesses: vec![2, 0],
    };
    assert!(!verify_positive_support_cert(&qa, &qb, false, &wrong_lbl_cert));

    // Mutation 5: deadlocked state mapped to live state (omitting deadlock check!).
    let dead_a = QuotientGraph::from_raw(&make_graph(1, vec![vec![]]), &[0]);
    let live_b = QuotientGraph::from_raw(&make_graph(1, vec![vec![0]]), &[0]);
    let dead_vs_live_cert = PositiveSupportCert {
        init_witness: vec![0],
        pairs: vec![(0, 0)],
        step_offsets: vec![0, 0],
        step_witnesses: Vec::new(),
    };
    assert!(!verify_positive_support_cert(&dead_a, &live_b, false, &dead_vs_live_cert));
    assert!(!verify_positive_support_cert(&dead_a, &live_b, true, &dead_vs_live_cert));

    // Mutation 6: bogus transition witness (`b_next` not a successor of `b`).
    let mut m6 = valid.clone();
    m6.step_witnesses[0] = 0; // 0 -> 0 is NOT an edge in B!
    assert!(!verify_positive_support_cert(&qa, &qb, false, &m6));

    // Mutation 7: illegal stutter when `allow_stutter = false`, and when label changes under `true`.
    let stut_a = QuotientGraph::from_raw(&make_graph(1, vec![vec![1], vec![1]]), &[0, 0]);
    let stut_b = QuotientGraph::from_raw(&make_graph(1, vec![vec![]]), &[0]);
    let stut_cert = match solve_completed_simulation_quotient(&stut_a, &stut_b, true) {
        SimOutcome::Simulated(c) => c,
        other => panic!("expected stuttering support cert, got {other:?}"),
    };
    assert!(verify_positive_support_cert(&stut_a, &stut_b, true, &stut_cert));
    assert!(!verify_positive_support_cert(&stut_a, &stut_b, false, &stut_cert));

    // Stutter across label change (0 -> 1 matched by b=0) must be rejected even when allow_stutter=true.
    let diff_lbl_a = QuotientGraph::from_raw(&make_graph(1, vec![vec![1], vec![]]), &[0, 1]);
    let bogus_stut = PositiveSupportCert {
        init_witness: vec![0],
        pairs: vec![(0, 0), (1, 0)],
        step_offsets: vec![0, 1, 1],
        step_witnesses: vec![0],
    };
    assert!(!verify_positive_support_cert(&diff_lbl_a, &stut_b, true, &bogus_stut));

    // Mutation 8: missing witness in `step_witnesses` / mismatched offsets.
    let mut m8 = valid.clone();
    m8.step_witnesses.pop();
    assert!(!verify_positive_support_cert(&qa, &qb, false, &m8));

    // Mutation 9: duplicate pair in `pairs`.
    let mut m9 = valid;
    m9.pairs.push((0, 0));
    m9.step_offsets.push(m9.step_witnesses.len() as u32 + 1);
    m9.step_witnesses.push(1);
    assert!(!verify_positive_support_cert(&qa, &qb, false, &m9));
}

#[test]
fn positive_certificate_rejects_stutter_teleport_empty_support_and_short_witnesses() {
    // (a) Stutter must stay on the same destination state (`b_next == b`).
    // A: 0 -> 1 (labels [0, 0]), 1 dead.
    // B: b0 -> b2 -> b1 with labels [0, 0, 1] (b1 dead, b2 label 1).
    // Without `b_next == b`, `{(0, b0), (1, b1)}` would pass because `b1` has the same label
    // as `b0` and A's label does not change; with it, `b1` is neither a successor of `b0`
    // nor a legal same-state stutter.
    let a = make_graph(1, vec![vec![1], vec![]]);
    let b = make_graph(1, vec![vec![2], vec![], vec![1]]);
    let qa = QuotientGraph::from_raw(&a, &[0, 0]);
    let qb = QuotientGraph::from_raw(&b, &[0, 0, 1]);
    let teleport = PositiveSupportCert {
        init_witness: vec![0],
        pairs: vec![(0, 0), (1, 1)],
        step_offsets: vec![0, 1, 1],
        step_witnesses: vec![1],
    };
    assert!(
        !verify_positive_support_cert(&qa, &qb, true, &teleport),
        "must reject stutter teleporting to another same-label state"
    );

    // (b) Every initial witness pair must be present in the support set.
    let empty_support = PositiveSupportCert {
        init_witness: vec![0],
        pairs: vec![],
        step_offsets: vec![0],
        step_witnesses: vec![],
    };
    assert!(
        !verify_positive_support_cert(&qa, &qa, false, &empty_support),
        "must reject empty support even when init_witness is populated"
    );
    let missing_init_pair = PositiveSupportCert {
        init_witness: vec![0],
        pairs: vec![(1, 1)],
        step_offsets: vec![0, 0],
        step_witnesses: vec![],
    };
    assert!(
        !verify_positive_support_cert(&qa, &qa, false, &missing_init_pair),
        "must reject support that omits the initial pair (0, 0)"
    );

    // (c) Each pair must have exactly one witness per outgoing transition; fewer witnesses
    // must not be accepted via zip truncation.
    let short_witnesses = PositiveSupportCert {
        init_witness: vec![0],
        pairs: vec![(0, 0), (1, 1)],
        step_offsets: vec![0, 0, 0],
        step_witnesses: vec![],
    };
    assert!(
        !verify_positive_support_cert(&qa, &qa, false, &short_witnesses),
        "must reject fewer step witnesses than outgoing transitions"
    );
}

#[test]
fn corrupted_negative_rank_certificate_mutations_are_all_rejected() {
    // A: 0 -> 1 -> 2 (labels [0, 1, 2], deadlocks at 2)
    // B: 0 -> 1 -> 0 (labels [0, 1], 2-cycle)
    // A is NOT simulated by B (rank 1 at (0,0) via 0->1, rank 0 at (1,1) via 1->2).
    let qa = QuotientGraph::from_raw(&make_graph(1, vec![vec![1], vec![2], vec![]]), &[0, 1, 2]);
    let qb = QuotientGraph::from_raw(&make_graph(1, vec![vec![1], vec![0]]), &[0, 1]);

    let valid = match solve_completed_simulation_quotient(&qa, &qb, false) {
        SimOutcome::NotSimulated(cert) => cert,
        other => panic!("expected negative rank cert, got {other:?}"),
    };
    assert!(verify_negative_rank_cert(&qa, &qb, false, &valid));
    assert!(valid.entries.len() >= 2, "expected multi-step rank witness: {valid:?}");

    // Mutation 1: out-of-bounds `failing_init`.
    let mut m1 = valid.clone();
    m1.failing_init = 5;
    assert!(!verify_negative_rank_cert(&qa, &qb, false, &m1));

    // Mutation 2: drop initial pair `(0, 0)` from `entries`.
    let mut m2 = valid.clone();
    m2.entries.retain(|e| !(e.a == 0 && e.b == 0));
    assert!(!verify_negative_rank_cert(&qa, &qb, false, &m2));

    // Mutation 3: rank inversion (set child rank >= parent rank).
    let mut m3 = valid.clone();
    for e in &mut m3.entries {
        if e.a == 1 && e.b == 1 {
            e.rank = 99;
        }
    }
    assert!(!verify_negative_rank_cert(&qa, &qb, false, &m3));

    // Mutation 4: non-strict rank descent (equal ranks on both parent and child).
    let mut m4 = valid.clone();
    for e in &mut m4.entries {
        e.rank = 1;
    }
    assert!(!verify_negative_rank_cert(&qa, &qb, false, &m4));

    // Mutation 5: bogus `bad_a_next` not an edge of `qa`.
    let mut m5 = valid.clone();
    m5.entries[0].bad_a_next = 0; // 0 -> 0 and 1 -> 0 are not edges of qa!
    assert!(!verify_negative_rank_cert(&qa, &qb, false, &m5));

    // Mutation 6: omit child entry `(1, 1)` from `entries`.
    let mut m6 = valid.clone();
    m6.entries.retain(|e| !(e.a == 1 && e.b == 1));
    assert!(!verify_negative_rank_cert(&qa, &qb, false, &m6));

    // Mutation 7: duplicate `(a, b)` entry.
    let mut m7 = valid.clone();
    let dup = m7.entries[0];
    m7.entries.push(dup);
    assert!(!verify_negative_rank_cert(&qa, &qb, false, &m7));

    // Mutation 8: omitting stutter match under `allow_stutter = true`!
    // A: 0 -> 1 -> 2 (labels [0, 0, 1]), B: 0 -> 0 (label [0] self-loop, no 1).
    // Under allow_stutter=true, edge 0->1 (label 0 -> 0) can match BOTH b->0 AND stutter b=0.
    // A certificate for (0, 0) using bad_a_next=1 MUST cover child (1, 0) with strictly smaller rank.
    let sa = QuotientGraph::from_raw(&make_graph(1, vec![vec![1], vec![2], vec![]]), &[0, 0, 1]);
    let sb = QuotientGraph::from_raw(&make_graph(1, vec![vec![]]), &[0]);
    let stut_neg = match solve_completed_simulation_quotient(&sa, &sb, true) {
        SimOutcome::NotSimulated(c) => c,
        other => panic!("expected negative stuttering cert, got {other:?}"),
    };
    assert!(verify_negative_rank_cert(&sa, &sb, true, &stut_neg));
    // Dropping `(1, 0)` breaks the stutter-match obligation (even though `sb` has NO outgoing edges!).
    let mut m8 = stut_neg;
    m8.entries.retain(|e| !(e.a == 1 && e.b == 0));
    assert!(
        !verify_negative_rank_cert(&sa, &sb, true, &m8),
        "must reject negative cert that omits a same-label stutter child"
    );

    // Mutation 9: circular equal-rank negative cert on genuinely simulated self-loops must be rejected!
    let loop_g = QuotientGraph::from_raw(&make_graph(1, vec![vec![0]]), &[0]);
    let circular = NegativeRankCert {
        failing_init: 0,
        entries: vec![spock_diff::bisim::NegativeRankEntry { a: 0, b: 0, rank: 0, bad_a_next: 0 }],
    };
    assert!(!verify_negative_rank_cert(&loop_g, &loop_g, false, &circular));
}

#[test]
fn regression_live_vs_dead_same_label_synthesizes_verified_hml_witness() {
    // Regression for live-labeled initial HML bug: both initial states have identical label
    // `x == 0`, but side A is live (`0 -> 0`) and side B deadlocks (`[] false`).
    let live = make_graph(1, vec![vec![0]]);
    let dead = make_graph(1, vec![vec![]]);
    let preds = vec!["x == 0".to_owned()];

    // Direction A=live, B=dead.
    match check_bisim_preds(&live, &dead, &[0], &[0], &preds) {
        BisimResult::NotBisimilar { distinguishing: Some(w) } => {
            assert_eq!(w.side, "a");
            assert!(
                w.formula.contains("<> true") || w.formula.contains("[] false"),
                "expected liveness/deadlock HML formula, got `{}`",
                w.formula
            );
        }
        other => panic!("expected verified HML witness for live vs dead, got {other:?}"),
    }

    // Direction A=dead, B=live.
    match check_bisim_preds(&dead, &live, &[0], &[0], &preds) {
        BisimResult::NotBisimilar { distinguishing: Some(w) } => {
            assert_eq!(w.side, "a");
            assert_eq!(w.formula, "[] false");
        }
        other => panic!("expected verified HML witness for dead vs live, got {other:?}"),
    }

    // Verify `Label(0)` alone fails `verify_hml_distinguisher`, while `And(Label(0), Not(Deadlock))`
    // succeeds — confirming the exact bug fix.
    assert_eq!(
        verify_hml_distinguisher(&live, &dead, Some(&[0]), Some(&[0]), &HmlFormula::Label(0)),
        None
    );
    let fixed = HmlFormula::And(vec![
        HmlFormula::Label(0),
        HmlFormula::Not(Box::new(HmlFormula::Deadlock)),
    ]);
    assert_eq!(verify_hml_distinguisher(&live, &dead, Some(&[0]), Some(&[0]), &fixed), Some("a"));
}

#[test]
fn regression_mismatched_inputs_and_over_budget_return_undecided_not_false() {
    let g = make_graph(1, vec![vec![0]]);
    // Label length mismatch must return `None` / `Unknown`, NEVER `Some(false)` or `NotBisimilar`.
    assert_eq!(check_completed_simulation(&g, &g, &[0, 1], &[0], false), None);
    assert!(matches!(
        analyze_bisimulation(&g, &g, Some((&[0, 1], &[0]))),
        BisimOutcome::Unknown(_)
    ));

    // Exceeding `MAX_BISIM_STATES` (`1_000_000`) returns `Unknown` cleanly without OOM.
    let half = MAX_BISIM_STATES / 2 + 1;
    let mut big_a =
        ExploredGraph::from_topology(1, vec![1; half], 1, Vec::new(), &vec![Vec::new(); half]);
    big_a.deadlocks = half as u64;
    assert!(matches!(check_bisimulation(&big_a, &big_a, None), BisimResult::Unknown(_)));
}

#[test]
fn scale_bisimulation_and_quotient_simulation_exceed_legacy_ceilings() {
    // 1. 300,000 combined states (100k cycle vs 200k doubled bisimilar cycle -> > legacy 200k cap!).
    let k = 100_000usize;
    let mut succs_a = Vec::with_capacity(k);
    let mut labels_a = Vec::with_capacity(k);
    for i in 0..k {
        succs_a.push(vec![((i + 1) % k) as u32]);
        labels_a.push((i % 8) as u32);
    }
    let ga = make_graph(1, succs_a);

    let k2 = 2 * k;
    let mut succs_b = Vec::with_capacity(k2);
    let mut labels_b = Vec::with_capacity(k2);
    for i in 0..k2 {
        succs_b.push(vec![((i + 1) % k2) as u32]);
        labels_b.push((i % 8) as u32);
    }
    let gb = make_graph(1, succs_b);

    assert!(matches!(
        analyze_bisimulation(&ga, &gb, Some((&labels_a, &labels_b))),
        BisimOutcome::Bisimilar
    ));

    // 2. 1,000,000 combined states (500k + 500k, right at `MAX_BISIM_STATES`!) with shared
    //    label across all states so naive `|A| x |B|` would be 2.5e11 pairs, yet Paige-Tarjan
    //    quotient + lazy watched-support simulation resolves both directions cleanly!
    let n = 500_000usize;
    let mut chain_succs = Vec::with_capacity(n);
    for i in 0..n {
        if i + 1 < n {
            chain_succs.push(vec![(i + 1) as u32]);
        } else {
            chain_succs.push(Vec::new()); // deadlock at state n-1
        }
    }
    let chain = make_graph(1, chain_succs);

    let mut cyc_succs = Vec::with_capacity(n);
    for i in 0..n {
        cyc_succs.push(vec![((i + 1) % n) as u32]);
    }
    let cycle = make_graph(1, cyc_succs);

    let all_zero = vec![0u32; n];
    // `chain` has 500,000 distinct bisimulation classes (distances 0..500k to deadlock!),
    // while `cycle` collapses to 1 bisimulation class!
    let outcome = analyze_bisimulation(&chain, &cycle, Some((&all_zero, &all_zero)));
    let analysis = match outcome {
        BisimOutcome::NotBisimilar(a) => a,
        other => panic!("expected NotBisimilar on 1M-state chain vs cycle, got {other:?}"),
    };
    let quots = analysis.build_quotients().expect("build 1M-state quotients");
    assert_eq!(quots.qa.state_count(), n);
    assert_eq!(quots.qb.state_count(), 1);

    // Strict completed simulation: neither simulates the other (chain deadlocks, cycle doesn't).
    assert_eq!(check_completed_simulation_quotient(&quots.qa, &quots.qb, false), Some(false));
    assert_eq!(check_completed_simulation_quotient(&quots.qb, &quots.qa, false), Some(false));

    // Stuttering completed simulation:
    // - chain (deadlocks at n-1) is NOT simulated by cycle (cycle has no deadlocked state).
    // - cycle (live self-loop on label 0) IS stutter-simulated by chain's initial state 0 via
    //   same-label stuttering `(0, 0) -> (0, 0)`!
    assert_eq!(check_completed_simulation_quotient(&quots.qa, &quots.qb, true), Some(false));
    assert_eq!(check_completed_simulation_quotient(&quots.qb, &quots.qa, true), Some(true));
}

#[test]
fn unlabeled_non_bisim_analysis_refuses_to_build_quotients() {
    let live = make_graph(1, vec![vec![0]]);
    let dead = make_graph(1, vec![vec![]]);
    let analysis = match analyze_bisimulation(&live, &dead, None) {
        BisimOutcome::NotBisimilar(a) => a,
        other => panic!("expected NotBisimilar on unlabeled live vs dead, got {other:?}"),
    };
    assert!(analysis.build_quotients().is_none());
    let witness = analysis
        .synthesize_hml_witness(&[])
        .expect("unlabeled analysis still synthesizes deadlock HML witness");
    assert!(verify_hml_distinguisher(&live, &dead, None, None, &HmlFormula::Deadlock).is_some());
    assert_eq!(witness.side, "a");
    assert_eq!(witness.formula, "<> true");
}

#[test]
fn single_quotient_fallback_and_empty_initial_early_exit() {
    // `try_from_raw` rejects short label slices cleanly without panicking.
    let g = make_graph(1, vec![vec![1], vec![]]);
    assert!(QuotientGraph::try_from_raw(&g, &[0]).is_none());
    let q = QuotientGraph::try_from_raw(&g, &[0, 1]).expect("valid raw quotient");
    assert_eq!(q.state_count(), 2);

    // Empty-initial simulation answers match the formal contract immediately.
    let empty = make_graph(0, vec![]);
    assert_eq!(check_completed_simulation(&empty, &g, &[], &[0, 1], false), Some(true));
    assert_eq!(check_completed_simulation(&g, &empty, &[0, 1], &[], false), Some(false));
    assert_eq!(check_completed_simulation(&empty, &empty, &[], &[], false), Some(true));

    // Empty initial state set in `diff_spock_strs` exits cleanly via the empty-initial path.
    let has_init = "\
struct State { x: 0..=1 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { State { x: 0 } }
}
model m { init = State::init; next = State::next; }
";
    let no_init = "\
struct State { x: 0..=1 }
impl State {
    action init() -> State { require false; State { x: 0 } }
    action next(self) -> State { State { x: 0 } }
}
model m { init = State::init; next = State::next; }
";
    let opts = spock_diff::DiffOptions::default();
    let reports_ab = spock_diff::diff_spock_strs(no_init, has_init, &opts);
    assert_eq!(reports_ab.len(), 1);
    assert_eq!(reports_ab[0].verdict, spock_diff::Verdict::RefinesAB);
    let reports_ba = spock_diff::diff_spock_strs(has_init, no_init, &opts);
    assert_eq!(reports_ba.len(), 1);
    assert_eq!(reports_ba[0].verdict, spock_diff::Verdict::RefinesBA);
}
