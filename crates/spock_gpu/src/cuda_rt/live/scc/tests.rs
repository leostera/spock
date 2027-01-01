//! Exercise the device verdict directly. CPU replay or a CPU fallback would
//! hide missing fairness and product-graph transitions in these fixtures.

use super::*;
use spock_engine::{LiveAutomaton, LiveFair, LiveLiteral, LivePart};

#[test]
fn cuda_source_binds_shared_kernels_without_metal_attributes() {
    let source = kernels::source().unwrap();
    for entry in [
        "live_scc_reach_edges",
        "live_scc_decide",
        "live_scc_advance",
        "live_path_step",
        "live_possible_acceptance",
    ] {
        assert!(source.contains(&format!("__global__ void {entry}(Buffers b, LiveSccParams sp)")));
    }
    assert!(!source.contains("[[buffer("));
    assert!(!source.contains("[[thread_position_in_grid]]"));
    assert!(!source.contains("metal_stdlib"));
}

fn load(ctx: &CudaCtx) -> CudaMod<'_> {
    let _scope = crate::CacheScope::enter(None);
    let mut budget = Duration::from_secs(20);
    super::super::compile_and_load(ctx, &kernels::source().unwrap(), &mut budget).unwrap().0
}

fn accepting(
    ctx: &CudaCtx,
    module: &CudaMod<'_>,
    part: LivePart,
    n_init: usize,
    states: &[u32],
    edges: &[(u32, u32, u32)],
) -> bool {
    let upload = |words: &[u32]| {
        let buf = ctx.alloc(size_of_val(words)).unwrap();
        buf.upload_slice(words).unwrap();
        buf
    };
    let bits = upload(states);
    let src = upload(&edges.iter().map(|e| e.0).collect::<Vec<_>>());
    let dst = upload(&edges.iter().map(|e| e.1).collect::<Vec<_>>());
    let labels = upload(&edges.iter().map(|e| e.2).collect::<Vec<_>>());
    let graph = Graph {
        deferred: None,
        n_init,
        seen_count: states.len(),
        edge_count: edges.len(),
        state_bits: &bits,
        edge_src: &src,
        edge_dst: &dst,
        edge_bits: &labels,
        level_edge_ranges: &[(0, edges.len())],
        depth: 1,
        generated: 1 + edges.len() as u64,
    };
    let live = PackedLiveness {
        state_preds: vec![],
        step_preds: vec![],
        deferred_states: 0,
        deferred_steps: 0,
        parts: vec![part],
    };
    match check_graph(ctx, module, &live, graph).unwrap() {
        Some(PackedOutcome::LivenessViolation { .. }) => true,
        None => false,
        other => panic!("unexpected raw CUDA result {other:?}"),
    }
}

fn part() -> LivePart {
    LivePart {
        name: "test".to_owned(),
        automaton: LiveAutomaton {
            initial: vec![0],
            labels: vec![vec![]],
            next: vec![vec![0]],
            accepting: vec![vec![true]],
        },
        fair: vec![],
    }
}

fn fairness(bit: u32, strong: bool) -> LiveFair {
    LiveFair { strong, enabled: bit, enabled_positive: true, taken: bit, taken_positive: true }
}

#[test]
#[ignore = "requires an NVIDIA GPU and CUDA-capable clang++"]
fn cuda_fairness_and_recurrent_subcomponents() {
    let ctx = CudaCtx::new().unwrap();
    let module = load(&ctx);
    let mut p = part();
    p.fair = vec![fairness(0, false)];
    // A stutter is fair exactly when the obligation is disabled.
    assert!(accepting(&ctx, &module, p.clone(), 1, &[0], &[]));
    assert!(!accepting(&ctx, &module, p.clone(), 1, &[1], &[]));

    // The only witness is in a partial warp in a second block.
    let mut parallel = vec![(0, 1, 0); BLOCK_THREADS as usize];
    parallel.push((1, 0, 1));
    assert!(accepting(&ctx, &module, p.clone(), 1, &[1, 1], &parallel));
    // The second action rules out stuttering. Weak fairness of the first
    // action holds at state 1, but strong fairness must remove state 0.
    p.fair.push(fairness(1, false));
    let cycle = [(0, 1, 2), (1, 0, 2)];
    assert!(accepting(&ctx, &module, p.clone(), 1, &[3, 2], &cycle));
    p.fair[0].strong = true;
    assert!(!accepting(&ctx, &module, p.clone(), 1, &[3, 2], &cycle));
    // After pruning, 1 <-> 2 is still a fair cycle.
    assert!(accepting(
        &ctx,
        &module,
        p,
        1,
        &[3, 2, 2],
        &[(0, 1, 2), (1, 0, 2), (1, 2, 2), (2, 1, 2)]
    ));
}

#[test]
#[ignore = "requires an NVIDIA GPU and CUDA-capable clang++"]
fn cuda_product_requires_reachable_acceptance_and_stutter_closure() {
    let ctx = CudaCtx::new().unwrap();
    let module = load(&ctx);
    let mut p = part();
    p.automaton.labels = vec![
        vec![LiveLiteral { step: true, pred: 0, positive: true, stutter: Some(false) }],
        vec![],
    ];
    p.automaton.next = vec![vec![1], vec![1]];
    p.automaton.accepting = vec![vec![false, true]];
    assert!(!accepting(&ctx, &module, p.clone(), 1, &[0, 0], &[(0, 1, 0)]));
    assert!(accepting(&ctx, &module, p.clone(), 1, &[0, 0], &[(0, 1, 1)]));
    // No real edges. A cross-automaton stutter must visit both acceptance sets.
    p.automaton.labels[0].clear();
    p.automaton.accepting.push(vec![true, false]);
    assert!(!accepting(&ctx, &module, p.clone(), 1, &[0], &[]));
    p.automaton.next[1] = vec![0];
    assert!(accepting(&ctx, &module, p, 1, &[0], &[]));
}

#[test]
#[ignore = "requires an NVIDIA GPU and CUDA-capable clang++"]
fn recurrence_filter_retains_fair_stutters_and_cycles() {
    let ctx = CudaCtx::new().unwrap();
    let module = load(&ctx);
    let mut p = part();
    p.fair = vec![fairness(0, false)];
    p.automaton.labels[0].push(LiveLiteral { step: false, pred: 1, positive: true, stutter: None });

    // Every state is initial. Bit 0 is the enabled predicate. A violation
    // requires an infinite path within the states matching bit 1.
    const N: usize = 4096;
    let mut states = vec![3; N];
    states[N - 1] = 0;
    let mut edges: Vec<_> = (0..N as u32 - 1).map(|s| (s, N as u32 - 1, 1)).collect();
    assert!(!accepting(&ctx, &module, p.clone(), N, &states, &edges));

    // A disabled state admits an accepting stutter, even with no predecessors.
    states[0] = 2;
    edges[0].2 = 0;
    assert!(accepting(&ctx, &module, p.clone(), N, &states, &edges));

    // A long transient survives the filter but fails the exact SCC check.
    states[0] = 3;
    for i in 0..RECURRENCE_ROUNDS {
        edges[i as usize] = (i, i + 1, 1);
    }
    assert!(!accepting(&ctx, &module, p.clone(), N, &states, &edges));
    // Closing the path produces a fair accepting cycle.
    edges[RECURRENCE_ROUNDS as usize] = (RECURRENCE_ROUNDS, 0, 1);
    assert!(accepting(&ctx, &module, p, N, &states, &edges));
}
