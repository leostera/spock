//! CUDA product reachability and accepting SCCs with weak and strong fairness.
//! All graph-sized structures stay on the device. Only the four control words
//! (changed, active, violation, edge count) cross back between batches.

use std::{mem, ptr, time::Duration};

use super::super::{BLOCK_THREADS, CuDevicePtr, CudaBuf, CudaCtx, CudaMod, PtxImage, checked_u32};
use super::{Graph, PackedLiveness};
use crate::{
    eval::PackedOutcome,
    live_scc::{LiveSccParams, RECURRENCE_ROUNDS, build_scc_params, recurrence_params},
};

mod kernels;
#[cfg(test)]
mod tests;
use kernels::Buffers;

pub(super) fn append_fair(source: &mut String) -> Result<(), String> {
    kernels::append_fair(source)
}

struct Search<'a> {
    ctx: &'a CudaCtx,
    module: &'a CudaMod<'a>,
    ctrl: &'a CudaBuf<'a>,
    buffers: Buffers,
    params: LiveSccParams,
    deferred: Option<super::Deferred<'a>>,
    cross_stutter: bool,
}

impl Search<'_> {
    fn launch(&mut self, kernel: &str, count: u32) -> Result<(), String> {
        if count == 0 {
            return Ok(());
        }
        // The driver copies both repr(C) values into this launch's argument
        // block. The graph and scratch allocations live through the readback.
        let mut args =
            [ptr::from_mut(&mut self.buffers).cast(), ptr::from_mut(&mut self.params).cast()];
        let module = match (self.deferred, kernel) {
            (Some(d), "live_scc_check_edges" | "live_fair_states" | "live_possible_acceptance") => {
                d.module
            }
            _ => self.module,
        };
        self.ctx.launch(
            module.func(kernel)?,
            count.div_ceil(BLOCK_THREADS),
            BLOCK_THREADS,
            &mut args,
        )
    }

    fn control(&self) -> Result<[u32; 4], String> {
        self.ctx.sync()?;
        self.ctrl.download_pod()
    }

    /// Run monotone updates in batches on the same stream. A last sweep with no
    /// writes certifies a fixed point, including cross-automaton stutters.
    fn propagate(
        &mut self,
        edges: &str,
        stutter: &str,
        edge_count: u32,
        batch: usize,
    ) -> Result<(), String> {
        if edge_count == 0 && !self.cross_stutter {
            return Ok(());
        }
        loop {
            for pass in 0..batch {
                // Earlier changes have already reached this sweep on the same
                // stream. Count only its edge and stutter writes together.
                if pass + 1 == batch {
                    self.ctrl.zero_all()?;
                }
                self.launch(edges, edge_count)?;
                if self.cross_stutter {
                    self.launch(stutter, self.params.n_states)?;
                }
            }
            if self.control()?[0] == 0 {
                return Ok(());
            }
        }
    }

    fn reach(&mut self, levels: &[(usize, usize)]) -> Result<(), String> {
        self.launch("live_scc_seed", self.params.n_verts)?;
        if self.buffers.n_init == self.params.n_states
            && self.buffers.initial_mask.count_ones() == self.params.n_auto
        {
            return Ok(());
        }
        // Sweep BFS levels in order once, then close over all edges. The
        // reach kernel uses n_active_edges as the start of its edge slice.
        let total = self.params.n_edges;
        if self.cross_stutter {
            self.launch("live_scc_reach_stutter", self.params.n_states)?;
        }
        for &(lo, hi) in levels {
            if lo > hi || hi > total as usize {
                return Err("invalid CUDA liveness level edge range".to_owned());
            }
            self.params.n_active_edges = lo as u32;
            self.params.n_edges = hi as u32;
            self.launch("live_scc_reach_edges", (hi - lo) as u32)?;
        }
        self.params.n_active_edges = 0;
        self.params.n_edges = total;
        self.propagate("live_scc_reach_edges", "live_scc_reach_stutter", total, 2)
    }

    /// Stuttering self-loops contribute to both degrees even though they
    /// cannot propagate marks, colors or reachability.
    fn trim(&mut self) -> Result<bool, String> {
        loop {
            self.ctrl.zero_all()?;
            self.launch("live_scc_trim_clear", self.params.n_verts)?;
            self.launch("live_scc_trim_edges", self.params.n_edges)?;
            self.launch("live_scc_trim_stutter", self.params.n_states)?;
            self.launch("live_scc_trim_apply", self.params.n_verts)?;
            let [changed, active, _, _] = self.control()?;
            if changed == 0 || active == 0 {
                return Ok(active != 0);
            }
        }
    }

    fn accepting_cycle(&mut self, graph: &Graph<'_>) -> Result<Option<PackedOutcome>, String> {
        self.ctrl.zero_all()?;
        self.launch("live_scc_compact_edges_init", self.params.n_edges)?;
        let mut edges = self.control()?[3];
        if edges > self.params.n_edges {
            return Err("CUDA liveness edge compaction overflow".to_owned());
        }
        // A compact list only shrinks. Allocate the second half of the
        // ping-pong pair for the edges actually retained by trimming.
        let scratch = self.ctx.alloc(super::bytes(edges as usize, 1)?)?;
        self.buffers.act_edges = scratch.ptr;
        loop {
            mem::swap(&mut self.buffers.act_edges, &mut self.buffers.out_edges);
            self.params.n_active_edges = edges;
            let verts = self.params.n_verts;
            self.launch("live_scc_init_round", verts)?;
            // On large active lists a redundant sweep costs more than a
            // control read. Reconsider after each round of edge compaction.
            let batch = if edges >= 1 << 18 { 1 } else { 6 };
            self.propagate("live_scc_fwd_edges", "live_scc_fwd_stutter", edges, batch)?;
            self.launch("live_scc_mark_roots", verts)?;
            self.propagate("live_scc_bwd_edges", "live_scc_bwd_stutter", edges, batch)?;

            // Retire finished components. If a strong fairness clause has
            // enabled vertices but no internal witness, prune those vertices
            // and search the remaining subcomponents again.
            self.ctrl.zero_all()?;
            if self.deferred.is_some() {
                let params = self.params;
                self.params = params.summary();
                self.launch("live_scc_check_verts", verts)?;
                self.params = params;
                self.launch("live_fair_states", params.n_states)?;
            } else {
                self.launch("live_scc_check_verts", verts)?;
            }
            self.launch("live_scc_check_edges", edges)?;
            self.launch("live_scc_decide", verts)?;
            self.launch("live_scc_advance", verts)?;
            self.launch("live_scc_compact_edges", edges)?;
            // Propagation has finished. This batch reserves ctrl[0] for
            // deferred predicate faults, which take priority over a lasso.
            let [fault_kind, active, violation, next] = self.control()?;
            if fault_kind != 0 {
                let d = self.deferred.ok_or("unexpected CUDA SCC fault")?;
                let status = super::StatusWords { fault_kind, ..Default::default() };
                return Ok(super::decode_fault(d.program, status, graph.depth));
            }
            if next > edges {
                return Err("CUDA liveness edge list grew during compaction".to_owned());
            }
            if violation != 0 || active == 0 {
                return Ok((violation != 0).then_some(PackedOutcome::LivenessViolation {
                    distinct: graph.seen_count as u64,
                    generated: graph.generated,
                    depth: graph.depth,
                }));
            }
            edges = next;
        }
    }
}

/// Only clang and disk I/O run on the worker. Loading PTX requires the
/// checking thread's CUDA context and can wait until BFS has succeeded.
pub(super) struct Pending {
    source: String,
    image: Option<Result<super::PtxImage, String>>,
}

pub(super) fn compile_recording<'a>(
    ctx: &'a CudaCtx,
    recording: &str,
    budget: &mut Duration,
    prepared: Option<(PtxImage, Duration)>,
) -> Result<(CudaMod<'a>, Pending), String> {
    let source = kernels::source()?;
    // Resolve the check's thread-local cache policy before spawning. The
    // generic SCC kernels are independent of the model-specific recording.
    let cache = super::ptx_cache_dir();
    let (major, minor) = (ctx.sm_major, ctx.sm_minor);
    let deadline = std::time::Instant::now() + *budget;
    let (module, image) = std::thread::scope(|scope| {
        let src = &source;
        let worker = std::thread::Builder::new()
            .name("spock-scc-ptx".into())
            .spawn_scoped(scope, move || {
                super::compile_cuda_to_ptx(src, major, minor, deadline, cache, true)
            })
            .ok();
        let (module, _, _, _) = super::super::load_or_compile(ctx, recording, budget, prepared)?;
        // Both compilers share a wall-clock budget. Charge only the wait
        // beyond the recording compile, and fall back to serial on spawn failure.
        let wait = std::time::Instant::now();
        let image = worker.and_then(|w| w.join().ok());
        *budget = budget.saturating_sub(wait.elapsed());
        Ok::<_, String>((module, image))
    })?;
    Ok((module, Pending { source, image }))
}

pub(super) fn run(
    ctx: &CudaCtx,
    live: &PackedLiveness,
    graph: Graph<'_>,
    budget: &mut Duration,
    pending: Pending,
) -> Result<Option<PackedOutcome>, String> {
    let image = pending.image.transpose()?.map(|image| (image, Duration::ZERO));
    let (module, _, _, _) = super::load_or_compile(ctx, &pending.source, budget, image)?;
    check_graph(ctx, &module, live, graph)
}

fn check_graph(
    ctx: &CudaCtx,
    module: &CudaMod<'_>,
    live: &PackedLiveness,
    graph: Graph<'_>,
) -> Result<Option<PackedOutcome>, String> {
    let states = checked_u32(graph.seen_count, "CUDA liveness states")?;
    let edges = checked_u32(graph.edge_count, "CUDA liveness edges")?;
    let n_init = checked_u32(graph.n_init, "CUDA initial states")?;
    let ctrl = ctx.alloc_zeroed(16)?;
    if let Some(params) = recurrence_params(live, graph.n_init, graph.seen_count, graph.edge_count)?
    {
        let start = std::time::Instant::now();
        // Each dispatch extends incoming paths by one non-stuttering edge.
        // The final mask includes all acceptance sets a recurring state
        // could meet, even when the only fair suffix is pure stuttering.
        let ranks = ctx.alloc_zeroed(super::bytes(graph.seen_count, 1)?)?;
        let buffers = Buffers {
            states: graph.deferred.map_or(0, |d| d.states),
            edge_src: graph.edge_src.ptr,
            edge_dst: graph.edge_dst.ptr,
            state_bits: graph.state_bits.ptr,
            rev_mark: ranks.ptr,
            ctrl: ctrl.ptr,
            ..Buffers::default()
        };
        let mut paths = Search {
            ctx,
            module,
            ctrl: &ctrl,
            buffers,
            params,
            deferred: graph.deferred,
            cross_stutter: false,
        };
        for round in 1..=RECURRENCE_ROUNDS {
            paths.params.n_active_edges = round;
            paths.launch("live_path_step", edges)?;
        }
        paths.launch("live_possible_acceptance", states)?;
        let possible = paths.control()?[0];
        if std::env::var_os("SPOCK_CUDA_DEBUG").is_some() {
            eprintln!(
                "[cuda_rt] recurrence={:.1}ms possible={possible:#x} required={:#x}",
                start.elapsed().as_secs_f64() * 1e3,
                params.all_acc_mask
            );
        }
        // A missing set rules out acceptance. If all sets survive, the
        // original graph still needs full SCC decomposition and fairness.
        if possible != params.all_acc_mask {
            return Ok(None);
        }
    }
    let out_edges = ctx.alloc(super::bytes(graph.edge_count, 1)?)?;
    for part in &live.parts {
        let params = build_scc_params(part, states, edges)?;
        if params.n_verts == 0 || part.automaton.initial.is_empty() {
            continue;
        }
        let mut initial_mask = 0u32;
        for &q in &part.automaton.initial {
            initial_mask |= 1u32 << q;
        }
        let cross_stutter = (0..params.n_auto as usize)
            .any(|q| params.q_stutter_ok[q] != 0 && params.q_next_mask[q] & !(1u32 << q) != 0);
        let bytes = super::bytes(params.n_verts as usize, 1)?;
        let wf_bytes = if params.n_wf > 0 { bytes } else { 4 };
        let sf_bytes = if params.n_sf > 0 { bytes } else { 4 };
        let active = ctx.alloc(bytes)?;
        let label = ctx.alloc(bytes)?;
        let color = ctx.alloc(bytes)?;
        let rev_mark = ctx.alloc(bytes)?;
        let scc_count = ctx.alloc(bytes)?;
        let scc_acc = ctx.alloc(bytes)?;
        let scc_wf_dis = ctx.alloc(wf_bytes)?;
        let scc_wf_tk = ctx.alloc(wf_bytes)?;
        let scc_sf_en = ctx.alloc(sf_bytes)?;
        let scc_sf_tk = ctx.alloc(sf_bytes)?;
        let scc_cycle = ctx.alloc(bytes)?;
        let scc_prune_sf = ctx.alloc(sf_bytes)?;
        let buffers = Buffers {
            states: graph.deferred.map_or(0, |d| d.states),
            edge_src: graph.edge_src.ptr,
            edge_dst: graph.edge_dst.ptr,
            edge_bits: graph.edge_bits.ptr,
            state_bits: graph.state_bits.ptr,
            active: active.ptr,
            label: label.ptr,
            color: color.ptr,
            rev_mark: rev_mark.ptr,
            scc_count: scc_count.ptr,
            scc_acc: scc_acc.ptr,
            scc_wf_dis: scc_wf_dis.ptr,
            scc_wf_tk: scc_wf_tk.ptr,
            scc_sf_en: scc_sf_en.ptr,
            scc_sf_tk: scc_sf_tk.ptr,
            scc_cycle: scc_cycle.ptr,
            scc_prune_sf: scc_prune_sf.ptr,
            act_edges: 0, // first compaction writes out_edges, then we swap
            out_edges: out_edges.ptr,
            ctrl: ctrl.ptr,
            n_init,
            initial_mask,
        };
        let mut search = Search {
            ctx,
            module,
            ctrl: &ctrl,
            buffers,
            params,
            deferred: graph.deferred,
            cross_stutter,
        };
        search.reach(graph.level_edge_ranges)?;
        if search.trim()?
            && let Some(outcome) = search.accepting_cycle(&graph)?
        {
            return Ok(Some(outcome));
        }
    }
    Ok(None)
}
