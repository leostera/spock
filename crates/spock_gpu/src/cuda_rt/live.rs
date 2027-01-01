//! Level-synchronous CUDA recording. Dense state ids are assigned in discovery
//! order, so BFS frontiers are contiguous ranges of the packed state buffer.
//! Only counters and faults return to the host. All three edge arrays stay on
//! the device until the last liveness obligation is decided.

use super::*;
use crate::lower::PackedLiveness;

mod scc;

#[derive(Clone, Copy)]
struct Deferred<'a> {
    program: &'a PackedProgram,
    module: &'a CudaMod<'a>,
    states: CuDevicePtr,
}

struct Graph<'a> {
    // Only model-specific fairness kernels need the original packed states.
    deferred: Option<Deferred<'a>>,
    n_init: usize,
    seen_count: usize,
    edge_count: usize,
    state_bits: &'a CudaBuf<'a>,
    edge_src: &'a CudaBuf<'a>,
    edge_dst: &'a CudaBuf<'a>,
    edge_bits: &'a CudaBuf<'a>,
    level_edge_ranges: &'a [(usize, usize)],
    depth: u32,
    generated: u64,
}

// Mirrored in cuda/record.cu. During claim, slot bit 31 denotes a
// candidate. Committed slots hold the dense state id plus one.
#[repr(C)]
#[derive(Clone, Copy)]
struct LiveTable {
    states: CuDevicePtr,
    slots: CuDevicePtr,
    status: CuDevicePtr,
    mask: u32,
    count: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct LiveChunk {
    src: CuDevicePtr,
    dst: CuDevicePtr,
    bits: CuDevicePtr,
    candidates: CuDevicePtr,
    pending: CuDevicePtr,
    lo: u32,
    len: u32,
    edge_base: u32,
    limit: u32,
}

impl LiveTable {
    fn dispatch<T: Copy>(
        mut self,
        ctx: &CudaCtx,
        kernel: CuFunction,
        threads: u32,
        mut arg: T,
    ) -> Result<(), String> {
        let mut args = [ptr::from_mut(&mut self).cast(), ptr::from_mut(&mut arg).cast()];
        ctx.launch(kernel, threads.div_ceil(BLOCK_THREADS), BLOCK_THREADS, &mut args)
    }
}

fn bytes(count: usize, words: usize) -> Result<usize, String> {
    count
        .checked_mul(words)
        .and_then(|n| n.checked_mul(4))
        .ok_or_else(|| "CUDA liveness buffer size overflow".to_owned())
}

/// Grow a buffer without copying its unused tail. Scratch buffers need no copy.
fn reserve<'a>(
    ctx: &'a CudaCtx,
    buf: &mut CudaBuf<'a>,
    used: usize,
    required: usize,
) -> Result<(), String> {
    if required > buf.len {
        let next = ctx.alloc(required.max(buf.len.saturating_mul(2)))?;
        next.copy_from_dev(buf, used)?;
        *buf = next;
    }
    Ok(())
}

fn rehash(
    ctx: &CudaCtx,
    kernel: CuFunction,
    mut table: LiveTable,
    status: &CudaBuf<'_>,
) -> Result<(), String> {
    let mut args = [ptr::from_mut(&mut table).cast()];
    ctx.launch(kernel, table.count.div_ceil(BLOCK_THREADS), BLOCK_THREADS, &mut args)?;
    ctx.sync()?;
    if status.download_pod::<StatusWords>()?.fault_kind != 0 {
        return Err("duplicate states while building CUDA liveness table".to_owned());
    }
    Ok(())
}

/// The recording module [`run`] compiles first for `prog`.
pub(super) fn recording_source(prog: &PackedProgram) -> Result<String, String> {
    let live = prog.liveness.as_ref().ok_or("missing CUDA liveness plan")?;
    let mut source = crate::cuda::emit_cuda_liveness(prog)?;
    if live.defers_fairness() {
        scc::append_fair(&mut source)?;
        source = crate::msl::within_cap(source, crate::msl::CodegenTarget::Cuda)?;
    }
    Ok(source)
}

pub(super) fn run(
    ctx: &CudaCtx,
    prog: &PackedProgram,
    init: &crate::Initial<'_>,
    init_generated: u64,
    budget: &mut std::time::Duration,
    prepared: Option<(PtxImage, std::time::Duration)>,
) -> Result<(PackedOutcome, GpuStats), String> {
    let live = prog.liveness.as_ref().ok_or("missing CUDA liveness plan")?;
    let w = prog.layout.words;
    let n_init = init.len();
    if n_init == 0 {
        return Ok((
            PackedOutcome::Ok { distinct: 0, generated: init_generated, depth: 0 },
            GpuStats::default(),
        ));
    }
    if n_init >= 1 << 31 || w == 0 {
        return Err("invalid CUDA liveness initial state layout or count".to_owned());
    }
    let prior_clang = prepared.as_ref().map_or(std::time::Duration::ZERO, |(_, clang)| *clang);
    let defer = live.defers_fairness();
    let compile_start = Instant::now();
    let source = recording_source(prog)?;
    let (module, pending_scc) = scc::compile_recording(ctx, &source, budget, prepared)?;
    let f_expand = module.func("live_expand")?;
    let f_claim = module.func("live_claim")?;
    let f_commit = module.func("live_commit")?;
    let f_rehash = module.func("live_rehash")?;
    let f_label = module.func("live_label")?;
    let mut stats = GpuStats {
        compile_ms: (compile_start.elapsed() + prior_clang).as_secs_f64() * 1e3,
        state_words: w,
        flat_actions: prog.actions.len(),
        max_tg_expand: BLOCK_THREADS as usize,
        ..GpuStats::default()
    };
    let start = Instant::now();
    let status = ctx.alloc_zeroed(mem::size_of::<StatusWords>())?;
    let mut states = ctx.alloc(bytes(n_init.max(4096), w)?)?;
    match init {
        crate::Initial::Words(words) if w == 1 => states.upload_slice(words)?,
        crate::Initial::Rows(rows) if rows.iter().all(|s| s.len() == w) => {
            states.upload_slice(&rows.concat())?;
        }
        _ => return Err("invalid CUDA liveness initial state width".to_owned()),
    }
    let capacity =
        (2 * n_init).max(8192).checked_next_power_of_two().ok_or("CUDA live table too large")?;
    let mut slots = ctx.alloc_zeroed(bytes(capacity, 1)?)?;
    let mut table = LiveTable {
        states: states.ptr,
        slots: slots.ptr,
        status: status.ptr,
        mask: checked_u32(slots.len / 4 - 1, "CUDA live table mask")?,
        count: n_init as u32,
    };
    rehash(ctx, f_rehash, table, &status)?;

    let [mut src, mut dst, mut bits] = [ctx.alloc(4)?, ctx.alloc(4)?, ctx.alloc(4)?];
    let mut candidates = ctx.alloc(4)?;
    let mut pending = ctx.alloc(4)?;
    let mut edges = 0usize;
    let mut generated = init_generated;
    let mut levels = Vec::new();
    let mut frontier_lo = 0usize;
    // Every flattened action emits at most once per parent. This bounds the
    // 32-bit per-chunk counters and every scratch write, even for duplicates.
    let fanout = prog.actions.len().max(1);
    let parent_limit = ((1 << 20) / fanout).max(1);
    while frontier_lo < table.count as usize {
        let frontier_hi = table.count as usize;
        stats.levels += 1;
        let level_start = edges;
        for lo in (frontier_lo..frontier_hi).step_by(parent_limit) {
            let len = (frontier_hi - lo).min(parent_limit);
            let limit = len.checked_mul(fanout).ok_or("CUDA live candidate count overflow")?;
            let max_edges = edges
                .checked_add(limit)
                .filter(|&n| n < 1 << 31)
                .ok_or("CUDA liveness graph exceeds 31-bit edge limit")?;
            let t = Instant::now();
            for buf in [&mut src, &mut dst, &mut bits] {
                reserve(ctx, buf, bytes(edges, 1)?, bytes(max_edges, 1)?)?;
            }
            reserve(ctx, &mut candidates, 0, bytes(limit, w)?)?;
            reserve(ctx, &mut pending, 0, bytes(limit, 4)?)?;
            stats.grow_ms += t.elapsed().as_secs_f64() * 1e3;
            let chunk = LiveChunk {
                src: src.ptr,
                dst: dst.ptr,
                bits: bits.ptr,
                candidates: candidates.ptr,
                pending: pending.ptr,
                lo: lo as u32,
                len: len as u32,
                edge_base: edges as u32,
                limit: limit as u32,
            };
            let t = Instant::now();
            status.zero_all()?;
            table.dispatch(ctx, f_expand, chunk.len, chunk)?;
            ctx.sync()?;
            let st = status.download_pod::<StatusWords>()?;
            stats.expand_ms += t.elapsed().as_secs_f64() * 1e3;
            if st.cand_count > st.next_count
                || st.next_count > st.gen_lo
                || st.gen_lo > chunk.limit
                || st.fault_kind == 6
            {
                return Err("CUDA liveness recording exceeded the flat action bound".to_owned());
            }
            if let Some(out) = decode_fault(prog, st, stats.levels) {
                stats.bfs_ms = start.elapsed().as_secs_f64() * 1e3;
                return Ok((out, stats));
            }
            generated = generated
                .checked_add(u64::from(st.gen_lo))
                .ok_or("CUDA generated count overflow")?;
            edges += st.next_count as usize;
            if st.cand_count == 0 {
                continue;
            }

            // Reserve for all misses winning. Even a burst of novel states
            // cannot fill the open-addressed table or exhaust the state slab.
            let needed = (table.count as usize)
                .checked_add(st.cand_count as usize)
                .filter(|&n| n < 1 << 31)
                .ok_or("CUDA liveness graph exceeds 31-bit state limit")?;
            let t = Instant::now();
            reserve(ctx, &mut states, bytes(table.count as usize, w)?, bytes(needed, w)?)?;
            table.states = states.ptr;
            stats.grow_ms += t.elapsed().as_secs_f64() * 1e3;
            if needed > slots.len / 8 {
                let t = Instant::now();
                let capacity =
                    (2 * needed).checked_next_power_of_two().ok_or("CUDA live table too large")?;
                slots = ctx.alloc_zeroed(bytes(capacity, 1)?)?;
                table.slots = slots.ptr;
                table.mask = checked_u32(capacity - 1, "CUDA live table mask")?;
                rehash(ctx, f_rehash, table, &status)?;
                stats.rehashes += 1;
                stats.rehash_ms += t.elapsed().as_secs_f64() * 1e3;
            }
            let t = Instant::now();
            table.dispatch(ctx, f_claim, st.cand_count, chunk)?;
            table.dispatch(ctx, f_commit, st.cand_count, chunk)?;
            ctx.sync()?;
            let result = status.download_pod::<StatusWords>()?;
            stats.claim_ms += t.elapsed().as_secs_f64() * 1e3;
            if let Some(out) = decode_fault(prog, result, stats.levels) {
                stats.bfs_ms = start.elapsed().as_secs_f64() * 1e3;
                return Ok((out, stats));
            }
            if result.batch_wins > st.cand_count {
                return Err("CUDA liveness invalid winner count".to_owned());
            }
            table.count += result.batch_wins;
        }
        if edges > level_start {
            levels.push((level_start, edges));
        }
        frontier_lo = frontier_hi;
    }

    stats.slab_cap = states.len / 4 / w;
    stats.table_cap = slots.len / 4;
    drop((slots, candidates, pending));
    let labels = ctx.alloc(bytes(table.count as usize, 1)?)?;
    status.zero_all()?;
    table.dispatch(ctx, f_label, table.count, labels.ptr)?;
    ctx.sync()?;
    if let Some(out) = decode_fault(prog, status.download_pod()?, stats.levels) {
        stats.bfs_ms = start.elapsed().as_secs_f64() * 1e3;
        return Ok((out, stats));
    }
    let deferred = defer.then_some(Deferred { program: prog, module: &module, states: states.ptr });
    if !defer {
        drop(states);
    }
    let graph = Graph {
        deferred,
        n_init,
        seen_count: table.count as usize,
        edge_count: edges,
        state_bits: &labels,
        edge_src: &src,
        edge_dst: &dst,
        edge_bits: &bits,
        level_edge_ranges: &levels,
        depth: stats.levels,
        generated,
    };
    if std::env::var_os("SPOCK_CUDA_DEBUG").is_some() {
        eprintln!(
            "[cuda_rt] live states={} generated={} edges={} levels={} record+eval={:.1}ms",
            table.count,
            generated,
            edges,
            stats.levels,
            start.elapsed().as_secs_f64() * 1e3
        );
    }
    let budget_before = *budget;
    let outcome = scc::run(ctx, live, graph, budget, pending_scc)?;
    let scc_compile = budget_before.saturating_sub(*budget).as_secs_f64() * 1e3;
    stats.compile_ms += scc_compile;
    stats.bfs_ms = (start.elapsed().as_secs_f64() * 1e3 - scc_compile).max(0.);
    Ok((
        outcome.unwrap_or(PackedOutcome::Ok {
            distinct: u64::from(table.count),
            generated,
            depth: stats.levels,
        }),
        stats,
    ))
}
