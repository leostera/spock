//! CUDA C++ / PTX code generator for `PackedProgram` (RFD0010, NVIDIA GPUs).
//!
//! Shares 100% of expression, write, action, and invariant lowering with `msl.rs` via
//! `emit_body(prog, CodegenTarget::Cuda)`, and emits self-contained header-free CUDA C++
//! (compilable by `libnvrtc`, `clang++ -x cuda --cuda-device-only -nocudainc -nocudalib`,
//! or `nvcc --ptx`) across three 100%-exact-state storage tiers:
//! - **QUOT32 (`total_bits <= 52`, 4 B/slot):** bijective quotient table with 32-bit CAS,
//!   4-way MLP pipelined probing, and lazy L2-resident radix-partitioned scatter/insert.
//! - **INLINE63 (`53..=63` bits, 8 B/slot):** single-kernel native 64-bit `atom.global.cas.b64`
//!   exact table (zero candidates/claim/commit buffers!), with lazy L2-resident scatter/insert.
//! - **SLAB (`total_bits > 63`, arbitrary `W` words):** 3-kernel wait-free exact multi-word
//!   table with 11-bit tag filtering in `seen_table` and full exact verification in `seen_slab`.

use crate::{
    lower::PackedProgram,
    msl::{CodegenTarget, SourceTooLarge, emit_body, within_cap},
};

/// Header-free CUDA/PTX preamble compatible with `clang++ -nocudainc -nocudalib`, `libnvrtc`,
/// and `nvcc --ptx`. Uses inline PTX (`sm_75`+) for atomics, bit ops, and warp shuffles.
pub(crate) const CUDA_PREAMBLE: &str = r#"#ifndef __global__
#define __global__ __attribute__((global))
#endif
#ifndef __device__
#define __device__ __attribute__((device))
#endif

typedef unsigned int uint;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
typedef unsigned long size_t;

struct alignas(8) SpockU2 {
    uint x;
    uint y;
    __device__ inline SpockU2() = default;
    __device__ inline SpockU2(uint a, uint b) : x(a), y(b) {}
};
#define uint2 SpockU2

__device__ static inline uint block_id_x() {
    uint r;
    asm("mov.u32 %0, %%ctaid.x;" : "=r"(r));
    return r;
}
__device__ static inline uint block_dim_x() {
    uint r;
    asm("mov.u32 %0, %%ntid.x;" : "=r"(r));
    return r;
}
__device__ static inline uint thread_id_x() {
    uint r;
    asm("mov.u32 %0, %%tid.x;" : "=r"(r));
    return r;
}
__device__ static inline uint lane_id() {
    uint r;
    asm("mov.u32 %0, %%laneid;" : "=r"(r));
    return r;
}
__device__ static inline uint active_mask() {
    uint r;
    asm volatile("activemask.b32 %0;" : "=r"(r));
    return r;
}
__device__ static inline uint cas32(uint* p, uint cmp, uint val) {
    uint old;
    asm volatile("atom.global.cas.b32 %0, [%1], %2, %3;"
                 : "=r"(old) : "l"(p), "r"(cmp), "r"(val) : "memory");
    return old;
}
__device__ static inline uint64_t cas64(uint64_t* p, uint64_t cmp, uint64_t val) {
    uint64_t old;
    asm volatile("atom.global.cas.b64 %0, [%1], %2, %3;"
                 : "=l"(old) : "l"(p), "l"(cmp), "l"(val) : "memory");
    return old;
}
__device__ static inline uint atomic_add32(uint* p, uint val) {
    uint old;
    asm volatile("atom.global.add.u32 %0, [%1], %2;"
                 : "=r"(old) : "l"(p), "r"(val) : "memory");
    return old;
}
__device__ static inline uint atomic_load32(const uint* p) {
    uint r;
    asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(r) : "l"(p));
    return r;
}
__device__ static inline uint64_t atomic_load64(const uint64_t* p) {
    uint64_t r;
    asm volatile("ld.global.cg.u64 %0, [%1];" : "=l"(r) : "l"(p));
    return r;
}
__device__ static inline void atomic_store32(uint* p, uint val) {
    asm volatile("st.global.cg.u32 [%0], %1;" :: "l"(p), "r"(val) : "memory");
}
__device__ static inline uint popcount(uint x) {
    uint r;
    asm("popc.b32 %0, %1;" : "=r"(r) : "r"(x));
    return r;
}
__device__ static inline uint clz(uint x) {
    uint r;
    asm("clz.b32 %0, %1;" : "=r"(r) : "r"(x));
    return r;
}
__device__ static inline uint ctz(uint x) {
    uint b;
    asm("brev.b32 %0, %1;" : "=r"(b) : "r"(x));
    return clz(b);
}
__device__ static inline uint shfl_down32(uint mask, uint val, uint delta) {
    uint r;
    asm volatile("shfl.sync.down.b32 %0, %1, %2, 31, %3;"
                 : "=r"(r) : "r"(val), "r"(delta), "r"(mask));
    return r;
}
__device__ static inline uint shfl_up32(uint mask, uint val, uint delta) {
    uint r;
    asm volatile("shfl.sync.up.b32 %0, %1, %2, 0, %3;"
                 : "=r"(r) : "r"(val), "r"(delta), "r"(mask));
    return r;
}
__device__ static inline uint shfl_idx32(uint mask, uint val, uint src) {
    uint r;
    asm volatile("shfl.sync.idx.b32 %0, %1, %2, 31, %3;"
                 : "=r"(r) : "r"(val), "r"(src), "r"(mask));
    return r;
}
__device__ static inline uint warp_sum(uint v) {
    uint m = 0xffffffffu;
    v += shfl_down32(m, v, 16u);
    v += shfl_down32(m, v, 8u);
    v += shfl_down32(m, v, 4u);
    v += shfl_down32(m, v, 2u);
    v += shfl_down32(m, v, 1u);
    return shfl_idx32(m, v, 0u);
}
__device__ static inline uint warp_prefix_exclusive_sum(uint v) {
    uint m = 0xffffffffu;
    uint lid = lane_id();
    uint x = v;
    uint t = shfl_up32(m, x, 1u);  if (lid >= 1u)  x += t;
    t = shfl_up32(m, x, 2u);       if (lid >= 2u)  x += t;
    t = shfl_up32(m, x, 4u);       if (lid >= 4u)  x += t;
    t = shfl_up32(m, x, 8u);       if (lid >= 8u)  x += t;
    t = shfl_up32(m, x, 16u);      if (lid >= 16u) x += t;
    return x - v;
}
__device__ static inline uint warp_broadcast_first(uint v) {
    return shfl_idx32(0xffffffffu, v, 0u);
}

"#;

/// Emits complete CUDA C++ source for `prog`: direct, rehash and the partitioned
/// scatter/insert kernels (used once the table exceeds L2). They share one module so
/// clang compiles the model's actions once.
pub fn emit_cuda(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let loop_switch = prog.layout.total_bits <= 63 || prog.actions.len() > 24;
    let mut s = emit_body(prog, CodegenTarget::Cuda, loop_switch)?;
    if prog.layout.total_bits <= 52 {
        s.push_str(CUDA_QUOT32_COMMON);
        s.push_str(CUDA_QUOT32_DIRECT);
        s.push_str(CUDA_QUOT32_SCATTER);
        s.push_str(CUDA_QUOT32_AUX);
    } else if prog.layout.total_bits <= 63 {
        s.push_str(CUDA_INLINE63_COMMON);
        s.push_str(CUDA_INLINE63_DIRECT);
        s.push_str(CUDA_INLINE63_SCATTER);
        s.push_str(CUDA_INLINE63_AUX);
    } else {
        s.push_str(CUDA_SLAB_KERNELS);
    }
    s.push_str(CUDA_NARROW);
    within_cap(s, CodegenTarget::Cuda)
}

/// Record the exact reachable graph and evaluate state and step atoms for the
/// model-independent product and fairness checker.
pub fn emit_cuda_liveness(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let mut s = crate::msl::emit_liveness_body(prog, CodegenTarget::Cuda)?;
    s.push_str(include_str!("cuda/record.cu"));
    within_cap(s, CodegenTarget::Cuda)
}

/// Emits INLINE63 explicitly (rare fallback if QUOT32 overflows probe distance).
pub fn emit_cuda_inline63(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let mut tmp = prog.clone();
    tmp.layout.total_bits = 53;
    emit_cuda(&tmp)
}

/// Emits two-phase exact SLAB kernels explicitly (rare fallback if QUOT32 & INLINE63 overflow).
pub fn emit_cuda_slab(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let loop_switch = prog.actions.len() > 24;
    let mut s = emit_body(prog, CodegenTarget::Cuda, loop_switch)?;
    s.push_str(CUDA_SLAB_KERNELS);
    s.push_str(CUDA_NARROW);
    within_cap(s, CodegenTarget::Cuda)
}

// One block owns both frontiers, so a block barrier also orders complete
// levels. The host caps the frontier using the flat action count: even if
// every action fires, one thread is available for each candidate and winner.
const CUDA_NARROW: &str = r#"
__device__ inline void narrow_sync() {
    asm volatile("bar.sync 0;" ::: "memory");
}

extern "C" __global__ void narrow_levels(
    NarrowState* a, NarrowState* b, NarrowSlot* table,
    uint* slab, uint* candidates, uint* slots, uint* sids,
    Status* status, Params params, uint steps, uint max_frontier)
{
    uint levels = 0u;
    uint wins = 0u;
    for (uint step = 0u; step < steps; ++step) {
#ifdef NARROW_SLAB
        expand_slab(a, slab, candidates, status, params);
        narrow_sync();
        uint expand_fault = atomic_load32(&status->fault_kind);
        narrow_sync();
        if (expand_fault) break;
        params.cand_count = atomic_load32(&status->cand_count);
        claim_slab(candidates, table, slab, slots, sids, b, status, params);
        narrow_sync();
        if (atomic_load32(&status->fault_kind)) break;
        commit_slab(table, slots, sids, status);
#else
        expand_direct(a, table, b, status, params);
#endif
        narrow_sync();
        if (atomic_load32(&status->fault_kind)) break;
        uint n = atomic_load32(&status->next_count);
        params.frontier_len = n;
        if (n == 0u) break;
        ++levels;
        wins += n;
        if (n > max_frontier) break;
        params.seen_count += n;
        NarrowState* tmp = a;
        a = b;
        b = tmp;
        // All lanes must finish reading n before lane zero clears it.
        narrow_sync();
        if (thread_id_x() == 0u) {
            atomic_store32(&status->next_count, 0u);
            atomic_store32(&status->cand_count, 0u);
        }
        narrow_sync();
    }
    narrow_sync();
    if (thread_id_x() == 0u) {
        status->batch_flen = params.frontier_len;
        status->batch_wins = wins;
        status->next_count = levels;
    }
}
"#;

const CUDA_QUOT32_COMMON: &str = r#"__device__ inline uint64_t biject_b(uint2 s) {
    uint64_t x = (uint64_t(s.x) | (uint64_t(s.y) << 32u)) & STATE_MASK;
    x = (x ^ (x >> BIJ_S1)) & STATE_MASK;
    x = (x * 0xbf58476d1ce4e5b9ULL) & STATE_MASK;
    x = (x ^ (x >> BIJ_S2)) & STATE_MASK;
    x = (x * 0x94d049bb133111ebULL) & STATE_MASK;
    x = (x ^ (x >> BIJ_S1)) & STATE_MASK;
    x = (x + 0x9e3779b97f4a7c15ULL) & STATE_MASK;
    return x;
}

__device__ inline uint2 pack_u2(const uint* s) {
    return uint2(s[0], (STATE_WORDS > 1u) ? s[1] : 0u);
}

__device__ inline void unpack_u2(uint2 v, uint* s) {
    s[0] = v.x;
    if (STATE_WORDS > 1u) s[1] = v.y;
}

__device__ inline bool quot32_finish_probe(
    uint* seen_table,
    uint home,
    uint qshift,
    uint pmask,
    uint max_disp,
    uint e0,
    bool& overflowed)
{
    uint entry0 = qshift | 1u;
    if (e0 == entry0) return false;
    if (e0 == 0u) {
        uint obs = 0u;
        if (cas_empty(&seen_table[home], entry0, obs)) return true;
        if (obs == entry0) return false;
    }
    uint part_base = home & ~pmask;
    uint local_home = home & pmask;
    for (uint d = 1u; d < max_disp; ++d) {
        uint slot = part_base | ((local_home + d) & pmask);
        uint entry = qshift | (d + 1u);
        uint cur_e = atomic_load32(&seen_table[slot]);
        if (cur_e == entry) return false;
        if (cur_e == 0u) {
            uint obs = 0u;
            if (cas_empty(&seen_table[slot], entry, obs)) return true;
            if (obs == entry) return false;
        }
    }
    overflowed = true;
    return false;
}
"#;

const CUDA_QUOT32_DIRECT: &str = r#"struct Quot32DirectSink {
    uint*   seen_table;
    uint2*  frontier_out;
    Status* status;
    uint    tmask;
    uint    pmask;
    uint    tk;
    uint    dbits;
    uint    max_disp;
    uint    front_out_base;
    uint    cand_cap;

    uint2   p_nv[4];
    uint    p_home[4];
    uint    p_qshift[4];
    uint    pn;

    uint2   batch[4];
    uint    bn;

    __device__ __attribute__((noinline)) void flush_pending(uint& flags, bool& aborted) {
        uint es[4];
        es[0] = atomic_load32(&seen_table[p_home[0]]);
        if (pn > 1u) es[1] = atomic_load32(&seen_table[p_home[1]]);
        if (pn > 2u) es[2] = atomic_load32(&seen_table[p_home[2]]);
        if (pn > 3u) es[3] = atomic_load32(&seen_table[p_home[3]]);

        for (uint i = 0u; i < pn; ++i) {
            bool ovf = false;
            bool is_new = quot32_finish_probe(
                seen_table, p_home[i], p_qshift[i], pmask, max_disp, es[i], ovf);
            if (ovf) {
                record_fault(status, 7u, 0u);
                aborted = true;
                break;
            }
            if (is_new) {
                int inv = check_invariants_u2(p_nv[i], flags);
                if (flags != 0u) {
                    record_fault(status, fault_code_for(flags), 0u);
                    aborted = true;
                    break;
                }
                if (inv >= 0) {
                    record_fault(status, 1u, uint(inv));
                    aborted = true;
                    break;
                }
                batch[bn++] = p_nv[i];
                if (bn == 4u) {
                    uint base = atomic_add32(&status->next_count, 4u);
                    uint out_i = front_out_base + base;
                    if (out_i + 4u <= cand_cap) {
                        frontier_out[out_i]      = batch[0];
                        frontier_out[out_i + 1u] = batch[1];
                        frontier_out[out_i + 2u] = batch[2];
                        frontier_out[out_i + 3u] = batch[3];
                    } else {
                        record_fault(status, 6u, 0u);
                    }
                    bn = 0u;
                }
            }
        }
        pn = 0u;
    }

    __device__ inline void emit(const uint* next, uint& flags, bool& aborted) {
        uint2 nv = pack_u2(next);
        uint64_t h = biject_b(nv);
        p_nv[pn]     = nv;
        p_home[pn]   = uint(h) & tmask;
        p_qshift[pn] = uint(h >> tk) << dbits;
        pn += 1u;
        if (pn == 4u) flush_pending(flags, aborted);
    }

    __device__ inline void finish(uint& flags, bool& aborted) {
        if (!aborted && pn > 0u) flush_pending(flags, aborted);
    }
};

typedef uint2 NarrowState;
typedef uint NarrowSlot;
__device__ inline void expand_direct(
    const uint2* frontier_in,
    uint*        seen_table,
    uint2*       frontier_out,
    Status*      status,
    Params       params)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    uint local_gen = 0u;
    Quot32DirectSink sink;
    sink.seen_table     = seen_table;
    sink.frontier_out   = frontier_out;
    sink.status         = status;
    sink.tmask          = params.table_mask;
    sink.pmask          = params.part_mask;
    sink.tk             = params.table_k;
    sink.dbits          = params.disp_bits;
    uint md_raw         = (1u << params.disp_bits) - 1u;
    sink.max_disp       = md_raw < 512u ? md_raw : 512u;
    sink.front_out_base = params.front_out_base;
    sink.cand_cap       = params.cand_cap;
    sink.pn             = 0u;
    sink.bn             = 0u;

    if (gid < params.frontier_len) {
        uint cur[STATE_WORDS];
        unpack_u2(frontier_in[params.frontier_base + gid], cur);
        run_actions(cur, status, local_gen, sink);
    }

    uint bn = sink.bn;
    uint lane_off = warp_prefix_exclusive_sum(bn);
    uint sg_new = warp_sum(bn);
    uint sg_base = 0u;
    if (lane_id() == 0u && sg_new > 0u) {
        sg_base = atomic_add32(&status->next_count, sg_new);
    }
    sg_base = warp_broadcast_first(sg_base);
    if (bn > 0u) {
        uint base = params.front_out_base + sg_base + lane_off;
        if (base + bn <= params.cand_cap) {
            for (uint i = 0u; i < bn; ++i) frontier_out[base + i] = sink.batch[i];
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    uint sg_gen = warp_sum(local_gen);
    if (lane_id() == 0u && sg_gen > 0u) {
        uint prev = atomic_add32(&status->gen_lo, sg_gen);
        if (prev + sg_gen < prev) atomic_add32(&status->gen_hi, 1u);
    }
}

extern "C" __global__ void expand_and_insert(
    const uint2* frontier_in,
    uint*        seen_table,
    uint2*       frontier_out,
    Status*      status,
    Params       params)
{
    expand_direct(frontier_in, seen_table, frontier_out, status, params);
}
"#;

const CUDA_QUOT32_SCATTER: &str = r#"struct Quot32ScatterSink {
    uint2*  scatter_buf;
    uint*   bucket_counts;
    Status* status;
    uint    pk;
    uint    np_mask;
    uint    scap;

    __device__ inline void emit(const uint* next, uint&, bool&) {
        uint2 nv = pack_u2(next);
        uint64_t h = biject_b(nv);
        uint b = uint(h >> pk) & np_mask;
        uint pos = atomic_add32(&bucket_counts[b << 4u], 1u);
        if (pos < scap) {
            scatter_buf[size_t(b) * size_t(scap) + size_t(pos)] = nv;
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    __device__ inline void finish(uint&, bool&) {}
};

extern "C" __global__ void expand_scatter(
    const uint2* frontier_in,
    uint2*       scatter_buf,
    uint*        bucket_counts,
    Status*      status,
    Params       params)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    uint local_gen = 0u;
    if (gid < params.frontier_len) {
        uint cur[STATE_WORDS];
        unpack_u2(frontier_in[params.frontier_base + gid], cur);
        Quot32ScatterSink sink;
        sink.scatter_buf   = scatter_buf;
        sink.bucket_counts = bucket_counts;
        sink.status        = status;
        sink.pk            = params.part_k;
        sink.np_mask       = params.num_parts_mask;
        sink.scap          = params.slice_cap;
        run_actions(cur, status, local_gen, sink);
    }

    uint sg_gen = warp_sum(local_gen);
    if (lane_id() == 0u && sg_gen > 0u) {
        uint prev = atomic_add32(&status->gen_lo, sg_gen);
        if (prev + sg_gen < prev) atomic_add32(&status->gen_hi, 1u);
    }
}

extern "C" __global__ void insert_partitions(
    const uint2* scatter_buf,
    const uint*  bucket_counts,
    uint*        seen_table,
    uint2*       frontier_out,
    Status*      status,
    Params       params)
{
    uint b = block_id_x() / params.tgs_per_part;
    uint local_tg = block_id_x() - b * params.tgs_per_part;
    uint cnt = bucket_counts[b << 4u];
    uint tgs = block_dim_x();
    uint tid = thread_id_x();
    uint stride = params.tgs_per_part * tgs;
    uint i = local_tg * tgs + tid;
    size_t slice_base = size_t(b) * size_t(params.slice_cap);

    uint tmask = params.table_mask;
    uint pmask = params.part_mask;
    uint tk = params.table_k;
    uint dbits = params.disp_bits;
    uint md_raw = (1u << dbits) - 1u;
    uint max_disp = md_raw < 512u ? md_raw : 512u;
    uint flags = 0u;
    uint2 batch[4];
    uint bn = 0u;

    for (; i < cnt; i += stride) {
        if (atomic_load32(&status->fault_kind) != 0u) break;
        uint2 nv = scatter_buf[slice_base + size_t(i)];
        uint64_t h = biject_b(nv);
        uint home = uint(h) & tmask;
        uint qshift = uint(h >> tk) << dbits;
        uint e0 = atomic_load32(&seen_table[home]);
        bool ovf = false;
        bool is_new = quot32_finish_probe(seen_table, home, qshift, pmask, max_disp, e0, ovf);
        if (ovf) {
            record_fault(status, 7u, 0u);
            break;
        }
        if (is_new) {
            int inv = check_invariants_u2(nv, flags);
            if (flags != 0u) {
                record_fault(status, fault_code_for(flags), 0u);
                break;
            }
            if (inv >= 0) {
                record_fault(status, 1u, uint(inv));
                break;
            }
            batch[bn++] = nv;
            if (bn == 4u) {
                uint base = atomic_add32(&status->next_count, 4u);
                uint out_i = params.front_out_base + base;
                if (out_i + 4u <= params.cand_cap) {
                    frontier_out[out_i]      = batch[0];
                    frontier_out[out_i + 1u] = batch[1];
                    frontier_out[out_i + 2u] = batch[2];
                    frontier_out[out_i + 3u] = batch[3];
                } else {
                    record_fault(status, 6u, 0u);
                }
                bn = 0u;
            }
        }
    }

    // All threads in the block reach here (no early return above!) so warp scan is safe.
    uint lane_off = warp_prefix_exclusive_sum(bn);
    uint sg_new = warp_sum(bn);
    uint sg_base = 0u;
    if (lane_id() == 0u && sg_new > 0u) {
        sg_base = atomic_add32(&status->next_count, sg_new);
    }
    sg_base = warp_broadcast_first(sg_base);
    if (bn > 0u) {
        uint base = params.front_out_base + sg_base + lane_off;
        if (base + bn <= params.cand_cap) {
            for (uint j = 0u; j < bn; ++j) frontier_out[base + j] = batch[j];
        } else {
            record_fault(status, 6u, 0u);
        }
    }
}
"#;

const CUDA_QUOT32_AUX: &str = r#"extern "C" __global__ void rehash_table(
    const uint* old_table,
    uint*       new_table,
    Status*     status,
    Params      params)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    if (gid >= params.seen_count) return;
    uint e = old_table[gid];
    if (e == 0u) return;
    uint old_db = params.disp_bits;
    uint old_dmask = (1u << old_db) - 1u;
    uint disp = (e & old_dmask) - 1u;
    uint old_pmask = params.part_mask;
    uint home = (gid & ~old_pmask) | ((gid - disp) & old_pmask);
    uint64_t quot = uint64_t(e >> old_db);
    uint64_t h = (quot << params.table_k) | uint64_t(home);
    uint new_home = uint(h) & params.new_mask;
    uint new_pmask = params.new_part_mask;
    uint new_pbase = new_home & ~new_pmask;
    uint new_lhome = new_home & new_pmask;
    uint new_db = params.new_disp_bits;
    uint new_md_raw = (1u << new_db) - 1u;
    uint new_max_disp = new_md_raw < 1024u ? new_md_raw : 1024u;
    uint new_qshift = uint(h >> params.new_k) << new_db;
    for (uint nd = 0u; nd < new_max_disp; ++nd) {
        uint slot = new_pbase | ((new_lhome + nd) & new_pmask);
        uint ne = new_qshift | (nd + 1u);
        uint obs = 0u;
        if (cas_empty(&new_table[slot], ne, obs)) return;
    }
    record_fault(status, 7u, 0u);
}
"#;

// ============================================================================
// Tier 2 (53..=63 bits): INLINE63 — single-kernel native 64-bit atomic CAS!
// ============================================================================

const CUDA_INLINE63_COMMON: &str = r#"__device__ inline uint hash_u2(uint2 s) {
    uint64_t x = uint64_t(s.x) | (uint64_t(s.y) << 32u);
    x ^= x >> 30u;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27u;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31u;
    return uint(x);
}

__device__ inline uint2 pack_u2(const uint* s) {
    return uint2(s[0], (STATE_WORDS > 1u) ? s[1] : 0u);
}

__device__ inline void unpack_u2(uint2 v, uint* s) {
    s[0] = v.x;
    if (STATE_WORDS > 1u) s[1] = v.y;
}

__device__ inline uint64_t pack_i63(uint2 s) {
    return (uint64_t(s.x) | (uint64_t(s.y) << 32u)) | 0x8000000000000000ULL;
}

__device__ inline uint2 unpack_i63(uint64_t key) {
    uint64_t raw = key & 0x7FFFFFFFFFFFFFFFULL;
    return uint2(uint(raw), uint(raw >> 32u));
}

__device__ inline bool inline63_finish_probe(
    uint64_t* seen_table,
    uint home,
    uint64_t key,
    uint pmask,
    uint64_t e0,
    bool& ovf)
{
    if (e0 == key) return false;
    if (e0 == 0ULL) {
        uint64_t prev = cas64(&seen_table[home], 0ULL, key);
        if (prev == 0ULL) return true;
        if (prev == key) return false;
    }
    uint part_base = home & ~pmask;
    uint local_home = home & pmask;
    uint max_d = pmask < 511u ? pmask : 511u;
    for (uint d = 1u; d <= max_d; ++d) {
        uint slot = part_base | ((local_home + d) & pmask);
        uint64_t cur_e = atomic_load64(&seen_table[slot]);
        if (cur_e == key) return false;
        if (cur_e == 0ULL) {
            uint64_t prev = cas64(&seen_table[slot], 0ULL, key);
            if (prev == 0ULL) return true;
            if (prev == key) return false;
        }
    }
    // P0-W: NEVER silently report "seen" when a partition exhausts all slots!
    ovf = true;
    return false;
}
"#;

const CUDA_INLINE63_DIRECT: &str = r#"struct Inline63DirectSink {
    uint64_t* seen_table;
    uint2*    frontier_out;
    Status*   status;
    uint      tmask;
    uint      pmask;
    uint      front_out_base;
    uint      cand_cap;

    uint2     p_nv[4];
    uint      p_home[4];
    uint64_t  p_key[4];
    uint      pn;

    uint2     batch[4];
    uint      bn;

    __device__ __attribute__((noinline)) void flush_pending(uint& flags, bool& aborted) {
        uint64_t es[4];
        es[0] = atomic_load64(&seen_table[p_home[0]]);
        if (pn > 1u) es[1] = atomic_load64(&seen_table[p_home[1]]);
        if (pn > 2u) es[2] = atomic_load64(&seen_table[p_home[2]]);
        if (pn > 3u) es[3] = atomic_load64(&seen_table[p_home[3]]);

        for (uint i = 0u; i < pn; ++i) {
            bool ovf = false;
            bool is_new = inline63_finish_probe(seen_table, p_home[i], p_key[i], pmask, es[i], ovf);
            if (ovf) {
                record_fault(status, 7u, 0u);
                aborted = true;
                break;
            }
            if (is_new) {
                int inv = check_invariants_u2(p_nv[i], flags);
                if (flags != 0u) {
                    record_fault(status, fault_code_for(flags), 0u);
                    aborted = true;
                    break;
                }
                if (inv >= 0) {
                    record_fault(status, 1u, uint(inv));
                    aborted = true;
                    break;
                }
                batch[bn++] = p_nv[i];
                if (bn == 4u) {
                    uint base = atomic_add32(&status->next_count, 4u);
                    uint out_i = front_out_base + base;
                    if (out_i + 4u <= cand_cap) {
                        frontier_out[out_i]      = batch[0];
                        frontier_out[out_i + 1u] = batch[1];
                        frontier_out[out_i + 2u] = batch[2];
                        frontier_out[out_i + 3u] = batch[3];
                    } else {
                        record_fault(status, 6u, 0u);
                    }
                    bn = 0u;
                }
            }
        }
        pn = 0u;
    }

    __device__ inline void emit(const uint* next, uint& flags, bool& aborted) {
        uint2 nv = pack_u2(next);
        p_nv[pn]   = nv;
        p_home[pn] = hash_u2(nv) & tmask;
        p_key[pn]  = pack_i63(nv);
        pn += 1u;
        if (pn == 4u) flush_pending(flags, aborted);
    }

    __device__ inline void finish(uint& flags, bool& aborted) {
        if (!aborted && pn > 0u) flush_pending(flags, aborted);
    }
};

typedef uint2 NarrowState;
typedef uint64_t NarrowSlot;
__device__ inline void expand_direct(
    const uint2* frontier_in,
    uint64_t*    seen_table,
    uint2*       frontier_out,
    Status*      status,
    Params       params)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    uint local_gen = 0u;
    Inline63DirectSink sink;
    sink.seen_table     = seen_table;
    sink.frontier_out   = frontier_out;
    sink.status         = status;
    sink.tmask          = params.table_mask;
    sink.pmask          = params.part_mask;
    sink.front_out_base = params.front_out_base;
    sink.cand_cap       = params.cand_cap;
    sink.pn             = 0u;
    sink.bn             = 0u;

    if (gid < params.frontier_len) {
        uint cur[STATE_WORDS];
        unpack_u2(frontier_in[params.frontier_base + gid], cur);
        run_actions(cur, status, local_gen, sink);
    }

    uint bn = sink.bn;
    uint lane_off = warp_prefix_exclusive_sum(bn);
    uint sg_new = warp_sum(bn);
    uint sg_base = 0u;
    if (lane_id() == 0u && sg_new > 0u) {
        sg_base = atomic_add32(&status->next_count, sg_new);
    }
    sg_base = warp_broadcast_first(sg_base);
    if (bn > 0u) {
        uint base = params.front_out_base + sg_base + lane_off;
        if (base + bn <= params.cand_cap) {
            for (uint i = 0u; i < bn; ++i) frontier_out[base + i] = sink.batch[i];
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    uint sg_gen = warp_sum(local_gen);
    if (lane_id() == 0u && sg_gen > 0u) {
        uint prev = atomic_add32(&status->gen_lo, sg_gen);
        if (prev + sg_gen < prev) atomic_add32(&status->gen_hi, 1u);
    }
}

extern "C" __global__ void expand_and_insert_i63(
    const uint2* frontier_in,
    uint64_t*    seen_table,
    uint2*       frontier_out,
    Status*      status,
    Params       params)
{
    expand_direct(frontier_in, seen_table, frontier_out, status, params);
}
"#;

const CUDA_INLINE63_SCATTER: &str = r#"struct Inline63ScatterSink {
    uint2*  scatter_buf;
    uint*   bucket_counts;
    Status* status;
    uint    pk;
    uint    np_mask;
    uint    scap;

    __device__ inline void emit(const uint* next, uint&, bool&) {
        uint2 nv = pack_u2(next);
        uint h = hash_u2(nv);
        uint b = (h >> pk) & np_mask;
        uint pos = atomic_add32(&bucket_counts[b << 4u], 1u);
        if (pos < scap) {
            scatter_buf[size_t(b) * size_t(scap) + size_t(pos)] = nv;
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    __device__ inline void finish(uint&, bool&) {}
};

extern "C" __global__ void expand_scatter_i63(
    const uint2* frontier_in,
    uint2*       scatter_buf,
    uint*        bucket_counts,
    Status*      status,
    Params       params)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    uint local_gen = 0u;
    if (gid < params.frontier_len) {
        uint cur[STATE_WORDS];
        unpack_u2(frontier_in[params.frontier_base + gid], cur);
        Inline63ScatterSink sink;
        sink.scatter_buf   = scatter_buf;
        sink.bucket_counts = bucket_counts;
        sink.status        = status;
        sink.pk            = params.part_k;
        sink.np_mask       = params.num_parts_mask;
        sink.scap          = params.slice_cap;
        run_actions(cur, status, local_gen, sink);
    }

    uint sg_gen = warp_sum(local_gen);
    if (lane_id() == 0u && sg_gen > 0u) {
        uint prev = atomic_add32(&status->gen_lo, sg_gen);
        if (prev + sg_gen < prev) atomic_add32(&status->gen_hi, 1u);
    }
}

extern "C" __global__ void insert_partitions_i63(
    const uint2* scatter_buf,
    const uint*  bucket_counts,
    uint64_t*    seen_table,
    uint2*       frontier_out,
    Status*      status,
    Params       params)
{
    uint b = block_id_x() / params.tgs_per_part;
    uint local_tg = block_id_x() - b * params.tgs_per_part;
    uint cnt = bucket_counts[b << 4u];
    uint tgs = block_dim_x();
    uint tid = thread_id_x();
    uint stride = params.tgs_per_part * tgs;
    uint i = local_tg * tgs + tid;
    size_t slice_base = size_t(b) * size_t(params.slice_cap);

    uint tmask = params.table_mask;
    uint pmask = params.part_mask;
    uint flags = 0u;
    uint2 batch[4];
    uint bn = 0u;

    for (; i < cnt; i += stride) {
        if (atomic_load32(&status->fault_kind) != 0u) break;
        uint2 nv = scatter_buf[slice_base + size_t(i)];
        uint home = hash_u2(nv) & tmask;
        uint64_t key = pack_i63(nv);
        uint64_t e0 = atomic_load64(&seen_table[home]);
        bool ovf = false;
        bool is_new = inline63_finish_probe(seen_table, home, key, pmask, e0, ovf);
        if (ovf) {
            record_fault(status, 7u, 0u);
            break;
        }
        if (is_new) {
            int inv = check_invariants_u2(nv, flags);
            if (flags != 0u) {
                record_fault(status, fault_code_for(flags), 0u);
                break;
            }
            if (inv >= 0) {
                record_fault(status, 1u, uint(inv));
                break;
            }
            batch[bn++] = nv;
            if (bn == 4u) {
                uint base = atomic_add32(&status->next_count, 4u);
                uint out_i = params.front_out_base + base;
                if (out_i + 4u <= params.cand_cap) {
                    frontier_out[out_i]      = batch[0];
                    frontier_out[out_i + 1u] = batch[1];
                    frontier_out[out_i + 2u] = batch[2];
                    frontier_out[out_i + 3u] = batch[3];
                } else {
                    record_fault(status, 6u, 0u);
                }
                bn = 0u;
            }
        }
    }

    uint lane_off = warp_prefix_exclusive_sum(bn);
    uint sg_new = warp_sum(bn);
    uint sg_base = 0u;
    if (lane_id() == 0u && sg_new > 0u) {
        sg_base = atomic_add32(&status->next_count, sg_new);
    }
    sg_base = warp_broadcast_first(sg_base);
    if (bn > 0u) {
        uint base = params.front_out_base + sg_base + lane_off;
        if (base + bn <= params.cand_cap) {
            for (uint j = 0u; j < bn; ++j) frontier_out[base + j] = batch[j];
        } else {
            record_fault(status, 6u, 0u);
        }
    }
}
"#;

const CUDA_INLINE63_AUX: &str = r#"extern "C" __global__ void rehash_table_i63(
    const uint64_t* old_table,
    uint64_t*       new_table,
    Status*         status,
    Params          params)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    if (gid >= params.seen_count) return;
    uint64_t key = old_table[gid];
    if (key == 0ULL) return;
    uint2 nv = unpack_i63(key);
    uint home = hash_u2(nv) & params.new_mask;
    uint pmask = params.new_part_mask;
    uint pbase = home & ~pmask;
    uint lhome = home & pmask;
    uint max_d = pmask < 1023u ? pmask : 1023u;
    for (uint d = 0u; d <= max_d; ++d) {
        uint slot = pbase | ((lhome + d) & pmask);
        if (cas64(&new_table[slot], 0ULL, key) == 0ULL) return;
    }
    record_fault(status, 7u, 0u);
}
"#;

// ============================================================================
// Tier 3 (> 63 bits): SLAB — 3-kernel wait-free exact multi-word table!
//   Table entry (32-bit uint):
//     0                         = empty
//     0x80000000 | cand_idx     = uncommitted claim in `candidates`
//     (h2 << 24) | (sid + 1)    = wait, use flat slab_idx (28 bits -> 268M states in 11 GiB VRAM)
//       actually: 0x00000001..0x7FFFFFFF -> sid + 1 directly (up to 2.14B exact states!).
// ============================================================================

const CUDA_SLAB_KERNELS: &str = r#"struct SlabExpandSink {
    uint*   candidates;
    Status* status;
    uint    cand_cap;

    __device__ __attribute__((noinline)) void emit(const uint* next, uint&, bool&) {
        uint am = active_mask();
        uint lid = lane_id();
        uint rank = popcount(am & ((1u << lid) - 1u));
        uint count = popcount(am);
        uint leader = ctz(am);
        uint base = 0u;
        if (lid == leader) {
            base = atomic_add32(&status->cand_count, count);
        }
        base = shfl_idx32(am, base, leader);
        uint ci = base + rank;
        if (ci < cand_cap) {
            size_t off = size_t(ci) * size_t(STATE_WORDS);
            for (uint w = 0u; w < STATE_WORDS; ++w) candidates[off + w] = next[w];
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    __device__ inline void finish(uint&, bool&) {}
};

#define NARROW_SLAB 1
typedef uint NarrowState;
typedef uint NarrowSlot;
__device__ inline void expand_slab(
    const uint* frontier_in,
    const uint* seen_slab,
    uint*       candidates,
    Status*     status,
    Params      params)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    uint local_gen = 0u;
    if (gid < params.frontier_len) {
        uint sid = frontier_in[params.frontier_base + gid];
        size_t off = size_t(sid) * size_t(STATE_WORDS);
        uint cur[STATE_WORDS];
        for (uint w = 0u; w < STATE_WORDS; ++w) cur[w] = seen_slab[off + w];

        SlabExpandSink sink;
        sink.candidates = candidates;
        sink.status     = status;
        sink.cand_cap   = params.cand_cap;
        run_actions(cur, status, local_gen, sink);
    }

    uint sg_gen = warp_sum(local_gen);
    if (lane_id() == 0u && sg_gen > 0u) {
        uint prev = atomic_add32(&status->gen_lo, sg_gen);
        if (prev + sg_gen < prev) atomic_add32(&status->gen_hi, 1u);
    }
}

extern "C" __global__ void expand_frontier(
    const uint* frontier_in,
    const uint* seen_slab,
    uint*       candidates,
    Status*     status,
    Params      params)
{
    expand_slab(frontier_in, seen_slab, candidates, status, params);
}

__device__ inline void claim_slab(
    const uint* candidates,
    uint*       seen_table,
    uint*       seen_slab,
    uint*       winner_slots,
    uint*       winner_sids,
    uint*       frontier_out,
    Status*     status,
    Params      params)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    if (gid >= params.cand_count) return;

    size_t coff = size_t(gid) * size_t(STATE_WORDS);
    uint c[STATE_WORDS];
    for (uint w = 0u; w < STATE_WORDS; ++w) c[w] = candidates[coff + w];

    uint mask = params.table_mask;
    uint slot = hash_state(c) & mask;
    uint claim_tag = 0x80000000u | gid;
    bool won = false;
    bool found_dup = false;
    uint win_slot = 0u;

    uint max_probe = mask < 511u ? mask : 511u;
    for (uint probe = 0u; probe <= max_probe; ++probe) {
        uint entry = atomic_load32(&seen_table[slot]);
        if (entry == 0u) {
            uint obs = 0u;
            if (cas_empty(&seen_table[slot], claim_tag, obs)) {
                won = true;
                win_slot = slot;
                break;
            }
            entry = obs;
        }
        if ((entry & 0x80000000u) != 0u) {
            size_t ooff = size_t(entry & 0x7FFFFFFFu) * size_t(STATE_WORDS);
            bool eq = true;
            for (uint w = 0u; w < STATE_WORDS; ++w) {
                if (candidates[ooff + w] != c[w]) { eq = false; break; }
            }
            if (eq) { found_dup = true; break; }
        } else {
            size_t ooff = size_t(entry - 1u) * size_t(STATE_WORDS);
            bool eq = true;
            for (uint w = 0u; w < STATE_WORDS; ++w) {
                if (seen_slab[ooff + w] != c[w]) { eq = false; break; }
            }
            if (eq) { found_dup = true; break; }
        }
        slot = (slot + 1u) & mask;
    }
    if (!won && !found_dup) {
        record_fault(status, 7u, 0u);
    }

    if (won) {
        // Divergent-safe single-instruction warp ballot aggregation (sm_75+).
        uint am = active_mask();
        uint lid = lane_id();
        uint lane_off = popcount(am & ((1u << lid) - 1u));
        uint sg_wins = popcount(am);
        uint first_lane = ctz(am);
        uint wi_base = 0u;
        if (lid == first_lane) {
            wi_base = atomic_add32(&status->next_count, sg_wins);
        }
        wi_base = shfl_idx32(am, wi_base, first_lane);
        uint wi = wi_base + lane_off;
        uint sid = params.seen_count + wi;
        uint out_i = params.front_out_base + wi;

        if (wi < params.slice_cap && out_i < params.cand_cap && sid < params.new_k) {
            size_t dst = size_t(sid) * size_t(STATE_WORDS);
            for (uint w = 0u; w < STATE_WORDS; ++w) seen_slab[dst + w] = c[w];
            winner_slots[wi] = win_slot;
            winner_sids[wi]  = sid + 1u;
            frontier_out[out_i] = sid;
        } else {
            record_fault(status, 6u, 0u);
        }

        uint flags = 0u;
        int inv = check_invariants(c, flags);
        if (flags != 0u) {
            record_fault(status, fault_code_for(flags), 0u);
        } else if (inv >= 0) {
            record_fault(status, 1u, uint(inv));
        }
    }
}

extern "C" __global__ void claim_candidates(
    const uint* candidates,
    uint*       seen_table,
    uint*       seen_slab,
    uint*       winner_slots,
    uint*       winner_sids,
    uint*       frontier_out,
    Status*     status,
    Params      params)
{
    claim_slab(candidates, seen_table, seen_slab, winner_slots, winner_sids, frontier_out, status, params);
}

__device__ inline void commit_slab(
    uint*       seen_table,
    const uint* winner_slots,
    const uint* winner_sids,
    Status*     status)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    uint n = atomic_load32(&status->next_count);
    if (gid >= n) return;
    seen_table[winner_slots[gid]] = winner_sids[gid];
}

extern "C" __global__ void commit_winners(
    uint*       seen_table,
    const uint* winner_slots,
    const uint* winner_sids,
    Status*     status)
{
    commit_slab(seen_table, winner_slots, winner_sids, status);
}

extern "C" __global__ void rehash_table(
    const uint* old_table,
    const uint* seen_slab,
    uint*       new_table,
    Status*     status,
    Params      params)
{
    uint gid = block_id_x() * block_dim_x() + thread_id_x();
    if (gid >= params.seen_count) return;
    uint entry = old_table[gid];
    if (entry == 0u) return;
    uint sid = entry - 1u;
    size_t off = size_t(sid) * size_t(STATE_WORDS);
    uint s[STATE_WORDS];
    for (uint w = 0u; w < STATE_WORDS; ++w) s[w] = seen_slab[off + w];
    uint mask = params.new_mask;
    uint slot = hash_state(s) & mask;
    uint max_probe = mask < 1023u ? mask : 1023u;
    for (uint probe = 0u; probe <= max_probe; ++probe) {
        uint obs = 0u;
        if (cas_empty(&new_table[slot], entry, obs)) return;
        slot = (slot + 1u) & mask;
    }
    record_fault(status, 7u, 0u);
}
"#;
