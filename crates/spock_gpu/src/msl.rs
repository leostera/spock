//! Metal Shading Language (MSL 3.2) code generator for `PackedProgram` (RFD0010).
//!
//! Emits a self-contained `.metal` compute library implementing:
//! - exact bitfield read/write helpers with range & signed-overflow checking,
//! - split `enabled_mask` + `build_action` (single shared emit path, zero GPU I-cache blowup),
//! - 4 wait-free, SIMT-deadlock-free 100%-exact-state BFS kernels (`expand_frontier`,
//!   `claim_candidates`, `commit_winners`, `rehash_table`) using only 32-bit `atomic_uint` CAS.

use spock_ir::{
    RationalOp,
    float::{FloatOp, FloatType},
};

use crate::source::Source;

use crate::{
    cuda::CUDA_PREAMBLE,
    lower::{
        FieldWrite, PBinOp, PExpr, PackedProgram, PreStep, ScalarKind, StateRef, VarRanges,
        count_action_nodes, value_range,
    },
};

/// Largest MSL or CUDA source handed to a GPU compiler. Compile time grows with the source, and a
/// program past this runs on the CPU; emission stops as soon as the source passes it (P1-V).
pub const MAX_SOURCE_BYTES: usize = 8 * 1024 * 1024;

/// Emission stopped because the source passed [`MAX_SOURCE_BYTES`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceTooLarge {
    /// `"MSL"` or `"CUDA"`.
    pub language: &'static str,
    /// Bytes emitted when emission stopped.
    pub bytes: usize,
}

impl std::fmt::Display for SourceTooLarge {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "generated {} passed the GPU compile cap of {MAX_SOURCE_BYTES} bytes (stopped at {} bytes)",
            self.language, self.bytes
        )
    }
}

impl From<SourceTooLarge> for String {
    fn from(e: SourceTooLarge) -> String {
        e.to_string()
    }
}

/// `s`, unless it has passed [`MAX_SOURCE_BYTES`].
pub(crate) fn within_cap(s: String, target: CodegenTarget) -> Result<String, SourceTooLarge> {
    check_cap(&s, target)?;
    Ok(s)
}

fn check_cap(s: &str, target: CodegenTarget) -> Result<(), SourceTooLarge> {
    if s.len() > MAX_SOURCE_BYTES {
        let language = match target {
            CodegenTarget::Msl => "MSL",
            CodegenTarget::Cuda => "CUDA",
        };
        return Err(SourceTooLarge { language, bytes: s.len() });
    }
    Ok(())
}

/// Target GPU shading/compute language for shared `PackedProgram` body codegen.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CodegenTarget {
    Msl,
    Cuda,
}

/// Emits complete Metal Shading Language source for `prog`.
///
/// For QUOT32 (`total_bits <= 52`), emits ONLY the direct + rehash + prep kernels (a single
/// instantiation of `run_actions`). Partitioned `expand_scatter` + `insert_partitions` are
/// emitted lazily via [`emit_msl_quot32_scatter`] only when a model grows past 64 MiB.
pub fn emit_msl(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let loop_switch = prog.layout.total_bits <= 62
        || prog.actions.len() > 48
        || (prog.actions.len() > 32 && prog.layout.words >= 8);
    let mut s = emit_body(prog, CodegenTarget::Msl, loop_switch)?;
    if prog.layout.total_bits <= 52 {
        s.push_str(QUOT32_COMMON);
        s.push_str(QUOT32_DIRECT_KERNELS);
        s.push_str(QUOT32_AUX_KERNELS);
    } else if prog.layout.total_bits <= 62 {
        s.push_str(INLINE62_COMMON);
        s.push_str(INLINE62_DIRECT_KERNELS);
        s.push_str(INLINE62_AUX_KERNELS);
    } else {
        s.push_str(SLAB_FLAT_KERNELS);
    }
    within_cap(s, CodegenTarget::Msl)
}

/// Emits the 2048-partition paged SLC-resident SLAB kernels lazily when a SLAB model exceeds 4M states.
pub fn emit_msl_slab_partitioned(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let loop_switch = prog.actions.len() > 48;
    let mut s = emit_body(prog, CodegenTarget::Msl, loop_switch)?;
    s.push_str(SLAB_KERNELS);
    within_cap(s, CodegenTarget::Msl)
}

/// Emits exact-state dense atomic bitmap kernels for 1-word models with `total_bits <= 28`
/// (at most 32 MiB bitmap, zero hashing/probing/rehashing, 4-byte frontiers).
pub fn emit_msl_dense(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let mut s = emit_body(prog, CodegenTarget::Msl, true)?;
    s.push_str(DENSE_BITMAP_KERNELS);
    within_cap(s, CodegenTarget::Msl)
}

/// Emits the partitioned QUOT32 scatter+insert kernels lazily when `table_cap >= 64 MiB`.
pub fn emit_msl_quot32_scatter(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let mut s = emit_body(prog, CodegenTarget::Msl, false)?;
    s.push_str(QUOT32_COMMON);
    s.push_str(QUOT32_SCATTER_KERNELS);
    within_cap(s, CodegenTarget::Msl)
}

/// Emits the partitioned INLINE62 scatter+claim kernels lazily when `table_cap >= 64 MiB`.
pub fn emit_msl_inline62_scatter(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let mut s = emit_body(prog, CodegenTarget::Msl, false)?;
    s.push_str(INLINE62_COMMON);
    s.push_str(INLINE62_SCATTER_KERNELS);
    within_cap(s, CodegenTarget::Msl)
}

/// The shared body (helpers, predicates, actions, `run_actions`) of every MSL and CUDA source.
/// Stops with [`SourceTooLarge`] as soon as the source passes [`MAX_SOURCE_BYTES`].
pub(crate) fn emit_body(
    prog: &PackedProgram,
    target: CodegenTarget,
    loop_switch: bool,
) -> Result<String, SourceTooLarge> {
    let w = prog.layout.words;
    let num_actions = prog.actions.len();
    let mask_words = num_actions.div_ceil(32).max(1);

    let use_i32 = prog.layout.int_bits <= 16 && program_fits_i32(prog);
    let val_ty = if use_i32 { "int32_t" } else { "int64_t" };
    let uval_ty = if use_i32 { "uint32_t" } else { "uint64_t" };

    let b_bij = prog.layout.total_bits.max(16);
    let state_mask: u64 = if b_bij >= 64 { u64::MAX } else { (1u64 << b_bij) - 1 };
    let bij_s1 = b_bij / 2;
    let bij_s2 = b_bij.div_ceil(3);

    let (q_const, q_fn, q_noinline, q_thread, q_dev) = match target {
        CodegenTarget::Msl => {
            ("constant", "inline", "__attribute__((noinline))", "thread ", "device ")
        }
        CodegenTarget::Cuda => (
            "static constexpr",
            "__device__ inline",
            "__device__ __attribute__((noinline))",
            "",
            "",
        ),
    };

    let mut s = Source::default();
    s.reserve(16 * 1024);
    match target {
        CodegenTarget::Msl => {
            writeln!(s, "#include <metal_stdlib>");
            writeln!(s, "using namespace metal;");
            writeln!(s);
        }
        CodegenTarget::Cuda => {
            s.push_str(CUDA_PREAMBLE);
        }
    }
    writeln!(s, "typedef {val_ty} Val;");
    writeln!(s, "typedef {uval_ty} UVal;");
    writeln!(s, "{q_const} uint STATE_WORDS = {w};");
    writeln!(s, "{q_const} uint NUM_ACTIONS = {num_actions};");
    writeln!(s, "{q_const} uint MASK_WORDS = {mask_words};");
    writeln!(s, "{q_const} bool CHECK_DEADLOCK = {};", prog.deadlock);
    writeln!(s, "{q_const} uint64_t STATE_MASK = {state_mask}ULL;");
    writeln!(s, "{q_const} uint BIJ_S1 = {bij_s1}u;");
    writeln!(s, "{q_const} uint BIJ_S2 = {bij_s2}u;");
    writeln!(s);

    // Fault flag bits inside kernel execution:
    //   1 = IntOverflow (unbounded Int exceeded int_bits -> host widens & retries)
    //   2 = EvalError   (div-by-zero / out-of-domain map read -> host falls back to Cranelift)
    //   4 = RangeViol   (TypeOK range violation on state write)
    //   8  = SeqOverflow (BoundedSeq exceeded seq_cap -> host widens seq_cap & retries)
    //   16 = SetOob      (runtime set element outside GPU bitset domain -> host CPU fallback)
    //   32 = LoopBudget  (a runtime-bounded loop is wider than the per-thread budget -> CPU)
    writeln!(s, "{q_const} uint FLAG_OVERFLOW     = 1u;");
    writeln!(s, "{q_const} uint FLAG_EVAL_ERR     = 2u;");
    writeln!(s, "{q_const} uint FLAG_RANGE_VIOL   = 4u;");
    writeln!(s, "{q_const} uint FLAG_SEQ_OVERFLOW = 8u;");
    writeln!(s, "{q_const} uint FLAG_SET_OOB      = 16u;");
    writeln!(s, "{q_const} uint FLAG_LOOP_BUDGET  = 32u;");
    writeln!(
        s,
        "\n{q_fn} uint fault_code_for(uint flags) {{\n    if (flags & FLAG_OVERFLOW) return 4u;\n    if (flags & FLAG_SEQ_OVERFLOW) return 8u;\n    if (flags & FLAG_SET_OOB) return 9u;\n    if (flags & FLAG_LOOP_BUDGET) return 10u;\n    return 5u;\n}}\n"
    );
    let atomic_u32 = match target {
        CodegenTarget::Msl => "atomic_uint",
        CodegenTarget::Cuda => "uint",
    };
    writeln!(
        s,
        "struct Status {{\n    {atomic_u32} cand_count;\n    {atomic_u32} next_count;\n    {atomic_u32} gen_lo;\n    {atomic_u32} gen_hi;\n    {atomic_u32} fault_kind;\n    {atomic_u32} fault_id;\n    uint        batch_flen;\n    uint        _pad;\n}};\n"
    );
    s.push_str(
        r#"struct Params {
    uint frontier_len;
    uint seen_count;
    uint table_mask;
    uint cand_cap;
    uint cand_count;
    uint table_k;
    uint new_mask;
    uint new_k;
    uint disp_bits;
    uint new_disp_bits;
    uint frontier_base;
    uint front_out_base;
    uint part_k;
    uint part_mask;
    uint new_part_mask;
    uint num_parts_mask;
    uint slice_cap;
    uint tgs_per_part;
};
"#,
    );

    // Generate constant-indexed `get_word` / `set_word` for `w <= 16` so LLVM's SROA keeps
    // `cur[STATE_WORDS]` and `next[STATE_WORDS]` 100% in GPU registers even when `ReadIndexed` /
    // `FieldWrite::Indexed` computes a dynamic bit offset (e.g. BoundedSeq push/index)!
    writeln!(s, "\n{q_fn} uint get_word({q_thread}const uint* buf, uint wi) {{");
    if w <= 16 {
        writeln!(s, "    switch (wi) {{");
        for i in 0..w {
            writeln!(s, "        case {i}u: return buf[{i}];");
        }
        writeln!(s, "        default: return 0u;\n    }}");
    } else {
        writeln!(s, "    return buf[wi];");
    }
    writeln!(s, "}}\n");

    writeln!(s, "{q_fn} void set_word({q_thread}uint* buf, uint wi, uint v) {{");
    if w <= 16 {
        writeln!(s, "    switch (wi) {{");
        for i in 0..w {
            writeln!(s, "        case {i}u: buf[{i}] = v; return;");
        }
        writeln!(s, "        default: return;\n    }}");
    } else {
        writeln!(s, "    buf[wi] = v;");
    }
    writeln!(s, "}}\n");

    let common_helpers = r#"QFN uint read_bits(QTHR const uint* buf, uint bit_offset, uint width) {
    if (width == 0u) return 0u;
    uint mask = (width == 32u) ? 0xFFFFFFFFu : ((1u << width) - 1u);
    if (STATE_WORDS == 1u) {
        return (buf[0] >> bit_offset) & mask;
    }
    if (STATE_WORDS == 2u) {
        uint64_t s = uint64_t(buf[0]) | (uint64_t(buf[1]) << 32u);
        return uint(s >> bit_offset) & mask;
    }
    uint wi = bit_offset >> 5u;
    uint bi = bit_offset & 31u;
    if (bi + width <= 32u) {
        return (get_word(buf, wi) >> bi) & mask;
    } else {
        uint low_bits = 32u - bi;
        uint low = get_word(buf, wi) >> bi;
        uint high = get_word(buf, wi + 1u) << low_bits;
        return (low | high) & mask;
    }
}

QFN void write_bits(QTHR uint* buf, uint bit_offset, uint width, uint val) {
    if (width == 0u) return;
    uint mask = (width == 32u) ? 0xFFFFFFFFu : ((1u << width) - 1u);
    uint v = val & mask;
    if (STATE_WORDS == 1u) {
        buf[0] = (buf[0] & ~(mask << bit_offset)) | (v << bit_offset);
        return;
    }
    if (STATE_WORDS == 2u) {
        uint64_t s = uint64_t(buf[0]) | (uint64_t(buf[1]) << 32u);
        uint64_t m64 = uint64_t(mask);
        s = (s & ~(m64 << bit_offset)) | (uint64_t(v) << bit_offset);
        buf[0] = uint(s);
        buf[1] = uint(s >> 32u);
        return;
    }
    uint wi = bit_offset >> 5u;
    uint bi = bit_offset & 31u;
    if (bi + width <= 32u) {
        set_word(buf, wi, (get_word(buf, wi) & ~(mask << bi)) | (v << bi));
    } else {
        uint low_bits = 32u - bi;
        uint low_mask = (1u << low_bits) - 1u;
        set_word(buf, wi, (get_word(buf, wi) & ~(low_mask << bi)) | ((v & low_mask) << bi));
        uint high_bits = width - low_bits;
        uint high_mask = (1u << high_bits) - 1u;
        set_word(buf, wi + 1u, (get_word(buf, wi + 1u) & ~high_mask) | (v >> low_bits));
    }
}

QFN int64_t read_bitset64(QTHR const uint* buf, uint bit_offset, uint bits) {
    uint lo_w = (bits < 32u) ? bits : 32u;
    uint64_t lo = uint64_t(read_bits(buf, bit_offset, lo_w));
    uint64_t hi = (bits > 32u) ? (uint64_t(read_bits(buf, bit_offset + 32u, bits - 32u)) << 32u) : 0ULL;
    return int64_t(lo | hi);
}

QFN void write_bitset64(QTHR uint* buf, uint bit_offset, uint bits, int64_t val) {
    uint64_t raw = uint64_t(val);
    uint lo_w = (bits < 32u) ? bits : 32u;
    write_bits(buf, bit_offset, lo_w, uint(raw));
    if (bits > 32u) {
        write_bits(buf, bit_offset + 32u, bits - 32u, uint(raw >> 32u));
    }
}

QFN Val safe_add(Val a, Val b, QTHR uint& flags) {
    if (sizeof(Val) == 4u) return a + b;
    int64_t r = int64_t(uint64_t(a) + uint64_t(b));
    if (((int64_t(a) ^ r) & (int64_t(b) ^ r)) < 0LL) flags |= FLAG_EVAL_ERR;
    return Val(r);
}

QFN Val safe_sub(Val a, Val b, QTHR uint& flags) {
    if (sizeof(Val) == 4u) return a - b;
    int64_t r = int64_t(uint64_t(a) - uint64_t(b));
    if (((int64_t(a) ^ int64_t(b)) & (int64_t(a) ^ r)) < 0LL) flags |= FLAG_EVAL_ERR;
    return Val(r);
}

QFN Val safe_neg(Val a, QTHR uint& flags) {
    if (sizeof(Val) == 4u) return -a;
    if (int64_t(a) == (-9223372036854775807LL - 1LL)) {
        flags |= FLAG_EVAL_ERR;
        return Val(0);
    }
    return -a;
}

QFN Val safe_mul(Val a, Val b, QTHR uint& flags) {
    if (sizeof(Val) == 4u) return a * b;
    int64_t x = int64_t(a), y = int64_t(b);
    if (x == 0LL || y == 0LL) return Val(0);
    bool neg = (x < 0LL) != (y < 0LL);
    uint64_t ux = (x < 0LL) ? (0ULL - uint64_t(x)) : uint64_t(x);
    uint64_t uy = (y < 0LL) ? (0ULL - uint64_t(y)) : uint64_t(y);
    uint64_t x_hi = ux >> 32u, x_lo = ux & 0xFFFFFFFFULL;
    uint64_t y_hi = uy >> 32u, y_lo = uy & 0xFFFFFFFFULL;
    if (x_hi != 0ULL && y_hi != 0ULL) { flags |= FLAG_EVAL_ERR; return Val(0); }
    uint64_t mid = x_hi * y_lo + x_lo * y_hi;
    if (mid > 0xFFFFFFFFULL) { flags |= FLAG_EVAL_ERR; return Val(0); }
    uint64_t lo = x_lo * y_lo;
    uint64_t p = lo + (mid << 32u);
    if (p < lo) { flags |= FLAG_EVAL_ERR; return Val(0); }
    uint64_t limit = neg ? 0x8000000000000000ULL : 0x7FFFFFFFFFFFFFFFULL;
    if (p > limit) { flags |= FLAG_EVAL_ERR; return Val(0); }
    return Val(neg ? int64_t(0ULL - p) : int64_t(p));
}

QFN Val safe_div(Val a, Val b, QTHR uint& flags) {
    if (b == Val(0) || (sizeof(Val) == 8u && int64_t(a) == (-9223372036854775807LL - 1LL) && int64_t(b) == -1LL)) {
        flags |= FLAG_EVAL_ERR;
        return Val(0);
    }
    return a / b;
}

QFN Val safe_rem(Val a, Val b, QTHR uint& flags) {
    if (b == Val(0) || (sizeof(Val) == 8u && int64_t(a) == (-9223372036854775807LL - 1LL) && int64_t(b) == -1LL)) {
        flags |= FLAG_EVAL_ERR;
        return Val(0);
    }
    return a % b;
}

QFN Val popcount_val(UVal x) {
    if (sizeof(UVal) == 4u) {
        return Val(popcount(uint(x)));
    }
    return Val(popcount(uint(x)) + popcount(uint(uint64_t(x) >> 32u)));
}

QFN uint64_t hash_state64(QTHR const uint* s) {
    uint64_t h = 0x9e3779b97f4a7c15ULL;
    for (uint i = 0u; i < STATE_WORDS; ++i) {
        h ^= uint64_t(s[i]) + 0x9e3779b97f4a7c15ULL + (h << 6u) + (h >> 2u);
    }
    h ^= h >> 30u;
    h *= 0xbf58476d1ce4e5b9ULL;
    h ^= h >> 27u;
    h *= 0x94d049bb133111ebULL;
    h ^= h >> 31u;
    return h;
}

QFN uint hash_state(QTHR const uint* s) {
    return uint(hash_state64(s));
}
"#;
    s.push_str(&common_helpers.replace("QFN", q_fn).replace("QTHR ", q_thread));

    if program_uses_float_or_rational(prog) {
        emit_numeric_helpers(&mut s, target, q_fn, q_thread);
    }

    match target {
        CodegenTarget::Msl => {
            s.push_str(
                r#"
inline bool cas_empty(device atomic_uint* addr, uint desired, thread uint& observed) {
    uint expected = 0u;
    while (expected == 0u) {
        if (atomic_compare_exchange_weak_explicit(addr, &expected, desired,
                memory_order_relaxed, memory_order_relaxed)) {
            return true;
        }
    }
    observed = expected;
    return false;
}

inline void record_fault(device Status* status, uint kind, uint id) {
    uint obs = 0u;
    if (cas_empty(&status->fault_kind, kind, obs)) {
        atomic_store_explicit(&status->fault_id, id, memory_order_relaxed);
    }
}

"#,
            );
        }
        CodegenTarget::Cuda => {
            s.push_str(
                r#"
__device__ inline bool cas_empty(uint* addr, uint desired, uint& observed) {
    uint prev = cas32(addr, 0u, desired);
    if (prev == 0u) return true;
    observed = prev;
    return false;
}

__device__ inline void record_fault(Status* status, uint kind, uint id) {
    uint obs = 0u;
    if (cas_empty(&status->fault_kind, kind, obs)) {
        atomic_store32(&status->fault_id, id);
    }
}

"#,
            );
        }
    }

    // Emit check_step_props(cur, next, flags) -> int (-1 = ok, else index).
    // RFD0001 / TLA+ `[][P]_vars`: a stuttering step (`next == cur`) satisfies every step property!
    // Marked `noinline` when non-empty to prevent Apple AGX DominatorTree SIGSEGV (P2-AI #1).
    if !prog.step_properties.is_empty() {
        writeln!(
            s,
            "{q_noinline} int check_step_props({q_thread}const uint* cur, {q_thread}const uint* next, {q_thread}uint& flags) {{"
        );
        writeln!(s, "    bool _stutter = true;");
        writeln!(
            s,
            "    for (uint _i = 0u; _i < STATE_WORDS; ++_i) {{ if (cur[_i] != next[_i]) {{ _stutter = false; break; }} }}"
        );
        writeln!(s, "    if (_stutter) return -1;");
        for (pi, (name, prop)) in prog.step_properties.iter().enumerate() {
            let mut eg = ExprGen::new(use_i32);
            writeln!(s, "    {{ // step_prop {pi}: {name}");
            let v = eg.emit(&mut s, prop, true, "        ");
            writeln!(s, "        if (flags != 0u) return -1;");
            writeln!(s, "        if ({v} == Val(0)) return {pi};");
            writeln!(s, "    }}");
        }
        writeln!(s, "    return -1;\n}}\n");
    }

    // Emit check_invariants: pass uint2 by value for <= 64-bit states so LLVM never spills
    // `next[STATE_WORDS]` to thread stack memory across the noinline call boundary!
    if w <= 2 {
        writeln!(s, "{q_noinline} int check_invariants_u2(uint2 _s, {q_thread}uint& flags) {{");
        writeln!(s, "    uint cur[STATE_WORDS];");
        writeln!(s, "    cur[0] = _s.x;");
        if w == 2 {
            writeln!(s, "    cur[1] = _s.y;");
        }
        for (ii, (name, inv)) in prog.invariants.iter().enumerate() {
            let mut eg = ExprGen::new(use_i32);
            writeln!(s, "    {{ // invariant {ii}: {name}");
            let v = eg.emit(&mut s, inv, false, "        ");
            writeln!(s, "        if (flags != 0u) return -1;");
            writeln!(s, "        if ({v} == Val(0)) return {ii};");
            writeln!(s, "    }}");
        }
        writeln!(s, "    return -1;\n}}\n");
        writeln!(
            s,
            "{q_fn} int check_invariants({q_thread}const uint* cur, {q_thread}uint& flags) {{ return check_invariants_u2(uint2(cur[0], (STATE_WORDS > 1u) ? cur[1] : 0u), flags); }}\n"
        );
    } else {
        writeln!(
            s,
            "{q_noinline} int check_invariants({q_thread}const uint* cur, {q_thread}uint& flags) {{"
        );
        for (ii, (name, inv)) in prog.invariants.iter().enumerate() {
            let mut eg = ExprGen::new(use_i32);
            writeln!(s, "    {{ // invariant {ii}: {name}");
            let v = eg.emit(&mut s, inv, false, "        ");
            writeln!(s, "        if (flags != 0u) return -1;");
            writeln!(s, "        if ({v} == Val(0)) return {ii};");
            writeln!(s, "    }}");
        }
        writeln!(s, "    return -1;\n}}\n");
    }

    // Emit check_constraints(cur, flags) -> bool.
    if !prog.constraints.is_empty() {
        writeln!(
            s,
            "{q_fn} bool check_constraints({q_thread}const uint* cur, {q_thread}uint& flags) {{"
        );
        for c in &prog.constraints {
            let mut eg = ExprGen::new(use_i32);
            writeln!(s, "    {{");
            let v = eg.emit(&mut s, c, false, "        ");
            writeln!(s, "        if (flags != 0u) return false;");
            writeln!(s, "        if ({v} == Val(0)) return false;");
            writeln!(s, "    }}");
        }
        writeln!(s, "    return true;\n}}\n");
    }

    // Emit check_step_constraints(cur, next, flags) -> bool.
    if !prog.step_constraints.is_empty() {
        writeln!(
            s,
            "{q_fn} bool check_step_constraints({q_thread}const uint* cur, {q_thread}const uint* next, {q_thread}uint& flags) {{"
        );
        for sc in &prog.step_constraints {
            let mut eg = ExprGen::new(use_i32);
            writeln!(s, "    {{");
            let v = eg.emit(&mut s, sc, true, "        ");
            writeln!(s, "        if (flags != 0u) return false;");
            writeln!(s, "        if ({v} == Val(0)) return false;");
            writeln!(s, "    }}");
        }
        writeln!(s, "    return true;\n}}\n");
    }

    // Emit check_terminal(cur, flags) -> bool.
    writeln!(s, "{q_fn} bool check_terminal({q_thread}const uint* cur, {q_thread}uint& flags) {{");
    if let Some(term) = &prog.terminal {
        let mut eg = ExprGen::new(use_i32);
        let v = eg.emit(&mut s, term, false, "    ");
        writeln!(s, "    if (flags != 0u) return false;");
        writeln!(s, "    return {v} != Val(0);");
    } else {
        writeln!(s, "    return false;");
    }
    writeln!(s, "}}\n");

    // Emit per-action fused guard + let + write functions `try_action_K`.
    // Eliminates `enabled_mask` + `mask[]` + `switch(k)` warp divergence AND enables `PreStep::Let`
    check_cap(&s, target)?;
    // CSE across guards and writes! Outline (`noinline`) large action sets so compilers stay O(N).
    // On Metal every action is outlined. Inlined into `run_actions`, in its loop and switch or in
    // a straight line, AGX compiled an action that sets an error flag into one that dropped it,
    // so `--gpu` said ok where the engine reports a division by zero (P1-AD). The MSL is right:
    // the same MSL with the action outlined reports the error, and passing the flags by value
    // doesn't help. Outlining costs Metal's compiler nothing since P2-AV, and some BFS time on
    // models with few small actions (about 15% on paxos_commit and lamport_mutex).
    let total_action_nodes: usize = prog.actions.iter().map(count_action_nodes).sum();
    let outline_actions =
        target == CodegenTarget::Msl || total_action_nodes > 8000 || prog.actions.len() > 64;
    for (ai, act) in prog.actions.iter().enumerate() {
        let mut eg = ExprGen::new(use_i32);
        let is_dead_end = action_is_dead_end(act);
        let fn_attr = if outline_actions || is_dead_end { q_noinline } else { q_fn };
        writeln!(
            s,
            "// action {ai}: {}\n{fn_attr} bool try_action_{ai}({q_thread}const uint* cur, {q_thread}uint* next, {q_thread}uint& flags, {q_thread}uint& range_id) {{",
            act.name
        );
        let pre_slice = if matches!(act.pre.last(), Some(PreStep::Guard(PExpr::Bool(false)))) {
            &act.pre[..act.pre.len() - 1]
        } else {
            &act.pre[..]
        };
        let mut let_ranges = VarRanges::new();
        for step in pre_slice {
            match step {
                PreStep::Guard(g) => {
                    let v = eg.emit(&mut s, g, false, "    ");
                    if !expr_is_pure(g, use_i32) {
                        writeln!(
                            s,
                            "    if (flags != 0u) {{ if (flags & FLAG_RANGE_VIOL) flags = (flags & ~FLAG_RANGE_VIOL) | FLAG_EVAL_ERR; return false; }}"
                        );
                    }
                    writeln!(s, "    if ({v} == Val(0)) return false;");
                }
                PreStep::Let { var, val } => {
                    let v = eg.emit(&mut s, val, false, "    ");
                    if !expr_is_pure(val, use_i32) {
                        writeln!(
                            s,
                            "    if (flags != 0u) {{ if (flags & FLAG_RANGE_VIOL) flags = (flags & ~FLAG_RANGE_VIOL) | FLAG_EVAL_ERR; return false; }}"
                        );
                    }
                    writeln!(s, "    Val _v{var} = {v};");
                    let r = value_range(val, &mut let_ranges);
                    let_ranges.push((*var, r));
                }
            }
        }
        if is_dead_end {
            writeln!(s, "    (void)next; (void)range_id;\n    return false;\n}}\n");
        } else {
            writeln!(s, "    for (uint _i = 0u; _i < STATE_WORDS; ++_i) next[_i] = cur[_i];");
            emit_writes_msl(&mut s, &mut eg, prog, &act.writes, use_i32, "    ", &mut let_ranges);
            writeln!(s, "    return true;\n}}\n");
        }
        check_cap(&s, target)?;
    }

    // Emit post-action step-property & constraint check helper.
    writeln!(
        s,
        "{q_fn} bool post_action_check({q_thread}const uint* cur, {q_thread}const uint* next, {q_dev}Status* status, {q_thread}uint& flags, {q_thread}bool& aborted) {{"
    );
    if !prog.step_properties.is_empty() {
        writeln!(s, "    int sp = check_step_props(cur, next, flags);");
        writeln!(
            s,
            "    if (flags != 0u) {{ record_fault(status, fault_code_for(flags), 0u); aborted = true; return false; }}"
        );
        writeln!(
            s,
            "    if (sp >= 0) {{ record_fault(status, 2u, uint(sp)); aborted = true; return false; }}"
        );
    }
    if !prog.constraints.is_empty() || !prog.step_constraints.is_empty() {
        writeln!(s, "    bool ok = true;");
        if !prog.constraints.is_empty() {
            writeln!(s, "    ok = check_constraints(next, flags);");
            writeln!(
                s,
                "    if (flags != 0u) {{ record_fault(status, fault_code_for(flags), 0u); aborted = true; return false; }}"
            );
        }
        if !prog.step_constraints.is_empty() {
            writeln!(
                s,
                "    if (ok) {{ ok = check_step_constraints(cur, next, flags); if (flags != 0u) {{ record_fault(status, fault_code_for(flags), 0u); aborted = true; return false; }} }}"
            );
        }
        writeln!(s, "    if (!ok) {{");
        writeln!(s, "        uint _inv_s[STATE_WORDS];");
        writeln!(s, "        for (uint _i = 0u; _i < STATE_WORDS; ++_i) _inv_s[_i] = next[_i];");
        writeln!(s, "        int inv = check_invariants(_inv_s, flags);");
        writeln!(
            s,
            "        if (flags != 0u) {{ record_fault(status, fault_code_for(flags), 0u); aborted = true; return false; }}"
        );
        writeln!(
            s,
            "        if (inv >= 0) {{ record_fault(status, 1u, uint(inv)); aborted = true; return false; }}"
        );
        writeln!(s, "        return false;");
        writeln!(s, "    }}");
    }
    writeln!(s, "    return true;\n}}\n");

    // Emit uniform loop+switch action runner parameterized over the backend Sink (P2-AO):
    // instantiates fault handling, `post_action_check`, and `sink.emit` ONCE instead of
    // duplicating them `N` times across `N` actions, preventing O(N^2) LLVM/Metal/PTXAS JIT
    // blowup while keeping `_act` uniform across every thread in a warp/SIMDgroup.
    writeln!(
        s,
        "template <typename Sink>\n{q_fn} void run_actions({q_thread}const uint* cur, {q_dev}Status* status, {q_thread}uint& local_gen, {q_thread}Sink& sink) {{"
    );
    writeln!(s, "    uint flags = 0u;");
    writeln!(s, "    bool aborted = false;");
    writeln!(s, "    uint next[STATE_WORDS];");
    let use_loop = (loop_switch && prog.actions.len() > 4) || outline_actions;
    if use_loop {
        writeln!(s, "    #pragma clang loop unroll(disable)");
        writeln!(
            s,
            "    for (uint _act = 0u; _act < {}u && !aborted; ++_act) {{",
            prog.actions.len()
        );
        writeln!(s, "        uint range_id = 0u;");
        writeln!(s, "        bool _fired = false;");
        writeln!(s, "        switch (_act) {{");
        for ai in 0..prog.actions.len() {
            writeln!(
                s,
                "            case {ai}u: _fired = try_action_{ai}(cur, next, flags, range_id); break;"
            );
        }
        writeln!(s, "        }}");
        writeln!(s, "        if (flags != 0u) {{");
        writeln!(s, "            if (flags & FLAG_OVERFLOW) record_fault(status, 4u, 0u);");
        writeln!(
            s,
            "            else if (flags & FLAG_SEQ_OVERFLOW) record_fault(status, 8u, 0u);"
        );
        writeln!(s, "            else if (flags & FLAG_SET_OOB) record_fault(status, 9u, 0u);");
        writeln!(
            s,
            "            else if (flags & FLAG_LOOP_BUDGET) record_fault(status, 10u, 0u);"
        );
        writeln!(
            s,
            "            else if (flags & FLAG_RANGE_VIOL) record_fault(status, 1u, 0x80000000u | range_id);"
        );
        writeln!(s, "            else record_fault(status, 5u, 0u);");
        writeln!(s, "            aborted = true;");
        writeln!(s, "        }} else if (_fired) {{");
        writeln!(s, "            local_gen += 1u;");
        writeln!(s, "            if (post_action_check(cur, next, status, flags, aborted)) {{");
        writeln!(s, "                sink.emit(next, flags, aborted);");
        writeln!(s, "            }}");
        writeln!(s, "        }}");
        writeln!(s, "    }}");
    } else {
        for (ai, act) in prog.actions.iter().enumerate() {
            let is_dead_end = action_is_dead_end(act);
            writeln!(s, "    if (!aborted) {{");
            writeln!(s, "        uint range_id = 0u;");
            writeln!(s, "        bool _fired = try_action_{ai}(cur, next, flags, range_id);");
            writeln!(s, "        if (flags != 0u) {{");
            writeln!(s, "            if (flags & FLAG_OVERFLOW) record_fault(status, 4u, 0u);");
            writeln!(
                s,
                "            else if (flags & FLAG_SEQ_OVERFLOW) record_fault(status, 8u, 0u);"
            );
            writeln!(s, "            else if (flags & FLAG_SET_OOB) record_fault(status, 9u, 0u);");
            writeln!(
                s,
                "            else if (flags & FLAG_LOOP_BUDGET) record_fault(status, 10u, 0u);"
            );
            writeln!(
                s,
                "            else if (flags & FLAG_RANGE_VIOL) record_fault(status, 1u, 0x80000000u | range_id);"
            );
            writeln!(s, "            else record_fault(status, 5u, 0u);");
            writeln!(s, "            aborted = true;");
            if is_dead_end {
                writeln!(s, "        }}");
                writeln!(s, "        (void)_fired;");
            } else {
                writeln!(s, "        }} else if (_fired) {{");
                writeln!(s, "            local_gen += 1u;");
                writeln!(
                    s,
                    "            if (post_action_check(cur, next, status, flags, aborted)) {{"
                );
                writeln!(s, "                sink.emit(next, flags, aborted);");
                writeln!(s, "            }}");
                writeln!(s, "        }}");
            }
            writeln!(s, "    }}");
        }
    }
    writeln!(s, "    sink.finish(flags, aborted);");
    writeln!(s, "    if (!aborted && local_gen == 0u && CHECK_DEADLOCK) {{");
    writeln!(s, "        bool term = check_terminal(cur, flags);");
    writeln!(s, "        if (flags != 0u) record_fault(status, fault_code_for(flags), 0u);");
    writeln!(s, "        else if (!term) record_fault(status, 3u, 0u);");
    writeln!(s, "    }}");
    writeln!(s, "}}\n");

    within_cap(s.into_string(), target)
}

/// Emits the inline62 MSL explicitly (used as the rare fallback if QUOT32 overflows probe/frontier).
pub fn emit_msl_inline62(prog: &PackedProgram) -> Result<String, SourceTooLarge> {
    let mut tmp = prog.clone();
    tmp.layout.total_bits = 53;
    emit_msl(&tmp)
}

const DENSE_BITMAP_KERNELS: &str = r#"struct DenseBitmapSink {
    device atomic_uint* visited;
    device uint*        frontier_out;
    device Status*      status;
    uint                num_bits;
    uint                front_out_base;
    uint                cand_cap;
    uint                p_key[4];
    uint                pn;
    uint                batch[4];
    uint                bn;

    inline void flush_pending(thread uint& flags, thread bool& aborted) {
        if (pn == 0u) return;
        uint es[4];
        es[0] = atomic_load_explicit(&visited[p_key[0] >> 5u], memory_order_relaxed);
        if (pn > 1u) es[1] = atomic_load_explicit(&visited[p_key[1] >> 5u], memory_order_relaxed);
        if (pn > 2u) es[2] = atomic_load_explicit(&visited[p_key[2] >> 5u], memory_order_relaxed);
        if (pn > 3u) es[3] = atomic_load_explicit(&visited[p_key[3] >> 5u], memory_order_relaxed);
        for (uint j = 0u; j < pn; ++j) {
            uint key = p_key[j];
            uint bit = 1u << (key & 31u);
            if ((es[j] & bit) != 0u) continue;
            uint old = atomic_fetch_or_explicit(&visited[key >> 5u], bit, memory_order_relaxed);
            if ((old & bit) != 0u) continue;
            int inv = check_invariants_u2(uint2(key, 0u), flags);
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
            batch[bn++] = key;
            if (bn == 4u) {
                uint base = atomic_fetch_add_explicit(&status->next_count, 4u, memory_order_relaxed);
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
        pn = 0u;
    }

    inline void emit(thread const uint* next, thread uint& flags, thread bool& aborted) {
        uint key = next[0];
        if (key >= num_bits) {
            record_fault(status, 7u, 0u);
            aborted = true;
            return;
        }
        p_key[pn++] = key;
        if (pn == 4u) {
            flush_pending(flags, aborted);
        }
    }

    inline void finish(thread uint& flags, thread bool& aborted) {
        if (!aborted && pn > 0u) {
            flush_pending(flags, aborted);
        }
    }
};

// SINGLE-KERNEL EXACT-STATE DENSE BITMAP BFS (total_bits <= 28, <= 32 MiB bitmap):
// Every packed 1-word state IS its exact bit index (bijection: zero hash collisions, zero
// probing, zero rehashing). Uses 4-way MLP relaxed reads to filter duplicates before issuing
// atomic_fetch_or, and 4-byte uint frontiers for half the frontier bandwidth.
kernel void dense_expand_and_insert(
    device const uint*       frontier_in  [[buffer(0)]],
    device atomic_uint*      visited      [[buffer(1)]],
    device uint*             frontier_out [[buffer(2)]],
    device Status*           status       [[buffer(3)]],
    constant Params&         params       [[buffer(4)]],
    uint                     gid          [[thread_position_in_grid]])
{
    uint local_gen = 0u;
    DenseBitmapSink sink;
    sink.visited        = visited;
    sink.frontier_out   = frontier_out;
    sink.status         = status;
    sink.num_bits       = params.table_mask;
    sink.front_out_base = params.front_out_base;
    sink.cand_cap       = params.cand_cap;
    sink.pn             = 0u;
    sink.bn             = 0u;

    uint flen = (params.frontier_len == 0u) ? status->batch_flen : params.frontier_len;
    if (gid < flen) {
        uint cur[STATE_WORDS];
        cur[0] = frontier_in[params.frontier_base + gid];
        run_actions(cur, status, local_gen, sink);
    }

    uint bn = sink.bn;
    uint lane_off = simd_prefix_exclusive_sum(bn);
    uint sg_new = simd_sum(bn);
    uint sg_base = 0u;
    if (simd_is_first() && sg_new > 0u) {
        sg_base = atomic_fetch_add_explicit(&status->next_count, sg_new, memory_order_relaxed);
    }
    sg_base = simd_broadcast_first(sg_base);
    if (bn > 0u) {
        uint base = params.front_out_base + sg_base + lane_off;
        if (base + bn <= params.cand_cap) {
            for (uint i = 0u; i < bn; ++i) frontier_out[base + i] = sink.batch[i];
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    uint sg_gen = simd_sum(local_gen);
    if (simd_is_first() && sg_gen > 0u) {
        uint prev = atomic_fetch_add_explicit(&status->gen_lo, sg_gen, memory_order_relaxed);
        if (prev + sg_gen < prev) {
            atomic_fetch_add_explicit(&status->gen_hi, 1u, memory_order_relaxed);
        }
    }
}

// GPU-side inter-level transition for multi-level indirect batching on narrow dense frontiers.
kernel void dense_prep_next(
    device Status*   status     [[buffer(0)]],
    constant Params& params     [[buffer(1)]],
    device uint*     indirect   [[buffer(2)]],
    device uint*     batch_meta [[buffer(3)]],
    uint             gid        [[thread_position_in_grid]])
{
    if (gid != 0u) return;
    if (batch_meta[6] != 0u) {
        indirect[0] = 0u; indirect[1] = 1u; indirect[2] = 1u;
        return;
    }
    uint fk = atomic_load_explicit(&status->fault_kind, memory_order_relaxed);
    uint nxt = atomic_load_explicit(&status->next_count, memory_order_relaxed);
    uint gl = atomic_load_explicit(&status->gen_lo, memory_order_relaxed);
    uint gh = atomic_load_explicit(&status->gen_hi, memory_order_relaxed);
    uint old_gl = batch_meta[1];
    uint new_gl = old_gl + gl;
    batch_meta[1] = new_gl;
    batch_meta[2] += gh + ((new_gl < old_gl) ? 1u : 0u);
    batch_meta[3] += nxt;
    if (fk != 0u) {
        batch_meta[6] = 1u;
        indirect[0] = 0u; indirect[1] = 1u; indirect[2] = 1u;
        return;
    }
    if (nxt == 0u) {
        batch_meta[4] = 0u;
        batch_meta[6] = 2u;
        indirect[0] = 0u; indirect[1] = 1u; indirect[2] = 1u;
        return;
    }
    batch_meta[0] += 1u;
    batch_meta[4] = nxt;
    batch_meta[5] ^= 1u;
    status->batch_flen = nxt;
    atomic_store_explicit(&status->next_count, 0u, memory_order_relaxed);
    atomic_store_explicit(&status->gen_lo, 0u, memory_order_relaxed);
    atomic_store_explicit(&status->gen_hi, 0u, memory_order_relaxed);
    uint max_step_new = nxt * 8u;
    if (nxt > 1024u || max_step_new > params.cand_cap) {
        batch_meta[6] = 3u;
        indirect[0] = 0u; indirect[1] = 1u; indirect[2] = 1u;
        return;
    }
    uint tg = batch_meta[7];
    indirect[0] = (nxt + tg - 1u) / tg;
    indirect[1] = 1u;
    indirect[2] = 1u;
}
"#;

const QUOT32_COMMON: &str = r#"inline uint64_t biject_b(uint2 s) {
    uint64_t x = (uint64_t(s.x) | (uint64_t(s.y) << 32u)) & STATE_MASK;
    x = (x ^ (x >> BIJ_S1)) & STATE_MASK;
    x = (x * 0xbf58476d1ce4e5b9ULL) & STATE_MASK;
    x = (x ^ (x >> BIJ_S2)) & STATE_MASK;
    x = (x * 0x94d049bb133111ebULL) & STATE_MASK;
    x = (x ^ (x >> BIJ_S1)) & STATE_MASK;
    x = (x + 0x9e3779b97f4a7c15ULL) & STATE_MASK;
    return x;
}

inline uint2 pack_u2(thread const uint* s) {
    return uint2(s[0], (STATE_WORDS > 1u) ? s[1] : 0u);
}

inline void unpack_u2(uint2 v, thread uint* s) {
    s[0] = v.x;
    if (STATE_WORDS > 1u) s[1] = v.y;
}

inline bool quot32_finish_probe(
    device atomic_uint* seen_table,
    uint home,
    uint qshift,
    uint pmask,
    uint dbits,
    uint max_disp,
    uint e0,
    thread bool& overflowed)
{
    uint entry0 = qshift | 1u;
    if (e0 == entry0) return false;
    if (e0 == 0u) {
        uint obs = 0u;
        if (cas_empty(&seen_table[home], entry0, obs)) {
            return true;
        }
        if (obs == entry0) return false;
    }
    uint part_base = home & ~pmask;
    uint local_home = home & pmask;
    for (uint disp = 1u; disp < max_disp; ++disp) {
        uint slot = part_base | ((local_home + disp) & pmask);
        uint entry = qshift | (disp + 1u);
        uint cur_e = atomic_load_explicit(&seen_table[slot], memory_order_relaxed);
        if (cur_e == entry) return false;
        if (cur_e == 0u) {
            uint obs = 0u;
            if (cas_empty(&seen_table[slot], entry, obs)) {
                return true;
            }
            if (obs == entry) return false;
        }
    }
    overflowed = true;
    return false;
}

"#;

const QUOT32_DIRECT_KERNELS: &str = r#"struct Quot32DirectSink {
    device atomic_uint* seen_table;
    device uint2*       frontier_out;
    device Status*      status;
    uint                tmask;
    uint                pmask;
    uint                tk;
    uint                dbits;
    uint                max_disp;
    uint                front_out_base;
    uint                cand_cap;
    uint2               p_nv[4];
    uint                p_home[4];
    uint                p_qshift[4];
    uint                pn;
    uint2               batch[4];
    uint                bn;

    inline void flush_pending(thread uint& flags, thread bool& aborted) {
        if (pn == 0u) return;
        uint es[4];
        es[0] = atomic_load_explicit(&seen_table[p_home[0]], memory_order_relaxed);
        if (pn > 1u) es[1] = atomic_load_explicit(&seen_table[p_home[1]], memory_order_relaxed);
        if (pn > 2u) es[2] = atomic_load_explicit(&seen_table[p_home[2]], memory_order_relaxed);
        if (pn > 3u) es[3] = atomic_load_explicit(&seen_table[p_home[3]], memory_order_relaxed);
        for (uint j = 0u; j < pn; ++j) {
            if (es[j] == (p_qshift[j] | 1u)) continue;
            bool overflowed = false;
            bool inserted = quot32_finish_probe(
                seen_table, p_home[j], p_qshift[j], pmask, dbits, max_disp, es[j], overflowed);
            if (overflowed) {
                record_fault(status, 7u, 0u);
                aborted = true;
                break;
            }
            if (inserted) {
                int inv = check_invariants_u2(p_nv[j], flags);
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
                batch[bn++] = p_nv[j];
                if (bn == 4u) {
                    uint base = atomic_fetch_add_explicit(&status->next_count, 4u, memory_order_relaxed);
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

    inline void emit(thread const uint* next, thread uint& flags, thread bool& aborted) {
        uint2 nv = pack_u2(next);
        uint64_t h = biject_b(nv);
        p_nv[pn]     = nv;
        p_home[pn]   = uint(h) & tmask;
        p_qshift[pn] = uint(h >> tk) << dbits;
        pn += 1u;
        if (pn == 4u) {
            flush_pending(flags, aborted);
        }
    }

    inline void finish(thread uint& flags, thread bool& aborted) {
        if (!aborted && pn > 0u) {
            flush_pending(flags, aborted);
        }
    }
};

// SINGLE-KERNEL EXACT-STATE BFS (QUOT32) WITH 4-WAY MLP PIPELINED PROBING:
// Used when the entire table fits in SLC or the frontier is small. Shares the EXACT same
// partitioned table layout (`part_mask`) as `expand_scatter` + `insert_partitions`!
kernel void expand_and_insert(
    device const uint2*      frontier_in  [[buffer(0)]],
    device atomic_uint*      seen_table   [[buffer(1)]],
    device uint2*            frontier_out [[buffer(2)]],
    device Status*           status       [[buffer(3)]],
    constant Params&         params       [[buffer(4)]],
    uint                     gid          [[thread_position_in_grid]])
{
    uint local_gen = 0u;
    Quot32DirectSink sink;
    sink.seen_table     = seen_table;
    sink.frontier_out   = frontier_out;
    sink.status         = status;
    sink.tmask          = params.table_mask;
    sink.pmask          = params.part_mask;
    sink.tk             = params.table_k;
    sink.dbits          = params.disp_bits;
    sink.max_disp       = min((1u << params.disp_bits) - 1u, 512u);
    sink.front_out_base = params.front_out_base;
    sink.cand_cap       = params.cand_cap;
    sink.pn             = 0u;
    sink.bn             = 0u;

    uint flen = (params.frontier_len == 0u) ? status->batch_flen : params.frontier_len;
    if (gid < flen) {
        uint cur[STATE_WORDS];
        unpack_u2(frontier_in[params.frontier_base + gid], cur);
        run_actions(cur, status, local_gen, sink);
    }

    uint bn = sink.bn;
    uint lane_off = simd_prefix_exclusive_sum(bn);
    uint sg_new = simd_sum(bn);
    uint sg_base = 0u;
    if (simd_is_first() && sg_new > 0u) {
        sg_base = atomic_fetch_add_explicit(&status->next_count, sg_new, memory_order_relaxed);
    }
    sg_base = simd_broadcast_first(sg_base);
    if (bn > 0u) {
        uint base = params.front_out_base + sg_base + lane_off;
        if (base + bn <= params.cand_cap) {
            for (uint i = 0u; i < bn; ++i) frontier_out[base + i] = sink.batch[i];
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    uint sg_gen = simd_sum(local_gen);
    if (simd_is_first() && sg_gen > 0u) {
        uint prev = atomic_fetch_add_explicit(&status->gen_lo, sg_gen, memory_order_relaxed);
        if (prev + sg_gen < prev) {
            atomic_fetch_add_explicit(&status->gen_hi, 1u, memory_order_relaxed);
        }
    }
}

"#;

const QUOT32_SCATTER_KERNELS: &str = r#"struct Quot32ScatterSink {
    device uint2*       scatter_buf;
    device atomic_uint* bucket_counts;
    device Status*      status;
    uint                pk;
    uint                np_mask;
    uint                scap;

    inline void emit(thread const uint* next, thread uint&, thread bool&) {
        uint2 nv = pack_u2(next);
        uint64_t h = biject_b(nv);
        uint b = uint(h >> pk) & np_mask;
        uint pos = atomic_fetch_add_explicit(&bucket_counts[b << 4u], 1u, memory_order_relaxed);
        if (pos < scap) {
            scatter_buf[size_t(b) * size_t(scap) + size_t(pos)] = nv;
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    inline void finish(thread uint&, thread bool&) {}
};

// RADIX-PARTITIONED QUOT32 KERNEL A (expand_scatter):
// Expands `frontier_in[frontier_base .. frontier_base + frontier_len]` and scatters passing
// successors into `P` partition slices of `scatter_buf` using 64B-padded bucket counters
// (measured ~6.1B appends/s on Apple M4 Pro!). Does NOT mutate `seen_table`, so slice overflow
// (fault 6) is 100% idempotent to retry with a smaller chunk or larger slice.
kernel void expand_scatter(
    device const uint2*      frontier_in   [[buffer(0)]],
    device uint2*            scatter_buf   [[buffer(1)]],
    device atomic_uint*      bucket_counts [[buffer(2)]],
    device Status*           status        [[buffer(3)]],
    constant Params&         params        [[buffer(4)]],
    uint                     gid           [[thread_position_in_grid]])
{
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

    uint sg_gen = simd_sum(local_gen);
    if (simd_is_first() && sg_gen > 0u) {
        uint prev = atomic_fetch_add_explicit(&status->gen_lo, sg_gen, memory_order_relaxed);
        if (prev + sg_gen < prev) {
            atomic_fetch_add_explicit(&status->gen_hi, 1u, memory_order_relaxed);
        }
    }
}

// RADIX-PARTITIONED QUOT32 KERNEL B (insert_partitions):
// Threadgroups are ordered linearly by partition `b = tg_id / tgs_per_part` so Apple Silicon's
// hardware TG scheduler keeps only 1-2 4 MiB partitions hot in the 24 MiB SLC at any instant
// (measured ~6.45B CAS/s on a 2 GiB table with ZERO barriers!).
kernel void insert_partitions(
    device const uint2*      scatter_buf   [[buffer(0)]],
    device const uint*       bucket_counts [[buffer(1)]],
    device atomic_uint*      seen_table    [[buffer(2)]],
    device uint2*            frontier_out  [[buffer(3)]],
    device Status*           status        [[buffer(4)]],
    constant Params&         params        [[buffer(5)]],
    uint                     tg_id         [[threadgroup_position_in_grid]],
    uint                     tid           [[thread_position_in_threadgroup]],
    uint                     tgs           [[threads_per_threadgroup]])
{
    uint tpp = params.tgs_per_part;
    uint b = tg_id / tpp;
    uint local_tg = tg_id - b * tpp;
    uint cnt = bucket_counts[b << 4u];
    uint stride = tpp * tgs;
    uint i0 = local_tg * tgs + tid;
    if (i0 >= cnt) return;

    uint tmask = params.table_mask;
    uint pmask = params.part_mask;
    uint tk = params.table_k;
    uint dbits = params.disp_bits;
    uint max_disp = min((1u << dbits) - 1u, 512u);
    size_t slice_base = size_t(b) * size_t(params.slice_cap);

    uint2 batch[4];
    uint bn = 0u;
    uint flags = 0u;
    bool aborted = false;

    for (uint i = i0; i < cnt && !aborted; i += stride) {
        if (atomic_load_explicit(&status->fault_kind, memory_order_relaxed) != 0u) break;
        uint2 nv = scatter_buf[slice_base + size_t(i)];
        uint64_t h = biject_b(nv);
        uint home = uint(h) & tmask;
        uint qshift = uint(h >> tk) << dbits;
        uint e0 = atomic_load_explicit(&seen_table[home], memory_order_relaxed);
        if (e0 == (qshift | 1u)) continue;
        bool overflowed = false;
        bool inserted = quot32_finish_probe(
            seen_table, home, qshift, pmask, dbits, max_disp, e0, overflowed);
        if (overflowed) {
            record_fault(status, 7u, 0u);
            aborted = true;
            break;
        }
        if (inserted) {
            int inv = check_invariants_u2(nv, flags);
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
            batch[bn++] = nv;
            if (bn == 4u) {
                uint base = atomic_fetch_add_explicit(&status->next_count, 4u, memory_order_relaxed);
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

    if (bn > 0u) {
        uint lane_off = simd_prefix_exclusive_sum(bn);
        uint sg_new = simd_sum(bn);
        uint sg_base = 0u;
        if (simd_is_first()) {
            sg_base = atomic_fetch_add_explicit(&status->next_count, sg_new, memory_order_relaxed);
        }
        sg_base = simd_broadcast_first(sg_base);
        uint base = params.front_out_base + sg_base + lane_off;
        if (base + bn <= params.cand_cap) {
            for (uint j = 0u; j < bn; ++j) frontier_out[base + j] = batch[j];
        } else {
            record_fault(status, 6u, 0u);
        }
    }
}

"#;

const QUOT32_AUX_KERNELS: &str = r#"// Exact QUOT32 parallel GPU rehash (partition-aware: old partition b maps into at most 2
// new 4 MiB partitions, so rehash naturally stays SLC-resident too!).
kernel void rehash_table(
    device const uint*       old_table    [[buffer(0)]],
    device atomic_uint*      new_table    [[buffer(1)]],
    device Status*           status       [[buffer(2)]],
    constant Params&         params       [[buffer(3)]],
    uint                     gid          [[thread_position_in_grid]])
{
    if (gid >= params.seen_count) return; // old_cap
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
    uint new_max_disp = min((1u << new_db) - 1u, 1024u);
    uint new_qshift = uint(h >> params.new_k) << new_db;
    for (uint nd = 0u; nd < new_max_disp; ++nd) {
        uint slot = new_pbase | ((new_lhome + nd) & new_pmask);
        uint ne = new_qshift | (nd + 1u);
        uint obs = 0u;
        if (cas_empty(&new_table[slot], ne, obs)) {
            return;
        }
    }
    record_fault(status, 7u, 0u);
}

// GPU-side inter-level transition for multi-level indirect batching on narrow frontiers:
// avoids per-level CPU round-trips on deep narrow models (e.g. chain20000).
// batch_meta layout (8 u32s):
//   [0] levels_done  [1] gen_lo  [2] gen_hi  [3] total_wins
//   [4] live_len     [5] live_buf (0=a, 1=b) [6] stop_reason (0=cont,1=fault,2=empty,3=cap)
//   [7] tg_size
kernel void quot32_prep_next(
    device Status*   status     [[buffer(0)]],
    constant Params& params     [[buffer(1)]],
    device uint*     indirect   [[buffer(2)]],
    device uint*     batch_meta [[buffer(3)]],
    uint             gid        [[thread_position_in_grid]])
{
    if (gid != 0u) return;
    if (batch_meta[6] != 0u) {
        indirect[0] = 0u; indirect[1] = 1u; indirect[2] = 1u;
        return;
    }
    uint fk = atomic_load_explicit(&status->fault_kind, memory_order_relaxed);
    uint nxt = atomic_load_explicit(&status->next_count, memory_order_relaxed);
    uint gl = atomic_load_explicit(&status->gen_lo, memory_order_relaxed);
    uint gh = atomic_load_explicit(&status->gen_hi, memory_order_relaxed);
    uint old_gl = batch_meta[1];
    uint new_gl = old_gl + gl;
    batch_meta[1] = new_gl;
    batch_meta[2] += gh + ((new_gl < old_gl) ? 1u : 0u);
    batch_meta[3] += nxt;
    if (fk != 0u) {
        batch_meta[6] = 1u;
        indirect[0] = 0u; indirect[1] = 1u; indirect[2] = 1u;
        return;
    }
    if (nxt == 0u) {
        batch_meta[4] = 0u;
        batch_meta[6] = 2u;
        indirect[0] = 0u; indirect[1] = 1u; indirect[2] = 1u;
        return;
    }
    batch_meta[0] += 1u;
    batch_meta[4] = nxt;
    batch_meta[5] ^= 1u;
    status->batch_flen = nxt;
    atomic_store_explicit(&status->next_count, 0u, memory_order_relaxed);
    atomic_store_explicit(&status->gen_lo, 0u, memory_order_relaxed);
    atomic_store_explicit(&status->gen_hi, 0u, memory_order_relaxed);
    uint cur_seen = params.seen_count + batch_meta[3];
    uint half_plus_eighth = (params.table_mask >> 1u) + (params.table_mask >> 3u);
    uint max_step_new = nxt * 8u;
    if (nxt > 1024u
        || max_step_new > params.cand_cap
        || cur_seen + max_step_new > half_plus_eighth)
    {
        batch_meta[6] = 3u;
        indirect[0] = 0u; indirect[1] = 1u; indirect[2] = 1u;
        return;
    }
    uint tg = batch_meta[7];
    indirect[0] = (nxt + tg - 1u) / tg;
    indirect[1] = 1u;
    indirect[2] = 1u;
}
"#;

const INLINE62_COMMON: &str = r#"inline uint hash_u2(uint2 s) {
    uint64_t x = uint64_t(s.x) | (uint64_t(s.y) << 32u);
    x ^= x >> 30u;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27u;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31u;
    return uint(x);
}

inline uint2 pack_u2(thread const uint* s) {
    return uint2(s[0], (STATE_WORDS > 1u) ? s[1] : 0u);
}

inline void unpack_u2(uint2 v, thread uint* s) {
    s[0] = v.x;
    if (STATE_WORDS > 1u) s[1] = v.y;
}

"#;

const INLINE62_DIRECT_KERNELS: &str = r#"struct Inline62DirectSink {
    device const uint2* seen_table;
    device uint2*       candidates;
    device Status*      status;
    uint                table_mask;
    uint                part_mask;
    uint                cand_cap;
    uint2               batch[4];
    uint                bn;

    inline void emit(thread const uint* next, thread uint&, thread bool&) {
        uint2 nv = pack_u2(next);
        uint nv_tag = nv.y | 0x80000000u;
        uint ghome = hash_u2(nv) & table_mask;
        uint pbase = ghome & ~part_mask;
        uint lslot = ghome & part_mask;
        bool found = false;
        uint max_probe = min(part_mask, 511u);
        for (uint probe = 0u; probe <= max_probe; ++probe) {
            uint2 e = seen_table[pbase | lslot];
            if (e.y == 0u) break;
            if (e.x == nv.x && e.y == nv_tag) { found = true; break; }
            lslot = (lslot + 1u) & part_mask;
        }
        if (!found) {
            batch[bn++] = nv;
            if (bn == 4u) {
                uint base = atomic_fetch_add_explicit(&status->cand_count, 4u, memory_order_relaxed);
                if (base + 4u <= cand_cap) {
                    candidates[base]      = batch[0];
                    candidates[base + 1u] = batch[1];
                    candidates[base + 2u] = batch[2];
                    candidates[base + 3u] = batch[3];
                } else {
                    record_fault(status, 6u, 0u);
                }
                bn = 0u;
            }
        }
    }

    inline void finish(thread uint&, thread bool&) {}
};

// Kernel 1 (Inline 62-bit exact states):
// - frontier_in holds exact `uint2` states directly (sequential streaming read, zero indirection).
// - seen_table holds `uint2(lo, hi | 0x80000000)` directly (1 single 8-byte DRAM read per probe).
// - invariants are skipped for states already in seen_table (already verified on insertion!).
// - 4-entry register batch + uniform simd_sum / simd_prefix_exclusive_sum reduces global atomics 32x!
kernel void expand_frontier(
    device const uint2*      frontier_in [[buffer(0)]],
    device const uint2*      seen_table  [[buffer(1)]],
    device uint2*            candidates  [[buffer(2)]],
    device Status*           status      [[buffer(3)]],
    constant Params&         params      [[buffer(4)]],
    uint                     gid         [[thread_position_in_grid]])
{
    uint local_gen = 0u;
    Inline62DirectSink sink;
    sink.seen_table = seen_table;
    sink.candidates = candidates;
    sink.status     = status;
    sink.table_mask = params.table_mask;
    sink.part_mask  = params.part_mask;
    sink.cand_cap   = params.cand_cap;
    sink.bn         = 0u;

    if (gid < params.frontier_len) {
        uint cur[STATE_WORDS];
        unpack_u2(frontier_in[gid], cur);
        run_actions(cur, status, local_gen, sink);
    }

    uint bn = sink.bn;
    uint lane_off = simd_prefix_exclusive_sum(bn);
    uint sg_cands = simd_sum(bn);
    uint sg_base = 0u;
    if (simd_is_first() && sg_cands > 0u) {
        sg_base = atomic_fetch_add_explicit(&status->cand_count, sg_cands, memory_order_relaxed);
    }
    sg_base = simd_broadcast_first(sg_base);
    if (bn > 0u) {
        uint base = sg_base + lane_off;
        if (base + bn <= params.cand_cap) {
            for (uint i = 0u; i < bn; ++i) candidates[base + i] = sink.batch[i];
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    uint sg_gen = simd_sum(local_gen);
    if (simd_is_first() && sg_gen > 0u) {
        uint prev = atomic_fetch_add_explicit(&status->gen_lo, sg_gen, memory_order_relaxed);
        if (prev + sg_gen < prev) {
            atomic_fetch_add_explicit(&status->gen_hi, 1u, memory_order_relaxed);
        }
    }
}

// Kernel 2 (Inline 62-bit exact states, direct mode — partition-local probing):
kernel void claim_candidates(
    device atomic_uint*      seen_table   [[buffer(0)]],
    device const uint2*      candidates   [[buffer(1)]],
    device uint*             winner_slots [[buffer(2)]],
    device uint2*            frontier_out [[buffer(3)]],
    device Status*           status       [[buffer(4)]],
    constant Params&         params       [[buffer(5)]],
    uint                     gid          [[thread_position_in_grid]])
{
    uint won = 0u;
    uint win_slot = 0u;
    uint2 c = uint2(0u, 0u);
    if (gid < params.cand_count) {
        c = candidates[gid];
        uint c_tag = c.y | 0x80000000u;
        uint claim_tag = 0x40000000u | gid;
        uint ghome = hash_u2(c) & params.table_mask;
        uint pmask = params.part_mask;
        uint pbase = ghome & ~pmask;
        uint lslot = ghome & pmask;
        uint max_probe = min(pmask, 511u);
        bool found_dup = false;
        for (uint probe = 0u; probe <= max_probe; ++probe) {
            uint slot = pbase | lslot;
            size_t idx = size_t(slot) << 1u;
            uint hi = atomic_load_explicit(&seen_table[idx + 1u], memory_order_relaxed);
            if (hi == 0u) {
                uint obs = 0u;
                if (cas_empty(&seen_table[idx + 1u], claim_tag, obs)) {
                    // Safe to write lo immediately: bit 31 is 0 in claim_tag, so no other thread
                    // reads seen_table[idx] before commit_winners.
                    atomic_store_explicit(&seen_table[idx], c.x, memory_order_relaxed);
                    won = 1u;
                    win_slot = slot;
                    break;
                }
                hi = obs;
            }
            if ((hi & 0x80000000u) != 0u) {
                if (hi == c_tag) {
                    uint lo = atomic_load_explicit(&seen_table[idx], memory_order_relaxed);
                    if (lo == c.x) { found_dup = true; break; }
                }
            } else {
                uint2 other = candidates[hi & 0x3FFFFFFFu];
                if (other.x == c.x && other.y == c.y) { found_dup = true; break; }
            }
            lslot = (lslot + 1u) & pmask;
        }
        if (won == 0u && !found_dup) {
            record_fault(status, 7u, 0u);
        }
    }

    uint lane_off = simd_prefix_exclusive_sum(won);
    uint sg_wins = simd_sum(won);
    uint sg_base = 0u;
    if (simd_is_first() && sg_wins > 0u) {
        sg_base = atomic_fetch_add_explicit(&status->next_count, sg_wins, memory_order_relaxed);
    }
    sg_base = simd_broadcast_first(sg_base);
    if (won != 0u) {
        uint wi = sg_base + lane_off;
        winner_slots[wi] = win_slot;
        frontier_out[params.front_out_base + wi] = c;
        uint flags = 0u;
        int inv = check_invariants_u2(c, flags);
        if (flags != 0u) {
            record_fault(status, fault_code_for(flags), 0u);
        } else if (inv >= 0) {
            record_fault(status, 1u, uint(inv));
        }
    }
}

"#;

const INLINE62_SCATTER_KERNELS: &str = r#"struct Inline62ScatterSink {
    device uint2*       scatter_buf;
    device atomic_uint* bucket_counts;
    device Status*      status;
    uint                pk;
    uint                np_mask;
    uint                scap;

    inline void emit(thread const uint* next, thread uint&, thread bool&) {
        uint2 nv = pack_u2(next);
        uint b = (hash_u2(nv) >> pk) & np_mask;
        uint pos = atomic_fetch_add_explicit(&bucket_counts[b << 4u], 1u, memory_order_relaxed);
        if (pos < scap) {
            scatter_buf[size_t(b) * size_t(scap) + size_t(pos)] = nv;
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    inline void finish(thread uint&, thread bool&) {}
};

// Kernel 2b (Radix-Partitioned Inline 62-bit exact states — SLC-resident):
// Scatters passing successors into P partition slices at ~6.48B items/s.
kernel void expand_scatter(
    device const uint2*      frontier_in   [[buffer(0)]],
    device uint2*            scatter_buf   [[buffer(1)]],
    device atomic_uint*      bucket_counts [[buffer(2)]],
    device Status*           status        [[buffer(3)]],
    constant Params&         params        [[buffer(4)]],
    uint                     gid           [[thread_position_in_grid]])
{
    uint local_gen = 0u;
    if (gid < params.frontier_len) {
        uint cur[STATE_WORDS];
        unpack_u2(frontier_in[params.frontier_base + gid], cur);
        Inline62ScatterSink sink;
        sink.scatter_buf   = scatter_buf;
        sink.bucket_counts = bucket_counts;
        sink.status        = status;
        sink.pk            = params.part_k;
        sink.np_mask       = params.num_parts_mask;
        sink.scap          = params.slice_cap;
        run_actions(cur, status, local_gen, sink);
    }

    uint sg_gen = simd_sum(local_gen);
    if (simd_is_first() && sg_gen > 0u) {
        uint prev = atomic_fetch_add_explicit(&status->gen_lo, sg_gen, memory_order_relaxed);
        if (prev + sg_gen < prev) {
            atomic_fetch_add_explicit(&status->gen_hi, 1u, memory_order_relaxed);
        }
    }
}

// Kernel 2c (Radix-Partitioned Inline 62-bit exact states — SLC-resident claim):
// Linearly-ordered threadgroups keep 1-2 2 MiB partitions hot in the 24 MiB SLC!
// Claim tag `0x40000000 | i` indexes strictly within partition `b`'s slice (never crosses partitions).
kernel void claim_partitions(
    device const uint2*      scatter_buf   [[buffer(0)]],
    device const uint*       bucket_counts [[buffer(1)]],
    device atomic_uint*      seen_table    [[buffer(2)]],
    device uint*             winner_slots  [[buffer(3)]],
    device uint2*            frontier_out  [[buffer(4)]],
    device Status*           status        [[buffer(5)]],
    constant Params&         params        [[buffer(6)]],
    uint                     tg_id         [[threadgroup_position_in_grid]],
    uint                     tid           [[thread_position_in_threadgroup]],
    uint                     tgs           [[threads_per_threadgroup]])
{
    uint tpp = params.tgs_per_part;
    uint b = tg_id / tpp;
    uint local_tg = tg_id - b * tpp;
    uint cnt = bucket_counts[b << 4u];
    uint stride = tpp * tgs;
    uint i0 = local_tg * tgs + tid;
    if (i0 >= cnt) return;

    uint pmask = params.part_mask;
    uint pbase = b << params.part_k;
    size_t slice_base = size_t(b) * size_t(params.slice_cap);

    uint2 w_st[4];
    uint  w_sl[4];
    uint  wn = 0u;
    uint  flags = 0u;
    bool  aborted = false;

    uint max_probe = min(pmask, 511u);
    for (uint i = i0; i < cnt && !aborted; i += stride) {
        if (atomic_load_explicit(&status->fault_kind, memory_order_relaxed) != 0u) break;
        uint2 c = scatter_buf[slice_base + size_t(i)];
        uint c_tag = c.y | 0x80000000u;
        uint claim_tag = 0x40000000u | i;
        uint lslot = hash_u2(c) & pmask;
        bool won = false;
        bool found_dup = false;
        uint win_slot = 0u;
        for (uint probe = 0u; probe <= max_probe; ++probe) {
            uint slot = pbase | lslot;
            size_t idx = size_t(slot) << 1u;
            uint hi = atomic_load_explicit(&seen_table[idx + 1u], memory_order_relaxed);
            if (hi == 0u) {
                uint obs = 0u;
                if (cas_empty(&seen_table[idx + 1u], claim_tag, obs)) {
                    atomic_store_explicit(&seen_table[idx], c.x, memory_order_relaxed);
                    won = true;
                    win_slot = slot;
                    break;
                }
                hi = obs;
            }
            if ((hi & 0x80000000u) != 0u) {
                if (hi == c_tag) {
                    uint lo = atomic_load_explicit(&seen_table[idx], memory_order_relaxed);
                    if (lo == c.x) { found_dup = true; break; }
                }
            } else {
                uint2 other = scatter_buf[slice_base + size_t(hi & 0x3FFFFFFFu)];
                if (other.x == c.x && other.y == c.y) { found_dup = true; break; }
            }
            lslot = (lslot + 1u) & pmask;
        }
        if (!won && !found_dup) {
            record_fault(status, 7u, 0u);
            aborted = true;
            break;
        }
        if (won) {
            int inv = check_invariants_u2(c, flags);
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
            w_st[wn] = c;
            w_sl[wn] = win_slot;
            wn += 1u;
            if (wn == 4u) {
                uint base = atomic_fetch_add_explicit(&status->next_count, 4u, memory_order_relaxed);
                uint out_i = params.front_out_base + base;
                for (uint j = 0u; j < 4u; ++j) {
                    winner_slots[base + j] = w_sl[j];
                    frontier_out[out_i + j] = w_st[j];
                }
                wn = 0u;
            }
        }
    }

    if (wn > 0u) {
        uint lane_off = simd_prefix_exclusive_sum(wn);
        uint sg_wins = simd_sum(wn);
        uint sg_base = 0u;
        if (simd_is_first()) {
            sg_base = atomic_fetch_add_explicit(&status->next_count, sg_wins, memory_order_relaxed);
        }
        sg_base = simd_broadcast_first(sg_base);
        uint base = sg_base + lane_off;
        uint out_i = params.front_out_base + base;
        for (uint j = 0u; j < wn; ++j) {
            winner_slots[base + j] = w_sl[j];
            frontier_out[out_i + j] = w_st[j];
        }
    }
}

"#;

const INLINE62_AUX_KERNELS: &str = r#"// Kernel 3 (Inline 62-bit exact states): minimal 4-byte commit of `hi | 0x80000000u`!
kernel void commit_winners(
    device uint*             seen_table   [[buffer(0)]],
    device const uint*       winner_slots [[buffer(1)]],
    device const uint2*      frontier_out [[buffer(2)]],
    device Status*           status       [[buffer(3)]],
    constant Params&         params       [[buffer(4)]],
    uint                     gid          [[thread_position_in_grid]])
{
    uint n = atomic_load_explicit(&status->next_count, memory_order_relaxed);
    if (gid >= n) return;
    uint slot = winner_slots[gid];
    uint hi = frontier_out[params.front_out_base + gid].y;
    seen_table[(size_t(slot) << 1u) + 1u] = hi | 0x80000000u;
}

// Kernel 4 (Inline 62-bit exact states, partition-aware SLC-resident rehash):
kernel void rehash_table(
    device const uint2*      old_table    [[buffer(0)]],
    device atomic_uint*      new_table    [[buffer(1)]],
    device Status*           status       [[buffer(2)]],
    constant Params&         params       [[buffer(3)]],
    uint                     gid          [[thread_position_in_grid]])
{
    if (gid >= params.seen_count) return;
    uint2 e = old_table[gid];
    if (e.y == 0u) return;
    uint2 s = uint2(e.x, e.y & 0x3FFFFFFFu);
    uint new_ghome = hash_u2(s) & params.new_mask;
    uint new_pmask = params.new_part_mask;
    uint new_pbase = new_ghome & ~new_pmask;
    uint new_lslot = new_ghome & new_pmask;
    uint max_probe = min(new_pmask, 1023u);
    for (uint probe = 0u; probe <= max_probe; ++probe) {
        uint slot = new_pbase | new_lslot;
        size_t idx = size_t(slot) << 1u;
        uint obs = 0u;
        if (cas_empty(&new_table[idx + 1u], e.y, obs)) {
            atomic_store_explicit(&new_table[idx], e.x, memory_order_relaxed);
            return;
        }
        new_lslot = (new_lslot + 1u) & new_pmask;
    }
    record_fault(status, 7u, 0u);
}
"#;

const SLAB_FLAT_KERNELS: &str = r#"// FLAT DIRECT EXACT-STATE SLAB (<= 4M states, zero 2048-partition scatter/page overhead!):
// Table entry (32-bit atomic_uint, 4 bytes/slot):
//   - 0                          : empty
//   - 0x80000000 | cand_idx      : uncommitted claim in `candidates`
//   - (h2 << 23) | (sid + 1)     : committed exact state (`h2` = 8-bit tag filters 99.6% of slab reads;
//                                  `sid` in 0..8,388,606 in flat `seen_slab`)
constant uint SLAB_FLAT_SID_MASK = 0x007FFFFFu;
constant uint SLAB_FLAT_TAG_MASK = 0x7F800000u;

struct SlabFlatSink {
    device uint*   candidates;
    device Status* status;
    uint           cand_cap;
    uint           lane_id;

    __attribute__((noinline)) void emit(thread const uint* next, thread uint&, thread bool&) {
        uint64_t active = uint64_t(simd_vote::vote_t(simd_ballot(true)));
        uint count = uint(popcount(active));
        uint rank = uint(popcount(active & ((1ULL << lane_id) - 1ULL)));
        uint leader = uint(ctz(active));
        uint base = 0u;
        if (lane_id == leader) {
            base = atomic_fetch_add_explicit(&status->cand_count, count, memory_order_relaxed);
        }
        base = simd_broadcast(base, ushort(leader));
        uint ci = base + rank;
        if (ci < cand_cap) {
            size_t off = size_t(ci) * size_t(STATE_WORDS);
            for (uint w = 0u; w < STATE_WORDS; ++w) candidates[off + w] = next[w];
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    inline void finish(thread uint&, thread bool&) {}
};

kernel void expand_frontier_flat(
    device const uint* frontier_in [[buffer(0)]],
    device const uint* seen_slab   [[buffer(1)]],
    device uint*       candidates  [[buffer(2)]],
    device Status*     status      [[buffer(3)]],
    constant Params&   params      [[buffer(4)]],
    uint               gid         [[thread_position_in_grid]],
    uint               lane_id     [[thread_index_in_simdgroup]])
{
    uint local_gen = 0u;
    if (gid < params.frontier_len) {
        uint sid = frontier_in[params.frontier_base + gid];
        size_t off = size_t(sid) * size_t(STATE_WORDS);
        uint cur[STATE_WORDS];
        for (uint w = 0u; w < STATE_WORDS; ++w) cur[w] = seen_slab[off + w];

        SlabFlatSink sink;
        sink.candidates = candidates;
        sink.status     = status;
        sink.cand_cap   = params.cand_cap;
        sink.lane_id    = lane_id;
        run_actions(cur, status, local_gen, sink);
    }

    uint sg_gen = simd_sum(local_gen);
    if (simd_is_first() && sg_gen > 0u) {
        uint prev = atomic_fetch_add_explicit(&status->gen_lo, sg_gen, memory_order_relaxed);
        if (prev + sg_gen < prev) {
            atomic_fetch_add_explicit(&status->gen_hi, 1u, memory_order_relaxed);
        }
    }
}

kernel void claim_candidates_flat(
    device const uint*  candidates   [[buffer(0)]],
    device atomic_uint* seen_table   [[buffer(1)]],
    device uint*        seen_slab    [[buffer(2)]],
    device uint*        winner_slots [[buffer(3)]],
    device uint*        winner_vals  [[buffer(4)]],
    device uint*        frontier_out [[buffer(5)]],
    device Status*      status       [[buffer(6)]],
    constant Params&    params       [[buffer(7)]],
    uint                gid          [[thread_position_in_grid]])
{
    uint won = 0u;
    uint win_slot = 0u;
    uint h2_shifted = 0u;
    uint c[STATE_WORDS];

    if (gid < params.cand_count) {
        size_t coff = size_t(gid) * size_t(STATE_WORDS);
        for (uint w = 0u; w < STATE_WORDS; ++w) c[w] = candidates[coff + w];

        uint64_t h = hash_state64(c);
        uint mask = params.table_mask;
        uint slot = uint(h) & mask;
        h2_shifted = (uint(h >> 32u) & 0xFFu) << 23u;
        uint claim_tag = 0x80000000u | gid;
        bool found_dup = false;
        uint max_probe = min(mask, 511u);

        for (uint probe = 0u; probe <= max_probe; ++probe) {
            uint entry = atomic_load_explicit(&seen_table[slot], memory_order_relaxed);
            if (entry == 0u) {
                uint obs = 0u;
                if (cas_empty(&seen_table[slot], claim_tag, obs)) {
                    won = 1u;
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
            } else if ((entry & SLAB_FLAT_TAG_MASK) == h2_shifted) {
                size_t ooff = size_t((entry & SLAB_FLAT_SID_MASK) - 1u) * size_t(STATE_WORDS);
                bool eq = true;
                for (uint w = 0u; w < STATE_WORDS; ++w) {
                    if (seen_slab[ooff + w] != c[w]) { eq = false; break; }
                }
                if (eq) { found_dup = true; break; }
            }
            slot = (slot + 1u) & mask;
        }
        if (won == 0u && !found_dup) {
            record_fault(status, 7u, 0u);
        }
    }

    uint lane_off = simd_prefix_exclusive_sum(won);
    uint sg_wins = simd_sum(won);
    uint wi_base = 0u;
    if (simd_is_first() && sg_wins > 0u) {
        wi_base = atomic_fetch_add_explicit(&status->next_count, sg_wins, memory_order_relaxed);
    }
    wi_base = simd_broadcast_first(wi_base);
    if (won != 0u) {
        uint wi = wi_base + lane_off;
        uint sid = params.seen_count + wi;
        uint out_i = params.front_out_base + wi;
        if (wi < params.slice_cap && out_i < params.cand_cap && sid < params.new_k) {
            size_t dst = size_t(sid) * size_t(STATE_WORDS);
            for (uint w = 0u; w < STATE_WORDS; ++w) seen_slab[dst + w] = c[w];
            winner_slots[wi] = win_slot;
            winner_vals[wi]  = h2_shifted | (sid + 1u);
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

kernel void commit_winners_flat(
    device uint*       seen_table   [[buffer(0)]],
    device const uint* winner_slots [[buffer(1)]],
    device const uint* winner_vals  [[buffer(2)]],
    device Status*     status       [[buffer(3)]],
    uint               gid          [[thread_position_in_grid]])
{
    uint n = atomic_load_explicit(&status->next_count, memory_order_relaxed);
    if (gid >= n) return;
    seen_table[winner_slots[gid]] = winner_vals[gid];
}

kernel void rehash_table_flat(
    device const uint*  old_table [[buffer(0)]],
    device const uint*  seen_slab [[buffer(1)]],
    device atomic_uint* new_table [[buffer(2)]],
    device Status*      status    [[buffer(3)]],
    constant Params&    params    [[buffer(4)]],
    uint                gid       [[thread_position_in_grid]])
{
    if (gid >= params.seen_count) return;
    uint entry = old_table[gid];
    if (entry == 0u) return;
    uint sid = (entry & SLAB_FLAT_SID_MASK) - 1u;
    size_t off = size_t(sid) * size_t(STATE_WORDS);
    uint s[STATE_WORDS];
    for (uint w = 0u; w < STATE_WORDS; ++w) s[w] = seen_slab[off + w];
    uint64_t h = hash_state64(s);
    uint mask = params.new_mask;
    uint slot = uint(h) & mask;
    uint max_probe = min(mask, 1023u);
    for (uint probe = 0u; probe <= max_probe; ++probe) {
        uint obs = 0u;
        if (cas_empty(&new_table[slot], entry, obs)) return;
        slot = (slot + 1u) & mask;
    }
    record_fault(status, 7u, 0u);
}
"#;

const SLAB_KERNELS: &str = r#"// RADIX-PARTITIONED SLC-RESIDENT EXACT-STATE SLAB (P = 2048 partitions, 4 bytes/table slot!):
// Each partition `b` in 0..2047 owns its own:
//   - hash table slice `seen_table[b << part_k .. (b+1) << part_k]` (4 B/slot, <= 2 MiB at 561M states!)
//   - paged exact-state slab `part_slab_ptrs[(b << 6) | (lid >> 14)]` (16K states/page, <= 13 MiB!)
// Combined working set per partition <= 15 MiB -> fits 100% inside the 24 MiB M4 Pro SLC!
// Disjoint hash slices of 64-bit `h = hash_state64(s)`:
//   - bits  0..part_k-1 : local hash slot `lslot`
//   - bits 32..42       : partition `b` (11 bits -> 2048 partitions)
//   - bits 43..53       : 11-bit tag `h2` (filters 99.95% of probe collisions without touching slab!)
// Table entry (32-bit atomic_uint):
//   - 0                          : empty
//   - 0x80000000 | scatter_idx   : uncommitted claim in partition `b`'s scatter slice
//   - (h2 << 20) | (lid + 1)     : committed exact state (`lid` in 0..1,048,574 -> 2.14B total states!)
constant uint SLAB_PART_MASK = 2047u;
constant uint SLAB_PAGE_SHIFT = 14u;
constant uint SLAB_PAGE_MASK  = (1u << SLAB_PAGE_SHIFT) - 1u;
constant uint SLAB_LID_MASK   = 0xFFFFFu;

inline device const uint* pslab_ptr_c(device const uint64_t* ptbl, uint b, uint lid) {
    return reinterpret_cast<device const uint*>(ptbl[(b << 6u) | (lid >> SLAB_PAGE_SHIFT)])
        + size_t(lid & SLAB_PAGE_MASK) * size_t(STATE_WORDS);
}

inline device uint* pslab_ptr_w(device const uint64_t* ptbl, uint b, uint lid) {
    return reinterpret_cast<device uint*>(ptbl[(b << 6u) | (lid >> SLAB_PAGE_SHIFT)])
        + size_t(lid & SLAB_PAGE_MASK) * size_t(STATE_WORDS);
}

struct SlabScatterSink {
    device uint*        scatter_buf;
    device atomic_uint* bucket_counts;
    device Status*      status;
    uint                scap;

    inline void emit(thread const uint* next, thread uint&, thread bool&) {
        uint64_t h = hash_state64(next);
        uint b = uint(h >> 32u) & SLAB_PART_MASK;
        uint pos = atomic_fetch_add_explicit(&bucket_counts[b << 4u], 1u, memory_order_relaxed);
        if (pos < scap) {
            size_t dst_off = (size_t(b) * size_t(scap) + size_t(pos)) * size_t(STATE_WORDS);
            for (uint i = 0u; i < STATE_WORDS; ++i) scatter_buf[dst_off + i] = next[i];
        } else {
            record_fault(status, 6u, 0u);
        }
    }

    inline void finish(thread uint&, thread bool&) {}
};

// Kernel 1 (Radix-Partitioned SLAB): expand frontier chunk and scatter exact states into 2048 slices.
// Zero seen_table reads here; frontier_in is already grouped by partition `b` so cur reads stay SLC-hot!
kernel void expand_frontier(
    device const uint*       frontier_in    [[buffer(0)]],
    device const uint64_t*   part_slab_ptrs [[buffer(1)]],
    device uint*             scatter_buf    [[buffer(2)]],
    device atomic_uint*      bucket_counts  [[buffer(3)]],
    device Status*           status         [[buffer(4)]],
    constant Params&         params         [[buffer(5)]],
    uint                     gid            [[thread_position_in_grid]])
{
    uint local_gen = 0u;
    if (gid < params.frontier_len) {
        uint sid = frontier_in[params.frontier_base + gid];
        uint cb = sid >> 20u;
        uint clid = sid & SLAB_LID_MASK;
        uint cur[STATE_WORDS];
        device const uint* cur_p = pslab_ptr_c(part_slab_ptrs, cb, clid);
        for (uint i = 0u; i < STATE_WORDS; ++i) cur[i] = cur_p[i];

        SlabScatterSink sink;
        sink.scatter_buf   = scatter_buf;
        sink.bucket_counts = bucket_counts;
        sink.status        = status;
        sink.scap          = params.slice_cap;
        run_actions(cur, status, local_gen, sink);
    }

    uint sg_gen = simd_sum(local_gen);
    if (simd_is_first() && sg_gen > 0u) {
        uint prev = atomic_fetch_add_explicit(&status->gen_lo, sg_gen, memory_order_relaxed);
        if (prev + sg_gen < prev) {
            atomic_fetch_add_explicit(&status->gen_hi, 1u, memory_order_relaxed);
        }
    }
}

// Kernel 2 (Radix-Partitioned SLAB): linear TG order by partition `b` keeps BOTH `seen_table[b]`
// AND `slab[b]` 100% resident in the 24 MiB SLC! 100% exact state verification, 32-bit CAS only!
kernel void claim_candidates(
    device atomic_uint*      seen_table     [[buffer(0)]],
    device const uint64_t*   part_slab_ptrs [[buffer(1)]],
    device const uint*       scatter_buf    [[buffer(2)]],
    device const uint*       bucket_counts  [[buffer(3)]],
    device atomic_uint*      part_counts    [[buffer(4)]],
    device uint*             winner_slots   [[buffer(5)]],
    device uint*             winner_vals    [[buffer(6)]],
    device uint*             frontier_out   [[buffer(7)]],
    device Status*           status         [[buffer(8)]],
    constant Params&         params         [[buffer(9)]],
    uint                     tg_id          [[threadgroup_position_in_grid]],
    uint                     tid            [[thread_position_in_threadgroup]],
    uint                     tgs            [[threads_per_threadgroup]])
{
    uint tpp = params.tgs_per_part;
    uint b = tg_id / tpp;
    uint local_tg = tg_id - b * tpp;
    uint cnt = bucket_counts[b << 4u];
    uint stride = tpp * tgs;
    uint i0 = local_tg * tgs + tid;
    if (i0 >= cnt) return;

    uint pmask = params.part_mask;
    uint pbase = b << params.part_k;
    size_t slice_base = size_t(b) * size_t(params.slice_cap);
    uint c[STATE_WORDS];

    uint max_probe = min(pmask, 511u);
    for (uint i = i0; i < cnt; i += stride) {
        if (atomic_load_explicit(&status->fault_kind, memory_order_relaxed) != 0u) break;
        size_t coff = (slice_base + size_t(i)) * size_t(STATE_WORDS);
        for (uint w = 0u; w < STATE_WORDS; ++w) c[w] = scatter_buf[coff + w];

        uint64_t h = hash_state64(c);
        uint lslot = uint(h) & pmask;
        uint h2_shifted = (uint(h >> 43u) & 0x7FFu) << 20u;
        uint claim_tag = 0x80000000u | i;
        bool won = false;
        bool found_dup = false;
        uint win_slot = 0u;

        for (uint probe = 0u; probe <= max_probe; ++probe) {
            uint slot = pbase | lslot;
            uint entry = atomic_load_explicit(&seen_table[slot], memory_order_relaxed);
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
                size_t ooff = (slice_base + size_t(entry & 0x7FFFFFFFu)) * size_t(STATE_WORDS);
                bool eq = true;
                for (uint w = 0u; w < STATE_WORDS; ++w) {
                    if (scatter_buf[ooff + w] != c[w]) { eq = false; break; }
                }
                if (eq) { found_dup = true; break; }
            } else {
                if ((entry & 0x7FF00000u) == h2_shifted) {
                    device const uint* op = pslab_ptr_c(part_slab_ptrs, b, (entry & SLAB_LID_MASK) - 1u);
                    bool eq = true;
                    for (uint w = 0u; w < STATE_WORDS; ++w) {
                        if (op[w] != c[w]) { eq = false; break; }
                    }
                    if (eq) { found_dup = true; break; }
                }
            }
            lslot = (lslot + 1u) & pmask;
        }
        if (!won && !found_dup) {
            record_fault(status, 7u, 0u);
            break;
        }

        if (won) {
            uint lane_off = simd_prefix_exclusive_sum(1u);
            uint sg_wins = simd_sum(1u);
            uint lid_base = 0u;
            uint wi_base = 0u;
            if (simd_is_first()) {
                lid_base = atomic_fetch_add_explicit(&part_counts[b << 4u], sg_wins, memory_order_relaxed);
                wi_base = atomic_fetch_add_explicit(&status->next_count, sg_wins, memory_order_relaxed);
            }
            lid_base = simd_broadcast_first(lid_base);
            wi_base = simd_broadcast_first(wi_base);
            uint lid = lid_base + lane_off;
            uint wi = wi_base + lane_off;
            uint out_i = params.front_out_base + wi;

            if (wi < params.new_k && out_i < params.cand_cap) {
                device uint* dst = pslab_ptr_w(part_slab_ptrs, b, lid);
                for (uint w = 0u; w < STATE_WORDS; ++w) dst[w] = c[w];
                winner_slots[wi] = win_slot;
                winner_vals[wi] = h2_shifted | (lid + 1u);
                frontier_out[out_i] = (b << 20u) | lid;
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
}

// Kernel 3 (Radix-Partitioned SLAB): single 4-byte commit in partition order!
kernel void commit_winners(
    device uint*             seen_table   [[buffer(0)]],
    device const uint*       winner_slots [[buffer(1)]],
    device const uint*       winner_vals  [[buffer(2)]],
    device Status*           status       [[buffer(3)]],
    uint                     gid          [[thread_position_in_grid]])
{
    uint n = atomic_load_explicit(&status->next_count, memory_order_relaxed);
    if (gid >= n) return;
    seen_table[winner_slots[gid]] = winner_vals[gid];
}

// Kernel 4 (Radix-Partitioned SLAB): SLC-resident partition-ordered rehash directly from slab[b]!
kernel void rehash_table(
    device const uint64_t*   part_slab_ptrs [[buffer(0)]],
    device const uint*       part_counts    [[buffer(1)]],
    device atomic_uint*      new_table      [[buffer(2)]],
    device Status*           status         [[buffer(3)]],
    constant Params&         params         [[buffer(4)]],
    uint                     tg_id          [[threadgroup_position_in_grid]],
    uint                     tid            [[thread_position_in_threadgroup]],
    uint                     tgs            [[threads_per_threadgroup]])
{
    uint tpp = params.tgs_per_part;
    uint b = tg_id / tpp;
    uint local_tg = tg_id - b * tpp;
    uint cnt = part_counts[b << 4u];
    uint stride = tpp * tgs;
    uint i0 = local_tg * tgs + tid;
    if (i0 >= cnt) return;

    uint new_pmask = params.new_part_mask;
    uint new_pbase = b << params.new_k;
    uint max_probe = min(new_pmask, 1023u);
    uint s[STATE_WORDS];
    for (uint lid = i0; lid < cnt; lid += stride) {
        if (atomic_load_explicit(&status->fault_kind, memory_order_relaxed) != 0u) break;
        device const uint* sp = pslab_ptr_c(part_slab_ptrs, b, lid);
        for (uint w = 0u; w < STATE_WORDS; ++w) s[w] = sp[w];
        uint64_t h = hash_state64(s);
        uint lslot = uint(h) & new_pmask;
        uint val = ((uint(h >> 43u) & 0x7FFu) << 20u) | (lid + 1u);
        bool placed = false;
        for (uint probe = 0u; probe <= max_probe; ++probe) {
            uint slot = new_pbase | lslot;
            uint obs = 0u;
            if (cas_empty(&new_table[slot], val, obs)) { placed = true; break; }
            lslot = (lslot + 1u) & new_pmask;
        }
        if (!placed) {
            record_fault(status, 7u, 0u);
            break;
        }
    }
}
"#;

/// Soundly proves that every scalar read, constant, bitset, and intermediate arithmetic result
/// in `prog` fits strictly within `int32_t` without overflow or wraparound (P0-R).
/// If ANY leaf or intermediate cannot be bounded inside `[-2^31 + 1, 2^31 - 1]`, returns `false`
/// so the kernel uses checked `int64_t` arithmetic.
fn program_fits_i32(prog: &PackedProgram) -> bool {
    const MAX_I32: i64 = (i32::MAX as i64) - 1;

    fn kind_bound(kind: ScalarKind) -> Option<i64> {
        match kind {
            ScalarKind::Bool => Some(1),
            ScalarKind::Range { lo, hi, .. } => {
                let a = lo.checked_abs()?.max(hi.checked_abs()?);
                (a <= MAX_I32).then_some(a)
            }
            ScalarKind::SignedInt { bits } if bits <= 16 => Some(1i64 << (bits - 1)),
            ScalarKind::UnsignedInt { bits } if bits <= 16 => Some((1i64 << bits) - 1),
            ScalarKind::Enum { count, .. } => Some(i64::from(count)),
            ScalarKind::BitSet64 { bits } | ScalarKind::RawBits { bits } if bits <= 30 => {
                Some((1i64 << bits) - 1)
            }
            _ => None,
        }
    }

    fn expr_bound(e: &PExpr, vars: &mut Vec<(u32, i64)>) -> Option<i64> {
        let b = match e {
            PExpr::Bool(_) => 1,
            PExpr::Int(n) => n.checked_abs()?,
            PExpr::Bits(v) => {
                if *v >= (1u64 << 30) {
                    return None;
                }
                *v as i64
            }
            PExpr::Var(id) => vars.iter().rev().find(|(v, _)| v == id)?.1,
            PExpr::Read { kind, .. } => kind_bound(*kind)?,
            PExpr::ReadIndexed { index, kind, .. } => {
                expr_bound(index, vars)?;
                kind_bound(*kind)?
            }
            PExpr::HasKey { index, .. } => {
                expr_bound(index, vars)?;
                1
            }
            PExpr::MapLen { count, .. } => i64::from(*count),
            PExpr::Not(inner) => {
                expr_bound(inner, vars)?;
                1
            }
            PExpr::Neg(inner) => expr_bound(inner, vars)?,
            PExpr::BitLen(inner) => {
                expr_bound(inner, vars)?;
                30
            }
            PExpr::BitIn { idx, set, domain_len } => {
                if *domain_len > 30 {
                    return None;
                }
                expr_bound(idx, vars)?;
                expr_bound(set, vars)?;
                1
            }
            PExpr::BitSingleton { idx, domain_len } => {
                if *domain_len > 30 {
                    return None;
                }
                expr_bound(idx, vars)?;
                (1i64 << *domain_len) - 1
            }
            PExpr::BitRange { lo, hi, domain_lo, domain_len } => {
                if *domain_len > 30 {
                    return None;
                }
                let lb = expr_bound(lo, vars)?;
                let hb = expr_bound(hi, vars)?;
                lb.checked_add(domain_lo.checked_abs()?)?;
                hb.checked_add(domain_lo.checked_abs()?)?;
                (1i64 << *domain_len) - 1
            }
            PExpr::BitExtremum { set, domain_lo, .. } => {
                expr_bound(set, vars)?;
                domain_lo.checked_abs()?.checked_add(64)?
            }
            PExpr::PackBits { parts } => {
                let mut max_end = 0u32;
                for (off, kind, pe) in parts {
                    kind_bound(*kind)?;
                    expr_bound(pe, vars)?;
                    max_end = max_end.max(off + kind.bits());
                }
                if max_end > 30 {
                    return None;
                }
                (1i64 << max_end) - 1
            }
            PExpr::ExtractBits { val, kind, .. } => {
                expr_bound(val, vars)?;
                kind_bound(*kind)?
            }
            PExpr::Bin { op, lhs, rhs } => {
                let lb = expr_bound(lhs, vars)?;
                let rb = expr_bound(rhs, vars)?;
                match op {
                    PBinOp::And
                    | PBinOp::Or
                    | PBinOp::Implies
                    | PBinOp::Eq
                    | PBinOp::Ne
                    | PBinOp::Lt
                    | PBinOp::Le
                    | PBinOp::Gt
                    | PBinOp::Ge
                    | PBinOp::BitSubset => 1,
                    PBinOp::Add | PBinOp::Sub => lb.checked_add(rb)?,
                    PBinOp::Mul => lb.checked_mul(rb)?,
                    PBinOp::Div | PBinOp::Rem => lb.max(rb),
                    PBinOp::BitOr | PBinOp::BitAnd | PBinOp::BitDiff => lb | rb,
                }
            }
            PExpr::If { cond, then, otherwise } => {
                expr_bound(cond, vars)?;
                expr_bound(then, vars)?.max(expr_bound(otherwise, vars)?)
            }
            PExpr::Let { var, val, body } => {
                let vb = expr_bound(val, vars)?;
                vars.push((*var, vb));
                let res = expr_bound(body, vars);
                vars.pop();
                res?
            }
            PExpr::QuantRange { var, lo, hi, body, .. } => {
                let lb = expr_bound(lo, vars)?;
                let hb = expr_bound(hi, vars)?;
                // Account for `++_v` reaching `hi + 1` at loop termination!
                let vb = lb.max(hb).checked_add(1)?;
                if vb > MAX_I32 {
                    return None;
                }
                vars.push((*var, vb));
                let res = expr_bound(body, vars);
                vars.pop();
                res?;
                1
            }
            PExpr::QuantBits { var, words, domain_lo, domain_len, body, .. } => {
                if *domain_len > 30 {
                    return None;
                }
                for w in words {
                    expr_bound(w, vars)?;
                }
                let vb = domain_lo.checked_abs()?.checked_add(i64::from(*domain_len))?;
                if vb > MAX_I32 {
                    return None;
                }
                vars.push((*var, vb));
                let res = expr_bound(body, vars);
                vars.pop();
                res?;
                1
            }
            PExpr::CheckSeqCap { len, cap } => {
                expr_bound(len, vars)?;
                i64::from(*cap)
            }
            PExpr::FloatOp { .. } | PExpr::RationalOp { .. } => return None,
        };
        (b <= MAX_I32).then_some(b)
    }

    fn check_writes(writes: &[FieldWrite], vars: &mut Vec<(u32, i64)>) -> bool {
        writes.iter().all(|w| match w {
            FieldWrite::Scalar { kind, value, .. } => {
                kind_bound(*kind).is_some() && expr_bound(value, vars).is_some()
            }
            FieldWrite::Indexed { index, kind, value, .. } => {
                kind_bound(*kind).is_some()
                    && expr_bound(index, vars).is_some()
                    && expr_bound(value, vars).is_some()
            }
            FieldWrite::RemoveKey { index, .. } => expr_bound(index, vars).is_some(),
            FieldWrite::ZeroBits { .. } => true,
            FieldWrite::Cond { cond, then, otherwise } => {
                expr_bound(cond, vars).is_some()
                    && check_writes(then, vars)
                    && check_writes(otherwise, vars)
            }
            FieldWrite::Let { var, val, .. } => match expr_bound(val, vars) {
                Some(b) => {
                    vars.push((*var, b));
                    true
                }
                None => false,
            },
        })
    }

    let check_e = |e: &PExpr| expr_bound(e, &mut Vec::new()).is_some();
    let check_action = |a: &crate::lower::FlatAction| {
        let mut vars = Vec::new();
        for step in &a.pre {
            match step {
                PreStep::Guard(g) => {
                    if expr_bound(g, &mut vars).is_none() {
                        return false;
                    }
                }
                PreStep::Let { var, val } => {
                    let Some(vb) = expr_bound(val, &mut vars) else {
                        return false;
                    };
                    vars.push((*var, vb));
                }
            }
        }
        check_writes(&a.writes, &mut vars)
    };
    prog.actions.iter().all(check_action)
        && prog.invariants.iter().all(|(_, e)| check_e(e))
        && prog.step_properties.iter().all(|(_, e)| check_e(e))
        && prog.constraints.iter().all(check_e)
        && prog.step_constraints.iter().all(check_e)
        && prog.terminal.as_ref().is_none_or(check_e)
}

fn pexpr_statically_false(e: &PExpr) -> bool {
    match e {
        PExpr::Bool(false) => true,
        PExpr::Not(inner) => matches!(inner.as_ref(), PExpr::Bool(true)),
        PExpr::Bin { op: PBinOp::And, lhs, rhs } => {
            pexpr_statically_false(lhs) || pexpr_statically_false(rhs)
        }
        PExpr::Let { body, .. } => pexpr_statically_false(body),
        _ => false,
    }
}

fn action_is_dead_end(act: &crate::lower::FlatAction) -> bool {
    act.pre.iter().any(|s| matches!(s, PreStep::Guard(g) if pexpr_statically_false(g)))
}

/// Emits `writes`; `vars` holds the intervals of the `let`s in scope, for `write_in_range`.
fn emit_writes_msl(
    s: &mut Source,
    eg: &mut ExprGen,
    prog: &PackedProgram,
    writes: &[FieldWrite],
    use_i32: bool,
    ind: &str,
    vars: &mut VarRanges,
) {
    for (wi, wr) in writes.iter().enumerate() {
        let field_idx = prog
            .layout
            .fields
            .iter()
            .position(|f| match wr {
                FieldWrite::Scalar { field_name, .. }
                | FieldWrite::Indexed { field_name, .. }
                | FieldWrite::Let { field_name, .. } => f.name == *field_name,
                FieldWrite::RemoveKey { .. }
                | FieldWrite::ZeroBits { .. }
                | FieldWrite::Cond { .. } => false,
            })
            .unwrap_or(wi);
        match wr {
            FieldWrite::Scalar { bit_offset, kind, value, .. } => {
                let v = eg.emit(s, value, false, ind);
                if !expr_is_pure(value, use_i32) {
                    writeln!(
                        s,
                        "{ind}if (flags != 0u) {{ if (flags & FLAG_RANGE_VIOL) range_id = {field_idx}u; return false; }}"
                    );
                }
                let off = format!("{bit_offset}u");
                if write_in_range(*kind, value, vars) {
                    emit_write_scalar_in_range(s, "next", &off, *kind, &v, ind);
                } else {
                    emit_write_scalar(s, "next", &off, *kind, &v, field_idx, ind);
                    if write_can_fail(*kind) {
                        writeln!(s, "{ind}if (flags != 0u) return false;");
                    }
                }
            }
            FieldWrite::Indexed {
                base_offset,
                stride_bits,
                count,
                is_partial,
                index,
                kind,
                value,
                ..
            } => {
                let iv = eg.emit(s, index, false, ind);
                writeln!(
                    s,
                    "{ind}if (flags != 0u) {{ if (flags & FLAG_RANGE_VIOL) range_id = {field_idx}u; return false; }}"
                );
                writeln!(
                    s,
                    "{ind}if ({iv} < Val(0) || {iv} >= Val({count})) {{ flags |= FLAG_RANGE_VIOL; range_id = {field_idx}u; return false; }}"
                );
                let vv = eg.emit(s, value, false, ind);
                writeln!(
                    s,
                    "{ind}if (flags != 0u) {{ if (flags & FLAG_RANGE_VIOL) range_id = {field_idx}u; return false; }}"
                );
                let off = eg.fresh("off");
                writeln!(s, "{ind}uint {off} = {base_offset}u + uint({iv}) * {stride_bits}u;");
                let slot = if *is_partial {
                    writeln!(s, "{ind}write_bits(next, {off}, 1u, 1u);");
                    format!("({off} + 1u)")
                } else {
                    off
                };
                if write_in_range(*kind, value, vars) {
                    emit_write_scalar_in_range(s, "next", &slot, *kind, &vv, ind);
                } else {
                    emit_write_scalar(s, "next", &slot, *kind, &vv, field_idx, ind);
                    writeln!(s, "{ind}if (flags != 0u) return false;");
                }
            }
            FieldWrite::RemoveKey { base_offset, slot_bits, count, index } => {
                let iv = eg.emit(s, index, false, ind);
                writeln!(s, "{ind}if (flags != 0u) return false;");
                writeln!(s, "{ind}if ({iv} >= Val(0) && {iv} < Val({count})) {{");
                let off = eg.fresh("off");
                writeln!(s, "{ind}    uint {off} = {base_offset}u + uint({iv}) * {slot_bits}u;");
                writeln!(
                    s,
                    "{ind}    for (uint _b = 0u; _b < {slot_bits}u; ++_b) write_bits(next, {off} + _b, 1u, 0u);"
                );
                writeln!(s, "{ind}}}");
            }
            FieldWrite::ZeroBits { bit_offset, width } => {
                let mut off = *bit_offset;
                let mut rem = *width;
                while rem > 0 {
                    let chunk = rem.min(32);
                    writeln!(s, "{ind}write_bits(next, {off}u, {chunk}u, 0u);");
                    off += chunk;
                    rem -= chunk;
                }
            }
            FieldWrite::Cond { cond, then, otherwise } => {
                let cv = eg.emit(s, cond, false, ind);
                if !expr_is_pure(cond, use_i32) {
                    writeln!(s, "{ind}if (flags != 0u) return false;");
                }
                let inner = format!("{ind}    ");
                let scope = vars.len();
                writeln!(s, "{ind}if ({cv} != Val(0)) {{");
                emit_writes_msl(s, eg, prog, then, use_i32, &inner, vars);
                vars.truncate(scope);
                if !otherwise.is_empty() {
                    writeln!(s, "{ind}}} else {{");
                    emit_writes_msl(s, eg, prog, otherwise, use_i32, &inner, vars);
                    vars.truncate(scope);
                }
                writeln!(s, "{ind}}}");
            }
            FieldWrite::Let { var, val, .. } => {
                // The checks of the scalar write it stands in for.
                let v = eg.emit(s, val, false, ind);
                if !expr_is_pure(val, use_i32) {
                    writeln!(
                        s,
                        "{ind}if (flags != 0u) {{ if (flags & FLAG_RANGE_VIOL) range_id = {field_idx}u; return false; }}"
                    );
                }
                writeln!(s, "{ind}Val _v{var} = {v};");
                let r = value_range(val, vars);
                vars.push((*var, r));
            }
        }
    }
}

/// The values a write of `kind` accepts, exactly as `emit_write_scalar` checks them, or `None`
/// for a kind it writes unchecked.
fn checked_write_range(kind: ScalarKind) -> Option<(i64, i64)> {
    match kind {
        ScalarKind::Range { lo, hi, .. } => Some((lo, hi)),
        ScalarKind::SignedInt { bits } if (1..=63).contains(&bits) => {
            let bias = 1i64 << (bits - 1);
            Some((-bias, bias - 1))
        }
        ScalarKind::UnsignedInt { bits } if bits <= 62 => Some((0, (1i64 << bits) - 1)),
        ScalarKind::Enum { count, .. } => (count > 0).then(|| (0, i64::from(count) - 1)),
        ScalarKind::SignedInt { .. } | ScalarKind::UnsignedInt { .. } => None,
        ScalarKind::Bool
        | ScalarKind::RawBits { .. }
        | ScalarKind::RawBits64
        | ScalarKind::BitSet64 { .. } => None,
    }
}

/// Whether `value` always fits a write of `kind`, so the write needs no range check and no
/// early return after it (P2-AV). Metal's back end compiles each early return into the kernel's
/// control flow: a sequence's unrolled slot writes, one checked write per slot, took AGX tens
/// of seconds to compile with a few copies of push and tail in one kernel. Whether computing
/// `value` failed is checked before the write either way.
fn write_in_range(kind: ScalarKind, value: &PExpr, vars: &mut VarRanges) -> bool {
    match (checked_write_range(kind), value_range(value, vars)) {
        (Some((klo, khi)), Some((lo, hi))) => klo <= lo && hi <= khi,
        _ => false,
    }
}

/// `emit_write_scalar` for a value `write_in_range` proved fits `kind`.
fn emit_write_scalar_in_range(
    out: &mut Source,
    buf: &str,
    off_expr: &str,
    kind: ScalarKind,
    val_expr: &str,
    ind: &str,
) {
    let bits = match kind {
        ScalarKind::Range { lo, bits, .. } => {
            let v = format!("uint({val_expr} - Val({lo}))");
            writeln!(out, "{ind}write_bits({buf}, {off_expr}, {bits}u, {v});");
            return;
        }
        ScalarKind::SignedInt { bits } => {
            let bias = 1i64 << (bits - 1);
            let v = format!("uint({val_expr} + Val({bias}))");
            writeln!(out, "{ind}write_bits({buf}, {off_expr}, {bits}u, {v});");
            return;
        }
        ScalarKind::UnsignedInt { bits } | ScalarKind::Enum { bits, .. } => bits,
        ScalarKind::Bool
        | ScalarKind::RawBits { .. }
        | ScalarKind::RawBits64
        | ScalarKind::BitSet64 { .. } => {
            unreachable!("write_in_range accepts only checked kinds")
        }
    };
    writeln!(out, "{ind}write_bits({buf}, {off_expr}, {bits}u, uint({val_expr}));");
}

fn write_can_fail(kind: ScalarKind) -> bool {
    matches!(
        kind,
        ScalarKind::Range { .. }
            | ScalarKind::SignedInt { .. }
            | ScalarKind::UnsignedInt { .. }
            | ScalarKind::Enum { .. }
    )
}

fn expr_is_pure(e: &PExpr, use_i32: bool) -> bool {
    match e {
        PExpr::Bool(_)
        | PExpr::Int(_)
        | PExpr::Bits(_)
        | PExpr::Var(_)
        | PExpr::Read { .. }
        | PExpr::MapLen { .. } => true,
        PExpr::ReadIndexed { .. }
        | PExpr::BitExtremum { .. }
        | PExpr::BitSingleton { .. }
        | PExpr::CheckSeqCap { .. }
        | PExpr::FloatOp { .. }
        | PExpr::RationalOp { .. } => false,
        PExpr::Neg(index) => use_i32 && expr_is_pure(index, use_i32),
        PExpr::HasKey { index, .. }
        | PExpr::Not(index)
        | PExpr::BitLen(index)
        | PExpr::ExtractBits { val: index, .. } => expr_is_pure(index, use_i32),
        PExpr::BitIn { idx, set, .. } => expr_is_pure(idx, use_i32) && expr_is_pure(set, use_i32),
        PExpr::BitRange { lo, hi, .. } => expr_is_pure(lo, use_i32) && expr_is_pure(hi, use_i32),
        PExpr::Bin { op, lhs, rhs } => {
            let op_pure = match op {
                PBinOp::Div | PBinOp::Rem => false,
                PBinOp::Add | PBinOp::Sub | PBinOp::Mul => use_i32,
                _ => true,
            };
            op_pure && expr_is_pure(lhs, use_i32) && expr_is_pure(rhs, use_i32)
        }
        PExpr::If { cond, then, otherwise } => {
            expr_is_pure(cond, use_i32)
                && expr_is_pure(then, use_i32)
                && expr_is_pure(otherwise, use_i32)
        }
        PExpr::Let { val, body, .. } => expr_is_pure(val, use_i32) && expr_is_pure(body, use_i32),
        PExpr::QuantRange { lo, hi, body, .. } => {
            !crate::lower::quant_range_is_dynamic(lo, hi)
                && expr_is_pure(lo, use_i32)
                && expr_is_pure(hi, use_i32)
                && expr_is_pure(body, use_i32)
        }
        PExpr::QuantBits { words, body, .. } => {
            words.iter().all(|w| expr_is_pure(w, use_i32)) && expr_is_pure(body, use_i32)
        }
        PExpr::PackBits { parts } => {
            parts.iter().all(|(_, k, pe)| !write_can_fail(*k) && expr_is_pure(pe, use_i32))
        }
    }
}

struct ExprGen {
    tmp: u32,
    use_i32: bool,
}

impl ExprGen {
    fn new(use_i32: bool) -> Self {
        Self { tmp: 0, use_i32 }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.tmp;
        self.tmp += 1;
        format!("_{prefix}{id}")
    }

    fn emit(&mut self, out: &mut Source, expr: &PExpr, has_next: bool, ind: &str) -> String {
        match expr {
            PExpr::Bool(b) => {
                if *b {
                    "Val(1)".to_owned()
                } else {
                    "Val(0)".to_owned()
                }
            }
            PExpr::Int(n) => {
                if *n == i64::MIN {
                    "Val(-9223372036854775807LL - 1LL)".to_owned()
                } else {
                    format!("Val({n})")
                }
            }
            PExpr::Bits(b) => format!("Val({b}ULL)"),
            PExpr::Var(id) => format!("_v{id}"),
            PExpr::Read { which, bit_offset, kind } => {
                let buf = match which {
                    StateRef::Cur => "cur",
                    StateRef::Next => {
                        debug_assert!(has_next);
                        "next"
                    }
                };
                let dst = self.fresh("r");
                emit_read_scalar(out, &dst, buf, &format!("{bit_offset}u"), *kind, ind);
                dst
            }
            PExpr::ReadIndexed {
                which,
                base_offset,
                stride_bits,
                count,
                is_partial,
                index,
                kind,
            } => {
                let iv = self.emit(out, index, has_next, ind);
                let dst = self.fresh("ri");
                let buf = match which {
                    StateRef::Cur => "cur",
                    StateRef::Next => "next",
                };
                writeln!(out, "{ind}Val {dst} = Val(0);");
                writeln!(out, "{ind}if (flags == 0u) {{");
                writeln!(
                    out,
                    "{ind}    if ({iv} < Val(0) || {iv} >= Val({count})) {{ flags |= FLAG_EVAL_ERR; }} else {{"
                );
                let off = self.fresh("off");
                writeln!(
                    out,
                    "{ind}        uint {off} = {base_offset}u + uint({iv}) * {stride_bits}u;"
                );
                if *is_partial {
                    writeln!(
                        out,
                        "{ind}        if (read_bits({buf}, {off}, 1u) == 0u) {{ flags |= FLAG_EVAL_ERR; }} else {{"
                    );
                    emit_read_scalar_assign(
                        out,
                        &dst,
                        buf,
                        &format!("({off} + 1u)"),
                        *kind,
                        &format!("{ind}            "),
                    );
                    writeln!(out, "{ind}        }}");
                } else {
                    emit_read_scalar_assign(out, &dst, buf, &off, *kind, &format!("{ind}        "));
                }
                writeln!(out, "{ind}    }}");
                writeln!(out, "{ind}}}");
                dst
            }
            PExpr::HasKey { which, base_offset, slot_bits, count, index } => {
                let iv = self.emit(out, index, has_next, ind);
                let dst = self.fresh("hk");
                let buf = match which {
                    StateRef::Cur => "cur",
                    StateRef::Next => "next",
                };
                writeln!(
                    out,
                    "{ind}Val {dst} = ({iv} >= Val(0) && {iv} < Val({count}) && read_bits({buf}, {base_offset}u + uint({iv}) * {slot_bits}u, 1u) != 0u) ? Val(1) : Val(0);"
                );
                dst
            }
            PExpr::MapLen { which, base_offset, slot_bits, count } => {
                let dst = self.fresh("ml");
                let buf = match which {
                    StateRef::Cur => "cur",
                    StateRef::Next => "next",
                };
                writeln!(out, "{ind}Val {dst} = Val(0);");
                writeln!(
                    out,
                    "{ind}for (uint _k = 0u; _k < {count}u; ++_k) {{ if (read_bits({buf}, {base_offset}u + _k * {slot_bits}u, 1u) != 0u) {dst} += Val(1); }}"
                );
                dst
            }
            PExpr::Not(inner) => {
                let v = self.emit(out, inner, has_next, ind);
                let dst = self.fresh("n");
                writeln!(out, "{ind}Val {dst} = ({v} == Val(0)) ? Val(1) : Val(0);");
                dst
            }
            PExpr::Neg(inner) => {
                let v = self.emit(out, inner, has_next, ind);
                let dst = self.fresh("ng");
                if self.use_i32 {
                    writeln!(out, "{ind}Val {dst} = -{v};");
                } else {
                    writeln!(out, "{ind}Val {dst} = safe_neg({v}, flags);");
                }
                dst
            }
            PExpr::Bin { op, lhs, rhs } => match op {
                PBinOp::And
                    if expr_is_pure(lhs, self.use_i32) && expr_is_pure(rhs, self.use_i32) =>
                {
                    let l = self.emit(out, lhs, has_next, ind);
                    let r = self.emit(out, rhs, has_next, ind);
                    let dst = self.fresh("and");
                    writeln!(
                        out,
                        "{ind}Val {dst} = ({l} != Val(0) && {r} != Val(0)) ? Val(1) : Val(0);"
                    );
                    dst
                }
                PBinOp::Or
                    if expr_is_pure(lhs, self.use_i32) && expr_is_pure(rhs, self.use_i32) =>
                {
                    let l = self.emit(out, lhs, has_next, ind);
                    let r = self.emit(out, rhs, has_next, ind);
                    let dst = self.fresh("or");
                    writeln!(
                        out,
                        "{ind}Val {dst} = ({l} != Val(0) || {r} != Val(0)) ? Val(1) : Val(0);"
                    );
                    dst
                }
                PBinOp::Implies
                    if expr_is_pure(lhs, self.use_i32) && expr_is_pure(rhs, self.use_i32) =>
                {
                    let l = self.emit(out, lhs, has_next, ind);
                    let r = self.emit(out, rhs, has_next, ind);
                    let dst = self.fresh("imp");
                    writeln!(
                        out,
                        "{ind}Val {dst} = ({l} == Val(0) || {r} != Val(0)) ? Val(1) : Val(0);"
                    );
                    dst
                }
                PBinOp::And => {
                    let l = self.emit(out, lhs, has_next, ind);
                    let dst = self.fresh("and");
                    writeln!(out, "{ind}Val {dst} = Val(0);");
                    writeln!(out, "{ind}if (flags == 0u && {l} != Val(0)) {{");
                    let r = self.emit(out, rhs, has_next, &format!("{ind}    "));
                    writeln!(out, "{ind}    {dst} = ({r} != Val(0)) ? Val(1) : Val(0);");
                    writeln!(out, "{ind}}}");
                    dst
                }
                PBinOp::Or => {
                    let l = self.emit(out, lhs, has_next, ind);
                    let dst = self.fresh("or");
                    writeln!(out, "{ind}Val {dst} = Val(1);");
                    writeln!(out, "{ind}if (flags == 0u && {l} == Val(0)) {{");
                    let r = self.emit(out, rhs, has_next, &format!("{ind}    "));
                    writeln!(out, "{ind}    {dst} = ({r} != Val(0)) ? Val(1) : Val(0);");
                    writeln!(out, "{ind}}}");
                    dst
                }
                PBinOp::Implies => {
                    let l = self.emit(out, lhs, has_next, ind);
                    let dst = self.fresh("imp");
                    writeln!(out, "{ind}Val {dst} = Val(1);");
                    writeln!(out, "{ind}if (flags == 0u && {l} != Val(0)) {{");
                    let r = self.emit(out, rhs, has_next, &format!("{ind}    "));
                    writeln!(out, "{ind}    {dst} = ({r} != Val(0)) ? Val(1) : Val(0);");
                    writeln!(out, "{ind}}}");
                    dst
                }
                _ => {
                    let l = self.emit(out, lhs, has_next, ind);
                    let r = self.emit(out, rhs, has_next, ind);
                    let dst = self.fresh("b");
                    let rhs_expr = match op {
                        PBinOp::Eq => format!("({l} == {r}) ? Val(1) : Val(0)"),
                        PBinOp::Ne => format!("({l} != {r}) ? Val(1) : Val(0)"),
                        PBinOp::Lt => format!("({l} < {r}) ? Val(1) : Val(0)"),
                        PBinOp::Le => format!("({l} <= {r}) ? Val(1) : Val(0)"),
                        PBinOp::Gt => format!("({l} > {r}) ? Val(1) : Val(0)"),
                        PBinOp::Ge => format!("({l} >= {r}) ? Val(1) : Val(0)"),
                        PBinOp::Add => {
                            if self.use_i32 {
                                format!("({l} + {r})")
                            } else {
                                format!("safe_add({l}, {r}, flags)")
                            }
                        }
                        PBinOp::Sub => {
                            if self.use_i32 {
                                format!("({l} - {r})")
                            } else {
                                format!("safe_sub({l}, {r}, flags)")
                            }
                        }
                        PBinOp::Mul => {
                            if self.use_i32 {
                                format!("({l} * {r})")
                            } else {
                                format!("safe_mul({l}, {r}, flags)")
                            }
                        }
                        PBinOp::Div => format!("safe_div({l}, {r}, flags)"),
                        PBinOp::Rem => format!("safe_rem({l}, {r}, flags)"),
                        PBinOp::BitOr => format!("Val(UVal({l}) | UVal({r}))"),
                        PBinOp::BitAnd => format!("Val(UVal({l}) & UVal({r}))"),
                        PBinOp::BitDiff => format!("Val(UVal({l}) & ~UVal({r}))"),
                        PBinOp::BitSubset => {
                            format!("((UVal({l}) & ~UVal({r})) == UVal(0)) ? Val(1) : Val(0)")
                        }
                        PBinOp::And | PBinOp::Or | PBinOp::Implies => unreachable!(),
                    };
                    writeln!(out, "{ind}Val {dst} = {rhs_expr};");
                    dst
                }
            },
            PExpr::BitLen(inner) => {
                let v = self.emit(out, inner, has_next, ind);
                let dst = self.fresh("bl");
                writeln!(out, "{ind}Val {dst} = popcount_val(UVal({v}));");
                dst
            }
            PExpr::BitIn { idx, set, domain_len } => {
                let iv = self.emit(out, idx, has_next, ind);
                let sv = self.emit(out, set, has_next, ind);
                let dst = self.fresh("bi");
                writeln!(
                    out,
                    "{ind}Val {dst} = ({iv} >= Val(0) && {iv} < Val({domain_len}) && ((UVal({sv}) >> uint({iv})) & UVal(1)) != UVal(0)) ? Val(1) : Val(0);"
                );
                dst
            }
            PExpr::BitSingleton { idx, domain_len } => {
                let iv = self.emit(out, idx, has_next, ind);
                let dst = self.fresh("bs");
                writeln!(out, "{ind}Val {dst} = Val(0);");
                writeln!(
                    out,
                    "{ind}if (flags == 0u) {{ if ({iv} < Val(0) || {iv} >= Val({domain_len})) {{ flags |= FLAG_SET_OOB; }} else {{ {dst} = Val(UVal(1) << uint({iv})); }} }}"
                );
                dst
            }
            PExpr::BitRange { lo, hi, domain_lo, domain_len } => {
                let lv = self.emit(out, lo, has_next, ind);
                let hv = self.emit(out, hi, has_next, ind);
                let dst = self.fresh("br");
                writeln!(out, "{ind}UVal {dst}_u = UVal(0);");
                writeln!(out, "{ind}for (Val _x = {lv}; _x <= {hv}; ++_x) {{");
                writeln!(
                    out,
                    "{ind}    Val _ix = _x - Val({domain_lo}); if (_ix >= Val(0) && _ix < Val({domain_len})) {dst}_u |= (UVal(1) << uint(_ix));"
                );
                writeln!(out, "{ind}}}");
                writeln!(out, "{ind}Val {dst} = Val({dst}_u);");
                dst
            }
            PExpr::If { cond, then, otherwise } => {
                if expr_is_pure(cond, self.use_i32)
                    && expr_is_pure(then, self.use_i32)
                    && expr_is_pure(otherwise, self.use_i32)
                {
                    let cv = self.emit(out, cond, has_next, ind);
                    let tv = self.emit(out, then, has_next, ind);
                    let ov = self.emit(out, otherwise, has_next, ind);
                    let dst = self.fresh("if");
                    writeln!(out, "{ind}Val {dst} = ({cv} != Val(0)) ? {tv} : {ov};");
                    return dst;
                }
                let cv = self.emit(out, cond, has_next, ind);
                let dst = self.fresh("if");
                writeln!(out, "{ind}Val {dst} = Val(0);");
                writeln!(out, "{ind}if (flags == 0u) {{");
                writeln!(out, "{ind}    if ({cv} != Val(0)) {{");
                let tv = self.emit(out, then, has_next, &format!("{ind}        "));
                writeln!(out, "{ind}        {dst} = {tv};");
                writeln!(out, "{ind}    }} else {{");
                let ov = self.emit(out, otherwise, has_next, &format!("{ind}        "));
                writeln!(out, "{ind}        {dst} = {ov};");
                writeln!(out, "{ind}    }}");
                writeln!(out, "{ind}}}");
                dst
            }
            PExpr::Let { var, val, body } => {
                let vv = self.emit(out, val, has_next, ind);
                let dst = self.fresh("let");
                writeln!(out, "{ind}Val {dst} = Val(0);");
                writeln!(out, "{ind}{{ Val _v{var} = {vv};");
                let bv = self.emit(out, body, has_next, &format!("{ind}    "));
                writeln!(out, "{ind}    {dst} = {bv};");
                writeln!(out, "{ind}}}");
                dst
            }
            PExpr::QuantRange { exists, var, lo, hi, body } => {
                let lv = self.emit(out, lo, has_next, ind);
                let hv = self.emit(out, hi, has_next, ind);
                let dst = self.fresh("qr");
                let init_val = if *exists { "Val(0)" } else { "Val(1)" };
                let hit_cond = if *exists { "!= Val(0)" } else { "== Val(0)" };
                let hit_val = if *exists { "Val(1)" } else { "Val(0)" };
                writeln!(out, "{ind}Val {dst} = {init_val};");
                writeln!(out, "{ind}if (flags == 0u && {lv} <= {hv}) {{");
                if crate::lower::quant_range_is_dynamic(lo, hi) {
                    // Runtime bounds: a span over the per-thread budget faults to the CPU
                    // instead of running one thread for minutes (P1-W). `lo <= hi` here, so
                    // the unsigned difference is exact.
                    let max = crate::lower::MAX_QUANT_RANGE_SPAN;
                    writeln!(
                        out,
                        "{ind}    if (UVal({hv}) - UVal({lv}) >= UVal({max})) flags |= FLAG_LOOP_BUDGET;"
                    );
                }
                writeln!(out, "{ind}    Val _v{var} = {lv};");
                writeln!(out, "{ind}    for (;flags == 0u;) {{");
                let bv = self.emit(out, body, has_next, &format!("{ind}        "));
                writeln!(out, "{ind}        if (flags != 0u) break;");
                writeln!(out, "{ind}        if ({bv} {hit_cond}) {{ {dst} = {hit_val}; break; }}");
                writeln!(out, "{ind}        if (_v{var} == {hv}) break;");
                writeln!(out, "{ind}        _v{var} += Val(1);");
                writeln!(out, "{ind}    }}");
                writeln!(out, "{ind}}}");
                dst
            }
            PExpr::PackBits { parts } => {
                let dst = self.fresh("pk");
                writeln!(out, "{ind}uint {dst}_u = 0u;");
                for (off, kind, pe) in parts {
                    let v = self.emit(out, pe, has_next, ind);
                    let bits = kind.bits();
                    let mask = if bits == 32 { u32::MAX } else { (1u32 << bits) - 1 };
                    writeln!(out, "{ind}if (flags == 0u) {{");
                    match kind {
                        ScalarKind::Bool => {
                            writeln!(
                                out,
                                "{ind}    {dst}_u |= (({v} != Val(0) ? 1u : 0u) << {off}u);"
                            );
                        }
                        ScalarKind::Range { lo, hi, .. } => {
                            writeln!(
                                out,
                                "{ind}    if ({v} < Val({lo}) || {v} > Val({hi})) {{ flags |= FLAG_RANGE_VIOL; }} else {{ {dst}_u |= ((uint({v} - Val({lo})) & {mask}u) << {off}u); }}"
                            );
                        }
                        ScalarKind::SignedInt { bits } => {
                            let lo = -(1i64 << (bits - 1));
                            let hi = (1i64 << (bits - 1)) - 1;
                            let bias = 1i64 << (bits - 1);
                            writeln!(
                                out,
                                "{ind}    if ({v} < Val({lo}) || {v} > Val({hi})) {{ flags |= FLAG_OVERFLOW; }} else {{ {dst}_u |= ((uint({v} + Val({bias})) & {mask}u) << {off}u); }}"
                            );
                        }
                        ScalarKind::UnsignedInt { bits } => {
                            let hi = (1i64 << bits) - 1;
                            writeln!(
                                out,
                                "{ind}    if ({v} < Val(0) || {v} > Val({hi})) {{ flags |= FLAG_OVERFLOW; }} else {{ {dst}_u |= ((uint({v}) & {mask}u) << {off}u); }}"
                            );
                        }
                        ScalarKind::Enum { .. }
                        | ScalarKind::RawBits { .. }
                        | ScalarKind::RawBits64
                        | ScalarKind::BitSet64 { .. } => {
                            writeln!(out, "{ind}    {dst}_u |= ((uint({v}) & {mask}u) << {off}u);");
                        }
                    }
                    writeln!(out, "{ind}}}");
                }
                writeln!(out, "{ind}Val {dst} = Val({dst}_u);");
                dst
            }
            PExpr::ExtractBits { val, bit_offset, kind } => {
                let v = self.emit(out, val, has_next, ind);
                let dst = self.fresh("ex");
                let bits = kind.bits();
                let mask = if bits == 32 { u32::MAX } else { (1u32 << bits) - 1 };
                let raw = format!("((uint({v}) >> {bit_offset}u) & {mask}u)");
                let expr_str = match kind {
                    ScalarKind::Bool
                    | ScalarKind::UnsignedInt { .. }
                    | ScalarKind::Enum { .. }
                    | ScalarKind::RawBits { .. }
                    | ScalarKind::RawBits64
                    | ScalarKind::BitSet64 { .. } => format!("Val({raw})"),
                    ScalarKind::Range { lo, .. } => format!("(Val({lo}) + Val({raw}))"),
                    ScalarKind::SignedInt { bits } => {
                        let bias = 1i64 << (bits - 1);
                        format!("(Val({raw}) - Val({bias}))")
                    }
                };
                writeln!(out, "{ind}Val {dst} = {expr_str};");
                dst
            }
            PExpr::BitExtremum { is_max, set, domain_lo } => {
                let sv = self.emit(out, set, has_next, ind);
                let dst = self.fresh("bx");
                writeln!(out, "{ind}Val {dst} = Val(0);");
                writeln!(out, "{ind}uint64_t {dst}_u = uint64_t({sv});");
                writeln!(out, "{ind}if ({dst}_u == 0ULL) {{ flags |= FLAG_EVAL_ERR; }} else {{");
                if *is_max {
                    writeln!(out, "{ind}    uint _hi = uint({dst}_u >> 32u);");
                    writeln!(
                        out,
                        "{ind}    uint _idx = (_hi != 0u) ? (63u - clz(_hi)) : (31u - clz(uint({dst}_u)));"
                    );
                    writeln!(out, "{ind}    {dst} = Val({domain_lo}) + Val(_idx);");
                } else {
                    writeln!(out, "{ind}    uint _lo = uint({dst}_u);");
                    writeln!(
                        out,
                        "{ind}    uint _idx = (_lo != 0u) ? ctz(_lo) : (32u + ctz(uint({dst}_u >> 32u)));"
                    );
                    writeln!(out, "{ind}    {dst} = Val({domain_lo}) + Val(_idx);");
                }
                writeln!(out, "{ind}}}");
                dst
            }
            PExpr::QuantBits { exists, var, words, domain_lo, domain_len, body }
                if words.len() > 1 =>
            {
                // Multi-word set (P1-V): one loop over the words around the one-word loop, so
                // the body is emitted once. Words are evaluated up front, in order.
                let wv: Vec<String> =
                    words.iter().map(|w| self.emit(out, w, has_next, ind)).collect();
                let dst = self.fresh("qb");
                let n = wv.len();
                let init_val = if *exists { "Val(0)" } else { "Val(1)" };
                let hit_cond = if *exists { "!= Val(0)" } else { "== Val(0)" };
                let hit_val = if *exists { "Val(1)" } else { "Val(0)" };
                let ws = wv.iter().map(|v| format!("uint64_t({v})")).collect::<Vec<_>>().join(", ");
                writeln!(out, "{ind}Val {dst} = {init_val};");
                writeln!(out, "{ind}uint64_t {dst}_w[{n}] = {{{ws}}};");
                writeln!(
                    out,
                    "{ind}for (uint {dst}_k = 0u; {dst}_k < {n}u && flags == 0u && {dst} == {init_val}; ++{dst}_k) {{"
                );
                writeln!(out, "{ind}    uint64_t {dst}_s = {dst}_w[{dst}_k];");
                // The CUDA preamble is header-free (no `min`), so the last word's length is
                // folded here.
                let last = *domain_len as usize - 64 * (n - 1);
                writeln!(out, "{ind}    uint {dst}_n = ({dst}_k + 1u < {n}u) ? 64u : {last}u;");
                writeln!(
                    out,
                    "{ind}    for (uint {dst}_i = 0u; {dst}_i < {dst}_n && flags == 0u; ++{dst}_i) {{"
                );
                writeln!(out, "{ind}        if ((({dst}_s >> {dst}_i) & 1ULL) == 0ULL) continue;");
                writeln!(
                    out,
                    "{ind}        Val _v{var} = Val({domain_lo}) + Val(64u * {dst}_k + {dst}_i);"
                );
                let bv = self.emit(out, body, has_next, &format!("{ind}        "));
                writeln!(out, "{ind}        if (flags != 0u) break;");
                writeln!(out, "{ind}        if ({bv} {hit_cond}) {{ {dst} = {hit_val}; break; }}");
                writeln!(out, "{ind}    }}");
                writeln!(out, "{ind}}}");
                dst
            }
            PExpr::QuantBits { exists, var, words, domain_lo, domain_len, body } => {
                let sv = self.emit(out, &words[0], has_next, ind);
                let dst = self.fresh("qb");
                let init_val = if *exists { "Val(0)" } else { "Val(1)" };
                let hit_cond = if *exists { "!= Val(0)" } else { "== Val(0)" };
                let hit_val = if *exists { "Val(1)" } else { "Val(0)" };
                writeln!(out, "{ind}Val {dst} = {init_val};");
                writeln!(out, "{ind}uint64_t {dst}_s = uint64_t({sv});");
                writeln!(
                    out,
                    "{ind}for (uint {dst}_i = 0u; {dst}_i < {domain_len}u && flags == 0u; ++{dst}_i) {{"
                );
                writeln!(out, "{ind}    if ((({dst}_s >> {dst}_i) & 1ULL) == 0ULL) continue;");
                writeln!(out, "{ind}    Val _v{var} = Val({domain_lo}) + Val({dst}_i);");
                let bv = self.emit(out, body, has_next, &format!("{ind}    "));
                writeln!(out, "{ind}    if (flags != 0u) break;");
                writeln!(out, "{ind}    if ({bv} {hit_cond}) {{ {dst} = {hit_val}; break; }}");
                writeln!(out, "{ind}}}");
                dst
            }
            PExpr::CheckSeqCap { len, cap } => {
                let lv = self.emit(out, len, has_next, ind);
                let dst = self.fresh("sc");
                writeln!(out, "{ind}Val {dst} = {lv};");
                writeln!(out, "{ind}if (flags == 0u) {{");
                writeln!(out, "{ind}    if ({dst} < Val(0)) {{ flags |= FLAG_EVAL_ERR; }}");
                writeln!(
                    out,
                    "{ind}    else if ({dst} > Val({cap})) {{ flags |= FLAG_SEQ_OVERFLOW; }}"
                );
                writeln!(out, "{ind}}}");
                dst
            }
            PExpr::FloatOp { op, ty, a, b } => {
                let av = self.emit(out, a, has_next, ind);
                let bv = b.as_deref().map(|rhs| self.emit(out, rhs, has_next, ind));
                let dst = self.fresh("fp");
                let call = emit_float_op_call(*op, *ty, &av, bv.as_deref());
                writeln!(out, "{ind}Val {dst} = (flags == 0u) ? {call} : Val(0);");
                dst
            }
            PExpr::RationalOp { op, a, b } => {
                let av = self.emit(out, a, has_next, ind);
                let bv = b.as_deref().map(|rhs| self.emit(out, rhs, has_next, ind));
                let dst = self.fresh("rq");
                let call = emit_rational_op_call(*op, &av, bv.as_deref());
                writeln!(out, "{ind}Val {dst} = (flags == 0u) ? {call} : Val(1);");
                dst
            }
        }
    }
}

fn emit_read_scalar(
    out: &mut Source,
    dst: &str,
    buf: &str,
    off_expr: &str,
    kind: ScalarKind,
    ind: &str,
) {
    writeln!(out, "{ind}Val {dst};");
    emit_read_scalar_assign(out, dst, buf, off_expr, kind, ind);
}

fn emit_read_scalar_assign(
    out: &mut Source,
    dst: &str,
    buf: &str,
    off_expr: &str,
    kind: ScalarKind,
    ind: &str,
) {
    match kind {
        ScalarKind::Bool => {
            writeln!(out, "{ind}{dst} = Val(read_bits({buf}, {off_expr}, 1u));");
        }
        ScalarKind::Range { lo, bits, .. } => {
            writeln!(out, "{ind}{dst} = Val({lo}) + Val(read_bits({buf}, {off_expr}, {bits}u));");
        }
        ScalarKind::SignedInt { bits } => {
            let bias = 1i64 << (bits - 1);
            writeln!(out, "{ind}{dst} = Val(read_bits({buf}, {off_expr}, {bits}u)) - Val({bias});");
        }
        ScalarKind::UnsignedInt { bits } => {
            writeln!(out, "{ind}{dst} = Val(read_bits({buf}, {off_expr}, {bits}u));");
        }
        ScalarKind::Enum { bits, .. } | ScalarKind::RawBits { bits } => {
            writeln!(out, "{ind}{dst} = Val(read_bits({buf}, {off_expr}, {bits}u));");
        }
        ScalarKind::BitSet64 { bits } => {
            writeln!(out, "{ind}{dst} = Val(read_bitset64({buf}, {off_expr}, {bits}u));");
        }
        ScalarKind::RawBits64 => {
            writeln!(out, "{ind}{dst} = Val(read_bitset64({buf}, {off_expr}, 64u));");
        }
    }
}

fn emit_write_scalar(
    out: &mut Source,
    buf: &str,
    off_expr: &str,
    kind: ScalarKind,
    val_expr: &str,
    field_idx: usize,
    ind: &str,
) {
    match kind {
        ScalarKind::Bool => {
            writeln!(
                out,
                "{ind}write_bits({buf}, {off_expr}, 1u, ({val_expr} != Val(0)) ? 1u : 0u);"
            );
        }
        ScalarKind::Range { lo, hi, bits } => {
            writeln!(
                out,
                "{ind}if ({val_expr} < Val({lo}) || {val_expr} > Val({hi})) {{ flags |= FLAG_RANGE_VIOL; range_id = {field_idx}u; }} else {{ write_bits({buf}, {off_expr}, {bits}u, uint({val_expr} - Val({lo}))); }}"
            );
        }
        ScalarKind::SignedInt { bits } => {
            let bias = 1i64 << (bits - 1);
            writeln!(
                out,
                "{ind}if ({val_expr} < Val(-{bias}) || {val_expr} >= Val({bias})) {{ flags |= FLAG_OVERFLOW; }} else {{ write_bits({buf}, {off_expr}, {bits}u, uint({val_expr} + Val({bias}))); }}"
            );
        }
        ScalarKind::UnsignedInt { bits } => {
            let limit = 1i64 << bits;
            writeln!(
                out,
                "{ind}if ({val_expr} < Val(0) || {val_expr} >= Val({limit})) {{ flags |= FLAG_OVERFLOW; }} else {{ write_bits({buf}, {off_expr}, {bits}u, uint({val_expr})); }}"
            );
        }
        ScalarKind::Enum { count, bits } => {
            writeln!(
                out,
                "{ind}if ({val_expr} < Val(0) || {val_expr} >= Val({count})) {{ flags |= FLAG_RANGE_VIOL; range_id = {field_idx}u; }} else {{ write_bits({buf}, {off_expr}, {bits}u, uint({val_expr})); }}"
            );
        }
        ScalarKind::RawBits { bits } => {
            writeln!(out, "{ind}write_bits({buf}, {off_expr}, {bits}u, uint({val_expr}));");
        }
        ScalarKind::BitSet64 { bits } => {
            writeln!(out, "{ind}write_bitset64({buf}, {off_expr}, {bits}u, int64_t({val_expr}));");
        }
        ScalarKind::RawBits64 => {
            writeln!(out, "{ind}write_bitset64({buf}, {off_expr}, 64u, int64_t({val_expr}));");
        }
    }
}

fn pexpr_uses_numeric(e: &PExpr) -> bool {
    match e {
        PExpr::FloatOp { .. } | PExpr::RationalOp { .. } => true,
        PExpr::Bool(_)
        | PExpr::Int(_)
        | PExpr::Bits(_)
        | PExpr::Var(_)
        | PExpr::Read { .. }
        | PExpr::MapLen { .. } => false,
        PExpr::ReadIndexed { index, .. }
        | PExpr::HasKey { index, .. }
        | PExpr::BitSingleton { idx: index, .. }
        | PExpr::Not(index)
        | PExpr::Neg(index)
        | PExpr::BitLen(index)
        | PExpr::BitExtremum { set: index, .. }
        | PExpr::CheckSeqCap { len: index, .. }
        | PExpr::ExtractBits { val: index, .. } => pexpr_uses_numeric(index),
        PExpr::Bin { lhs, rhs, .. }
        | PExpr::BitIn { idx: lhs, set: rhs, .. }
        | PExpr::BitRange { lo: lhs, hi: rhs, .. }
        | PExpr::Let { val: lhs, body: rhs, .. } => {
            pexpr_uses_numeric(lhs) || pexpr_uses_numeric(rhs)
        }
        PExpr::If { cond, then, otherwise } => {
            pexpr_uses_numeric(cond) || pexpr_uses_numeric(then) || pexpr_uses_numeric(otherwise)
        }
        PExpr::QuantRange { lo, hi, body, .. } => {
            pexpr_uses_numeric(lo) || pexpr_uses_numeric(hi) || pexpr_uses_numeric(body)
        }
        PExpr::QuantBits { words, body, .. } => {
            words.iter().any(pexpr_uses_numeric) || pexpr_uses_numeric(body)
        }
        PExpr::PackBits { parts } => parts.iter().any(|(_, _, p)| pexpr_uses_numeric(p)),
    }
}

fn writes_use_numeric(writes: &[FieldWrite]) -> bool {
    writes.iter().any(|w| match w {
        FieldWrite::Scalar { value, .. } => pexpr_uses_numeric(value),
        FieldWrite::Indexed { index, value, .. } => {
            pexpr_uses_numeric(index) || pexpr_uses_numeric(value)
        }
        FieldWrite::RemoveKey { index, .. } => pexpr_uses_numeric(index),
        FieldWrite::ZeroBits { .. } => false,
        FieldWrite::Cond { cond, then, otherwise } => {
            pexpr_uses_numeric(cond) || writes_use_numeric(then) || writes_use_numeric(otherwise)
        }
        FieldWrite::Let { val, .. } => pexpr_uses_numeric(val),
    })
}

fn program_uses_float_or_rational(prog: &PackedProgram) -> bool {
    prog.invariants.iter().any(|(_, e)| pexpr_uses_numeric(e))
        || prog.step_properties.iter().any(|(_, e)| pexpr_uses_numeric(e))
        || prog.constraints.iter().any(pexpr_uses_numeric)
        || prog.step_constraints.iter().any(pexpr_uses_numeric)
        || prog.terminal.as_ref().is_some_and(pexpr_uses_numeric)
        || prog.actions.iter().any(|a| {
            a.pre.iter().any(|p| match p {
                PreStep::Guard(e) | PreStep::Let { val: e, .. } => pexpr_uses_numeric(e),
            }) || writes_use_numeric(&a.writes)
        })
}

fn emit_numeric_helpers(s: &mut Source, target: CodegenTarget, q_fn: &str, q_thread: &str) {
    let (u2f, f2u, rint_fn) = match target {
        CodegenTarget::Msl => ("as_type<float>(u)", "as_type<uint>(f)", "rint(f)"),
        CodegenTarget::Cuda => ("__uint_as_float(u)", "__float_as_uint(f)", "rintf(f)"),
    };
    let helpers = format!(
        r#"
QFN float spock_u2f(uint u) {{ return {u2f}; }}
QFN uint spock_f2u(float f) {{
    uint u = {f2u};
    return ((u & 0x7FFFFFFFu) > 0x7F800000u) ? 0x7FC00000u : u;
}}
QFN float spock_f_rint(float f) {{ return {rint_fn}; }}
QFN bool spock_is_nan_bits(Val v, bool is_f16) {{
    uint u = uint(v);
    return is_f16 ? ((u & 0x7FFFu) > 0x7C00u) : ((u & 0x7FFFFFFFu) > 0x7F800000u);
}}
QFN float spock_f16_to_f32(uint h) {{
    uint sign = (h & 0x8000u) << 16u;
    uint exp = (h >> 10u) & 0x1Fu;
    uint frac = h & 0x03FFu;
    if (exp == 0u) {{
        if (frac == 0u) return spock_u2f(sign);
        while ((frac & 0x0400u) == 0u) {{ frac <<= 1u; exp = exp - 1u; }}
        exp = exp + 1u;
        frac &= 0x03FFu;
        return spock_u2f(sign | ((exp + 112u) << 23u) | (frac << 13u));
    }}
    if (exp == 31u) {{
        if (frac == 0u) return spock_u2f(sign | 0x7F800000u);
        return spock_u2f(0x7FC00000u);
    }}
    return spock_u2f(sign | ((exp + 112u) << 23u) | (frac << 13u));
}}
QFN uint spock_f32_to_f16(float f) {{
    uint u = spock_f2u(f);
    uint sign = (u >> 16u) & 0x8000u;
    uint exp = (u >> 23u) & 0xFFu;
    uint frac = u & 0x007FFFFFu;
    if (exp == 255u) return (frac != 0u) ? 0x7E00u : (sign | 0x7C00u);
    int e = int(exp) - 112;
    if (e >= 31) return sign | 0x7C00u;
    if (e <= 0) {{
        if (e < -10) return sign;
        uint shift = uint(1 - e);
        uint sig = frac | 0x00800000u;
        uint sticky = ((sig & ((1u << shift) - 1u)) != 0u) ? 1u : 0u;
        uint m = (sig >> shift) | sticky;
        uint half_m = (m + 0x00000FFFu + ((m >> 13u) & 1u)) >> 13u;
        return sign | half_m;
    }}
    uint rounded = frac + 0x00000FFFu + ((frac >> 13u) & 1u);
    if (rounded >= 0x00800000u) {{
        rounded = 0u;
        e += 1;
        if (e >= 31) return sign | 0x7C00u;
    }}
    return sign | (uint(e) << 10u) | (rounded >> 13u);
}}
QFN float spock_f_load(Val v, bool is_f16) {{
    return is_f16 ? spock_f16_to_f32(uint(v) & 0xFFFFu) : spock_u2f(uint(v));
}}
QFN Val spock_f_store(float f, bool is_f16) {{
    return Val(is_f16 ? spock_f32_to_f16(f) : spock_f2u(f));
}}
QFN Val spock_f_neg(Val v, bool is_f16) {{
    if (spock_is_nan_bits(v, is_f16)) return Val(is_f16 ? 0x7E00u : 0x7FC00000u);
    uint mask = is_f16 ? 0x8000u : 0x80000000u;
    return Val(uint(v) ^ mask);
}}
QFN Val spock_f_abs(Val v, bool is_f16) {{
    if (spock_is_nan_bits(v, is_f16)) return Val(is_f16 ? 0x7E00u : 0x7FC00000u);
    uint mask = is_f16 ? 0x7FFFu : 0x7FFFFFFFu;
    return Val(uint(v) & mask);
}}
QFN Val spock_f_min(Val a, Val b, bool is_f16) {{
    if (spock_is_nan_bits(a, is_f16)) return spock_is_nan_bits(b, is_f16) ? Val(is_f16 ? 0x7E00u : 0x7FC00000u) : b;
    if (spock_is_nan_bits(b, is_f16)) return a;
    float fa = spock_f_load(a, is_f16);
    float fb = spock_f_load(b, is_f16);
    if (fa == 0.0f && fb == 0.0f) {{
        uint sign_mask = is_f16 ? 0x8000u : 0x80000000u;
        return ((uint(a) & sign_mask) != 0u) ? a : b;
    }}
    return (fa < fb) ? a : b;
}}
QFN Val spock_f_max(Val a, Val b, bool is_f16) {{
    if (spock_is_nan_bits(a, is_f16)) return spock_is_nan_bits(b, is_f16) ? Val(is_f16 ? 0x7E00u : 0x7FC00000u) : b;
    if (spock_is_nan_bits(b, is_f16)) return a;
    float fa = spock_f_load(a, is_f16);
    float fb = spock_f_load(b, is_f16);
    if (fa == 0.0f && fb == 0.0f) {{
        uint sign_mask = is_f16 ? 0x8000u : 0x80000000u;
        return ((uint(a) & sign_mask) == 0u) ? a : b;
    }}
    return (fa > fb) ? a : b;
}}
QFN Val spock_f_is_inf(Val v, bool is_f16) {{
    uint u = uint(v);
    return is_f16 ? Val((u & 0x7FFFu) == 0x7C00u ? 1 : 0) : Val((u & 0x7FFFFFFFu) == 0x7F800000u ? 1 : 0);
}}
QFN Val spock_f_is_nan(Val v, bool is_f16) {{
    return Val(spock_is_nan_bits(v, is_f16) ? 1 : 0);
}}
QFN Val spock_f_is_finite(Val v, bool is_f16) {{
    return Val((spock_f_is_nan(v, is_f16) == Val(0) && spock_f_is_inf(v, is_f16) == Val(0)) ? 1 : 0);
}}

QFN uint64_t spock_rat_gcd(uint64_t a, uint64_t b) {{
    while (b != 0ULL) {{ uint64_t t = a % b; a = b; b = t; }}
    return a;
}}
QFN int64_t spock_rat_num(Val v) {{ return int64_t(int(uint(uint64_t(v) >> 32u))); }}
QFN uint64_t spock_rat_den(Val v) {{ return uint64_t(uint(uint64_t(v))); }}
QFN Val spock_rat_pack(int64_t n, uint64_t d, QTHR uint& flags) {{
    if (d == 0ULL) {{ flags |= FLAG_EVAL_ERR; return Val(1); }}
    if (n == 0LL) return Val(1);
    bool neg = n < 0LL;
    uint64_t an = neg ? (uint64_t(-(n + 1LL)) + 1ULL) : uint64_t(n);
    uint64_t g = spock_rat_gcd(an, d);
    an /= g; d /= g;
    if (d > 4294967295ULL) {{ flags |= FLAG_SET_OOB; return Val(1); }}
    int rn;
    if (neg) {{
        if (an > 2147483648ULL) {{ flags |= FLAG_SET_OOB; return Val(1); }}
        rn = (an == 2147483648ULL) ? (-2147483647 - 1) : -int(an);
    }} else {{
        if (an > 2147483647ULL) {{ flags |= FLAG_SET_OOB; return Val(1); }}
        rn = int(an);
    }}
    return Val(int64_t((uint64_t(uint(rn)) << 32u) | d));
}}
QFN Val spock_rat_new(Val n, Val d, QTHR uint& flags) {{
    int64_t ni = int64_t(n); int64_t di = int64_t(d);
    if (di == 0LL) {{ flags |= FLAG_EVAL_ERR; return Val(1); }}
    if (di < 0LL) {{
        if (ni == (-9223372036854775807LL - 1LL) || di == (-9223372036854775807LL - 1LL)) {{
            flags |= FLAG_SET_OOB; return Val(1);
        }}
        ni = -ni; di = -di;
    }}
    return spock_rat_pack(ni, uint64_t(di), flags);
}}
QFN Val spock_rat_add(Val a, Val b, QTHR uint& flags) {{
    int64_t na = spock_rat_num(a); uint64_t da = spock_rat_den(a);
    int64_t nb = spock_rat_num(b); uint64_t db = spock_rat_den(b);
    int64_t t1 = na * int64_t(db);
    int64_t t2 = nb * int64_t(da);
    int64_t num = int64_t(uint64_t(t1) + uint64_t(t2));
    if (((t1 ^ num) & (t2 ^ num)) < 0LL) {{ flags |= FLAG_SET_OOB; return Val(1); }}
    return spock_rat_pack(num, da * db, flags);
}}
QFN Val spock_rat_sub(Val a, Val b, QTHR uint& flags) {{
    int64_t na = spock_rat_num(a); uint64_t da = spock_rat_den(a);
    int64_t nb = spock_rat_num(b); uint64_t db = spock_rat_den(b);
    int64_t t1 = na * int64_t(db);
    int64_t t2 = nb * int64_t(da);
    int64_t num = int64_t(uint64_t(t1) - uint64_t(t2));
    if (((t1 ^ t2) & (t1 ^ num)) < 0LL) {{ flags |= FLAG_SET_OOB; return Val(1); }}
    return spock_rat_pack(num, da * db, flags);
}}
QFN Val spock_rat_mul(Val a, Val b, QTHR uint& flags) {{
    int64_t na = spock_rat_num(a); uint64_t da = spock_rat_den(a);
    int64_t nb = spock_rat_num(b); uint64_t db = spock_rat_den(b);
    return spock_rat_pack(na * nb, da * db, flags);
}}
QFN Val spock_rat_div(Val a, Val b, QTHR uint& flags) {{
    int64_t na = spock_rat_num(a); uint64_t da = spock_rat_den(a);
    int64_t nb = spock_rat_num(b); uint64_t db = spock_rat_den(b);
    if (nb == 0LL) {{ flags |= FLAG_EVAL_ERR; return Val(1); }}
    int64_t num = (nb < 0LL) ? -(na * int64_t(db)) : (na * int64_t(db));
    uint64_t anb = (nb < 0LL) ? (uint64_t(-(nb + 1LL)) + 1ULL) : uint64_t(nb);
    return spock_rat_pack(num, da * anb, flags);
}}
QFN Val spock_rat_neg(Val a, QTHR uint& flags) {{
    return spock_rat_pack(-spock_rat_num(a), spock_rat_den(a), flags);
}}
QFN Val spock_rat_abs(Val a, QTHR uint& flags) {{
    int64_t n = spock_rat_num(a);
    return spock_rat_pack((n < 0LL) ? -n : n, spock_rat_den(a), flags);
}}
QFN int spock_rat_cmp(Val a, Val b) {{
    int64_t lhs = spock_rat_num(a) * int64_t(spock_rat_den(b));
    int64_t rhs = spock_rat_num(b) * int64_t(spock_rat_den(a));
    return (lhs < rhs) ? -1 : ((lhs > rhs) ? 1 : 0);
}}
QFN Val spock_rat_floor(Val a) {{
    int64_t n = spock_rat_num(a); int64_t d = int64_t(spock_rat_den(a));
    int64_t q = n / d; int64_t r = n % d;
    return Val((r < 0LL) ? (q - 1LL) : q);
}}
QFN Val spock_rat_ceil(Val a) {{
    int64_t n = spock_rat_num(a); int64_t d = int64_t(spock_rat_den(a));
    int64_t q = n / d; int64_t r = n % d;
    return Val((r > 0LL) ? (q + 1LL) : q);
}}
QFN Val spock_rat_trunc(Val a) {{
    return Val(spock_rat_num(a) / int64_t(spock_rat_den(a)));
}}
QFN Val spock_rat_round(Val a) {{
    int64_t n = spock_rat_num(a); int64_t d = int64_t(spock_rat_den(a));
    int64_t q = n / d; int64_t r = n % d;
    int64_t ar = (r < 0LL) ? -r : r;
    if (2LL * ar >= d) q += (n >= 0LL) ? 1LL : -1LL;
    return Val(q);
}}
"#
    );
    s.push_str(&helpers.replace("QFN", q_fn).replace("QTHR ", q_thread));
}

fn emit_float_op_call(op: FloatOp, ty: FloatType, a: &str, b: Option<&str>) -> String {
    let f16 = if ty == FloatType::F16 { "true" } else { "false" };
    let b = b.unwrap_or("Val(0)");
    match op {
        FloatOp::FromInt(_) => format!("spock_f_store(float(int64_t({a})), {f16})"),
        FloatOp::Add => {
            format!("spock_f_store(spock_f_load({a}, {f16}) + spock_f_load({b}, {f16}), {f16})")
        }
        FloatOp::Sub => {
            format!("spock_f_store(spock_f_load({a}, {f16}) - spock_f_load({b}, {f16}), {f16})")
        }
        FloatOp::Mul => {
            format!("spock_f_store(spock_f_load({a}, {f16}) * spock_f_load({b}, {f16}), {f16})")
        }
        FloatOp::Div => {
            format!("spock_f_store(spock_f_load({a}, {f16}) / spock_f_load({b}, {f16}), {f16})")
        }
        FloatOp::Neg => format!("spock_f_neg({a}, {f16})"),
        FloatOp::Abs => format!("spock_f_abs({a}, {f16})"),
        FloatOp::Min => format!("spock_f_min({a}, {b}, {f16})"),
        FloatOp::Max => format!("spock_f_max({a}, {b}, {f16})"),
        FloatOp::Floor => format!("spock_f_store(floor(spock_f_load({a}, {f16})), {f16})"),
        FloatOp::Ceil => format!("spock_f_store(ceil(spock_f_load({a}, {f16})), {f16})"),
        FloatOp::Round => format!("spock_f_store(spock_f_rint(spock_f_load({a}, {f16})), {f16})"),
        FloatOp::Trunc => format!("spock_f_store(trunc(spock_f_load({a}, {f16})), {f16})"),
        FloatOp::Eq => {
            format!("Val((spock_f_load({a}, {f16}) == spock_f_load({b}, {f16})) ? 1 : 0)")
        }
        FloatOp::Ne => {
            format!("Val((spock_f_load({a}, {f16}) != spock_f_load({b}, {f16})) ? 1 : 0)")
        }
        FloatOp::Lt => {
            format!("Val((spock_f_load({a}, {f16}) < spock_f_load({b}, {f16})) ? 1 : 0)")
        }
        FloatOp::Le => {
            format!("Val((spock_f_load({a}, {f16}) <= spock_f_load({b}, {f16})) ? 1 : 0)")
        }
        FloatOp::Gt => {
            format!("Val((spock_f_load({a}, {f16}) > spock_f_load({b}, {f16})) ? 1 : 0)")
        }
        FloatOp::Ge => {
            format!("Val((spock_f_load({a}, {f16}) >= spock_f_load({b}, {f16})) ? 1 : 0)")
        }
        FloatOp::TotalEq => format!("Val(({a} == {b}) ? 1 : 0)"),
        FloatOp::IsNan => format!("spock_f_is_nan({a}, {f16})"),
        FloatOp::IsInfinite => format!("spock_f_is_inf({a}, {f16})"),
        FloatOp::IsFinite => format!("spock_f_is_finite({a}, {f16})"),
        _ => "Val(0)".into(),
    }
}

fn emit_rational_op_call(op: RationalOp, a: &str, b: Option<&str>) -> String {
    let b = b.unwrap_or("Val(1)");
    match op {
        RationalOp::New => format!("spock_rat_new({a}, {b}, flags)"),
        RationalOp::FromInt => format!("spock_rat_pack(int64_t({a}), 1ULL, flags)"),
        RationalOp::Num => format!("Val(spock_rat_num({a}))"),
        RationalOp::Den => format!("Val(int64_t(spock_rat_den({a})))"),
        RationalOp::Add => format!("spock_rat_add({a}, {b}, flags)"),
        RationalOp::Sub => format!("spock_rat_sub({a}, {b}, flags)"),
        RationalOp::Mul => format!("spock_rat_mul({a}, {b}, flags)"),
        RationalOp::Div => format!("spock_rat_div({a}, {b}, flags)"),
        RationalOp::Neg => format!("spock_rat_neg({a}, flags)"),
        RationalOp::Abs => format!("spock_rat_abs({a}, flags)"),
        RationalOp::Lt => format!("Val((spock_rat_cmp({a}, {b}) < 0) ? 1 : 0)"),
        RationalOp::Le => format!("Val((spock_rat_cmp({a}, {b}) <= 0) ? 1 : 0)"),
        RationalOp::Gt => format!("Val((spock_rat_cmp({a}, {b}) > 0) ? 1 : 0)"),
        RationalOp::Ge => format!("Val((spock_rat_cmp({a}, {b}) >= 0) ? 1 : 0)"),
        RationalOp::Floor => format!("spock_rat_floor({a})"),
        RationalOp::Ceil => format!("spock_rat_ceil({a})"),
        RationalOp::Trunc => format!("spock_rat_trunc({a})"),
        RationalOp::Round => format!("spock_rat_round({a})"),
        RationalOp::IsInt => format!("Val((spock_rat_den({a}) == 1ULL) ? 1 : 0)"),
    }
}
