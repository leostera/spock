//! Native Apple Silicon Metal GPU runtime for `PackedProgram` (RFD0010).
//!
//! Uses `MTLResourceOptions::StorageModeShared` (Apple Unified Memory) so the CPU and GPU share
//! state slabs and hash tables with zero PCIe copies.
//!
//! Automatically selects between two 100%-exact-state GPU representations:
//! - **Inline 62-bit mode (`total_bits <= 62`)**: stores exact states directly inside `uint2`
//!   hash-table slots and frontiers (zero `seen_slab`, 1 coalesced 8-byte DRAM read per probe).
//! - **Slab mode (`total_bits > 62`)**: stores full `STATE_WORDS` exact states in `seen_slab`
//!   indexed by 32-bit `seen_table` slots.

use std::{
    fs, mem,
    path::{Path, PathBuf},
    ptr,
    sync::{
        OnceLock,
        atomic::{AtomicU64, Ordering},
    },
    time::Instant,
};

use metal::{
    BinaryArchiveDescriptor, Buffer, ComputePipelineDescriptor, ComputePipelineState, Device,
    MTLCommandBufferStatus, MTLResourceOptions, MTLResourceUsage, MTLSize, ResourceRef, URL,
};

use crate::{
    eval::PackedOutcome,
    lower::PackedProgram,
    msl::{
        emit_msl, emit_msl_dense, emit_msl_inline62, emit_msl_inline62_scatter,
        emit_msl_quot32_scatter, emit_msl_slab_partitioned,
    },
};

/// Timing breakdown from a GPU Metal run (useful for benchmarking and diagnostics).
#[derive(Clone, Debug, Default)]
pub struct GpuStats {
    pub compile_ms: f64,
    pub bfs_ms: f64,
    pub expand_ms: f64,
    pub claim_ms: f64,
    pub commit_ms: f64,
    pub rehash_ms: f64,
    pub grow_ms: f64,
    pub levels: u32,
    pub rehashes: u32,
    pub table_cap: usize,
    pub slab_cap: usize,
    pub state_words: usize,
    pub flat_actions: usize,
    pub max_tg_expand: usize,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct StatusWords {
    cand_count: u32,
    next_count: u32,
    gen_lo: u32,
    gen_hi: u32,
    fault_kind: u32,
    fault_id: u32,
    batch_flen: u32,
    _pad: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct ParamsWords {
    frontier_len: u32,
    seen_count: u32,
    table_mask: u32,
    cand_cap: u32,
    cand_count: u32,
    table_k: u32,
    new_mask: u32,
    new_k: u32,
    disp_bits: u32,
    new_disp_bits: u32,
    frontier_base: u32,
    front_out_base: u32,
    part_k: u32,
    part_mask: u32,
    new_part_mask: u32,
    num_parts_mask: u32,
    slice_cap: u32,
    tgs_per_part: u32,
}

#[inline]
fn quot32_disp_bits(total_bits: u32, table_k: u32) -> u32 {
    let b = total_bits.max(16);
    let q = b.saturating_sub(table_k);
    (32u32.saturating_sub(q)).clamp(6, 12)
}

#[inline]
fn biject_b_cpu(lo: u32, hi: u32, total_bits: u32) -> u64 {
    let b = total_bits.max(16);
    let mask = if b >= 64 { u64::MAX } else { (1u64 << b) - 1 };
    let s1 = b / 2;
    let s2 = b.div_ceil(3);
    let mut x = (u64::from(lo) | (u64::from(hi) << 32)) & mask;
    x = (x ^ (x >> s1)) & mask;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9) & mask;
    x = (x ^ (x >> s2)) & mask;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb) & mask;
    x = (x ^ (x >> s1)) & mask;
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15) & mask;
    x
}

#[inline]
fn hash_u2_cpu(lo: u32, hi: u32) -> u32 {
    let mut x = u64::from(lo) | (u64::from(hi) << 32);
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^= x >> 31;
    x as u32
}

#[inline]
fn hash_state64_cpu(s: &[u32]) -> u64 {
    let mut h: u64 = 0x9e37_79b9_7f4a_7c15;
    for &w in s {
        h ^= u64::from(w)
            .wrapping_add(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(h << 6)
            .wrapping_add(h >> 2);
    }
    h ^= h >> 30;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 27;
    h = h.wrapping_mul(0x94d0_49bb_1331_11eb);
    h ^= h >> 31;
    h
}

fn wait_cmd(cmd: &metal::CommandBufferRef) -> Result<(), String> {
    cmd.commit();
    cmd.wait_until_completed();
    if cmd.status() != MTLCommandBufferStatus::Completed {
        return Err(format!("Metal command buffer failed with status {:?}", cmd.status()));
    }
    Ok(())
}

fn copy_buffer_gpu(
    queue: &metal::CommandQueue,
    src: &Buffer,
    dst: &Buffer,
    bytes: usize,
) -> Result<(), String> {
    if bytes == 0 {
        return Ok(());
    }
    if bytes >= (1 << 20) {
        let cmd = queue.new_command_buffer();
        let blit = cmd.new_blit_command_encoder();
        blit.copy_from_buffer(src, 0, dst, 0, bytes as u64);
        blit.end_encoding();
        wait_cmd(cmd)?;
    } else {
        // SAFETY: `src` and `dst` are distinct `StorageModeShared` Metal buffers of at least
        // `bytes` bytes, and no GPU command referencing them is in flight.
        unsafe {
            ptr::copy_nonoverlapping(
                src.contents().cast::<u8>(),
                dst.contents().cast::<u8>(),
                bytes,
            );
        }
    }
    Ok(())
}

/// Reads a `#[repr(C)] Copy` value from the start of a synchronized shared Metal buffer.
#[inline]
fn read_pod<T: Copy>(buf: &Buffer) -> T {
    debug_assert!((buf.length() as usize) >= mem::size_of::<T>());
    // SAFETY: `buf` was allocated via `try_alloc_uninit` with `StorageModeShared`, is page-aligned
    // (satisfying `T`'s alignment), has length >= `size_of::<T>()`, and the prior GPU command
    // buffer has completed via `wait_cmd`.
    unsafe { *buf.contents().cast::<T>() }
}

/// Writes a `#[repr(C)] Copy` value to the start of an idle shared Metal buffer.
#[inline]
fn write_pod<T: Copy>(buf: &Buffer, val: T) {
    debug_assert!((buf.length() as usize) >= mem::size_of::<T>());
    // SAFETY: `buf` was allocated via `try_alloc_uninit` with `StorageModeShared`, is page-aligned,
    // has length >= `size_of::<T>()`, and no GPU command is currently reading/writing `buf`.
    unsafe { *buf.contents().cast::<T>() = val };
}

/// Zeroes `bytes` bytes at the start of an idle shared Metal buffer.
#[inline]
fn zero_bytes(buf: &Buffer, bytes: usize) {
    debug_assert!((buf.length() as usize) >= bytes);
    // SAFETY: `buf` is a non-null `StorageModeShared` buffer of at least `bytes` bytes and idle.
    unsafe { ptr::write_bytes(buf.contents().cast::<u8>(), 0, bytes) };
}

fn try_alloc_uninit(device: &Device, bytes: usize) -> Result<Buffer, String> {
    let len = bytes.max(8) as u64;
    let max_len = device.max_buffer_length();
    if len > max_len {
        return Err(format!(
            "Metal buffer request {len} bytes exceeds device max_buffer_length {max_len}"
        ));
    }
    let buf = device.new_buffer(len, MTLResourceOptions::StorageModeShared);
    if buf.contents().is_null() {
        return Err(format!("Metal buffer allocation of {len} bytes returned null"));
    }
    Ok(buf)
}

fn try_alloc_zeroed(device: &Device, bytes: usize) -> Result<Buffer, String> {
    let len = bytes.max(8);
    let buf = try_alloc_uninit(device, len)?;
    zero_bytes(&buf, len);
    Ok(buf)
}

fn try_alloc_zeroed_gpu(
    device: &Device,
    queue: &metal::CommandQueue,
    bytes: usize,
) -> Result<Buffer, String> {
    let len = bytes.max(8);
    let buf = try_alloc_uninit(device, len)?;
    if len >= (1 << 20) {
        let cmd = queue.new_command_buffer();
        let blit = cmd.new_blit_command_encoder();
        blit.fill_buffer(&buf, metal::NSRange::new(0, len as u64), 0);
        blit.end_encoding();
        wait_cmd(cmd)?;
    } else {
        zero_bytes(&buf, len);
    }
    Ok(buf)
}

fn checked_u32(val: usize, label: &str) -> Result<u32, String> {
    u32::try_from(val).map_err(|_| format!("Metal GPU {label} ({val}) exceeds u32::MAX"))
}

fn dispatch_1d(
    cmd: &metal::CommandBufferRef,
    pipe: &ComputePipelineState,
    count: usize,
    bind: impl FnOnce(&metal::ComputeCommandEncoderRef),
) {
    if count == 0 {
        return;
    }
    let enc = cmd.new_compute_command_encoder();
    enc.set_compute_pipeline_state(pipe);
    bind(enc);
    let max_tg = (pipe.max_total_threads_per_threadgroup() as usize).clamp(1, 256);
    let tg = MTLSize::new(max_tg.min(count) as u64, 1, 1);
    let grid = MTLSize::new(count as u64, 1, 1);
    enc.dispatch_threads(grid, tg);
    enc.end_encoding();
}

fn dispatch_tgs(
    cmd: &metal::CommandBufferRef,
    pipe: &ComputePipelineState,
    num_tgs: usize,
    tg_size: usize,
    bind: impl FnOnce(&metal::ComputeCommandEncoderRef),
) {
    if num_tgs == 0 {
        return;
    }
    let enc = cmd.new_compute_command_encoder();
    enc.set_compute_pipeline_state(pipe);
    bind(enc);
    let tg = MTLSize::new(tg_size as u64, 1, 1);
    let grid = MTLSize::new(num_tgs as u64, 1, 1);
    enc.dispatch_thread_groups(grid, tg);
    enc.end_encoding();
}

fn decode_fault(prog: &PackedProgram, st: StatusWords, depth: u32) -> Option<PackedOutcome> {
    match st.fault_kind {
        0 => None,
        1 => {
            let name = if (st.fault_id & 0x8000_0000) != 0 {
                let fi = (st.fault_id & 0x7FFF_FFFF) as usize;
                prog.layout
                    .fields
                    .get(fi)
                    .map(|f| f.name.clone())
                    .unwrap_or_else(|| "State".to_owned())
            } else {
                prog.invariants
                    .get(st.fault_id as usize)
                    .map(|(n, _)| n.clone())
                    .unwrap_or_else(|| "invariant".to_owned())
            };
            Some(PackedOutcome::InvariantViolated { name, depth: depth + 1 })
        }
        2 => {
            let name = prog
                .step_properties
                .get(st.fault_id as usize)
                .map(|(n, _)| n.clone())
                .unwrap_or_else(|| "step_property".to_owned());
            Some(PackedOutcome::StepPropertyViolated { name, depth: depth + 1 })
        }
        3 => Some(PackedOutcome::Deadlock { depth }),
        4 => Some(PackedOutcome::IntOverflow),
        8 => Some(PackedOutcome::SeqOverflow),
        9 => Some(PackedOutcome::SetDomainExceeded),
        10 => Some(PackedOutcome::LoopBudgetExceeded),
        _ => Some(PackedOutcome::EvalError),
    }
}

/// Runs `prog` on the system's default Apple Silicon Metal GPU.
const COMPILE_DEADLINE_SECS: u64 = 20;

fn compile_library_with_deadline(
    msl: String,
    kernel_names: &'static [&'static str],
) -> Result<(metal::Library, Vec<ComputePipelineState>), String> {
    if msl.len() > crate::msl::MAX_SOURCE_BYTES {
        return Err(format!(
            "generated MSL ({} bytes) exceeds GPU compile cap of {} bytes",
            msl.len(),
            crate::msl::MAX_SOURCE_BYTES
        ));
    }
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let res = (|| -> Result<(metal::Library, Vec<ComputePipelineState>), String> {
            let device = Device::system_default()
                .ok_or_else(|| "no Metal GPU device available".to_owned())?;
            let opts = metal::CompileOptions::new();
            opts.set_fast_math_enabled(false);
            let lib = device
                .new_library_with_source(&msl, &opts)
                .map_err(|e| format!("Metal MSL compile failed: {e}"))?;
            let pipes = compile_pipelines_cached(&device, &lib, &msl, kernel_names)?;
            Ok((lib, pipes))
        })();
        let _ = tx.send(res);
    });
    match rx.recv_timeout(std::time::Duration::from_secs(COMPILE_DEADLINE_SECS)) {
        Ok(res) => res,
        Err(_) => Err(format!("Metal MSL compile exceeded {COMPILE_DEADLINE_SECS}s deadline")),
    }
}

/// Cached macOS SystemVersion.plist bytes so Metal binary archives automatically invalidate
/// across macOS / Metal driver upgrades.
fn macos_version_bytes() -> &'static [u8] {
    static VER: OnceLock<Vec<u8>> = OnceLock::new();
    VER.get_or_init(|| {
        fs::read("/System/Library/CoreServices/SystemVersion.plist").unwrap_or_default()
    })
}

fn metal_archive_dir() -> Option<PathBuf> {
    if std::env::var_os("SPOCK_NO_METAL_CACHE").is_some() {
        return None;
    }
    let root = std::env::var_os("SPOCK_CACHE_DIR")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("XDG_CACHE_HOME").map(|d| PathBuf::from(d).join("spock")))
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache/spock")))?;
    Some(root.join("metal"))
}

fn archive_cache_key(device_name: &str, msl: &str, kernel_names: &[&str]) -> String {
    // Two independent 64-bit keyed FNV-1a/splitmix lanes -> 128-bit digest.
    let mut h1: u64 = 0xcbf2_9ce4_8422_2325;
    let mut h2: u64 = 0x8422_2325_cbf2_9ce4;
    let mut feed = |bytes: &[u8]| {
        for &b in bytes {
            h1 ^= u64::from(b);
            h1 = h1.wrapping_mul(0x0000_0100_0000_01b3);
            h2 = h2.wrapping_add(u64::from(b)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            h2 ^= h2 >> 30;
        }
        h1 ^= 0xff;
        h2 = h2.rotate_left(13) ^ 0x517c_c1b7_2722_0a95;
    };
    feed(b"spock-metal-archive-v1");
    feed(device_name.as_bytes());
    feed(macos_version_bytes());
    feed(msl.as_bytes());
    for &k in kernel_names {
        feed(k.as_bytes());
    }
    format!("{h1:016x}{h2:016x}")
}

fn file_url_for_path(path: &Path) -> Option<URL> {
    let raw = path.to_str()?;
    let mut encoded = String::with_capacity(raw.len() + 8);
    encoded.push_str("file://");
    for b in raw.bytes() {
        match b {
            b' ' => encoded.push_str("%20"),
            b'%' => encoded.push_str("%25"),
            b'#' => encoded.push_str("%23"),
            b'?' => encoded.push_str("%3F"),
            _ => encoded.push(b as char),
        }
    }
    Some(URL::new_with_string(&encoded))
}

/// Builds compute pipelines for `kernel_names`, using a persistent on-disk `MTLBinaryArchive`
/// cache to skip Apple AGX backend codegen on repeat checks of the same spec/driver.
fn compile_pipelines_cached(
    device: &Device,
    lib: &metal::Library,
    msl: &str,
    kernel_names: &[&str],
) -> Result<Vec<ComputePipelineState>, String> {
    let cache_path = metal_archive_dir().map(|dir| {
        dir.join(format!("{}.binarchive", archive_cache_key(device.name(), msl, kernel_names)))
    });

    // Try loading an existing binary archive from disk.
    let loaded_archive = cache_path.as_ref().and_then(|path| {
        if !path.is_file() {
            return None;
        }
        let url = file_url_for_path(path)?;
        let desc = BinaryArchiveDescriptor::new();
        desc.set_url(&url);
        // `metal` 0.33 wraps autoreleased `+[NSURL URLWithString:]` in an owning `URL` whose
        // `Drop` over-releases it; `mem::forget` avoids double-freeing the autoreleased NSURL.
        mem::forget(url);
        match device.new_binary_archive_with_descriptor(&desc) {
            Ok(arch) => Some(arch),
            Err(_) => {
                let _ = fs::remove_file(path);
                None
            }
        }
    });

    let mut pipes = Vec::with_capacity(kernel_names.len());
    let mut descs = Vec::with_capacity(kernel_names.len());
    for &name in kernel_names {
        let f = lib.get_function(name, None).map_err(|e| format!("missing kernel {name}: {e}"))?;
        let desc = ComputePipelineDescriptor::new();
        desc.set_compute_function(Some(&f));
        if let Some(arch) = loaded_archive.as_ref() {
            desc.set_binary_archives(&[arch.as_ref()]);
        }
        let p = device
            .new_compute_pipeline_state(&desc)
            .map_err(|e| format!("pipeline {name}: {e}"))?;
        pipes.push(p);
        descs.push(desc);
    }

    // On a cache miss, persist the compiled pipelines atomically via temp file + rename.
    if loaded_archive.is_none()
        && let Some(path) = cache_path
        && let Some(parent) = path.parent()
        && fs::create_dir_all(parent).is_ok()
    {
        let empty = BinaryArchiveDescriptor::new();
        if let Ok(arch) = device.new_binary_archive_with_descriptor(&empty) {
            let mut all_ok = true;
            for desc in &descs {
                if arch.add_compute_pipeline_functions_with_descriptor(desc).is_err() {
                    all_ok = false;
                    break;
                }
            }
            if all_ok {
                static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
                let pid = std::process::id();
                let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
                let tmp = path.with_extension(format!("tmp.{pid}.{seq}.binarchive"));
                if let Some(tmp_url) = file_url_for_path(&tmp) {
                    let ok = arch.serialize_to_url(&tmp_url).is_ok();
                    mem::forget(tmp_url);
                    if ok {
                        let _ = fs::rename(&tmp, &path);
                    } else {
                        let _ = fs::remove_file(&tmp);
                    }
                }
            }
        }
    }

    Ok(pipes)
}

/// The radix-partitioned modes' scatter slices and their per-bucket counts, made the first
/// time a level is big enough to need them.
struct ScatterBuffers {
    slots: Buffer,
    bucket_counts: Buffer,
}

/// One pipeline for each of `kernel_names`, in their order.
fn compile_pipelines_with_deadline<const N: usize>(
    msl: String,
    kernel_names: &'static [&'static str; N],
) -> Result<[ComputePipelineState; N], String> {
    let (_, pipes) = compile_library_with_deadline(msl, kernel_names)?;
    <[ComputePipelineState; N]>::try_from(pipes)
        .map_err(|pipes| format!("compiled {} pipelines for {N} kernels", pipes.len()))
}

fn lazy_pipeline<'a>(
    slot: &'a mut Option<ComputePipelineState>,
    device: &Device,
    lib: &metal::Library,
    msl: &str,
    name: &str,
    compile_ms: &mut f64,
) -> Result<&'a ComputePipelineState, String> {
    match slot {
        Some(p) => Ok(p),
        None => {
            let t = Instant::now();
            let pipes = compile_pipelines_cached(device, lib, msl, &[name])?;
            let p = pipes.into_iter().next().expect("single pipeline");
            *compile_ms += t.elapsed().as_secs_f64() * 1000.0;
            Ok(slot.insert(p))
        }
    }
}

pub fn run_metal(
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
) -> Result<(PackedOutcome, GpuStats), String> {
    let device =
        Device::system_default().ok_or_else(|| "no Metal GPU device available".to_owned())?;
    let queue = device.new_command_queue();

    let t_compile = Instant::now();

    // Dense atomic visited bitmap for 1-word models with `total_bits <= 28` (<= 32 MiB bitmap):
    // every packed state word IS its exact bit index (bijection: zero hashing, zero probing,
    // zero rehashing, 4-byte frontiers). Falls back cleanly to QUOT32 on frontier overflow.
    if prog.layout.total_bits <= 28 && std::env::var_os("SPOCK_GPU_NO_DENSE_BITMAP").is_none() {
        let msl_dense = emit_msl_dense(prog)?;
        let (lib_d, pipes_d) =
            compile_library_with_deadline(msl_dense.clone(), &["dense_expand_and_insert"])?;
        let [p_dense] = pipes_d.as_slice() else { unreachable!() };
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
        if let Some(res) = run_dense_bitmap(
            &device,
            &queue,
            &lib_d,
            &msl_dense,
            prog,
            init_packed,
            init_generated,
            max_distinct,
            compile_ms,
            p_dense,
        )? {
            return Ok(res);
        }
    }

    let t_compile = Instant::now();
    let msl = emit_msl(prog)?;

    if prog.layout.total_bits <= 52 {
        // Compile ONLY `expand_and_insert` upfront; lazily compile `rehash_table`,
        // `expand_scatter`, `insert_partitions`, and `quot32_prep_next` on first use so small
        // and medium models never pay AGX backend codegen for unused kernels.
        let (lib, pipes) = compile_library_with_deadline(msl.clone(), &["expand_and_insert"])?;
        let [p_step] = pipes.as_slice() else { unreachable!() };
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
        if let Some(res) = run_quot32(
            &device,
            &queue,
            &lib,
            &msl,
            prog,
            init_packed,
            init_generated,
            max_distinct,
            compile_ms,
            p_step,
        )? {
            return Ok(res);
        }
        // Rare fallback if QUOT32 hit probe-distance or frontier-buffer overflow: try inline62, then SLAB.
        let msl2 = emit_msl_inline62(prog)?;
        let (lib2, pipes2) = compile_library_with_deadline(
            msl2.clone(),
            &["expand_frontier", "claim_candidates", "commit_winners"],
        )?;
        let [p_expand, p_claim, p_commit] = pipes2.as_slice() else { unreachable!() };
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
        if let Some(res) = run_inline62(
            &device,
            &queue,
            &lib2,
            &msl2,
            prog,
            init_packed,
            init_generated,
            max_distinct,
            compile_ms,
            p_expand,
            p_claim,
            p_commit,
        )? {
            return Ok(res);
        }
        let msl3 = emit_msl_slab_partitioned(prog)?;
        let pipes3 = compile_pipelines_with_deadline(
            msl3,
            &["expand_frontier", "claim_candidates", "commit_winners", "rehash_table"],
        )?;
        let [p_expand, p_claim, p_commit, p_rehash] = &pipes3;
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
        return run_slab(
            &device,
            &queue,
            prog,
            init_packed,
            init_generated,
            max_distinct,
            compile_ms,
            p_expand,
            p_claim,
            p_commit,
            p_rehash,
        );
    }

    if prog.layout.total_bits <= 62 {
        let (lib, pipes) = compile_library_with_deadline(
            msl.clone(),
            &["expand_frontier", "claim_candidates", "commit_winners"],
        )?;
        let [p_expand, p_claim, p_commit] = pipes.as_slice() else { unreachable!() };
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
        if let Some(res) = run_inline62(
            &device,
            &queue,
            &lib,
            &msl,
            prog,
            init_packed,
            init_generated,
            max_distinct,
            compile_ms,
            p_expand,
            p_claim,
            p_commit,
        )? {
            return Ok(res);
        }
        let msl3 = emit_msl_slab_partitioned(prog)?;
        let pipes3 = compile_pipelines_with_deadline(
            msl3,
            &["expand_frontier", "claim_candidates", "commit_winners", "rehash_table"],
        )?;
        let [p_expand, p_claim, p_commit, p_rehash] = &pipes3;
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
        run_slab(
            &device,
            &queue,
            prog,
            init_packed,
            init_generated,
            max_distinct,
            compile_ms,
            p_expand,
            p_claim,
            p_commit,
            p_rehash,
        )
    } else {
        // Fast flat direct SLAB up to 4M states (zero 2048-partition scatter/page-fault overhead);
        // lazily compiles and hands off to 2048-partition paged SLC-resident SLAB above 4M states.
        let (lib, pipes) = compile_library_with_deadline(
            msl.clone(),
            &["expand_frontier_flat", "claim_candidates_flat", "commit_winners_flat"],
        )?;
        let [p_expand, p_claim, p_commit] = pipes.as_slice() else { unreachable!() };
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
        if let Some(res) = run_slab_flat(
            &device,
            &queue,
            &lib,
            &msl,
            prog,
            init_packed,
            init_generated,
            max_distinct,
            compile_ms,
            p_expand,
            p_claim,
            p_commit,
        )? {
            return Ok(res);
        }
        let msl_p = emit_msl_slab_partitioned(prog)?;
        let pipes_p = compile_pipelines_with_deadline(
            msl_p,
            &["expand_frontier", "claim_candidates", "commit_winners", "rehash_table"],
        )?;
        let [p_expand, p_claim, p_commit, p_rehash] = &pipes_p;
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
        run_slab(
            &device,
            &queue,
            prog,
            init_packed,
            init_generated,
            max_distinct,
            compile_ms,
            p_expand,
            p_claim,
            p_commit,
            p_rehash,
        )
    }
}

#[allow(clippy::too_many_arguments)]
fn run_dense_bitmap(
    device: &Device,
    queue: &metal::CommandQueue,
    lib: &metal::Library,
    msl: &str,
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
    compile_ms: f64,
    p_step: &ComputePipelineState,
) -> Result<Option<(PackedOutcome, GpuStats)>, String> {
    let t_bfs = Instant::now();
    let w = prog.layout.words;
    let total_bits = prog.layout.total_bits;
    debug_assert!(total_bits <= 28 && w == 1);
    let num_bits: usize = 1usize << total_bits;
    let bitmap_words: usize = num_bits.div_ceil(32);
    let bitmap_bytes: usize = bitmap_words * 4;
    let front_cap: usize = init_packed.len().saturating_mul(4).max(1 << 18).min(num_bits);

    let visited = try_alloc_zeroed_gpu(device, queue, bitmap_bytes)?;
    let mut frontier_a = try_alloc_uninit(device, front_cap * 4)?;
    let mut frontier_b = try_alloc_uninit(device, front_cap * 4)?;
    let status_buf = try_alloc_zeroed(device, mem::size_of::<StatusWords>())?;
    let params_buf = try_alloc_zeroed(device, mem::size_of::<ParamsWords>())?;
    let indirect_buf = try_alloc_zeroed(device, 16)?;
    let batch_meta_buf = try_alloc_zeroed(device, 32)?;

    // Seed initial states directly into the visited bitmap and 4-byte frontier_a.
    let mut seen_count: usize = 0;
    // SAFETY: `visited` holds `bitmap_words` u32s and `frontier_a` holds at least
    // `init_packed.len()` u32s; neither buffer is accessed by the GPU yet.
    unsafe {
        let bits = visited.contents().cast::<u32>();
        let fa = frontier_a.contents().cast::<u32>();
        for st in init_packed {
            let key = st[0] as usize;
            if key >= num_bits {
                return Ok(None);
            }
            let wi = key >> 5;
            let mask = 1u32 << (key & 31);
            let slot = bits.add(wi);
            let cur = *slot;
            if (cur & mask) == 0 {
                *slot = cur | mask;
                *fa.add(seen_count) = key as u32;
                seen_count += 1;
            }
        }
    }

    let mut frontier_len = seen_count;
    let mut generated = init_generated;
    let mut depth: u32 = u32::from(frontier_len > 0);
    let mut growth_ratio: f64 = 3.0;
    let mut stats = GpuStats {
        compile_ms,
        state_words: w,
        flat_actions: prog.actions.len(),
        table_cap: num_bits,
        max_tg_expand: p_step.max_total_threads_per_threadgroup() as usize,
        ..GpuStats::default()
    };

    if let Some(max) = max_distinct
        && seen_count as u64 > max
    {
        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
        return Ok(Some((
            PackedOutcome::MaxDistinctExceeded { distinct: seen_count as u64, generated, depth },
            stats,
        )));
    }

    let mut p_prep_slot: Option<ComputePipelineState> = None;
    let mut lazy_compile_ms: f64 = 0.0;
    let mut narrow_streak: u32 = 0;
    let num_bits_u32 = num_bits as u32;

    while frontier_len > 0 {
        stats.levels += 1;

        // Proactively size frontier_b before dispatching (4 bytes/state, bounded by remaining
        // unvisited bits so frontier_b can never exceed the reachable universe).
        let remaining = num_bits.saturating_sub(seen_count).max(1);
        let est_new = ((frontier_len as f64) * growth_ratio).ceil() as usize;
        let need_b = est_new.max(frontier_len.saturating_mul(2)).min(remaining);
        let mut b_cap = (frontier_b.length() as usize) / 4;
        if b_cap < need_b {
            let new_cap = need_b.next_power_of_two().min(num_bits).max(need_b);
            frontier_b = try_alloc_uninit(device, new_cap * 4)?;
            b_cap = new_cap;
        }

        if frontier_len <= 1024 {
            narrow_streak = narrow_streak.saturating_add(1);
        } else {
            narrow_streak = 0;
        }
        let a_cap = (frontier_a.length() as usize) / 4;
        if narrow_streak >= 3
            && max_distinct.is_none()
            && frontier_len <= 1024
            && a_cap >= 16_384
            && b_cap >= 16_384
        {
            let batch_steps = (16usize << (narrow_streak - 3).min(4)).min(256);
            let p_prep = lazy_pipeline(
                &mut p_prep_slot,
                device,
                lib,
                msl,
                "dense_prep_next",
                &mut lazy_compile_ms,
            )?;
            let t1 = Instant::now();
            let tg_size = p_step.max_total_threads_per_threadgroup().clamp(1, 256) as u32;
            let fl_u32 = checked_u32(frontier_len, "dense batch frontier_len")?;
            let sc_u32 = checked_u32(seen_count, "dense batch seen_count")?;
            let cap_u32 = checked_u32(a_cap.min(b_cap), "dense batch cand_cap")?;
            write_pod(&status_buf, StatusWords { batch_flen: fl_u32, ..StatusWords::default() });
            write_pod(
                &params_buf,
                ParamsWords {
                    frontier_len: 0,
                    seen_count: sc_u32,
                    table_mask: num_bits_u32,
                    cand_cap: cap_u32,
                    ..ParamsWords::default()
                },
            );
            let init_tgs = fl_u32.div_ceil(tg_size);
            write_pod(&indirect_buf, [init_tgs, 1u32, 1u32, 0u32]);
            write_pod(&batch_meta_buf, [0u32, 0u32, 0u32, 0u32, fl_u32, 0u32, 0u32, tg_size]);

            let cmd = queue.new_command_buffer();
            let enc = cmd.new_compute_command_encoder();
            let tg_mtl = MTLSize::new(u64::from(tg_size), 1, 1);
            let one_mtl = MTLSize::new(1, 1, 1);
            for step in 0..batch_steps {
                let (fin, fout) = if (step & 1) == 0 {
                    (&frontier_a, &frontier_b)
                } else {
                    (&frontier_b, &frontier_a)
                };
                enc.set_compute_pipeline_state(p_step);
                enc.set_buffer(0, Some(fin), 0);
                enc.set_buffer(1, Some(&visited), 0);
                enc.set_buffer(2, Some(fout), 0);
                enc.set_buffer(3, Some(&status_buf), 0);
                enc.set_buffer(4, Some(&params_buf), 0);
                enc.dispatch_thread_groups_indirect(&indirect_buf, 0, tg_mtl);

                enc.set_compute_pipeline_state(p_prep);
                enc.set_buffer(0, Some(&status_buf), 0);
                enc.set_buffer(1, Some(&params_buf), 0);
                enc.set_buffer(2, Some(&indirect_buf), 0);
                enc.set_buffer(3, Some(&batch_meta_buf), 0);
                enc.dispatch_thread_groups(one_mtl, one_mtl);
            }
            enc.end_encoding();
            wait_cmd(cmd)?;
            stats.commit_ms += t1.elapsed().as_secs_f64() * 1000.0;

            let meta: [u32; 8] = read_pod(&batch_meta_buf);
            let levels_done = meta[0];
            let batch_gen = (u64::from(meta[2]) << 32) | u64::from(meta[1]);
            let batch_wins = meta[3] as usize;
            let live_len = meta[4] as usize;
            let live_buf = meta[5];
            let stop_reason = meta[6];

            generated += batch_gen;
            seen_count += batch_wins;
            depth += levels_done;

            if stop_reason == 1 {
                let st: StatusWords = read_pod(&status_buf);
                if st.fault_kind == 6 || st.fault_kind == 7 {
                    return Ok(None);
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    return Ok(Some((out, stats)));
                }
            }
            if stop_reason == 3 {
                narrow_streak = 0;
            }
            if live_buf == 1 {
                mem::swap(&mut frontier_a, &mut frontier_b);
            }
            frontier_len = live_len;
            continue;
        }

        let t1 = Instant::now();
        let fl_u32 = checked_u32(frontier_len, "dense frontier_len")?;
        let sc_u32 = checked_u32(seen_count, "dense seen_count")?;
        let bc_u32 = checked_u32(b_cap, "dense cand_cap")?;
        write_pod(&status_buf, StatusWords::default());
        write_pod(
            &params_buf,
            ParamsWords {
                frontier_len: fl_u32,
                seen_count: sc_u32,
                table_mask: num_bits_u32,
                cand_cap: bc_u32,
                ..ParamsWords::default()
            },
        );
        let cmd = queue.new_command_buffer();
        dispatch_1d(cmd, p_step, frontier_len, |enc| {
            enc.set_buffer(0, Some(&frontier_a), 0);
            enc.set_buffer(1, Some(&visited), 0);
            enc.set_buffer(2, Some(&frontier_b), 0);
            enc.set_buffer(3, Some(&status_buf), 0);
            enc.set_buffer(4, Some(&params_buf), 0);
        });
        wait_cmd(cmd)?;
        stats.commit_ms += t1.elapsed().as_secs_f64() * 1000.0;

        let st: StatusWords = read_pod(&status_buf);
        if st.fault_kind == 6 || st.fault_kind == 7 {
            return Ok(None);
        }
        if let Some(out) = decode_fault(prog, st, depth) {
            stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
            return Ok(Some((out, stats)));
        }
        let level_gen = (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
        let next_count = st.next_count as usize;
        generated += level_gen;
        if next_count == 0 {
            break;
        }
        let observed = (next_count as f64) / (frontier_len.max(1) as f64);
        growth_ratio = (observed * 1.35).clamp(1.25, 8.0);
        seen_count += next_count;
        depth += 1;
        if let Some(max) = max_distinct
            && seen_count as u64 > max
        {
            stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
            return Ok(Some((
                PackedOutcome::MaxDistinctExceeded {
                    distinct: seen_count as u64,
                    generated,
                    depth,
                },
                stats,
            )));
        }
        mem::swap(&mut frontier_a, &mut frontier_b);
        frontier_len = next_count;
    }

    stats.compile_ms += lazy_compile_ms;
    stats.bfs_ms = (t_bfs.elapsed().as_secs_f64() * 1000.0 - lazy_compile_ms).max(0.0);
    Ok(Some((PackedOutcome::Ok { distinct: seen_count as u64, generated, depth }, stats)))
}

#[allow(clippy::too_many_arguments)]
fn run_quot32(
    device: &Device,
    queue: &metal::CommandQueue,
    lib: &metal::Library,
    msl: &str,
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
    compile_ms: f64,
    p_step: &ComputePipelineState,
) -> Result<Option<(PackedOutcome, GpuStats)>, String> {
    const QUOT_PART_K: u32 = 19; // 512K slots = 2 MiB/partition -> P=1024 at 2 GiB (5.4B/s scatter + 8.7B/s SLC CAS!)
    const SCATTER_TOTAL_SLOTS: usize = 1 << 27; // 128M uint2 slots = 1 GiB reusable scatter buf (0 chunking on EWD998!)
    const TGS_PER_PART: usize = 64; // 64 TGs/partition keeps 2-4 MiB active in 24 MiB SLC!

    let t_bfs = Instant::now();
    let w = prog.layout.words;
    let total_bits = prog.layout.total_bits;
    // Quotient width Q = B - K must be <= 26 (since 6 bits hold disp+1 in 1..=63).
    let k_min = total_bits.saturating_sub(26).max(16);
    let init_k =
        (init_packed.len().saturating_mul(4)).max(1 << k_min).next_power_of_two().trailing_zeros();
    let mut table_k: u32 = init_k.max(k_min);
    if table_k >= 32 {
        return Ok(None);
    }
    let mut table_cap: usize = 1usize << table_k;
    let mut part_k: u32 = table_k.min(QUOT_PART_K);
    let mut part_mask: u32 = (1u32 << part_k) - 1;
    let front_cap: usize = init_packed.len().saturating_mul(4).max(1 << 18);

    let mut seen_table = try_alloc_zeroed_gpu(device, queue, table_cap * 4)?;
    let mut frontier_a = try_alloc_uninit(device, front_cap * 8)?;
    let mut frontier_b = try_alloc_uninit(device, front_cap * 8)?;
    let mut scatter_bufs: Option<ScatterBuffers> = None;
    let status_buf = try_alloc_zeroed(device, mem::size_of::<StatusWords>())?;
    let params_buf = try_alloc_zeroed(device, mem::size_of::<ParamsWords>())?;
    let indirect_buf = try_alloc_zeroed(device, 16)?;
    let batch_meta_buf = try_alloc_zeroed(device, 32)?;

    // Seed initial states into seen_table & frontier_a (partition-local linear probing).
    let mut disp_bits = quot32_disp_bits(total_bits, table_k);
    let mut seen_count: usize = 0;
    // SAFETY: `seen_table` holds `table_cap` u32 slots and `frontier_a` holds `init_packed.len()`
    // packed 2-word states (all within capacity); neither buffer is accessed by the GPU yet.
    unsafe {
        let tbl = seen_table.contents().cast::<u32>();
        let fa = frontier_a.contents().cast::<u32>();
        let mask = (table_cap - 1) as u32;
        let max_disp = (1u32 << disp_bits) - 1;
        for st in init_packed {
            let lo = st[0];
            let hi = if st.len() > 1 { st[1] } else { 0 };
            let h = biject_b_cpu(lo, hi, total_bits);
            let home = (h as u32) & mask;
            let pbase = home & !part_mask;
            let lhome = home & part_mask;
            let qshift = ((h >> table_k) as u32) << disp_bits;
            let mut placed = false;
            for disp in 0u32..max_disp {
                let slot = pbase | (lhome.wrapping_add(disp) & part_mask);
                let entry = qshift | (disp + 1);
                let cur_e = *tbl.add(slot as usize);
                if cur_e == entry {
                    placed = true;
                    break;
                }
                if cur_e == 0 {
                    *tbl.add(slot as usize) = entry;
                    *fa.add(seen_count * 2) = lo;
                    *fa.add(seen_count * 2 + 1) = hi;
                    seen_count += 1;
                    placed = true;
                    break;
                }
            }
            if !placed {
                return Ok(None);
            }
        }
    }

    let mut frontier_len = seen_count;
    let mut generated = init_generated;
    let mut depth: u32 = u32::from(frontier_len > 0);
    let mut growth_ratio: f64 = 3.0;
    let mut avg_fanout: f64 = prog.actions.len().clamp(2, 12) as f64;
    let mut stats = GpuStats {
        compile_ms,
        state_words: w,
        flat_actions: prog.actions.len(),
        table_cap,
        max_tg_expand: p_step.max_total_threads_per_threadgroup() as usize,
        ..GpuStats::default()
    };

    if let Some(max) = max_distinct
        && seen_count as u64 > max
    {
        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
        return Ok(Some((
            PackedOutcome::MaxDistinctExceeded { distinct: seen_count as u64, generated, depth },
            stats,
        )));
    }

    let mut scatter_pipes: Option<[ComputePipelineState; 2]> = None;
    let mut p_rehash_slot: Option<ComputePipelineState> = None;
    let mut p_prep_slot: Option<ComputePipelineState> = None;
    let mut lazy_compile_ms: f64 = 0.0;
    let mut narrow_streak: u32 = 0;

    while frontier_len > 0 {
        stats.levels += 1;

        // Proactively size frontier_b and seen_table BEFORE the level dispatch.
        let est_new = ((frontier_len as f64) * growth_ratio).ceil() as usize;
        let max_possible = frontier_len.saturating_mul(prog.actions.len().max(1));
        let desired_front = est_new
            .saturating_mul(2)
            .max(frontier_len.saturating_mul(4))
            .min(max_possible)
            .max(1 << 20);
        let mut b_cap = (frontier_b.length() as usize) / 8;
        if desired_front > b_cap {
            let tg = Instant::now();
            b_cap = desired_front.next_power_of_two();
            checked_u32(b_cap, "quot32 frontier_b cap")?;
            frontier_b = try_alloc_uninit(device, b_cap * 8)?;
            stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
        }

        let est_seen = seen_count.saturating_add(est_new.max(frontier_len * 2));
        if est_seen * 100 > table_cap * 58 || seen_count * 100 > table_cap * 50 {
            let tr = Instant::now();
            let grow_mul = if est_new * 4 >= table_cap { 4 } else { 2 };
            let mut new_cap = table_cap.saturating_mul(grow_mul);
            while est_seen * 100 > new_cap * 52 {
                new_cap = new_cap.saturating_mul(2);
            }
            if new_cap >= (1usize << 32) {
                return Ok(None);
            }
            let new_k = new_cap.trailing_zeros();
            let new_part_k = new_k.min(QUOT_PART_K);
            let new_part_mask = (1u32 << new_part_k) - 1;
            let new_disp_bits = quot32_disp_bits(total_bits, new_k);
            let new_bytes = (new_cap * 4).max(8);
            let new_table = try_alloc_uninit(device, new_bytes)?;
            let old_cap_u32 = checked_u32(table_cap, "quot32 rehash old_cap")?;
            write_pod(&status_buf, StatusWords::default());
            write_pod(
                &params_buf,
                ParamsWords {
                    seen_count: old_cap_u32,
                    table_mask: (table_cap - 1) as u32,
                    table_k,
                    new_mask: (new_cap - 1) as u32,
                    new_k,
                    disp_bits,
                    new_disp_bits,
                    part_k,
                    part_mask,
                    new_part_mask,
                    ..ParamsWords::default()
                },
            );
            let p_rehash = lazy_pipeline(
                &mut p_rehash_slot,
                device,
                lib,
                msl,
                "rehash_table",
                &mut lazy_compile_ms,
            )?;
            let cmd = queue.new_command_buffer();
            if new_bytes >= (1 << 20) {
                let blit = cmd.new_blit_command_encoder();
                blit.fill_buffer(&new_table, metal::NSRange::new(0, new_bytes as u64), 0);
                blit.end_encoding();
            } else {
                zero_bytes(&new_table, new_bytes);
            }
            dispatch_1d(cmd, p_rehash, table_cap, |enc| {
                enc.set_buffer(0, Some(&seen_table), 0);
                enc.set_buffer(1, Some(&new_table), 0);
                enc.set_buffer(2, Some(&status_buf), 0);
                enc.set_buffer(3, Some(&params_buf), 0);
            });
            wait_cmd(cmd)?;
            let rst: StatusWords = read_pod(&status_buf);
            if rst.fault_kind != 0 {
                return Ok(None);
            }
            seen_table = new_table;
            table_cap = new_cap;
            table_k = new_k;
            part_k = new_part_k;
            part_mask = new_part_mask;
            disp_bits = new_disp_bits;
            stats.rehashes += 1;
            stats.rehash_ms += tr.elapsed().as_secs_f64() * 1000.0;
        }

        let num_parts = 1usize << (table_k - part_k);
        let est_gen = ((frontier_len as f64) * avg_fanout).ceil() as usize;
        // Engage radix-partitioned scatter when either:
        // - the table far exceeds SLC (`num_parts >= 128` => `>= 256 MiB`) with a non-trivial frontier, or
        // - the table exceeds SLC (`num_parts >= 32` => `>= 64 MiB`) and a single level generates at
        //   least `SCATTER_TOTAL_SLOTS` (32M) candidates, amortizing the scatter buffer & 2nd shader.
        let use_partitioned = (num_parts >= 128 && est_gen >= (table_cap / 64).max(1 << 20))
            || (num_parts >= 32 && est_gen >= SCATTER_TOTAL_SLOTS);

        // Multi-level indirect command-buffer batching for genuinely deep narrow frontiers:
        // only engages after 3 consecutive narrow levels (`frontier_len <= 1024`), ramping
        // batch size 16 -> 32 -> 64 -> 128 -> 256 so wide graphs pay zero overhead while deep
        // chains (e.g. chain20000) execute 256 levels per command buffer.
        if frontier_len <= 1024 {
            narrow_streak = narrow_streak.saturating_add(1);
        } else {
            narrow_streak = 0;
        }
        let a_cap = (frontier_a.length() as usize) / 8;
        if !use_partitioned
            && narrow_streak >= 3
            && max_distinct.is_none()
            && frontier_len <= 1024
            && seen_count * 100 < table_cap * 50
            && a_cap >= 16_384
            && b_cap >= 16_384
        {
            let batch_steps = (16usize << (narrow_streak - 3).min(4)).min(256);
            let p_prep = lazy_pipeline(
                &mut p_prep_slot,
                device,
                lib,
                msl,
                "quot32_prep_next",
                &mut lazy_compile_ms,
            )?;
            let t1 = Instant::now();
            let tg_size = p_step.max_total_threads_per_threadgroup().clamp(1, 256) as u32;
            let fl_u32 = checked_u32(frontier_len, "quot32 batch frontier_len")?;
            let sc_u32 = checked_u32(seen_count, "quot32 batch seen_count")?;
            let cap_u32 = checked_u32(a_cap.min(b_cap), "quot32 batch cand_cap")?;
            write_pod(&status_buf, StatusWords { batch_flen: fl_u32, ..StatusWords::default() });
            write_pod(
                &params_buf,
                ParamsWords {
                    frontier_len: 0, // 0 => expand_and_insert reads dynamic status->batch_flen
                    seen_count: sc_u32,
                    table_mask: (table_cap - 1) as u32,
                    cand_cap: cap_u32,
                    table_k,
                    disp_bits,
                    part_k,
                    part_mask,
                    ..ParamsWords::default()
                },
            );
            let init_tgs = fl_u32.div_ceil(tg_size);
            write_pod(&indirect_buf, [init_tgs, 1u32, 1u32, 0u32]);
            write_pod(&batch_meta_buf, [0u32, 0u32, 0u32, 0u32, fl_u32, 0u32, 0u32, tg_size]);

            let cmd = queue.new_command_buffer();
            let enc = cmd.new_compute_command_encoder();
            let tg_mtl = MTLSize::new(u64::from(tg_size), 1, 1);
            let one_mtl = MTLSize::new(1, 1, 1);
            for step in 0..batch_steps {
                let (fin, fout) = if (step & 1) == 0 {
                    (&frontier_a, &frontier_b)
                } else {
                    (&frontier_b, &frontier_a)
                };
                enc.set_compute_pipeline_state(p_step);
                enc.set_buffer(0, Some(fin), 0);
                enc.set_buffer(1, Some(&seen_table), 0);
                enc.set_buffer(2, Some(fout), 0);
                enc.set_buffer(3, Some(&status_buf), 0);
                enc.set_buffer(4, Some(&params_buf), 0);
                enc.dispatch_thread_groups_indirect(&indirect_buf, 0, tg_mtl);

                enc.set_compute_pipeline_state(p_prep);
                enc.set_buffer(0, Some(&status_buf), 0);
                enc.set_buffer(1, Some(&params_buf), 0);
                enc.set_buffer(2, Some(&indirect_buf), 0);
                enc.set_buffer(3, Some(&batch_meta_buf), 0);
                enc.dispatch_thread_groups(one_mtl, one_mtl);
            }
            enc.end_encoding();
            wait_cmd(cmd)?;
            stats.commit_ms += t1.elapsed().as_secs_f64() * 1000.0;

            let meta: [u32; 8] = read_pod(&batch_meta_buf);
            let levels_done = meta[0];
            let batch_gen = (u64::from(meta[2]) << 32) | u64::from(meta[1]);
            let batch_wins = meta[3] as usize;
            let live_len = meta[4] as usize;
            let live_buf = meta[5];
            let stop_reason = meta[6];

            generated += batch_gen;
            seen_count += batch_wins;
            depth += levels_done;

            if stop_reason == 1 {
                let st: StatusWords = read_pod(&status_buf);
                if st.fault_kind == 6 || st.fault_kind == 7 {
                    return Ok(None);
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    stats.table_cap = table_cap;
                    return Ok(Some((out, stats)));
                }
            }
            if stop_reason == 3 {
                narrow_streak = 0;
            }
            if live_buf == 1 {
                mem::swap(&mut frontier_a, &mut frontier_b);
            }
            frontier_len = live_len;
            continue;
        }

        let (level_gen, next_count) = if !use_partitioned {
            // Direct single-kernel mode (entire table fits in SLC or frontier is small).
            let t1 = Instant::now();
            let fl_u32 = checked_u32(frontier_len, "quot32 frontier_len")?;
            let sc_u32 = checked_u32(seen_count, "quot32 seen_count")?;
            let bc_u32 = checked_u32(b_cap, "quot32 cand_cap")?;
            write_pod(&status_buf, StatusWords::default());
            write_pod(
                &params_buf,
                ParamsWords {
                    frontier_len: fl_u32,
                    seen_count: sc_u32,
                    table_mask: (table_cap - 1) as u32,
                    cand_cap: bc_u32,
                    table_k,
                    disp_bits,
                    part_k,
                    part_mask,
                    ..ParamsWords::default()
                },
            );
            let cmd = queue.new_command_buffer();
            dispatch_1d(cmd, p_step, frontier_len, |enc| {
                enc.set_buffer(0, Some(&frontier_a), 0);
                enc.set_buffer(1, Some(&seen_table), 0);
                enc.set_buffer(2, Some(&frontier_b), 0);
                enc.set_buffer(3, Some(&status_buf), 0);
                enc.set_buffer(4, Some(&params_buf), 0);
            });
            wait_cmd(cmd)?;
            stats.commit_ms += t1.elapsed().as_secs_f64() * 1000.0;

            let st: StatusWords = read_pod(&status_buf);
            if st.fault_kind == 6 || st.fault_kind == 7 {
                return Ok(None);
            }
            if let Some(out) = decode_fault(prog, st, depth) {
                stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                stats.table_cap = table_cap;
                return Ok(Some((out, stats)));
            }
            let lg = (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
            (lg, st.next_count as usize)
        } else {
            // Radix-partitioned SLC-resident mode: scatter into P slices at ~6.1B/s, then
            // insert in partition-ordered TG waves keeping 1-2 4 MiB partitions hot in SLC!
            let [p_scatter, p_insert] = match scatter_pipes {
                Some(ref pipes) => pipes,
                None => {
                    let ts = Instant::now();
                    let msl_sc = emit_msl_quot32_scatter(prog)?;
                    let pipes = compile_pipelines_with_deadline(
                        msl_sc,
                        &["expand_scatter", "insert_partitions"],
                    )?;
                    lazy_compile_ms += ts.elapsed().as_secs_f64() * 1000.0;
                    &*scatter_pipes.insert(pipes)
                }
            };
            let insert_tg = (p_insert.max_total_threads_per_threadgroup() as usize).clamp(32, 256);
            let ScatterBuffers { slots: sbuf, bucket_counts: bcbuf } = match scatter_bufs {
                Some(ref bufs) => bufs,
                None => {
                    let tg = Instant::now();
                    let bufs = ScatterBuffers {
                        slots: try_alloc_uninit(device, SCATTER_TOTAL_SLOTS * 8)?,
                        bucket_counts: try_alloc_zeroed(device, 16384 * 64)?,
                    };
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                    &*scatter_bufs.insert(bufs)
                }
            };
            let slice_cap = SCATTER_TOTAL_SLOTS / num_parts;
            let safe_gen_per_chunk = ((SCATTER_TOTAL_SLOTS as f64) * 0.72) as usize;
            let mut chunk_limit =
                ((safe_gen_per_chunk as f64) / avg_fanout.max(1.0)).floor().max(1024.0) as usize;
            let mut chunk_start: usize = 0;
            let mut level_gen_acc: u64 = 0;
            let mut next_acc: usize = 0;

            while chunk_start < frontier_len {
                let mut cur_chunk = (frontier_len - chunk_start).min(chunk_limit);
                let chunk_gen = loop {
                    let t1 = Instant::now();
                    zero_bytes(bcbuf, num_parts * 64);
                    write_pod(&status_buf, StatusWords::default());
                    write_pod(
                        &params_buf,
                        ParamsWords {
                            frontier_len: checked_u32(cur_chunk, "quot32 scatter chunk")?,
                            frontier_base: checked_u32(chunk_start, "quot32 scatter base")?,
                            part_k,
                            part_mask,
                            num_parts_mask: (num_parts - 1) as u32,
                            slice_cap: checked_u32(slice_cap, "quot32 slice_cap")?,
                            ..ParamsWords::default()
                        },
                    );
                    let cmd = queue.new_command_buffer();
                    dispatch_1d(cmd, p_scatter, cur_chunk, |enc| {
                        enc.set_buffer(0, Some(&frontier_a), 0);
                        enc.set_buffer(1, Some(sbuf), 0);
                        enc.set_buffer(2, Some(bcbuf), 0);
                        enc.set_buffer(3, Some(&status_buf), 0);
                        enc.set_buffer(4, Some(&params_buf), 0);
                    });
                    wait_cmd(cmd)?;
                    stats.expand_ms += t1.elapsed().as_secs_f64() * 1000.0;

                    let st: StatusWords = read_pod(&status_buf);
                    if st.fault_kind == 6 {
                        if cur_chunk <= 1024 {
                            return Ok(None);
                        }
                        cur_chunk = (cur_chunk / 2).max(1024);
                        chunk_limit = cur_chunk;
                        continue;
                    }
                    if let Some(out) = decode_fault(prog, st, depth) {
                        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                        stats.table_cap = table_cap;
                        return Ok(Some((out, stats)));
                    }
                    break (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
                };

                // Insert all P partitions in linear TG order (1-2 4 MiB partitions in SLC!).
                let t2 = Instant::now();
                write_pod(&status_buf, StatusWords::default());
                write_pod(
                    &params_buf,
                    ParamsWords {
                        table_mask: (table_cap - 1) as u32,
                        cand_cap: checked_u32(b_cap, "quot32 front_b cap")?,
                        table_k,
                        disp_bits,
                        front_out_base: checked_u32(next_acc, "quot32 front_out_base")?,
                        part_k,
                        part_mask,
                        num_parts_mask: (num_parts - 1) as u32,
                        slice_cap: checked_u32(slice_cap, "quot32 slice_cap")?,
                        tgs_per_part: TGS_PER_PART as u32,
                        ..ParamsWords::default()
                    },
                );
                let cmd2 = queue.new_command_buffer();
                dispatch_tgs(cmd2, p_insert, num_parts * TGS_PER_PART, insert_tg, |enc| {
                    enc.set_buffer(0, Some(sbuf), 0);
                    enc.set_buffer(1, Some(bcbuf), 0);
                    enc.set_buffer(2, Some(&seen_table), 0);
                    enc.set_buffer(3, Some(&frontier_b), 0);
                    enc.set_buffer(4, Some(&status_buf), 0);
                    enc.set_buffer(5, Some(&params_buf), 0);
                });
                wait_cmd(cmd2)?;
                stats.claim_ms += t2.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = read_pod(&status_buf);
                if st.fault_kind == 6 || st.fault_kind == 7 {
                    return Ok(None);
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    stats.table_cap = table_cap;
                    return Ok(Some((out, stats)));
                }
                level_gen_acc += chunk_gen;
                next_acc += st.next_count as usize;
                chunk_start += cur_chunk;
            }
            (level_gen_acc, next_acc)
        };

        generated += level_gen;
        if frontier_len >= 1024 {
            let obs_fan = (level_gen as f64) / (frontier_len as f64);
            avg_fanout = (avg_fanout * 0.4 + obs_fan * 0.6).clamp(1.0, 64.0);
        }
        if next_count == 0 {
            break;
        }
        let observed = (next_count as f64) / (frontier_len.max(1) as f64);
        growth_ratio = (observed * 1.35).clamp(1.25, 8.0);
        seen_count += next_count;
        depth += 1;
        if let Some(max) = max_distinct
            && seen_count as u64 > max
        {
            stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
            stats.table_cap = table_cap;
            return Ok(Some((
                PackedOutcome::MaxDistinctExceeded {
                    distinct: seen_count as u64,
                    generated,
                    depth,
                },
                stats,
            )));
        }
        mem::swap(&mut frontier_a, &mut frontier_b);
        frontier_len = next_count;
    }

    stats.compile_ms += lazy_compile_ms;
    stats.bfs_ms = (t_bfs.elapsed().as_secs_f64() * 1000.0 - lazy_compile_ms).max(0.0);
    stats.table_cap = table_cap;
    Ok(Some((PackedOutcome::Ok { distinct: seen_count as u64, generated, depth }, stats)))
}

#[allow(clippy::too_many_arguments)]
fn run_inline62(
    device: &Device,
    queue: &metal::CommandQueue,
    lib: &metal::Library,
    msl: &str,
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
    compile_ms: f64,
    p_expand: &ComputePipelineState,
    p_claim: &ComputePipelineState,
    p_commit: &ComputePipelineState,
) -> Result<Option<(PackedOutcome, GpuStats)>, String> {
    const INLINE62_PART_K: u32 = 18; // 256K uint2 slots = 2 MiB/partition -> P=2048 at 4 GiB!
    const SCATTER_TOTAL_SLOTS: usize = 1 << 28; // 256M uint2 slots = 2 GiB (4x fewer 4 GiB SLC sweeps!)
    const TGS_PER_PART: usize = 64; // 64 TGs/partition keeps 2-4 MiB hot in 24 MiB SLC!

    let t_bfs = Instant::now();
    let w = prog.layout.words;
    let mut table_cap: usize =
        (init_packed.len().saturating_mul(4)).max(1 << 16).next_power_of_two();
    let mut table_k: u32 = table_cap.trailing_zeros();
    let mut part_k: u32 = table_k.min(INLINE62_PART_K);
    let mut part_mask: u32 = (1u32 << part_k) - 1;
    let mut cand_cap: usize = (init_packed.len().saturating_mul(16)).max(1 << 18);
    let mut front_a_cap: usize = init_packed.len().max(1 << 18);
    let mut front_b_cap: usize = init_packed.len().max(1 << 18);
    let mut win_cap: usize = cand_cap;

    // seen_table: table_cap * uint2 (8 bytes/slot), zeroed.
    let mut seen_table = try_alloc_zeroed(device, table_cap * 8)?;
    let mut candidates = try_alloc_uninit(device, cand_cap * 8)?;
    let mut winner_slots = try_alloc_uninit(device, win_cap * 4)?;
    let mut frontier_a = try_alloc_uninit(device, front_a_cap * 8)?;
    let mut frontier_b = try_alloc_uninit(device, front_b_cap * 8)?;
    let mut scatter_bufs: Option<ScatterBuffers> = None;
    let status_buf = try_alloc_zeroed(device, mem::size_of::<StatusWords>())?;
    let params_buf = try_alloc_zeroed(device, mem::size_of::<ParamsWords>())?;

    let mut seen_count: usize = 0;
    // SAFETY: `seen_table` holds `table_cap` uint2 slots and `frontier_a` holds `init_packed.len()`
    // uint2 states; neither buffer is in use by the GPU during host seeding.
    unsafe {
        let tbl = seen_table.contents().cast::<u32>();
        let fa = frontier_a.contents().cast::<u32>();
        let mask = (table_cap - 1) as u32;
        for st in init_packed {
            let lo = st[0];
            let hi = if st.len() > 1 { st[1] } else { 0 };
            let tag = hi | 0x8000_0000;
            let ghome = hash_u2_cpu(lo, hi) & mask;
            let pbase = ghome & !part_mask;
            let mut lslot = ghome & part_mask;
            loop {
                let slot = pbase | lslot;
                let idx = (slot as usize) * 2;
                let e_hi = *tbl.add(idx + 1);
                if e_hi == 0 {
                    *tbl.add(idx) = lo;
                    *tbl.add(idx + 1) = tag;
                    *fa.add(seen_count * 2) = lo;
                    *fa.add(seen_count * 2 + 1) = hi;
                    seen_count += 1;
                    break;
                }
                if e_hi == tag && *tbl.add(idx) == lo {
                    break;
                }
                lslot = (lslot + 1) & part_mask;
            }
        }
    }

    let mut frontier_len = seen_count;
    let mut generated = init_generated;
    let mut depth: u32 = u32::from(frontier_len > 0);
    let mut avg_fanout: f64 = prog.actions.len().clamp(2, 16) as f64;
    let mut stats = GpuStats {
        compile_ms,
        state_words: w,
        flat_actions: prog.actions.len(),
        table_cap,
        max_tg_expand: p_expand.max_total_threads_per_threadgroup() as usize,
        ..GpuStats::default()
    };

    if let Some(max) = max_distinct
        && seen_count as u64 > max
    {
        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
        return Ok(Some((
            PackedOutcome::MaxDistinctExceeded { distinct: seen_count as u64, generated, depth },
            stats,
        )));
    }

    let mut scatter_pipes: Option<[ComputePipelineState; 2]> = None;
    let mut p_rehash_slot: Option<ComputePipelineState> = None;
    let mut lazy_compile_ms: f64 = 0.0;

    while frontier_len > 0 {
        stats.levels += 1;
        let num_parts = 1usize << (table_k - part_k);
        let est_gen = ((frontier_len as f64) * avg_fanout).ceil() as usize;
        let use_partitioned = num_parts >= 16 && est_gen >= (table_cap / 32).max(1 << 20);

        let (level_gen, next_count) = if !use_partitioned {
            // Direct mode (small table / small frontier).
            let (cand_count, lg) = loop {
                let t1 = Instant::now();
                let fl_u32 = checked_u32(frontier_len, "inline62 frontier_len")?;
                let sc_u32 = checked_u32(seen_count, "inline62 seen_count")?;
                let cc_u32 = checked_u32(cand_cap, "inline62 cand_cap")?;
                write_pod(&status_buf, StatusWords::default());
                write_pod(
                    &params_buf,
                    ParamsWords {
                        frontier_len: fl_u32,
                        seen_count: sc_u32,
                        table_mask: (table_cap - 1) as u32,
                        cand_cap: cc_u32,
                        part_k,
                        part_mask,
                        ..ParamsWords::default()
                    },
                );
                let cmd = queue.new_command_buffer();
                dispatch_1d(cmd, p_expand, frontier_len, |enc| {
                    enc.set_buffer(0, Some(&frontier_a), 0);
                    enc.set_buffer(1, Some(&seen_table), 0);
                    enc.set_buffer(2, Some(&candidates), 0);
                    enc.set_buffer(3, Some(&status_buf), 0);
                    enc.set_buffer(4, Some(&params_buf), 0);
                });
                wait_cmd(cmd)?;
                stats.expand_ms += t1.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = read_pod(&status_buf);
                if st.fault_kind == 6 {
                    let tg = Instant::now();
                    cand_cap = (st.cand_count as usize).max(cand_cap * 2).next_power_of_two();
                    if cand_cap >= (1usize << 30) {
                        return Err(
                            "inline62 candidate count exceeds 2^30 claim-tag limit".to_owned()
                        );
                    }
                    candidates = try_alloc_uninit(device, cand_cap * 8)?;
                    if cand_cap > win_cap {
                        win_cap = cand_cap;
                        winner_slots = try_alloc_uninit(device, win_cap * 4)?;
                    }
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                    continue;
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    return Ok(Some((out, stats)));
                }
                break (
                    st.cand_count as usize,
                    (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo),
                );
            };

            if cand_count == 0 {
                (lg, 0usize)
            } else {
                if cand_count >= (1usize << 30) {
                    return Ok(None);
                }
                let needed_seen = seen_count + cand_count;
                if needed_seen * 100 > table_cap * 65 {
                    let tr = Instant::now();
                    let grow_mul = if cand_count * 4 >= table_cap { 4 } else { 2 };
                    let mut new_cap = table_cap.saturating_mul(grow_mul);
                    while needed_seen * 100 > new_cap * 58 {
                        new_cap = new_cap.saturating_mul(2);
                    }
                    let old_cap_u32 = checked_u32(table_cap, "inline62 rehash old_cap")?;
                    if new_cap >= (1usize << 32) {
                        return Ok(None);
                    }
                    let new_k = new_cap.trailing_zeros();
                    let new_part_k = new_k.min(INLINE62_PART_K);
                    let new_part_mask = (1u32 << new_part_k) - 1;
                    let new_table = try_alloc_zeroed_gpu(device, queue, new_cap * 8)?;
                    write_pod(&status_buf, StatusWords::default());
                    write_pod(
                        &params_buf,
                        ParamsWords {
                            seen_count: old_cap_u32,
                            new_mask: (new_cap - 1) as u32,
                            new_part_mask,
                            ..ParamsWords::default()
                        },
                    );
                    let p_rehash = lazy_pipeline(
                        &mut p_rehash_slot,
                        device,
                        lib,
                        msl,
                        "rehash_table",
                        &mut lazy_compile_ms,
                    )?;
                    let cmd = queue.new_command_buffer();
                    dispatch_1d(cmd, p_rehash, table_cap, |enc| {
                        enc.set_buffer(0, Some(&seen_table), 0);
                        enc.set_buffer(1, Some(&new_table), 0);
                        enc.set_buffer(2, Some(&status_buf), 0);
                        enc.set_buffer(3, Some(&params_buf), 0);
                    });
                    wait_cmd(cmd)?;
                    let rst: StatusWords = read_pod(&status_buf);
                    if rst.fault_kind != 0 {
                        return Ok(None);
                    }
                    seen_table = new_table;
                    table_cap = new_cap;
                    table_k = new_k;
                    part_k = new_part_k;
                    part_mask = new_part_mask;
                    stats.rehashes += 1;
                    stats.rehash_ms += tr.elapsed().as_secs_f64() * 1000.0;
                }

                if cand_count > front_b_cap {
                    let tg = Instant::now();
                    front_b_cap = cand_count.next_power_of_two();
                    frontier_b = try_alloc_uninit(device, front_b_cap * 8)?;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }
                if cand_count > win_cap {
                    let tg = Instant::now();
                    win_cap = cand_count.next_power_of_two();
                    winner_slots = try_alloc_uninit(device, win_cap * 4)?;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }

                let t2 = Instant::now();
                let fl_u32 = checked_u32(frontier_len, "inline62 frontier_len")?;
                let sc_u32 = checked_u32(seen_count, "inline62 seen_count")?;
                let cc_u32 = checked_u32(cand_cap, "inline62 cand_cap")?;
                let cnt_u32 = checked_u32(cand_count, "inline62 cand_count")?;
                write_pod(&status_buf, StatusWords::default());
                write_pod(
                    &params_buf,
                    ParamsWords {
                        frontier_len: fl_u32,
                        seen_count: sc_u32,
                        table_mask: (table_cap - 1) as u32,
                        cand_cap: cc_u32,
                        cand_count: cnt_u32,
                        part_k,
                        part_mask,
                        ..ParamsWords::default()
                    },
                );
                let cmd2 = queue.new_command_buffer();
                dispatch_1d(cmd2, p_claim, cand_count, |enc| {
                    enc.set_buffer(0, Some(&seen_table), 0);
                    enc.set_buffer(1, Some(&candidates), 0);
                    enc.set_buffer(2, Some(&winner_slots), 0);
                    enc.set_buffer(3, Some(&frontier_b), 0);
                    enc.set_buffer(4, Some(&status_buf), 0);
                    enc.set_buffer(5, Some(&params_buf), 0);
                });
                dispatch_1d(cmd2, p_commit, cand_count, |enc| {
                    enc.set_buffer(0, Some(&seen_table), 0);
                    enc.set_buffer(1, Some(&winner_slots), 0);
                    enc.set_buffer(2, Some(&frontier_b), 0);
                    enc.set_buffer(3, Some(&status_buf), 0);
                    enc.set_buffer(4, Some(&params_buf), 0);
                });
                wait_cmd(cmd2)?;
                stats.claim_ms += t2.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = read_pod(&status_buf);
                if st.fault_kind == 6 || st.fault_kind == 7 {
                    return Ok(None);
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    return Ok(Some((out, stats)));
                }
                (lg, st.next_count as usize)
            }
        } else {
            // Radix-Partitioned SLC-resident INLINE62 mode!
            let [p_scatter, p_claim_part] = match scatter_pipes {
                Some(ref pipes) => pipes,
                None => {
                    let ts = Instant::now();
                    let msl_sc = emit_msl_inline62_scatter(prog)?;
                    let pipes = compile_pipelines_with_deadline(
                        msl_sc,
                        &["expand_scatter", "claim_partitions"],
                    )?;
                    lazy_compile_ms += ts.elapsed().as_secs_f64() * 1000.0;
                    &*scatter_pipes.insert(pipes)
                }
            };
            let claim_tg =
                (p_claim_part.max_total_threads_per_threadgroup() as usize).clamp(32, 256);
            let ScatterBuffers { slots: sbuf, bucket_counts: bcbuf } = match scatter_bufs {
                Some(ref bufs) => bufs,
                None => {
                    let tg = Instant::now();
                    let bufs = ScatterBuffers {
                        slots: try_alloc_uninit(device, SCATTER_TOTAL_SLOTS * 8)?,
                        bucket_counts: try_alloc_zeroed(device, 16384 * 64)?,
                    };
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                    &*scatter_bufs.insert(bufs)
                }
            };
            let safe_gen_per_chunk = ((SCATTER_TOTAL_SLOTS as f64) * 0.72) as usize;
            let mut chunk_limit =
                ((safe_gen_per_chunk as f64) / avg_fanout.max(1.0)).floor().max(1024.0) as usize;
            let mut chunk_start: usize = 0;
            let mut level_gen_acc: u64 = 0;
            let mut next_acc: usize = 0;

            while chunk_start < frontier_len {
                // Only pre-grow when current load already exceeds 58%; the post-scatter check
                // below grows from exact chunk_gen + max_bucket (avoids 4 GiB over-rehash on
                // dead-end last levels with huge frontiers and 0 successors).
                let needed_seen = seen_count;
                if seen_count * 100 > table_cap * 58 {
                    let tr = Instant::now();
                    let mut new_cap = table_cap.saturating_mul(2);
                    while needed_seen * 100 > new_cap * 58 {
                        new_cap = new_cap.saturating_mul(2);
                    }
                    let old_cap_u32 = checked_u32(table_cap, "inline62 rehash old_cap")?;
                    if new_cap >= (1usize << 32) {
                        return Ok(None);
                    }
                    let new_k = new_cap.trailing_zeros();
                    let new_part_k = new_k.min(INLINE62_PART_K);
                    let new_part_mask = (1u32 << new_part_k) - 1;
                    let new_table = try_alloc_zeroed_gpu(device, queue, new_cap * 8)?;
                    write_pod(&status_buf, StatusWords::default());
                    write_pod(
                        &params_buf,
                        ParamsWords {
                            seen_count: old_cap_u32,
                            new_mask: (new_cap - 1) as u32,
                            new_part_mask,
                            ..ParamsWords::default()
                        },
                    );
                    let p_rehash = lazy_pipeline(
                        &mut p_rehash_slot,
                        device,
                        lib,
                        msl,
                        "rehash_table",
                        &mut lazy_compile_ms,
                    )?;
                    let cmd = queue.new_command_buffer();
                    dispatch_1d(cmd, p_rehash, table_cap, |enc| {
                        enc.set_buffer(0, Some(&seen_table), 0);
                        enc.set_buffer(1, Some(&new_table), 0);
                        enc.set_buffer(2, Some(&status_buf), 0);
                        enc.set_buffer(3, Some(&params_buf), 0);
                    });
                    wait_cmd(cmd)?;
                    let rst: StatusWords = read_pod(&status_buf);
                    if rst.fault_kind != 0 {
                        return Ok(None);
                    }
                    seen_table = new_table;
                    table_cap = new_cap;
                    table_k = new_k;
                    part_k = new_part_k;
                    part_mask = new_part_mask;
                    stats.rehashes += 1;
                    stats.rehash_ms += tr.elapsed().as_secs_f64() * 1000.0;
                }

                let cur_num_parts = 1usize << (table_k - part_k);
                let slice_cap = SCATTER_TOTAL_SLOTS / cur_num_parts;
                let mut cur_chunk = (frontier_len - chunk_start).min(chunk_limit);

                let chunk_gen = loop {
                    let t1 = Instant::now();
                    zero_bytes(bcbuf, cur_num_parts * 64);
                    write_pod(&status_buf, StatusWords::default());
                    write_pod(
                        &params_buf,
                        ParamsWords {
                            frontier_len: checked_u32(cur_chunk, "inline62 scatter chunk")?,
                            frontier_base: checked_u32(chunk_start, "inline62 scatter base")?,
                            part_k,
                            part_mask,
                            num_parts_mask: (cur_num_parts - 1) as u32,
                            slice_cap: checked_u32(slice_cap, "inline62 slice_cap")?,
                            ..ParamsWords::default()
                        },
                    );
                    let cmd = queue.new_command_buffer();
                    dispatch_1d(cmd, p_scatter, cur_chunk, |enc| {
                        enc.set_buffer(0, Some(&frontier_a), 0);
                        enc.set_buffer(1, Some(sbuf), 0);
                        enc.set_buffer(2, Some(bcbuf), 0);
                        enc.set_buffer(3, Some(&status_buf), 0);
                        enc.set_buffer(4, Some(&params_buf), 0);
                    });
                    wait_cmd(cmd)?;
                    stats.expand_ms += t1.elapsed().as_secs_f64() * 1000.0;

                    let st: StatusWords = read_pod(&status_buf);
                    if st.fault_kind == 6 {
                        if cur_chunk <= 1024 {
                            return Ok(None);
                        }
                        cur_chunk = (cur_chunk / 2).max(1024);
                        chunk_limit = cur_chunk;
                        continue;
                    }
                    if let Some(out) = decode_fault(prog, st, depth) {
                        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                        return Ok(Some((out, stats)));
                    }
                    break (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
                };

                // Post-scatter capacity check: if an unexpected fanout burst (e.g. 64x jump)
                // exceeded our pre-scatter table estimate or skewed any partition past 50% load,
                // grow & rehash seen_table NOW and re-scatter this chunk cleanly before claiming!
                let mut max_bucket: usize = 0;
                // SAFETY: `bcbuf` has `cur_num_parts * 16` u32s and `expand_scatter` completed.
                unsafe {
                    let bc_ptr = bcbuf.contents().cast::<u32>();
                    for b in 0..cur_num_parts {
                        let bc = *bc_ptr.add(b << 4) as usize;
                        if bc > max_bucket {
                            max_bucket = bc;
                        }
                    }
                }
                let part_slots = 1usize << part_k;
                let actual_needed = seen_count.saturating_add(chunk_gen as usize);
                if actual_needed.saturating_mul(100) > table_cap.saturating_mul(90)
                    || max_bucket.saturating_mul(100) > part_slots.saturating_mul(75)
                {
                    let tr = Instant::now();
                    let mut new_cap = table_cap.saturating_mul(2);
                    while actual_needed.saturating_mul(100) > new_cap.saturating_mul(58) {
                        new_cap = new_cap.saturating_mul(2);
                    }
                    if new_cap >= (1usize << 32) {
                        return Ok(None);
                    }
                    let old_cap_u32 = checked_u32(table_cap, "inline62 burst rehash old_cap")?;
                    let new_k = new_cap.trailing_zeros();
                    let new_part_k = new_k.min(INLINE62_PART_K);
                    let new_part_mask = (1u32 << new_part_k) - 1;
                    let new_table = try_alloc_zeroed_gpu(device, queue, new_cap * 8)?;
                    write_pod(&status_buf, StatusWords::default());
                    write_pod(
                        &params_buf,
                        ParamsWords {
                            seen_count: old_cap_u32,
                            new_mask: (new_cap - 1) as u32,
                            new_part_mask,
                            ..ParamsWords::default()
                        },
                    );
                    let p_rehash = lazy_pipeline(
                        &mut p_rehash_slot,
                        device,
                        lib,
                        msl,
                        "rehash_table",
                        &mut lazy_compile_ms,
                    )?;
                    let cmd = queue.new_command_buffer();
                    dispatch_1d(cmd, p_rehash, table_cap, |enc| {
                        enc.set_buffer(0, Some(&seen_table), 0);
                        enc.set_buffer(1, Some(&new_table), 0);
                        enc.set_buffer(2, Some(&status_buf), 0);
                        enc.set_buffer(3, Some(&params_buf), 0);
                    });
                    wait_cmd(cmd)?;
                    let rst: StatusWords = read_pod(&status_buf);
                    if rst.fault_kind != 0 {
                        return Ok(None);
                    }
                    seen_table = new_table;
                    table_cap = new_cap;
                    table_k = new_k;
                    part_k = new_part_k;
                    part_mask = new_part_mask;
                    stats.rehashes += 1;
                    stats.rehash_ms += tr.elapsed().as_secs_f64() * 1000.0;
                    let obs_chunk_fan = ((chunk_gen as f64) / (cur_chunk as f64)).clamp(1.0, 256.0);
                    avg_fanout = avg_fanout.max(obs_chunk_fan);
                    chunk_limit =
                        ((safe_gen_per_chunk as f64) / avg_fanout).floor().max(1024.0) as usize;
                    continue;
                }

                let max_chunk_wins = (chunk_gen as usize).min(SCATTER_TOTAL_SLOTS);
                if max_chunk_wins > 0 {
                    let needed_front = next_acc.saturating_add(max_chunk_wins);
                    if needed_front > front_b_cap {
                        let tg = Instant::now();
                        let new_cap = needed_front.max(front_b_cap * 2).next_power_of_two();
                        let new_fb = try_alloc_uninit(device, new_cap * 8)?;
                        copy_buffer_gpu(queue, &frontier_b, &new_fb, next_acc * 8)?;
                        frontier_b = new_fb;
                        front_b_cap = new_cap;
                        stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                    }
                    if max_chunk_wins > win_cap {
                        let tg = Instant::now();
                        win_cap = max_chunk_wins.next_power_of_two();
                        winner_slots = try_alloc_uninit(device, win_cap * 4)?;
                        stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                    }

                    let t2 = Instant::now();
                    write_pod(&status_buf, StatusWords::default());
                    write_pod(
                        &params_buf,
                        ParamsWords {
                            table_mask: (table_cap - 1) as u32,
                            front_out_base: checked_u32(next_acc, "inline62 front_out_base")?,
                            part_k,
                            part_mask,
                            num_parts_mask: (cur_num_parts - 1) as u32,
                            slice_cap: checked_u32(slice_cap, "inline62 slice_cap")?,
                            tgs_per_part: TGS_PER_PART as u32,
                            ..ParamsWords::default()
                        },
                    );
                    let cmd2 = queue.new_command_buffer();
                    dispatch_tgs(
                        cmd2,
                        p_claim_part,
                        cur_num_parts * TGS_PER_PART,
                        claim_tg,
                        |enc| {
                            enc.set_buffer(0, Some(sbuf), 0);
                            enc.set_buffer(1, Some(bcbuf), 0);
                            enc.set_buffer(2, Some(&seen_table), 0);
                            enc.set_buffer(3, Some(&winner_slots), 0);
                            enc.set_buffer(4, Some(&frontier_b), 0);
                            enc.set_buffer(5, Some(&status_buf), 0);
                            enc.set_buffer(6, Some(&params_buf), 0);
                        },
                    );
                    dispatch_1d(cmd2, p_commit, max_chunk_wins, |enc| {
                        enc.set_buffer(0, Some(&seen_table), 0);
                        enc.set_buffer(1, Some(&winner_slots), 0);
                        enc.set_buffer(2, Some(&frontier_b), 0);
                        enc.set_buffer(3, Some(&status_buf), 0);
                        enc.set_buffer(4, Some(&params_buf), 0);
                    });
                    wait_cmd(cmd2)?;
                    stats.claim_ms += t2.elapsed().as_secs_f64() * 1000.0;

                    let st: StatusWords = read_pod(&status_buf);
                    if st.fault_kind == 6 || st.fault_kind == 7 {
                        return Ok(None);
                    }
                    if let Some(out) = decode_fault(prog, st, depth) {
                        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                        return Ok(Some((out, stats)));
                    }
                    let chunk_wins = st.next_count as usize;
                    seen_count += chunk_wins;
                    next_acc += chunk_wins;
                }
                level_gen_acc += chunk_gen;
                chunk_start += cur_chunk;
            }
            (level_gen_acc, next_acc)
        };

        generated += level_gen;
        if frontier_len >= 1024 {
            let obs_fan = (level_gen as f64) / (frontier_len as f64);
            avg_fanout = (avg_fanout * 0.4 + obs_fan * 0.6).clamp(1.0, 64.0);
        }
        if next_count == 0 {
            break;
        }
        if !use_partitioned {
            seen_count += next_count;
        }
        depth += 1;
        if let Some(max) = max_distinct
            && seen_count as u64 > max
        {
            stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
            stats.table_cap = table_cap;
            return Ok(Some((
                PackedOutcome::MaxDistinctExceeded {
                    distinct: seen_count as u64,
                    generated,
                    depth,
                },
                stats,
            )));
        }
        mem::swap(&mut frontier_a, &mut frontier_b);
        mem::swap(&mut front_a_cap, &mut front_b_cap);
        frontier_len = next_count;
    }

    stats.compile_ms += lazy_compile_ms;
    stats.bfs_ms = (t_bfs.elapsed().as_secs_f64() * 1000.0 - lazy_compile_ms).max(0.0);
    stats.table_cap = table_cap;
    Ok(Some((PackedOutcome::Ok { distinct: seen_count as u64, generated, depth }, stats)))
}

/// Fast flat direct exact-state SLAB for models up to 4M states (`table_cap <= 8M` = 32 MiB).
/// Avoids the 2,048-partition scatter/page-fault overhead of `run_slab` on small/medium wide-state
/// specs, returning `Ok(None)` to hand off cleanly to `run_slab` above 4M states.
#[allow(clippy::too_many_arguments)]
fn run_slab_flat(
    device: &Device,
    queue: &metal::CommandQueue,
    lib: &metal::Library,
    msl: &str,
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
    compile_ms: f64,
    p_expand: &ComputePipelineState,
    p_claim: &ComputePipelineState,
    p_commit: &ComputePipelineState,
) -> Result<Option<(PackedOutcome, GpuStats)>, String> {
    const SLAB_FLAT_MAX_STATES: usize = 1 << 22; // 4,194,304 states (hands off to 2048-part above!)
    const SLAB_FLAT_MAX_TABLE: usize = 1 << 23; // 8,388,608 slots = 32 MiB (near M4 Pro 24 MiB SLC)
    const SLAB_FLAT_SID_MASK: u32 = 0x007F_FFFF;
    const SLAB_FLAT_TAG_MASK: u32 = 0x7F80_0000;

    if init_packed.len() > SLAB_FLAT_MAX_STATES {
        return Ok(None);
    }

    let t_bfs = Instant::now();
    let w = prog.layout.words;
    let state_bytes =
        w.checked_mul(4).ok_or_else(|| "slab_flat state_bytes overflow".to_owned())?;
    let mut table_cap = init_packed.len().saturating_mul(4).max(1 << 16).next_power_of_two();
    if table_cap > SLAB_FLAT_MAX_TABLE {
        return Ok(None);
    }
    let mut slab_cap = init_packed.len().saturating_mul(4).max(1 << 16).next_power_of_two();
    let max_cand_cap =
        (128usize << 20).div_ceil(state_bytes).clamp(1 << 16, 1 << 23).next_power_of_two();
    let mut cand_cap =
        init_packed.len().saturating_mul(8).max(1 << 16).next_power_of_two().min(max_cand_cap);
    let mut front_a_cap = init_packed.len().max(1 << 16).next_power_of_two();
    let mut front_b_cap = front_a_cap;
    let mut win_cap = cand_cap;

    let mut seen_table = try_alloc_zeroed(device, table_cap * 4)?;
    let mut seen_slab = try_alloc_uninit(device, slab_cap * state_bytes)?;
    let mut candidates = try_alloc_uninit(device, cand_cap * state_bytes)?;
    let mut winner_slots = try_alloc_uninit(device, win_cap * 4)?;
    let mut winner_vals = try_alloc_uninit(device, win_cap * 4)?;
    let mut frontier_a = try_alloc_uninit(device, front_a_cap * 4)?;
    let mut frontier_b = try_alloc_uninit(device, front_b_cap * 4)?;
    let status_buf = try_alloc_zeroed(device, mem::size_of::<StatusWords>())?;
    let params_buf = try_alloc_zeroed(device, mem::size_of::<ParamsWords>())?;

    // Seed initial states into flat seen_table + seen_slab + frontier_a.
    let mut seen_count: usize = 0;
    let mask = (table_cap - 1) as u32;
    // SAFETY: all Metal buffers are `StorageModeShared` and idle during host seeding; indices
    // are strictly within `table_cap`, `slab_cap`, and `front_a_cap`.
    unsafe {
        let tbl = seen_table.contents().cast::<u32>();
        let slab = seen_slab.contents().cast::<u32>();
        let fa = frontier_a.contents().cast::<u32>();
        for st in init_packed {
            let h = hash_state64_cpu(&st[..w]);
            let h2_shifted = (((h >> 32) as u32) & 0xFF) << 23;
            let mut slot = (h as u32) & mask;
            loop {
                let entry = *tbl.add(slot as usize);
                if entry == 0 {
                    let sid = seen_count;
                    ptr::copy_nonoverlapping(st.as_ptr(), slab.add(sid * w), w);
                    *tbl.add(slot as usize) = h2_shifted | ((sid + 1) as u32);
                    *fa.add(sid) = sid as u32;
                    seen_count += 1;
                    break;
                }
                if (entry & SLAB_FLAT_TAG_MASK) == h2_shifted {
                    let osid = ((entry & SLAB_FLAT_SID_MASK) - 1) as usize;
                    let op = slab.add(osid * w);
                    let mut eq = true;
                    for (i, &sw) in st.iter().enumerate().take(w) {
                        if *op.add(i) != sw {
                            eq = false;
                            break;
                        }
                    }
                    if eq {
                        break;
                    }
                }
                slot = (slot + 1) & mask;
            }
        }
    }

    let mut frontier_len = seen_count;
    let mut generated = init_generated;
    let mut depth: u32 = u32::from(frontier_len > 0);
    let mut avg_fanout: f64 = prog.actions.len().clamp(2, 12) as f64;
    let mut novel_ratio: f64 = 1.0;
    let mut stats = GpuStats {
        compile_ms,
        state_words: w,
        flat_actions: prog.actions.len(),
        table_cap,
        slab_cap,
        max_tg_expand: p_expand.max_total_threads_per_threadgroup() as usize,
        ..GpuStats::default()
    };

    if let Some(max) = max_distinct
        && seen_count as u64 > max
    {
        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
        return Ok(Some((
            PackedOutcome::MaxDistinctExceeded { distinct: seen_count as u64, generated, depth },
            stats,
        )));
    }

    let mut p_rehash_slot: Option<ComputePipelineState> = None;
    let mut lazy_compile_ms: f64 = 0.0;

    while frontier_len > 0 {
        stats.levels += 1;
        // Grow `candidates` lazily as levels widen so medium specs run 1 chunk/level while tiny
        // specs never fault 64 MiB of unused pages.
        let est_level_gen = ((frontier_len as f64) * avg_fanout * 1.4).ceil() as usize;
        if est_level_gen * 100 > cand_cap * 70 && cand_cap < max_cand_cap {
            let tg = Instant::now();
            let new_cc = est_level_gen.saturating_mul(2).next_power_of_two().min(max_cand_cap);
            if new_cc > cand_cap {
                candidates = try_alloc_uninit(device, new_cc * state_bytes)?;
                cand_cap = new_cc;
                if cand_cap > win_cap {
                    win_cap = cand_cap;
                    winner_slots = try_alloc_uninit(device, win_cap * 4)?;
                    winner_vals = try_alloc_uninit(device, win_cap * 4)?;
                }
                stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
            }
        }
        let safe_cand = ((cand_cap as f64) * 0.72) as usize;
        let mut chunk_limit =
            ((safe_cand as f64) / avg_fanout.max(1.0)).floor().max(256.0) as usize;
        let mut chunk_start: usize = 0;
        let mut level_gen: u64 = 0;
        let mut level_new: usize = 0;

        while chunk_start < frontier_len {
            let mut cur_chunk = (frontier_len - chunk_start).min(chunk_limit);
            let (chunk_gen, cand_count) = loop {
                let t1 = Instant::now();
                write_pod(&status_buf, StatusWords::default());
                write_pod(
                    &params_buf,
                    ParamsWords {
                        frontier_len: checked_u32(cur_chunk, "slab_flat chunk_len")?,
                        frontier_base: checked_u32(chunk_start, "slab_flat frontier_base")?,
                        cand_cap: checked_u32(cand_cap, "slab_flat cand_cap")?,
                        ..ParamsWords::default()
                    },
                );
                let cmd = queue.new_command_buffer();
                dispatch_1d(cmd, p_expand, cur_chunk, |enc| {
                    enc.set_buffer(0, Some(&frontier_a), 0);
                    enc.set_buffer(1, Some(&seen_slab), 0);
                    enc.set_buffer(2, Some(&candidates), 0);
                    enc.set_buffer(3, Some(&status_buf), 0);
                    enc.set_buffer(4, Some(&params_buf), 0);
                });
                wait_cmd(cmd)?;
                stats.expand_ms += t1.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = read_pod(&status_buf);
                if st.fault_kind == 6 {
                    if cand_cap < max_cand_cap {
                        let new_cc = (st.cand_count as usize)
                            .max(cand_cap.saturating_mul(2))
                            .next_power_of_two()
                            .min(max_cand_cap);
                        let tg = Instant::now();
                        candidates = try_alloc_uninit(device, new_cc * state_bytes)?;
                        cand_cap = new_cc;
                        if cand_cap > win_cap {
                            win_cap = cand_cap;
                            winner_slots = try_alloc_uninit(device, win_cap * 4)?;
                            winner_vals = try_alloc_uninit(device, win_cap * 4)?;
                        }
                        stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                    } else if cur_chunk <= 64 {
                        return Ok(None);
                    } else {
                        cur_chunk /= 2;
                        chunk_limit = cur_chunk;
                    }
                    continue;
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.compile_ms += lazy_compile_ms;
                    stats.bfs_ms =
                        (t_bfs.elapsed().as_secs_f64() * 1000.0 - lazy_compile_ms).max(0.0);
                    stats.table_cap = table_cap;
                    stats.slab_cap = slab_cap;
                    return Ok(Some((out, stats)));
                }
                break (
                    (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo),
                    st.cand_count as usize,
                );
            };

            if cand_count > 0 {
                // Size `seen_slab` for the exact worst case (`seen_count + cand_count`) so sudden
                // novelty spikes after low-novelty levels never trigger fault 6 (P2-AR). Size
                // `seen_table` using the observed novelty ratio (2.5x margin) while guaranteeing
                // even a 100% novelty spike stays <= 75% load factor.
                let est_new = (((cand_count as f64) * novel_ratio * 2.5).ceil() as usize)
                    .max(cand_count / 4)
                    .min(cand_count);
                let max_needed_slab = seen_count.saturating_add(cand_count);
                let needed_table = seen_count.saturating_add(est_new);
                if max_needed_slab > SLAB_FLAT_MAX_STATES {
                    return Ok(None);
                }
                if max_needed_slab > slab_cap {
                    let tg = Instant::now();
                    let new_sc = max_needed_slab
                        .max(slab_cap.saturating_mul(2))
                        .next_power_of_two()
                        .min(SLAB_FLAT_MAX_STATES);
                    let new_slab = try_alloc_uninit(device, new_sc * state_bytes)?;
                    copy_buffer_gpu(queue, &seen_slab, &new_slab, seen_count * state_bytes)?;
                    seen_slab = new_slab;
                    slab_cap = new_sc;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }
                if needed_table * 100 > table_cap * 60
                    || max_needed_slab * 100 > table_cap * 75
                    || seen_count * 100 > table_cap * 52
                {
                    let tr = Instant::now();
                    let grow_mul = if est_new * 4 >= table_cap { 4 } else { 2 };
                    let mut new_cap = table_cap.saturating_mul(grow_mul);
                    while needed_table * 100 > new_cap * 52 || max_needed_slab * 100 > new_cap * 75
                    {
                        new_cap = new_cap.saturating_mul(2);
                    }
                    if new_cap > SLAB_FLAT_MAX_TABLE {
                        return Ok(None);
                    }
                    let new_table = try_alloc_zeroed_gpu(device, queue, new_cap * 4)?;
                    let old_u32 = checked_u32(table_cap, "slab_flat rehash old_cap")?;
                    write_pod(&status_buf, StatusWords::default());
                    write_pod(
                        &params_buf,
                        ParamsWords {
                            seen_count: old_u32,
                            new_mask: (new_cap - 1) as u32,
                            ..ParamsWords::default()
                        },
                    );
                    let p_rehash = lazy_pipeline(
                        &mut p_rehash_slot,
                        device,
                        lib,
                        msl,
                        "rehash_table_flat",
                        &mut lazy_compile_ms,
                    )?;
                    let cmd = queue.new_command_buffer();
                    dispatch_1d(cmd, p_rehash, table_cap, |enc| {
                        enc.set_buffer(0, Some(&seen_table), 0);
                        enc.set_buffer(1, Some(&seen_slab), 0);
                        enc.set_buffer(2, Some(&new_table), 0);
                        enc.set_buffer(3, Some(&status_buf), 0);
                        enc.set_buffer(4, Some(&params_buf), 0);
                    });
                    wait_cmd(cmd)?;
                    let rst: StatusWords = read_pod(&status_buf);
                    if rst.fault_kind != 0 {
                        return Ok(None);
                    }
                    seen_table = new_table;
                    table_cap = new_cap;
                    stats.rehashes += 1;
                    stats.rehash_ms += tr.elapsed().as_secs_f64() * 1000.0;
                }
                let needed_fb = level_new.saturating_add(cand_count);
                if needed_fb > front_b_cap {
                    let tg = Instant::now();
                    let new_fc = needed_fb.next_power_of_two();
                    let new_fb = try_alloc_uninit(device, new_fc * 4)?;
                    copy_buffer_gpu(queue, &frontier_b, &new_fb, level_new * 4)?;
                    frontier_b = new_fb;
                    front_b_cap = new_fc;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }
                if cand_count > win_cap {
                    let tg = Instant::now();
                    win_cap = cand_count.next_power_of_two();
                    winner_slots = try_alloc_uninit(device, win_cap * 4)?;
                    winner_vals = try_alloc_uninit(device, win_cap * 4)?;
                    stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                }

                let t2 = Instant::now();
                write_pod(&status_buf, StatusWords::default());
                write_pod(
                    &params_buf,
                    ParamsWords {
                        seen_count: checked_u32(seen_count, "slab_flat seen_count")?,
                        table_mask: (table_cap - 1) as u32,
                        cand_cap: checked_u32(front_b_cap, "slab_flat front_b_cap")?,
                        cand_count: checked_u32(cand_count, "slab_flat cand_count")?,
                        new_k: checked_u32(slab_cap, "slab_flat slab_cap")?,
                        front_out_base: checked_u32(level_new, "slab_flat front_out_base")?,
                        slice_cap: checked_u32(win_cap, "slab_flat win_cap")?,
                        ..ParamsWords::default()
                    },
                );
                let cmd2 = queue.new_command_buffer();
                dispatch_1d(cmd2, p_claim, cand_count, |enc| {
                    enc.set_buffer(0, Some(&candidates), 0);
                    enc.set_buffer(1, Some(&seen_table), 0);
                    enc.set_buffer(2, Some(&seen_slab), 0);
                    enc.set_buffer(3, Some(&winner_slots), 0);
                    enc.set_buffer(4, Some(&winner_vals), 0);
                    enc.set_buffer(5, Some(&frontier_b), 0);
                    enc.set_buffer(6, Some(&status_buf), 0);
                    enc.set_buffer(7, Some(&params_buf), 0);
                });
                dispatch_1d(cmd2, p_commit, cand_count, |enc| {
                    enc.set_buffer(0, Some(&seen_table), 0);
                    enc.set_buffer(1, Some(&winner_slots), 0);
                    enc.set_buffer(2, Some(&winner_vals), 0);
                    enc.set_buffer(3, Some(&status_buf), 0);
                });
                wait_cmd(cmd2)?;
                stats.claim_ms += t2.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = read_pod(&status_buf);
                if st.fault_kind == 6 || st.fault_kind == 7 {
                    return Ok(None);
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.compile_ms += lazy_compile_ms;
                    stats.bfs_ms =
                        (t_bfs.elapsed().as_secs_f64() * 1000.0 - lazy_compile_ms).max(0.0);
                    stats.table_cap = table_cap;
                    stats.slab_cap = slab_cap;
                    return Ok(Some((out, stats)));
                }
                let wins = st.next_count as usize;
                if cand_count >= 1024 {
                    let obs_nov = (wins as f64) / (cand_count as f64);
                    novel_ratio = (novel_ratio * 0.4 + obs_nov * 0.6).clamp(0.05, 1.0);
                }
                seen_count += wins;
                level_new += wins;
            }

            level_gen += chunk_gen;
            chunk_start += cur_chunk;
        }

        generated += level_gen;
        if frontier_len >= 512 {
            let obs_fan = (level_gen as f64) / (frontier_len as f64);
            avg_fanout = (avg_fanout * 0.4 + obs_fan * 0.6).clamp(1.0, 64.0);
        }
        if level_new == 0 {
            break;
        }
        depth += 1;
        if let Some(max) = max_distinct
            && seen_count as u64 > max
        {
            stats.compile_ms += lazy_compile_ms;
            stats.bfs_ms = (t_bfs.elapsed().as_secs_f64() * 1000.0 - lazy_compile_ms).max(0.0);
            stats.table_cap = table_cap;
            stats.slab_cap = slab_cap;
            return Ok(Some((
                PackedOutcome::MaxDistinctExceeded {
                    distinct: seen_count as u64,
                    generated,
                    depth,
                },
                stats,
            )));
        }
        mem::swap(&mut frontier_a, &mut frontier_b);
        mem::swap(&mut front_a_cap, &mut front_b_cap);
        frontier_len = level_new;
    }

    stats.compile_ms += lazy_compile_ms;
    stats.bfs_ms = (t_bfs.elapsed().as_secs_f64() * 1000.0 - lazy_compile_ms).max(0.0);
    stats.table_cap = table_cap;
    stats.slab_cap = slab_cap;
    Ok(Some((PackedOutcome::Ok { distinct: seen_count as u64, generated, depth }, stats)))
}

#[allow(clippy::too_many_arguments)]
fn run_slab(
    device: &Device,
    queue: &metal::CommandQueue,
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
    compile_ms: f64,
    p_expand: &ComputePipelineState,
    p_claim: &ComputePipelineState,
    p_commit: &ComputePipelineState,
    p_rehash: &ComputePipelineState,
) -> Result<(PackedOutcome, GpuStats), String> {
    const SLAB_NUM_PARTS: usize = 2048;
    const SLAB_PART_MASK: usize = SLAB_NUM_PARTS - 1;
    const SLAB_PAGE_SHIFT: usize = 14; // 16,384 states/page
    const SLAB_PAGE_STATES: usize = 1usize << SLAB_PAGE_SHIFT;
    const SLAB_PAGE_MASK: usize = SLAB_PAGE_STATES - 1;
    const SLAB_MAX_PAGES_PER_PART: usize = 64; // 64 * 16K = 1,048,576 states/part (2.14B total!)
    const MAX_SCATTER_BYTES: usize = 1024 << 20; // 1.0 GiB cap keeps total RAM under macOS VM pressure!

    let t_bfs = Instant::now();
    let w = prog.layout.words;
    let state_bytes = w.checked_mul(4).ok_or_else(|| "slab state_bytes overflow".to_owned())?;
    let page_bytes = SLAB_PAGE_STATES
        .checked_mul(state_bytes)
        .ok_or_else(|| "slab page_bytes overflow".to_owned())?;

    // Per-partition paged slab backed by large pool buffers (zero copy on growth, ~150 MTLBuffers at 26 GiB!).
    let mut slab_pools: Vec<Buffer> = Vec::new();
    let mut pool_cap_pages: usize = 0;
    let mut pool_used_pages: usize = 0;
    let part_slab_ptrs_buf =
        try_alloc_zeroed(device, SLAB_NUM_PARTS * SLAB_MAX_PAGES_PER_PART * 8)?;
    let mut part_pages: Vec<usize> = vec![0; SLAB_NUM_PARTS];
    let mut part_cpu_ptrs: Vec<Vec<*mut u32>> = vec![Vec::new(); SLAB_NUM_PARTS];
    let mut total_slab_pages: usize = 0;

    let alloc_part_page = |b: usize,
                           slab_pools: &mut Vec<Buffer>,
                           pool_cap_pages: &mut usize,
                           pool_used_pages: &mut usize,
                           part_pages: &mut [usize],
                           part_cpu_ptrs: &mut [Vec<*mut u32>],
                           total_slab_pages: &mut usize|
     -> Result<(), String> {
        let p_idx = part_pages[b];
        if p_idx >= SLAB_MAX_PAGES_PER_PART {
            return Err(format!(
                "slab partition {b} exceeded 2^20 state limit ({SLAB_MAX_PAGES_PER_PART} pages)"
            ));
        }
        if *pool_used_pages >= *pool_cap_pages {
            let pages_in_pool: usize = if slab_pools.is_empty() {
                64
            } else {
                (192usize << 20).div_ceil(page_bytes).clamp(32, 256)
            };
            let pool = try_alloc_uninit(device, pages_in_pool * page_bytes)?;
            slab_pools.push(pool);
            *pool_cap_pages = pages_in_pool;
            *pool_used_pages = 0;
        }
        let Some(pool) = slab_pools.last() else {
            return Err("no slab pool to place a page in".to_owned());
        };
        let off_bytes = (*pool_used_pages) * page_bytes;
        *pool_used_pages += 1;
        let gpu_addr = pool.gpu_address() + off_bytes as u64;
        // SAFETY: `off_bytes < pool_cap_pages * page_bytes <= pool.length()` and `page_bytes` is a
        // multiple of 4, so `cpu_ptr` stays inside `pool` (kept alive in `slab_pools`).
        let cpu_ptr = unsafe { pool.contents().cast::<u8>().add(off_bytes).cast::<u32>() };
        // SAFETY: `b < SLAB_NUM_PARTS` and `p_idx < 64`, so `(b << 6) | p_idx` is within
        // `part_slab_ptrs_buf` (`SLAB_NUM_PARTS * 64` u64 entries) while the GPU is idle.
        unsafe {
            *part_slab_ptrs_buf.contents().cast::<u64>().add((b << 6) | p_idx) = gpu_addr;
        }
        part_pages[b] = p_idx + 1;
        part_cpu_ptrs[b].push(cpu_ptr);
        *total_slab_pages += 1;
        Ok(())
    };

    // seen_table: SLAB_NUM_PARTS << part_k u32 slots (4 bytes/slot!).
    let mut part_k: u32 = ((init_packed.len() / SLAB_NUM_PARTS).saturating_mul(4))
        .max(32)
        .next_power_of_two()
        .trailing_zeros()
        .clamp(5, 20);
    let mut table_cap: usize = SLAB_NUM_PARTS << part_k;
    let mut seen_table = try_alloc_zeroed(device, table_cap * 4)?;

    let max_slice_cap: usize = (MAX_SCATTER_BYTES / (SLAB_NUM_PARTS * state_bytes)).max(256);
    let mut slice_cap: usize = 256.min(max_slice_cap);
    let mut scatter_buf = try_alloc_uninit(device, SLAB_NUM_PARTS * slice_cap * state_bytes)?;
    let bucket_counts_buf = try_alloc_zeroed(device, SLAB_NUM_PARTS * 64)?;
    let part_counts_buf = try_alloc_zeroed(device, SLAB_NUM_PARTS * 64)?;

    let mut win_cap: usize = init_packed.len().saturating_mul(8).max(1 << 16);
    let mut winner_slots = try_alloc_uninit(device, win_cap * 4)?;
    let mut winner_vals = try_alloc_uninit(device, win_cap * 4)?;
    let mut front_a_cap: usize = init_packed.len().max(1 << 16);
    let mut front_b_cap: usize = init_packed.len().max(1 << 16);
    let mut frontier_a = try_alloc_uninit(device, front_a_cap * 4)?;
    let mut frontier_b = try_alloc_uninit(device, front_b_cap * 4)?;
    let status_buf = try_alloc_zeroed(device, mem::size_of::<StatusWords>())?;
    let params_buf = try_alloc_zeroed(device, mem::size_of::<ParamsWords>())?;

    // Seed initial states into per-partition slabs + 4-byte seen_table.
    let mut seen_count: usize = 0;
    let part_mask = (1u32 << part_k) - 1;
    for st in init_packed {
        let h = hash_state64_cpu(st);
        let b = ((h >> 32) as usize) & SLAB_PART_MASK;
        let h2_shifted = (((h >> 43) as u32) & 0x7FF) << 20;
        let mut lslot = (h as u32) & part_mask;
        let pbase = b << part_k;
        loop {
            let slot = pbase | (lslot as usize);
            // SAFETY: `slot < table_cap` and the GPU is idle during initial-state seeding.
            let entry = unsafe { *seen_table.contents().cast::<u32>().add(slot) };
            if entry == 0 {
                // SAFETY: `b < SLAB_NUM_PARTS`, so `b << 4` is in-bounds of `part_counts_buf`.
                let lid = unsafe { *part_counts_buf.contents().cast::<u32>().add(b << 4) } as usize;
                while (lid + 1) > part_pages[b] * SLAB_PAGE_STATES {
                    alloc_part_page(
                        b,
                        &mut slab_pools,
                        &mut pool_cap_pages,
                        &mut pool_used_pages,
                        &mut part_pages,
                        &mut part_cpu_ptrs,
                        &mut total_slab_pages,
                    )?;
                }
                // SAFETY: `alloc_part_page` ensured page `lid >> SLAB_PAGE_SHIFT` exists with room
                // for `w` u32 words; `slot < table_cap`, `b < SLAB_NUM_PARTS`, and
                // `seen_count < init_packed.len() <= front_a_cap`.
                unsafe {
                    let dst =
                        part_cpu_ptrs[b][lid >> SLAB_PAGE_SHIFT].add((lid & SLAB_PAGE_MASK) * w);
                    ptr::copy_nonoverlapping(st.as_ptr(), dst, w);
                    *part_counts_buf.contents().cast::<u32>().add(b << 4) = (lid + 1) as u32;
                    *seen_table.contents().cast::<u32>().add(slot) =
                        h2_shifted | ((lid + 1) as u32);
                    *frontier_a.contents().cast::<u32>().add(seen_count) =
                        ((b as u32) << 20) | (lid as u32);
                }
                seen_count += 1;
                break;
            }
            if (entry & 0x7FF0_0000) == h2_shifted {
                let olid = ((entry & 0x000F_FFFF) - 1) as usize;
                // SAFETY: `olid` was previously inserted into partition `b`, so its slab page and
                // `w` state words are allocated and initialized.
                let op = unsafe {
                    part_cpu_ptrs[b][olid >> SLAB_PAGE_SHIFT].add((olid & SLAB_PAGE_MASK) * w)
                };
                let mut eq = true;
                for (i, &sw) in st.iter().enumerate().take(w) {
                    // SAFETY: `i < w`, within the `w`-word state slot at `op`.
                    if unsafe { *op.add(i) } != sw {
                        eq = false;
                        break;
                    }
                }
                if eq {
                    break;
                }
            }
            lslot = (lslot + 1) & part_mask;
        }
    }

    let mut frontier_len = seen_count;
    let mut generated = init_generated;
    let mut depth: u32 = u32::from(frontier_len > 0);
    let mut avg_fanout: f64 = prog.actions.len().clamp(2, 12) as f64;
    let mut stats = GpuStats {
        compile_ms,
        state_words: w,
        flat_actions: prog.actions.len(),
        table_cap,
        slab_cap: total_slab_pages * SLAB_PAGE_STATES,
        max_tg_expand: p_expand.max_total_threads_per_threadgroup() as usize,
        ..GpuStats::default()
    };

    if let Some(max) = max_distinct
        && seen_count as u64 > max
    {
        stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
        return Ok((
            PackedOutcome::MaxDistinctExceeded { distinct: seen_count as u64, generated, depth },
            stats,
        ));
    }

    let claim_tg = (p_claim.max_total_threads_per_threadgroup() as usize).clamp(32, 256);
    let rehash_tg = (p_rehash.max_total_threads_per_threadgroup() as usize).clamp(32, 256);

    while frontier_len > 0 {
        stats.levels += 1;

        // Grow scatter_buf lazily up to MAX_SCATTER_BYTES (1.5 GiB) as levels get fatter.
        let est_level_gen = ((frontier_len as f64) * avg_fanout * 1.4).ceil() as usize;
        let cur_scatter_slots = SLAB_NUM_PARTS * slice_cap;
        if est_level_gen > cur_scatter_slots && slice_cap < max_slice_cap {
            let tg = Instant::now();
            let desired_slice = est_level_gen.div_ceil(SLAB_NUM_PARTS).next_power_of_two();
            slice_cap = desired_slice.max(slice_cap * 2).min(max_slice_cap);
            scatter_buf = try_alloc_uninit(device, SLAB_NUM_PARTS * slice_cap * state_bytes)?;
            stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
        }

        let total_scatter_slots = SLAB_NUM_PARTS * slice_cap;
        let safe_gen_per_chunk = ((total_scatter_slots as f64) * 0.72) as usize;
        let mut chunk_limit =
            ((safe_gen_per_chunk as f64) / avg_fanout.max(1.0)).floor().max(1024.0) as usize;
        let mut next_total: usize = 0;
        let mut level_gen_acc: u64 = 0;
        let mut chunk_start: usize = 0;

        while chunk_start < frontier_len {
            let mut cur_chunk = (frontier_len - chunk_start).min(chunk_limit);

            // Phase 1: expand_frontier -> scatter exact states into 2048 slices (idempotent on fault 6!).
            let chunk_gen = loop {
                let t1 = Instant::now();
                zero_bytes(&bucket_counts_buf, SLAB_NUM_PARTS * 64);
                write_pod(&status_buf, StatusWords::default());
                write_pod(
                    &params_buf,
                    ParamsWords {
                        frontier_len: checked_u32(cur_chunk, "slab chunk_len")?,
                        frontier_base: checked_u32(chunk_start, "slab frontier_base")?,
                        slice_cap: checked_u32(slice_cap, "slab slice_cap")?,
                        ..ParamsWords::default()
                    },
                );
                let pool_refs: Vec<&ResourceRef> =
                    slab_pools.iter().map(|b| b.as_ref() as &ResourceRef).collect();
                let cmd = queue.new_command_buffer();
                dispatch_1d(cmd, p_expand, cur_chunk, |enc| {
                    enc.use_resources(&pool_refs, MTLResourceUsage::Read);
                    enc.set_buffer(0, Some(&frontier_a), 0);
                    enc.set_buffer(1, Some(&part_slab_ptrs_buf), 0);
                    enc.set_buffer(2, Some(&scatter_buf), 0);
                    enc.set_buffer(3, Some(&bucket_counts_buf), 0);
                    enc.set_buffer(4, Some(&status_buf), 0);
                    enc.set_buffer(5, Some(&params_buf), 0);
                });
                wait_cmd(cmd)?;
                stats.expand_ms += t1.elapsed().as_secs_f64() * 1000.0;

                let st: StatusWords = read_pod(&status_buf);
                if st.fault_kind == 6 {
                    // Grow per-partition slice capacity first when many states collide into one
                    // hot partition (e.g. shared reset/abort successor: P2-AS), then halve chunk.
                    if slice_cap < max_slice_cap {
                        let tg = Instant::now();
                        slice_cap = (slice_cap * 2).min(max_slice_cap);
                        scatter_buf =
                            try_alloc_uninit(device, SLAB_NUM_PARTS * slice_cap * state_bytes)?;
                        stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
                        continue;
                    }
                    if cur_chunk <= 128 {
                        return Err("slab scatter slice overflow at minimum chunk".to_owned());
                    }
                    cur_chunk = (cur_chunk / 2).max(128);
                    chunk_limit = cur_chunk;
                    continue;
                }
                if let Some(out) = decode_fault(prog, st, depth) {
                    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                    stats.table_cap = table_cap;
                    stats.slab_cap = total_slab_pages * SLAB_PAGE_STATES;
                    return Ok((out, stats));
                }
                break (u64::from(st.gen_hi) << 32) | u64::from(st.gen_lo);
            };

            generated += chunk_gen;
            level_gen_acc += chunk_gen;
            chunk_start += cur_chunk;

            // Inspect per-partition counts (8 KiB in unified memory!) to guarantee:
            // (a) every partition has enough slab pages, (b) worst-case partition load <= 65%.
            let mut total_cands: usize = 0;
            let mut max_needed_in_part: usize = 0;
            let tg_prep = Instant::now();
            // SAFETY: both `bucket_counts_buf` and `part_counts_buf` have `SLAB_NUM_PARTS * 16`
            // u32 entries (64-byte stride per partition) and Phase 1 completed via `wait_cmd`.
            unsafe {
                let bc_ptr = bucket_counts_buf.contents().cast::<u32>();
                let pc_ptr = part_counts_buf.contents().cast::<u32>();
                for b in 0..SLAB_NUM_PARTS {
                    let bc = *bc_ptr.add(b << 4) as usize;
                    if bc == 0 {
                        continue;
                    }
                    total_cands += bc;
                    let pc = *pc_ptr.add(b << 4) as usize;
                    let needed = pc + bc;
                    if needed > max_needed_in_part {
                        max_needed_in_part = needed;
                    }
                    while needed > part_pages[b] * SLAB_PAGE_STATES {
                        alloc_part_page(
                            b,
                            &mut slab_pools,
                            &mut pool_cap_pages,
                            &mut pool_used_pages,
                            &mut part_pages,
                            &mut part_cpu_ptrs,
                            &mut total_slab_pages,
                        )?;
                    }
                }
            }
            stats.grow_ms += tg_prep.elapsed().as_secs_f64() * 1000.0;

            if total_cands == 0 {
                continue;
            }
            if max_needed_in_part >= (1usize << 20) - 1 {
                return Err("slab partition exceeded 2^20 - 1 local state-id limit".to_owned());
            }

            let part_slots = 1usize << part_k;
            if max_needed_in_part * 100 > part_slots * 65 {
                let tr = Instant::now();
                let mut new_part_k = part_k + 1;
                while max_needed_in_part * 100 > (1usize << new_part_k) * 58 {
                    new_part_k += 1;
                }
                if new_part_k > 20 {
                    return Err("slab seen_table exceeded 2^31 slot limit".to_owned());
                }
                let new_table_cap = SLAB_NUM_PARTS << new_part_k;
                // Drop old seen_table BEFORE allocating new_table (saves up to 4 GiB peak RAM!).
                drop(seen_table);
                let new_table = try_alloc_zeroed_gpu(device, queue, new_table_cap * 4)?;
                let rehash_tpp: usize = if seen_count >= (1 << 22) {
                    64
                } else if seen_count >= (1 << 18) {
                    8
                } else {
                    1
                };
                write_pod(&status_buf, StatusWords::default());
                write_pod(
                    &params_buf,
                    ParamsWords {
                        new_k: new_part_k,
                        new_part_mask: (1u32 << new_part_k) - 1,
                        tgs_per_part: rehash_tpp as u32,
                        ..ParamsWords::default()
                    },
                );
                let pool_refs: Vec<&ResourceRef> =
                    slab_pools.iter().map(|b| b.as_ref() as &ResourceRef).collect();
                let cmd = queue.new_command_buffer();
                dispatch_tgs(cmd, p_rehash, SLAB_NUM_PARTS * rehash_tpp, rehash_tg, |enc| {
                    enc.use_resources(&pool_refs, MTLResourceUsage::Read);
                    enc.set_buffer(0, Some(&part_slab_ptrs_buf), 0);
                    enc.set_buffer(1, Some(&part_counts_buf), 0);
                    enc.set_buffer(2, Some(&new_table), 0);
                    enc.set_buffer(3, Some(&status_buf), 0);
                    enc.set_buffer(4, Some(&params_buf), 0);
                });
                wait_cmd(cmd)?;
                let rst: StatusWords = read_pod(&status_buf);
                if rst.fault_kind != 0 {
                    return Err(format!("slab rehash overflow (fault {})", rst.fault_kind));
                }
                seen_table = new_table;
                part_k = new_part_k;
                table_cap = new_table_cap;
                stats.rehashes += 1;
                stats.rehash_ms += tr.elapsed().as_secs_f64() * 1000.0;
            }

            let needed_front = next_total.saturating_add(total_cands);
            if needed_front > front_b_cap {
                let tg = Instant::now();
                let new_cap = needed_front.max(front_b_cap * 2).next_power_of_two();
                let new_fb = try_alloc_uninit(device, new_cap * 4)?;
                copy_buffer_gpu(queue, &frontier_b, &new_fb, next_total * 4)?;
                frontier_b = new_fb;
                front_b_cap = new_cap;
                stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
            }
            if total_cands > win_cap {
                let tg = Instant::now();
                win_cap = total_cands.next_power_of_two();
                winner_slots = try_alloc_uninit(device, win_cap * 4)?;
                winner_vals = try_alloc_uninit(device, win_cap * 4)?;
                stats.grow_ms += tg.elapsed().as_secs_f64() * 1000.0;
            }

            // Phase 2 + 3: SLC-resident partition-ordered claim_candidates + 4-byte commit_winners!
            let claim_tpp: usize = if total_cands >= (1 << 22) {
                64
            } else if total_cands >= (1 << 18) {
                8
            } else {
                1
            };
            let t2 = Instant::now();
            write_pod(&status_buf, StatusWords::default());
            write_pod(
                &params_buf,
                ParamsWords {
                    cand_cap: checked_u32(front_b_cap, "slab front_b_cap")?,
                    new_k: checked_u32(win_cap, "slab win_cap")?,
                    front_out_base: checked_u32(next_total, "slab front_out_base")?,
                    part_k,
                    part_mask: (1u32 << part_k) - 1,
                    slice_cap: checked_u32(slice_cap, "slab slice_cap")?,
                    tgs_per_part: claim_tpp as u32,
                    ..ParamsWords::default()
                },
            );
            let pool_refs: Vec<&ResourceRef> =
                slab_pools.iter().map(|b| b.as_ref() as &ResourceRef).collect();
            let cmd2 = queue.new_command_buffer();
            dispatch_tgs(cmd2, p_claim, SLAB_NUM_PARTS * claim_tpp, claim_tg, |enc| {
                enc.use_resources(&pool_refs, MTLResourceUsage::Read | MTLResourceUsage::Write);
                enc.set_buffer(0, Some(&seen_table), 0);
                enc.set_buffer(1, Some(&part_slab_ptrs_buf), 0);
                enc.set_buffer(2, Some(&scatter_buf), 0);
                enc.set_buffer(3, Some(&bucket_counts_buf), 0);
                enc.set_buffer(4, Some(&part_counts_buf), 0);
                enc.set_buffer(5, Some(&winner_slots), 0);
                enc.set_buffer(6, Some(&winner_vals), 0);
                enc.set_buffer(7, Some(&frontier_b), 0);
                enc.set_buffer(8, Some(&status_buf), 0);
                enc.set_buffer(9, Some(&params_buf), 0);
            });
            dispatch_1d(cmd2, p_commit, total_cands, |enc| {
                enc.set_buffer(0, Some(&seen_table), 0);
                enc.set_buffer(1, Some(&winner_slots), 0);
                enc.set_buffer(2, Some(&winner_vals), 0);
                enc.set_buffer(3, Some(&status_buf), 0);
            });
            wait_cmd(cmd2)?;
            stats.claim_ms += t2.elapsed().as_secs_f64() * 1000.0;

            let st: StatusWords = read_pod(&status_buf);
            if st.fault_kind == 6 || st.fault_kind == 7 {
                return Err(format!("slab claim overflow (fault {})", st.fault_kind));
            }
            if let Some(out) = decode_fault(prog, st, depth) {
                stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                stats.table_cap = table_cap;
                stats.slab_cap = total_slab_pages * SLAB_PAGE_STATES;
                return Ok((out, stats));
            }
            let chunk_wins = st.next_count as usize;
            seen_count += chunk_wins;
            next_total += chunk_wins;
            if let Some(max) = max_distinct
                && seen_count as u64 > max
            {
                stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
                stats.table_cap = table_cap;
                stats.slab_cap = total_slab_pages * SLAB_PAGE_STATES;
                return Ok((
                    PackedOutcome::MaxDistinctExceeded {
                        distinct: seen_count as u64,
                        generated,
                        depth: depth + 1,
                    },
                    stats,
                ));
            }
        }

        if frontier_len >= 1024 {
            let obs_fan = (level_gen_acc as f64) / (frontier_len as f64);
            avg_fanout = (avg_fanout * 0.4 + obs_fan * 0.6).clamp(1.0, 64.0);
        }
        if next_total == 0 {
            break;
        }
        depth += 1;
        mem::swap(&mut frontier_a, &mut frontier_b);
        mem::swap(&mut front_a_cap, &mut front_b_cap);
        frontier_len = next_total;
    }

    stats.bfs_ms = t_bfs.elapsed().as_secs_f64() * 1000.0;
    stats.table_cap = table_cap;
    stats.slab_cap = total_slab_pages * SLAB_PAGE_STATES;
    Ok((PackedOutcome::Ok { distinct: seen_count as u64, generated, depth }, stats))
}
