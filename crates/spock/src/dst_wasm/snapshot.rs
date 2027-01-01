//! Extension 3: Post-Boot WASM Memory & VFS Snapshots (`spock_dst::checkpoint`).
//!
//! When a `.wasm` guest exports `spock_run(seed: u64, steps: u64)` (optionally invoking
//! `spock_dst::checkpoint()` during `_start()`), the host boots the module ONCE, captures
//! a snapshot of:
//!   - Full WASM linear memory (`Vec<u8>`)
//!   - All exported mutable WASM globals
//!   - Post-boot `VirtualFs` state
//!   - Post-boot virtual clock (`virtual_ns` and `wall_offset_ns`)
//!
//! Each seed `0..N` then restores the snapshot via a single `memcpy` (~0.05–0.5 ms),
//! resets the seeded PRNG + `VirtualNet` + `stdout`, and invokes `spock_run(seed, steps)`
//! directly — skipping heavy one-time init (crypto keygen, DB schema, interpreter boot)!
//!
//! If the module has non-exported mutable globals, tables, or multiple memories, or if a
//! seed traps, exits early via `proc_exit`, or grows linear memory past the snapshot size,
//! the runner cleanly re-instantiates from `InstancePre` and overlays the post-boot memory
//! and exported globals so zero hidden WASM state can ever leak across seeds.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::{Context as _, Result};
use serde_json::Value;
use wasmtime::{Engine, Instance, InstancePre, Linker, Module, Store, TypedFunc, Val};

use super::{
    DEFAULT_FUEL_LIMIT, RunOutput, SandboxState, WasiExit, configure_p1_store, net::VirtualNet,
    vfs::VirtualFs,
};

#[derive(Clone)]
pub struct BootSnapshot {
    pub memory: Vec<u8>,
    pub exported_globals: Vec<(String, Val)>,
    pub vfs: VirtualFs,
    pub virtual_ns: u64,
    pub wall_offset_ns: i64,
    pub boot_fuel: u64,
}

/// Warm snapshot-backed runner holding a post-boot `Store` + `Instance` + `BootSnapshot`.
///
/// Whenever the instance cannot be safely reused in-place (non-exported mutable globals,
/// tables, multi-memory, memory growth, or any trap / early `proc_exit`), the next seed
/// re-instantiates a clean `Store` + `Instance` from `instance_pre` and restores linear
/// memory + exported globals so zero state leaks across seeds.
pub struct SnapshotRunner {
    engine: Engine,
    instance_pre: InstancePre<SandboxState>,
    extra_args: Vec<String>,
    base_vfs: VirtualFs,
    store: Store<SandboxState>,
    instance: Instance,
    run_fn: TypedFunc<(u64, u64), ()>,
    snapshot: BootSnapshot,
    can_reuse_in_place: bool,
    dirty: bool,
}

struct BootedInstance {
    store: Store<SandboxState>,
    instance: Instance,
    run_fn: TypedFunc<(u64, u64), ()>,
}

fn instantiate_fresh(
    engine: &Engine,
    instance_pre: &InstancePre<SandboxState>,
    extra_args: &[String],
    base_vfs: &VirtualFs,
) -> Result<BootedInstance> {
    let init_faults = BTreeMap::new();
    let state = SandboxState::new(0, 0, &init_faults, extra_args, base_vfs.clone());
    let mut store = Store::new(engine, state);
    configure_p1_store(&mut store)?;

    let instance = instance_pre.instantiate(&mut store)?;
    let run_fn = instance
        .get_typed_func::<(u64, u64), ()>(&mut store, "spock_run")
        .context("`spock_run` export must have signature `(seed: u64, steps: u64) -> ()`")?;

    Ok(BootedInstance { store, instance, run_fn })
}

fn instantiate_and_boot(
    engine: &Engine,
    instance_pre: &InstancePre<SandboxState>,
    extra_args: &[String],
    base_vfs: &VirtualFs,
) -> Result<BootedInstance> {
    let mut booted = instantiate_fresh(engine, instance_pre, extra_args, base_vfs)?;

    // Run optional `_initialize` or `_start` to perform deterministic one-time boot.
    if let Ok(init_fn) = booted.instance.get_typed_func::<(), ()>(&mut booted.store, "_initialize")
    {
        match init_fn.call(&mut booted.store, ()) {
            Ok(()) => {}
            Err(err) if err.downcast_ref::<WasiExit>().is_some_and(|e| e.0 == 0) => {}
            Err(err) => return Err(err),
        }
    } else if let Ok(start_fn) =
        booted.instance.get_typed_func::<(), ()>(&mut booted.store, "_start")
    {
        match start_fn.call(&mut booted.store, ()) {
            Ok(()) => {}
            Err(err) if err.downcast_ref::<WasiExit>().is_some_and(|e| e.0 == 0) => {}
            Err(err) => return Err(err),
        }
    }

    Ok(booted)
}

impl SnapshotRunner {
    /// Attempt to create a `SnapshotRunner` if `module` exports `spock_run(i64, i64)`.
    /// Returns `Ok(None)` if the module is a standard `_start`-only WASI binary.
    #[allow(dead_code)]
    pub fn try_new(
        engine: &Engine,
        linker: &Linker<SandboxState>,
        module: &Module,
        extra_args: &[String],
        base_vfs: &VirtualFs,
    ) -> Result<Option<Self>> {
        Self::try_new_with_bytes(engine, linker, module, None, extra_args, base_vfs)
    }

    /// Create a `SnapshotRunner`, inspecting `wasm_bytes` (when available) to determine
    /// whether the instance can be safely reused in-place or must be cleanly re-instantiated
    /// from `InstancePre` on every seed.
    pub fn try_new_with_bytes(
        engine: &Engine,
        linker: &Linker<SandboxState>,
        module: &Module,
        wasm_bytes: Option<&[u8]>,
        extra_args: &[String],
        base_vfs: &VirtualFs,
    ) -> Result<Option<Self>> {
        // Quick check: does module export `spock_run`?
        let has_spock_run = module.exports().any(|e| e.name() == "spock_run");
        if !has_spock_run {
            return Ok(None);
        }

        let can_reuse_in_place = module_can_reuse_in_place(module, wasm_bytes);

        let instance_pre = linker.instantiate_pre(module)?;
        let BootedInstance { mut store, instance, run_fn } =
            instantiate_and_boot(engine, &instance_pre, extra_args, base_vfs)?;

        let boot_fuel = DEFAULT_FUEL_LIMIT.saturating_sub(store.get_fuel().unwrap_or(0));

        // Capture linear memory + exported mutable globals + durable VFS state + clocks.
        let mem = instance
            .get_memory(&mut store, "memory")
            .context("snapshot module missing exported `memory`")?;
        let memory = mem.data(&store).to_vec();

        let mut exported_globals = Vec::new();
        for exp in module.exports() {
            if let Some(g) = instance.get_global(&mut store, exp.name())
                && g.ty(&store).mutability().is_var()
            {
                let val = g.get(&mut store);
                // Exclude store-bound reference types (`funcref`, `externref`, etc.) from
                // snapshot overlay; `has_unrestorable_instance_state` already forces fresh
                // re-instantiation for modules with mutable reference-type globals.
                if matches!(
                    val,
                    Val::I32(_) | Val::I64(_) | Val::F32(_) | Val::F64(_) | Val::V128(_)
                ) {
                    exported_globals.push((exp.name().to_owned(), val));
                }
            }
        }

        store.data_mut().vfs.sync_all();
        let vfs = store.data().vfs.clone();
        let virtual_ns = store.data().virtual_ns;
        let wall_offset_ns = store.data().wall_offset_ns;

        let snapshot =
            BootSnapshot { memory, exported_globals, vfs, virtual_ns, wall_offset_ns, boot_fuel };
        // If the module cannot be safely reused in-place, mark dirty immediately so seed 0
        // and every subsequent seed/replay start from an identical freshly instantiated instance.
        let dirty = !can_reuse_in_place;
        Ok(Some(Self {
            engine: engine.clone(),
            instance_pre,
            extra_args: extra_args.to_vec(),
            base_vfs: base_vfs.clone(),
            store,
            instance,
            run_fn,
            snapshot,
            can_reuse_in_place,
            dirty,
        }))
    }

    pub fn boot_fuel(&self) -> u64 {
        self.snapshot.boot_fuel
    }

    pub fn snapshot_bytes(&self) -> usize {
        self.snapshot.memory.len()
    }

    #[cfg(test)]
    pub fn can_reuse_in_place(&self) -> bool {
        self.can_reuse_in_place
    }

    /// Restore the post-boot snapshot in ~0.05–0.5ms and run `spock_run(seed, steps)`.
    pub fn run_seed(
        &mut self,
        seed: u64,
        steps: u64,
        faults: &BTreeMap<String, Value>,
        extra_args: &[String],
    ) -> Result<RunOutput> {
        // 1. If the instance is dirty (non-reusable module, previous trap/proc_exit, or
        //    linear memory grew past the snapshot size), re-instantiate cleanly from
        //    `InstancePre` so hidden globals, tables, and memory.size never leak across seeds.
        let snap_len = self.snapshot.memory.len();
        let current_len = self
            .instance
            .get_memory(&mut self.store, "memory")
            .context("snapshot module missing exported `memory`")?
            .data(&self.store)
            .len();
        if self.dirty || current_len != snap_len {
            let BootedInstance { store, instance, run_fn } = instantiate_fresh(
                &self.engine,
                &self.instance_pre,
                &self.extra_args,
                &self.base_vfs,
            )?;
            self.store = store;
            self.instance = instance;
            self.run_fn = run_fn;
            self.dirty = false;
        }

        // 2. Restore linear memory via a single memcpy.
        let mem = self
            .instance
            .get_memory(&mut self.store, "memory")
            .context("snapshot module missing exported `memory`")?;
        {
            let cur_len = mem.data(&self.store).len();
            if cur_len < snap_len {
                let delta_pages = (snap_len - cur_len).div_ceil(65_536) as u64;
                mem.grow(&mut self.store, delta_pages)
                    .context("failed growing fresh instance memory to snapshot size")?;
            }
            let data = mem.data_mut(&mut self.store);
            if data.len() != snap_len {
                anyhow::bail!(
                    "snapshot memory size mismatch: instance has {} bytes, snapshot has {} bytes",
                    data.len(),
                    snap_len
                );
            }
            data.copy_from_slice(&self.snapshot.memory);
        }

        // 3. Restore exported mutable globals.
        for (name, val) in &self.snapshot.exported_globals {
            if let Some(g) = self.instance.get_global(&mut self.store, name) {
                g.set(&mut self.store, *val)
                    .with_context(|| format!("failed to restore exported global `{name}`"))?;
            }
        }

        // 4. Reset host sandbox state for this seed (keeping post-boot VFS + clocks!).
        let st = self.store.data_mut();
        st.reset_for_seed(
            seed,
            steps,
            faults,
            extra_args,
            self.snapshot.vfs.clone(),
            self.snapshot.virtual_ns,
            self.snapshot.wall_offset_ns,
            VirtualNet::from_faults(faults),
        );
        self.store.set_fuel(DEFAULT_FUEL_LIMIT)?;

        // Mark dirty BEFORE execution so any trap, early `proc_exit`, or host error
        // guarantees a clean re-instantiation on the next seed.
        self.dirty = true;

        // 5. Execute `spock_run(seed, steps)`.
        let exit_code = match self.run_fn.call(&mut self.store, (seed, steps)) {
            Ok(()) => {
                // Only reuse in-place when the module has no hidden mutable state, returned
                // cleanly (no trap / no proc_exit), and did not grow memory.
                if self.can_reuse_in_place
                    && self
                        .instance
                        .get_memory(&mut self.store, "memory")
                        .is_some_and(|m| m.data(&self.store).len() == snap_len)
                {
                    self.dirty = false;
                }
                0
            }
            Err(err) => {
                if let Some(exit) = err.downcast_ref::<WasiExit>() {
                    // `self.dirty` remains `true` after any `proc_exit` (even exit 0)
                    // because stack frames / unwind state may have been aborted early.
                    exit.0
                } else {
                    return Err(err);
                }
            }
        };

        let fuel_used = DEFAULT_FUEL_LIMIT.saturating_sub(self.store.get_fuel().unwrap_or(0));
        let st = self.store.data();
        Ok(RunOutput {
            stdout: String::from_utf8_lossy(&st.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&st.stderr).into_owned(),
            exit_code,
            warped_ns: st.warped_ns,
            random_bytes: st.random_bytes,
            fuel_used,
            used_snapshot: true,
        })
    }
}

/// Returns `true` only if `module` has at most 1 memory, 0 tables, zero non-exported
/// mutable globals, and zero passive data segments (proven from `wasm_bytes`). Otherwise
/// returns `false` so the runner cleanly re-instantiates from `InstancePre` between seeds.
pub(crate) fn module_can_reuse_in_place(module: &Module, wasm_bytes: Option<&[u8]>) -> bool {
    let req = module.resources_required();
    if req.num_tables > 0 || req.num_memories > 1 {
        return false;
    }
    let Some(bytes) = wasm_bytes else {
        return false;
    };
    matches!(has_unrestorable_instance_state(bytes), Some(false))
}

fn read_leb_u32(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let mut result = 0u32;
    let mut shift = 0u32;
    for _ in 0..5 {
        let b = *bytes.get(*pos)?;
        *pos += 1;
        result |= u32::from(b & 0x7f).checked_shl(shift)?;
        if (b & 0x80) == 0 {
            return Some(result);
        }
        shift += 7;
    }
    None
}

fn skip_leb_signed(bytes: &[u8], pos: &mut usize, max_bytes: usize) -> Option<()> {
    for _ in 0..max_bytes {
        let b = *bytes.get(*pos)?;
        *pos += 1;
        if (b & 0x80) == 0 {
            return Some(());
        }
    }
    None
}

fn skip_limits(bytes: &[u8], pos: &mut usize) -> Option<()> {
    let flags = *bytes.get(*pos)?;
    *pos += 1;
    match flags {
        0x00 => {
            let _min = read_leb_u32(bytes, pos)?;
            Some(())
        }
        0x01 => {
            let _min = read_leb_u32(bytes, pos)?;
            let _max = read_leb_u32(bytes, pos)?;
            Some(())
        }
        // Conservative fallback for shared/memory64/extended limits.
        _ => None,
    }
}

fn read_valtype(bytes: &[u8], pos: &mut usize) -> Option<u8> {
    let b = *bytes.get(*pos)?;
    *pos += 1;
    match b {
        0x7f | 0x7e | 0x7d | 0x7c | 0x7b | 0x70 | 0x6f => Some(b),
        _ => None,
    }
}

fn skip_const_expr(bytes: &[u8], pos: &mut usize) -> Option<()> {
    loop {
        let op = *bytes.get(*pos)?;
        *pos += 1;
        match op {
            0x0b => return Some(()), // end
            0x41 => skip_leb_signed(bytes, pos, 5)?,
            0x42 => skip_leb_signed(bytes, pos, 10)?,
            0x43 => {
                *pos = pos.checked_add(4)?;
                if *pos > bytes.len() {
                    return None;
                }
            }
            0x44 => {
                *pos = pos.checked_add(8)?;
                if *pos > bytes.len() {
                    return None;
                }
            }
            0x23 | 0xd2 => {
                let _ = read_leb_u32(bytes, pos)?;
            }
            0xd0 => skip_leb_signed(bytes, pos, 5)?,
            0x6a | 0x6b | 0x6c | 0x7c | 0x7d | 0x7e => {}
            0xfd => {
                let sub = read_leb_u32(bytes, pos)?;
                if sub == 12 {
                    *pos = pos.checked_add(16)?;
                    if *pos > bytes.len() {
                        return None;
                    }
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
}

/// Inspect a core Wasm binary and return `Some(true)` if any mutable global is not exported,
/// any mutable global has a reference type (`0x70` `funcref`, `0x6f` `externref`), or any
/// passive data segment (`flags == 0x01` in section 11) exists; `Some(false)` if no
/// unrestorable instance state is present; or `None` if parsing encounters an unfamiliar or
/// malformed construct (caller should conservatively assume non-reusable).
fn has_unrestorable_instance_state(wasm: &[u8]) -> Option<bool> {
    if wasm.len() < 8 || &wasm[..8] != b"\0asm\x01\x00\x00\x00" {
        return None;
    }
    let mut pos = 8usize;
    let mut next_global_idx = 0u32;
    let mut mutable_globals: Vec<u32> = Vec::new();
    let mut exported_globals: BTreeSet<u32> = BTreeSet::new();
    let mut has_mutable_ref_global = false;
    let mut has_passive_data = false;

    while pos < wasm.len() {
        let sec_id = *wasm.get(pos)?;
        pos += 1;
        let sec_len = read_leb_u32(wasm, &mut pos)? as usize;
        let sec_end = pos.checked_add(sec_len)?;
        if sec_end > wasm.len() {
            return None;
        }
        let sec = &wasm[pos..sec_end];
        let mut s = 0usize;

        match sec_id {
            // Import section
            2 => {
                let count = read_leb_u32(sec, &mut s)?;
                for _ in 0..count {
                    let mod_len = read_leb_u32(sec, &mut s)? as usize;
                    s = s.checked_add(mod_len)?;
                    let name_len = read_leb_u32(sec, &mut s)? as usize;
                    s = s.checked_add(name_len)?;
                    let kind = *sec.get(s)?;
                    s += 1;
                    match kind {
                        0x00 => {
                            let _ = read_leb_u32(sec, &mut s)?;
                        }
                        0x01 => {
                            let _ = read_valtype(sec, &mut s)?;
                            skip_limits(sec, &mut s)?;
                        }
                        0x02 => {
                            skip_limits(sec, &mut s)?;
                        }
                        0x03 => {
                            let valtype = read_valtype(sec, &mut s)?;
                            let mutability = *sec.get(s)?;
                            s += 1;
                            if mutability == 0x01 {
                                if matches!(valtype, 0x70 | 0x6f) {
                                    has_mutable_ref_global = true;
                                }
                                mutable_globals.push(next_global_idx);
                            } else if mutability != 0x00 {
                                return None;
                            }
                            next_global_idx = next_global_idx.checked_add(1)?;
                        }
                        0x04 => {
                            let _attr = *sec.get(s)?;
                            s += 1;
                            let _ = read_leb_u32(sec, &mut s)?;
                        }
                        _ => return None,
                    }
                }
            }
            // Global section
            6 => {
                let count = read_leb_u32(sec, &mut s)?;
                for _ in 0..count {
                    let valtype = read_valtype(sec, &mut s)?;
                    let mutability = *sec.get(s)?;
                    s += 1;
                    if mutability == 0x01 {
                        if matches!(valtype, 0x70 | 0x6f) {
                            has_mutable_ref_global = true;
                        }
                        mutable_globals.push(next_global_idx);
                    } else if mutability != 0x00 {
                        return None;
                    }
                    skip_const_expr(sec, &mut s)?;
                    next_global_idx = next_global_idx.checked_add(1)?;
                }
            }
            // Export section
            7 => {
                let count = read_leb_u32(sec, &mut s)?;
                for _ in 0..count {
                    let name_len = read_leb_u32(sec, &mut s)? as usize;
                    s = s.checked_add(name_len)?;
                    let kind = *sec.get(s)?;
                    s += 1;
                    let idx = read_leb_u32(sec, &mut s)?;
                    if kind == 0x03 {
                        exported_globals.insert(idx);
                    }
                }
            }
            // Data section (section 11): passive data segments (`flags == 0x01`) hold hidden
            // per-instance dropped state (`data.drop`) that linear-memory memcpy cannot restore.
            11 => {
                let count = read_leb_u32(sec, &mut s)?;
                for _ in 0..count {
                    let flags = read_leb_u32(sec, &mut s)?;
                    match flags {
                        0x00 => {
                            skip_const_expr(sec, &mut s)?;
                            let len = read_leb_u32(sec, &mut s)? as usize;
                            s = s.checked_add(len)?;
                            if s > sec.len() {
                                return None;
                            }
                        }
                        0x01 => {
                            has_passive_data = true;
                            let len = read_leb_u32(sec, &mut s)? as usize;
                            s = s.checked_add(len)?;
                            if s > sec.len() {
                                return None;
                            }
                        }
                        0x02 => {
                            let _memidx = read_leb_u32(sec, &mut s)?;
                            skip_const_expr(sec, &mut s)?;
                            let len = read_leb_u32(sec, &mut s)? as usize;
                            s = s.checked_add(len)?;
                            if s > sec.len() {
                                return None;
                            }
                        }
                        _ => return None,
                    }
                }
                if s != sec.len() {
                    return None;
                }
            }
            _ => {}
        }

        pos = sec_end;
    }

    Some(
        has_passive_data
            || has_mutable_ref_global
            || mutable_globals.iter().any(|idx| !exported_globals.contains(idx)),
    )
}
