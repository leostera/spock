//! Exact explicit transition-system exploration for `spock diff`.
//!
//! Unlike [`crate::check`], this runs with COI, POR, and automatic symmetry disabled, does not
//! stop early on invariant or deadlock violations, and returns the full explored state graph
//! (up to `max_states` / `max_depth`) along with per-property check outcomes.
//!
//! States are kept in a single flat row-major `Vec<Word>` arena backed by a hash-consed
//! [`Store`], and outgoing transitions are stored in Compressed Sparse Row (CSR) layout so
//! large graphs avoid eager `Vec<Value>` un-sharing and per-state heap allocations.

use std::{collections::BTreeMap, fmt, sync::Arc};

use rustc_hash::FxHashMap;
use spock_ir::{ActionId, Program, Type, TypeDef, TypeId, Value};

use crate::{
    Backend,
    clock::Instant,
    code::{Code, Compiled, Fields},
    compile::compile_with_options,
    hash,
    layout::Layout,
    report::decode_field_with_types,
    rt::{Error, Heap},
    search::{failing, failing_step},
    store::{FIRST_LOG2, Kind, SESSION_FIRST_CHUNK, SESSION_LOG2, Store, StoreWriter},
    symmetry::{Renamer, Symmetry},
    threads,
    vm::Vm,
    word::Word,
};

/// Options controlling exact transition-system exploration.
#[derive(Clone, Debug)]
pub struct GraphOptions {
    /// Maximum distinct reachable states to explore before truncating.
    pub max_states: u64,
    /// Optional maximum BFS depth (1-indexed, matching TLC / `spock check`: depth 1 = initial
    /// states, depth 2 = 1 step from initial, etc.).
    pub max_depth: Option<u32>,
    /// Execution backend (defaults to [`Backend::default`]).
    pub backend: Backend,
}

impl Default for GraphOptions {
    fn default() -> Self {
        Self { max_states: 1_000_000, max_depth: None, backend: Backend::default() }
    }
}

/// Lightweight IR type and slot-layout metadata retained by [`ExploredGraph`] for lazy
/// decoding of encoded [`Word`] states into [`Value`]s on demand.
#[derive(Clone)]
struct DecodeSchema {
    tys: Vec<Type>,
    types: Vec<TypeDef>,
    state: TypeId,
    layout: Layout,
    field_names: Vec<String>,
}

/// The explored transition system and property observations of one model.
#[derive(Clone)]
pub struct ExploredGraph {
    /// Flat row-major encoded state words (`state_count * word_width` words; state `id` lives
    /// at `id * word_width..(id + 1) * word_width`).
    state_words: Vec<Word>,
    /// Number of encoded `Word` slots per state (`Layout::slots`).
    word_width: usize,
    /// Compressed Sparse Row (CSR) offsets (`state_count + 1` entries; state `id`'s sorted,
    /// deduplicated outgoing transitions live at
    /// `succ_targets[succ_offsets[id]..succ_offsets[id + 1]]`).
    succ_offsets: Vec<usize>,
    /// Flat sorted, deduplicated outgoing transition targets across all explored states.
    succ_targets: Vec<u32>,
    /// Hash-consed compound-value store backing `state_words` for lazy decoding.
    store: Arc<Store>,
    /// Type and slot-layout schema backing lazy decoding into [`Value`].
    decode: Arc<DecodeSchema>,
    /// Number of initial states (`0..initial_count`).
    pub initial_count: usize,
    /// BFS depth of each state (1-indexed, matching TLC / `spock check`).
    pub state_depth: Vec<u32>,
    /// Shortest-path parent `(parent_idx, action_id)` for each state (`None` for initial states).
    pub parent: Vec<Option<(u32, Option<ActionId>)>>,
    /// Maximum BFS depth reached (0 if no initial states, 1 if only initial states, etc.).
    pub depth: u32,
    /// Highest BFS depth whose states were ALL completely expanded (all outgoing transitions
    /// discovered and inserted). Useful for sound bounded-depth witness verification when
    /// `truncated` is true.
    pub complete_depth: u32,
    /// Total number of transitions emitted (including duplicates and constrained-out steps).
    pub generated: u64,
    /// Number of fully-expanded reachable states with no successors (excluding valid `terminal`
    /// states).
    pub deadlocks: u64,
    /// Indices of fully-expanded deadlock states.
    pub deadlock_states: Vec<u32>,
    /// Whether exploration stopped early due to `max_states`, `max_depth`, or a post-violation
    /// runtime evaluation error.
    pub truncated: bool,
    /// Human-readable reason for truncation, if any.
    pub truncation_reason: Option<String>,
    /// Set when transition exploration stopped due to a runtime evaluation error (e.g. an
    /// empty `choose`) encountered only *after* a prior model violation (deadlock, invariant,
    /// type, step-property, or assumption failure). Runtime errors during compilation,
    /// assumptions, initial states, or before any violation still return `Err`.
    pub stopped_reason: Option<String>,
    /// Names of `ASSUME` predicates that evaluated to `false`.
    pub assumptions_failed: Vec<String>,
    /// First violating state index per failed invariant name.
    pub invariant_violations: BTreeMap<String, u32>,
    /// First violating state index per failed range/type check name.
    pub type_violations: BTreeMap<String, u32>,
    /// First violating `(from_idx, to_idx)` edge per failed step property name.
    pub step_property_violations: BTreeMap<String, (u32, u32)>,
}

impl fmt::Debug for ExploredGraph {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ExploredGraph")
            .field("state_count", &self.state_count())
            .field("word_width", &self.word_width)
            .field("edge_count", &self.edge_count())
            .field("initial_count", &self.initial_count)
            .field("depth", &self.depth)
            .field("complete_depth", &self.complete_depth)
            .field("generated", &self.generated)
            .field("deadlocks", &self.deadlocks)
            .field("truncated", &self.truncated)
            .field("truncation_reason", &self.truncation_reason)
            .field("stopped_reason", &self.stopped_reason)
            .finish_non_exhaustive()
    }
}

impl ExploredGraph {
    /// Number of distinct reachable states in the explored graph.
    pub fn state_count(&self) -> usize {
        self.state_depth.len()
    }

    /// Whether the explored graph contains no reachable states.
    pub fn is_empty(&self) -> bool {
        self.state_depth.is_empty()
    }

    /// Number of encoded [`Word`] slots stored per state.
    pub fn word_width(&self) -> usize {
        self.word_width
    }

    /// Raw encoded [`Word`] slice for state `id` (`len == word_width()`).
    pub fn state_words(&self, id: usize) -> &[Word] {
        assert!(id < self.state_count(), "state index {id} out of range ({})", self.state_count());
        let start = id * self.word_width;
        &self.state_words[start..start + self.word_width]
    }

    /// Declared state field names in `Program::state_fields` order.
    pub fn field_names(&self) -> &[String] {
        &self.decode.field_names
    }

    /// Sorted, deduplicated outgoing transition targets for state `id` (including self-loops).
    pub fn successors(&self, id: usize) -> &[u32] {
        let start = self.succ_offsets[id];
        let end = self.succ_offsets[id + 1];
        &self.succ_targets[start..end]
    }

    /// Total number of deduplicated directed edges across all explored states.
    pub fn edge_count(&self) -> usize {
        self.succ_targets.len()
    }

    /// Decodes all field values of state `id` in `Program::state_fields` order on demand.
    pub fn decode_state(&self, id: usize) -> Vec<Value> {
        let slots = self.state_words(id);
        let field_count = self.decode.field_names.len();
        let mut out = Vec::with_capacity(field_count);
        for field in 0..field_count {
            if let Some(val) = decode_field_with_types(
                &self.decode.tys,
                &self.decode.types,
                self.decode.state,
                &self.decode.layout,
                &self.store,
                slots,
                field,
            ) {
                out.push(val);
            }
        }
        out
    }

    /// Decodes a single field value of state `id` by `Program::state_fields` index on demand.
    pub fn decode_field(&self, id: usize, field: usize) -> Option<Value> {
        if id >= self.state_count() {
            return None;
        }
        let slots = self.state_words(id);
        decode_field_with_types(
            &self.decode.tys,
            &self.decode.types,
            self.decode.state,
            &self.decode.layout,
            &self.store,
            slots,
            field,
        )
    }

    /// 1-indexed BFS depth of state `id`.
    pub fn depth_of(&self, id: usize) -> u32 {
        self.state_depth[id]
    }

    /// Shortest-path BFS parent state index of state `id`, or `None` for initial states.
    pub fn parent_state(&self, id: usize) -> Option<u32> {
        self.parent[id].map(|(parent_idx, _)| parent_idx)
    }

    /// Approximate heap bytes occupied by this graph's flat state arena, CSR adjacency, and
    /// per-state metadata (excluding the shared hash-consed compound-value store).
    pub fn compact_storage_bytes(&self) -> usize {
        self.state_words.capacity() * std::mem::size_of::<Word>()
            + self.succ_offsets.capacity() * std::mem::size_of::<usize>()
            + self.succ_targets.capacity() * std::mem::size_of::<u32>()
            + self.state_depth.capacity() * std::mem::size_of::<u32>()
            + self.parent.capacity() * std::mem::size_of::<Option<(u32, Option<ActionId>)>>()
            + self.deadlock_states.capacity() * std::mem::size_of::<u32>()
    }
}

/// Collision-checked open-addressing hash index over a flat row-major `Vec<Word>` arena.
///
/// Each occupied slot packs `(tag << 32) | idx`, where `tag = ((hash >> 32) as u32) | 1` is
/// always non-zero (`0` marks an empty slot) and `idx: u32` identifies the slice
/// `arena[idx * width .. (idx + 1) * width]`. Lookups always verify exact `&[Word]` slice
/// equality so hash collisions never merge distinct states.
struct WordArenaIndex {
    slots: Vec<u64>,
    len: usize,
}

impl WordArenaIndex {
    const INITIAL_CAPACITY: usize = 64;

    fn new() -> Self {
        Self { slots: vec![0; Self::INITIAL_CAPACITY], len: 0 }
    }

    #[inline]
    fn tag(hash: u64) -> u32 {
        ((hash >> 32) as u32) | 1
    }

    #[inline]
    fn pack(tag: u32, idx: u32) -> u64 {
        (u64::from(tag) << 32) | u64::from(idx)
    }

    #[inline]
    fn slice(arena: &[Word], width: usize, idx: u32) -> &[Word] {
        let start = (idx as usize) * width;
        &arena[start..start + width]
    }

    #[inline]
    fn get(&self, arena: &[Word], width: usize, key: &[Word], hash: u64) -> Option<u32> {
        debug_assert_eq!(key.len(), width);
        let mask = self.slots.len() - 1;
        let tag = Self::tag(hash);
        let mut pos = (hash as usize) & mask;
        loop {
            let slot = self.slots[pos];
            if slot == 0 {
                return None;
            }
            if (slot >> 32) as u32 == tag {
                let idx = slot as u32;
                if Self::slice(arena, width, idx) == key {
                    return Some(idx);
                }
            }
            pos = (pos + 1) & mask;
        }
    }

    /// Inserts `idx` (whose words MUST already occupy `arena[idx * width .. (idx + 1) * width]`),
    /// assuming `key` is not already present in the index.
    fn insert(
        &mut self,
        arena: &[Word],
        width: usize,
        idx: u32,
        hash: u64,
        rehash: &impl Fn(&[Word]) -> u64,
    ) {
        if (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow(arena, width, rehash);
        }
        let mask = self.slots.len() - 1;
        let packed = Self::pack(Self::tag(hash), idx);
        let mut pos = (hash as usize) & mask;
        while self.slots[pos] != 0 {
            pos = (pos + 1) & mask;
        }
        self.slots[pos] = packed;
        self.len += 1;
    }

    fn grow(&mut self, arena: &[Word], width: usize, rehash: &impl Fn(&[Word]) -> u64) {
        let new_cap = self.slots.len() * 2;
        let mask = new_cap - 1;
        let mut new_slots = vec![0u64; new_cap];
        for &slot in &self.slots {
            if slot == 0 {
                continue;
            }
            let idx = slot as u32;
            let h = rehash(Self::slice(arena, width, idx));
            let packed = Self::pack(Self::tag(h), idx);
            let mut pos = (h as usize) & mask;
            while new_slots[pos] != 0 {
                pos = (pos + 1) & mask;
            }
            new_slots[pos] = packed;
        }
        self.slots = new_slots;
    }
}

/// Computes the canonical deduplication key slice for `state` without heap allocation
/// (respecting explicit model `symmetry` and `view`, never `auto_symmetry`).
fn state_key_slice<'a, 's>(
    compiled: &Compiled,
    checks: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    renamer: &'a mut Renamer,
    state: &'a [Word],
    view_slot: &'a mut [Word; 1],
) -> Result<&'a [Word], Error> {
    if !compiled.keyed() {
        return Ok(state);
    }
    let target = match &compiled.symmetry {
        Some(symmetry) => renamer.key(symmetry, heap, state, compiled.view.is_some()),
        None => state,
    };
    if let Some(view) = &compiled.view {
        let v = checks.eval(heap, &view.entry, target).map_err(|e| e.context(&view.name))?;
        view_slot[0] = v;
        Ok(&view_slot[..])
    } else {
        Ok(target)
    }
}

#[allow(clippy::too_many_arguments)]
fn check_state_props<'s>(
    compiled: &Compiled,
    idx: u32,
    words: &[Word],
    overflow: Option<&[Option<Word>]>,
    checks: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    type_violations: &mut BTreeMap<String, u32>,
    invariant_violations: &mut BTreeMap<String, u32>,
) -> Result<(), String> {
    let type_fail = match overflow {
        Some(ov) => compiled.types.overflowing(heap.store, words, ov),
        None => compiled.types.failing(heap.store, words, None),
    };
    if let Some(name) = type_fail {
        type_violations.entry(name.to_owned()).or_insert(idx);
    }
    for inv in &compiled.invariants {
        if invariant_violations.contains_key(&inv.name) {
            continue;
        }
        let held = checks
            .holds(heap, &inv.entry, words, None)
            .map_err(|e| format!("evaluating invariant {}: {}", inv.name, e.message))?;
        if !held {
            invariant_violations.insert(inv.name.clone(), idx);
        }
    }
    Ok(())
}

fn prior_violation_summary(
    compiled: &Compiled,
    assumptions_failed: &[String],
    invariant_violations: &BTreeMap<String, u32>,
    type_violations: &BTreeMap<String, u32>,
    step_property_violations: &BTreeMap<String, (u32, u32)>,
    deadlocks: u64,
) -> Option<String> {
    if let Some(name) = assumptions_failed.first() {
        return Some(format!("assumption `{name}` violated"));
    }
    if let Some(name) = invariant_violations.keys().next() {
        return Some(format!("invariant `{name}` violated"));
    }
    if let Some(name) = type_violations.keys().next() {
        return Some(format!("type/range `{name}` violated"));
    }
    if let Some(name) = step_property_violations.keys().next() {
        return Some(format!("step property `{name}` violated"));
    }
    if compiled.deadlock && deadlocks > 0 {
        return Some("deadlock reached".to_owned());
    }
    None
}

/// Promotes `code` to Cranelift native machine code once exploration crosses the same
/// bytecode-scaled frontier/wall-time thresholds as [`crate::search`] (or generated-transition
/// volume), so small-state heavy-action models do not stay on Tier-0 VM.
fn maybe_promote_native(
    code: &Code,
    store: &Store,
    distinct: usize,
    generated: u64,
    started: Instant,
) {
    if !code.wants_native || code.native.get().is_some() {
        return;
    }
    let insts = code.insts.len();
    let (min_states, min_ms) = if insts <= 1_500 {
        (256usize, 12u128)
    } else if insts <= 3_500 {
        (1_024, 30)
    } else {
        (2_500, 120)
    };
    let min_generated = (min_states as u64).saturating_mul(8);
    if distinct >= min_states
        || generated >= min_generated
        || started.elapsed().as_millis() >= min_ms
    {
        let _ = code.promote_native(store);
    }
}

/// Explores `program`'s exact transition system without COI, POR, or automatic symmetry.
///
/// Unlike [`crate::check`], exploration does not halt on invariant, type, step-property, or
/// deadlock violations so that the full transition system and exact deadlock counts are
/// available for semantic diffing.
pub fn explore_graph(program: &Program, options: &GraphOptions) -> Result<ExploredGraph, String> {
    threads::on_big_stack(|| explore_here(program, options))
        .unwrap_or_else(|_| Err("the engine panicked during graph exploration".to_owned()))
}

fn explore_here(program: &Program, options: &GraphOptions) -> Result<ExploredGraph, String> {
    explore_here_with_hash(program, options, hash::state_words)
}

#[cfg(test)]
fn explore_here_with_stats(
    program: &Program,
    options: &GraphOptions,
) -> Result<(ExploredGraph, bool), String> {
    explore_here_with_hash_stats(program, options, hash::state_words)
}

fn explore_here_with_hash(
    program: &Program,
    options: &GraphOptions,
    hash_fn: impl Fn(&[Word]) -> u64,
) -> Result<ExploredGraph, String> {
    explore_here_with_hash_stats(program, options, hash_fn).map(|(graph, _)| graph)
}

fn explore_here_with_hash_stats(
    program: &Program,
    options: &GraphOptions,
    hash_fn: impl Fn(&[Word]) -> u64,
) -> Result<(ExploredGraph, bool), String> {
    let started = Instant::now();
    let store = Arc::new(Store::new(FIRST_LOG2, 1));
    let mut heap = Heap::new(store.writer(0));

    let mut compiled = compile_with_options(
        program,
        &[],
        &[],
        &mut heap,
        options.backend,
        false, // POR disabled (exact)
        false, // arm tracking disabled
        true,  // tiered VM -> Cranelift JIT when hot
    )
    .map_err(|e| e.message)?;

    let mut checks = Vm::new(&compiled.code, compiled.vars);
    let mut walk = Vm::new(&compiled.code, compiled.vars);

    // Evaluate every assumption independently.
    let mut assumptions_failed = Vec::new();
    for assumption in &compiled.assumptions {
        match checks.holds(&mut heap, &assumption.entry, &[], None) {
            Ok(true) => {}
            Ok(false) => assumptions_failed.push(assumption.name.clone()),
            Err(err) => {
                return Err(format!("evaluating assumption {}: {}", assumption.name, err.message));
            }
        }
    }

    compiled.symmetry =
        Symmetry::new(program, &compiled.code.layout, &mut heap, &compiled.consts, false)
            .map_err(|e| e.message)?;

    // Promote to Cranelift native machine code before `init` when `init` iterates over large
    // function/subset spaces (matching `search.rs`).
    if compiled.code.init_heavy
        && compiled.code.wants_native
        && compiled.code.native.get().is_none()
    {
        let _ = compiled.code.promote_native(&store);
    }

    let word_width = compiled.vars;
    let keyed = compiled.keyed();
    let key_width = if compiled.view.is_some() { 1 } else { word_width };

    let mut renamer = Renamer::default();
    let mut view_slot = [Word::FALSE; 1];
    let mut seen = WordArenaIndex::new();
    let mut state_words: Vec<Word> = Vec::new();
    // Separate flat key arena only populated when explicit `symmetry` or `view` is active;
    // dropped before returning `ExploredGraph`.
    let mut key_words: Vec<Word> = Vec::new();
    let mut state_depth: Vec<u32> = Vec::new();
    let mut parent: Vec<Option<(u32, Option<ActionId>)>> = Vec::new();
    let mut succ_offsets: Vec<usize> = vec![0];
    let mut succ_targets: Vec<u32> = Vec::new();
    let mut invariant_violations: BTreeMap<String, u32> = BTreeMap::new();
    let mut type_violations: BTreeMap<String, u32> = BTreeMap::new();
    let mut step_property_violations: BTreeMap<String, (u32, u32)> = BTreeMap::new();
    let mut generated: u64 = 0;
    let mut truncated = false;
    let mut truncation_reason: Option<String> = None;
    let mut stopped_reason: Option<String> = None;

    // 1. Initial states (depth 1).
    if compiled.code.init_heavy
        && compiled.code.wants_native
        && compiled.code.native.get().is_none()
    {
        let _ = compiled.code.promote_native(&store);
    }
    let mut init_err: Option<String> = None;
    let init_res = walk.run(&mut heap, &compiled.init, &[], &mut |heap, state, emit| {
        generated += 1;
        if generated.is_multiple_of(256) {
            maybe_promote_native(&compiled.code, heap.store, state_depth.len(), generated, started);
        }
        if let Some(0) = options.max_depth {
            truncated = true;
            truncation_reason = Some("max_depth (0)".to_owned());
            return Ok(false);
        }
        let in_model = if let Some(ov) = emit.overflow {
            checks
                .with_overflow(crate::code::Src::Cur, ov, |vm| {
                    failing(vm, heap, &compiled.constraints, state, None, Fields::ALL)
                })?
                .is_none()
        } else {
            failing(&mut checks, heap, &compiled.constraints, state, None, Fields::ALL)?.is_none()
        };
        if !in_model {
            return Ok(true);
        }
        let key =
            state_key_slice(&compiled, &mut checks, heap, &mut renamer, state, &mut view_slot)?;
        let h = hash_fn(key);
        let lookup_arena: &[Word] = if keyed { &key_words } else { &state_words };
        if seen.get(lookup_arena, key_width, key, h).is_none() {
            if state_depth.len() as u64 >= options.max_states {
                truncated = true;
                truncation_reason = Some(format!("max_states ({})", options.max_states));
                return Ok(false);
            }
            let Ok(idx) = u32::try_from(state_depth.len()) else {
                truncated = true;
                truncation_reason = Some(format!("max_states ({})", u32::MAX));
                return Ok(false);
            };
            state_words.extend_from_slice(state);
            if keyed {
                key_words.extend_from_slice(key);
            }
            let insert_arena: &[Word] = if keyed { &key_words } else { &state_words };
            seen.insert(insert_arena, key_width, idx, h, &hash_fn);
            state_depth.push(1);
            parent.push(None);
            if let Err(e) = check_state_props(
                &compiled,
                idx,
                state,
                emit.overflow,
                &mut checks,
                heap,
                &mut type_violations,
                &mut invariant_violations,
            ) {
                init_err = Some(e);
                return Ok(false);
            }
        }
        Ok(true)
    });
    if let Some(e) = init_err {
        return Err(e);
    }
    init_res.map_err(|e| format!("computing initial states: {}", e.message))?;

    let initial_count = state_depth.len();
    let mut depth: u32 = u32::from(initial_count > 0);
    let mut complete_depth: u32 = 0;
    let mut deadlocks: u64 = 0;
    let mut deadlock_states: Vec<u32> = Vec::new();

    // 2. Level-by-level exact BFS with reusable current-state and successor scratch buffers.
    let mut level_start: usize = 0;
    let mut level_end: usize = initial_count;
    let mut cur: Vec<Word> = Vec::with_capacity(word_width);
    let mut out: Vec<u32> = Vec::new();

    while !truncated && level_start < level_end {
        let cur_depth = state_depth[level_start];
        let depth_cap = options.max_depth.filter(|&cap| cur_depth >= cap);

        maybe_promote_native(&compiled.code, &store, state_depth.len(), generated, started);

        let mut level_truncated = false;

        for u_usize in level_start..level_end {
            if u_usize > level_start {
                maybe_promote_native(&compiled.code, &store, state_depth.len(), generated, started);
            }
            let u = u_usize as u32;
            cur.clear();
            let start = u_usize * word_width;
            cur.extend_from_slice(&state_words[start..start + word_width]);
            let mut raw_succs: u64 = 0;
            out.clear();
            let mut step_err: Option<String> = None;

            let step_res = walk.run(&mut heap, &compiled.next, &cur, &mut |heap, succ, emit| {
                raw_succs += 1;
                generated += 1;

                let in_model = if let Some(ov) = emit.overflow {
                    checks
                        .with_overflow(crate::code::Src::Cur, ov, |vm| {
                            failing(vm, heap, &compiled.constraints, succ, None, Fields::ALL)
                        })?
                        .is_none()
                        && checks
                            .with_overflow(crate::code::Src::Next, ov, |vm| {
                                failing(
                                    vm,
                                    heap,
                                    &compiled.step_constraints,
                                    &cur,
                                    Some(succ),
                                    Fields::ALL,
                                )
                            })?
                            .is_none()
                } else {
                    failing(&mut checks, heap, &compiled.constraints, succ, None, Fields::ALL)?
                        .is_none()
                        && failing(
                            &mut checks,
                            heap,
                            &compiled.step_constraints,
                            &cur,
                            Some(succ),
                            Fields::ALL,
                        )?
                        .is_none()
                };
                if !in_model {
                    return Ok(true);
                }

                let key = state_key_slice(
                    &compiled,
                    &mut checks,
                    heap,
                    &mut renamer,
                    succ,
                    &mut view_slot,
                )?;
                let h = hash_fn(key);
                let lookup_arena: &[Word] = if keyed { &key_words } else { &state_words };
                let target_idx = if let Some(existing) = seen.get(lookup_arena, key_width, key, h) {
                    existing
                } else {
                    if let Some(cap) = depth_cap {
                        truncated = true;
                        level_truncated = true;
                        truncation_reason = Some(format!("max_depth ({cap})"));
                        return Ok(true);
                    }
                    if state_depth.len() as u64 >= options.max_states {
                        truncated = true;
                        level_truncated = true;
                        truncation_reason = Some(format!("max_states ({})", options.max_states));
                        return Ok(false);
                    }
                    let Ok(idx) = u32::try_from(state_depth.len()) else {
                        truncated = true;
                        level_truncated = true;
                        truncation_reason = Some(format!("max_states ({})", u32::MAX));
                        return Ok(false);
                    };
                    let action =
                        compiled.code.sites.get(emit.site as usize).map(|s| ActionId(s.action));
                    state_words.extend_from_slice(succ);
                    if keyed {
                        key_words.extend_from_slice(key);
                    }
                    let insert_arena: &[Word] = if keyed { &key_words } else { &state_words };
                    seen.insert(insert_arena, key_width, idx, h, &hash_fn);
                    state_depth.push(cur_depth + 1);
                    parent.push(Some((u, action)));
                    if let Err(e) = check_state_props(
                        &compiled,
                        idx,
                        succ,
                        emit.overflow,
                        &mut checks,
                        heap,
                        &mut type_violations,
                        &mut invariant_violations,
                    ) {
                        step_err = Some(e);
                        return Ok(false);
                    }
                    idx
                };

                out.push(target_idx);

                // Check step properties on non-stuttering transitions.
                if let Some(props) = &compiled.step_properties
                    && succ != cur.as_slice()
                {
                    match failing_step(&mut checks, heap, props, &cur, succ) {
                        Ok(Some(name)) => {
                            step_property_violations.entry(name).or_insert((u, target_idx));
                        }
                        Ok(None) => {}
                        Err(err) => {
                            step_err = Some(format!("evaluating step property: {}", err.message));
                            return Ok(false);
                        }
                    }
                }

                Ok(true)
            });

            let runtime_err: Option<String> = match (step_err, step_res) {
                (Some(e), _) => Some(e),
                (None, Err(e)) => Some(format!("exploring transitions: {}", e.message)),
                (None, Ok(_)) => None,
            };

            if let Some(err_msg) = runtime_err {
                if let Some(prior) = prior_violation_summary(
                    &compiled,
                    &assumptions_failed,
                    &invariant_violations,
                    &type_violations,
                    &step_property_violations,
                    deadlocks,
                ) {
                    let reason = format!(
                        "stopped during post-violation exploration (after {prior}): {err_msg}"
                    );
                    truncated = true;
                    level_truncated = true;
                    truncation_reason = Some(reason.clone());
                    stopped_reason = Some(reason);
                    break;
                }
                return Err(err_msg);
            }

            out.sort_unstable();
            out.dedup();
            succ_targets.extend_from_slice(&out);
            succ_offsets.push(succ_targets.len());

            if level_truncated && depth_cap.is_none() {
                // Stopped mid-state due to max_states; do not classify this state as deadlock.
                break;
            }

            // Deadlock check: 0 raw successors from `next`, unless valid `terminal` holds.
            if raw_succs == 0 {
                let is_terminal = match &compiled.terminal {
                    Some(term) => match checks.holds(&mut heap, &term.entry, &cur, None) {
                        Ok(b) => b,
                        Err(e) => {
                            let err_msg =
                                format!("evaluating terminal {}: {}", term.name, e.message);
                            if let Some(prior) = prior_violation_summary(
                                &compiled,
                                &assumptions_failed,
                                &invariant_violations,
                                &type_violations,
                                &step_property_violations,
                                deadlocks,
                            ) {
                                let reason = format!(
                                    "stopped during post-violation exploration (after {prior}): {err_msg}"
                                );
                                truncated = true;
                                level_truncated = true;
                                truncation_reason = Some(reason.clone());
                                stopped_reason = Some(reason);
                                break;
                            }
                            return Err(err_msg);
                        }
                    },
                    None => false,
                };
                if !is_terminal {
                    deadlocks += 1;
                    deadlock_states.push(u);
                }
            }
        }

        if !level_truncated {
            complete_depth = cur_depth;
        }
        let next_end = state_depth.len();
        if next_end > level_end {
            depth = cur_depth + 1;
        }
        level_start = level_end;
        level_end = next_end;
    }

    // Pad CSR offsets for any unexpanded frontier/tail states with empty successor slices.
    let state_count = state_depth.len();
    succ_offsets.resize(state_count + 1, succ_targets.len());

    // Free exploration-only allocations (seen hash table, symmetry/view key arena, VM, JIT code)
    // before retaining only the compact graph + lazy decode schema.
    drop(seen);
    drop(key_words);
    drop(renamer);
    drop(walk);
    drop(checks);
    drop(heap);

    let promoted = compiled.code.native.get().is_some();
    let mut layout = match Arc::try_unwrap(compiled.code) {
        Ok(code) => code.layout,
        Err(arc) => arc.layout.clone(),
    };
    // Reclaim dead exploration-only compound values (e.g. symmetry renamings, `init`
    // comprehensions, filtered-out states) by copying only live words reachable from
    // `state_words` and `layout.domains` into a compact store.
    let store = match compact_live_store(&store, &mut state_words, &mut layout) {
        Some(compacted) => compacted,
        None => store,
    };
    let field_names: Vec<String> = program.state_fields().iter().map(|f| f.name.clone()).collect();
    let decode = Arc::new(DecodeSchema {
        tys: program.tys.clone(),
        types: program.types.clone(),
        state: program.state,
        layout,
        field_names,
    });

    state_words.shrink_to_fit();
    succ_offsets.shrink_to_fit();
    succ_targets.shrink_to_fit();
    state_depth.shrink_to_fit();
    parent.shrink_to_fit();

    Ok((
        ExploredGraph {
            state_words,
            word_width,
            succ_offsets,
            succ_targets,
            store,
            decode,
            initial_count,
            state_depth,
            parent,
            depth,
            complete_depth,
            generated,
            deadlocks,
            deadlock_states,
            truncated,
            truncation_reason,
            stopped_reason,
            assumptions_failed,
            invariant_violations,
            type_violations,
            step_property_violations,
        },
        promoted,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load_model(source: &str, model: &str) -> Program {
        spock_types::load("<test>", source, Some(model)).expect("valid test spec")
    }

    fn assert_graphs_identical(a: &ExploredGraph, b: &ExploredGraph) {
        assert_eq!(a.state_count(), b.state_count(), "state counts differ");
        for u in 0..a.state_count() {
            assert_eq!(a.decode_state(u), b.decode_state(u), "state {u} differs");
        }
        assert_eq!(a.initial_count, b.initial_count, "initial_count differs");
        assert_eq!(a.state_depth, b.state_depth, "state_depth differs");
        assert_eq!(a.parent, b.parent, "parent differs");
        assert_eq!(a.succ_offsets, b.succ_offsets, "successor offsets differ");
        assert_eq!(a.succ_targets, b.succ_targets, "successor targets differ");
        assert_eq!(a.depth, b.depth, "depth differs");
        assert_eq!(a.complete_depth, b.complete_depth, "complete_depth differs");
        assert_eq!(a.generated, b.generated, "generated differs");
        assert_eq!(a.deadlocks, b.deadlocks, "deadlocks differ");
        assert_eq!(a.deadlock_states, b.deadlock_states, "deadlock_states differ");
        assert_eq!(a.truncated, b.truncated, "truncated differs");
        assert_eq!(a.truncation_reason, b.truncation_reason, "truncation_reason differs");
        assert_eq!(a.stopped_reason, b.stopped_reason, "stopped_reason differs");
        assert_eq!(a.assumptions_failed, b.assumptions_failed, "assumptions_failed differ");
        assert_eq!(a.invariant_violations, b.invariant_violations, "invariant_violations differ");
        assert_eq!(a.type_violations, b.type_violations, "type_violations differ");
        assert_eq!(
            a.step_property_violations, b.step_property_violations,
            "step_property_violations differ"
        );
    }

    #[test]
    fn explore_graph_promotes_init_heavy_small_model_and_matches_vm() {
        let src = r#"
type Node;
struct State {
    m: Map<Node, 0..=1>,
    done: Bool,
}
impl State {
    action init() -> State {
        any m in maps({n for n: Node}, {0, 1}) {
            State { m, done: false }
        }
    }
    action step(self) -> State {
        require !self.done;
        any n: Node {
            Self { m: self.m.update(n, 1 - self.m[n]), done: true }
        }
    }
    fn inv_ok(self) -> Bool {
        all n: Node { self.m[n] >= 0 }
    }
}
model m {
    type Node = {n1, n2, n3};
    init = State::init;
    next = State::step;
    invariants = [State::inv_ok];
}
"#;
        let program = load_model(src, "m");
        let vm_opts = GraphOptions { backend: Backend::Vm, ..GraphOptions::default() };
        let (vm_graph, vm_promoted) =
            explore_here_with_stats(&program, &vm_opts).expect("VM explore_graph");
        assert!(!vm_promoted);
        assert_eq!(vm_graph.state_count(), 16);

        #[cfg(not(target_family = "wasm"))]
        {
            let native_opts =
                GraphOptions { backend: Backend::MachineCode, ..GraphOptions::default() };
            let (native_graph, native_promoted) =
                explore_here_with_stats(&program, &native_opts).expect("Native explore_graph");
            assert!(
                native_promoted,
                "init_heavy model should promote to Cranelift JIT even with <256 states"
            );
            assert_graphs_identical(&native_graph, &vm_graph);
        }
    }

    #[test]
    fn explore_graph_promotes_small_state_heavy_action_mid_level_and_matches_vm() {
        let src = r#"
struct State {
    x: 0..=11,
}
impl State {
    action init() -> State {
        State { x: 0 }
    }
    action next(self) -> State {
        require self.x < 11;
        any k in 0..=500 {
            State { x: if k == 500 { self.x + 1 } else { self.x } }
        }
    }
    fn inv_small(self) -> Bool {
        self.x < 10
    }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv_small];
}
"#;
        let program = load_model(src, "m");
        let vm_opts = GraphOptions { backend: Backend::Vm, ..GraphOptions::default() };
        let (vm_graph, vm_promoted) =
            explore_here_with_stats(&program, &vm_opts).expect("VM explore_graph");
        assert!(!vm_promoted);
        assert_eq!(vm_graph.state_count(), 12);
        assert_eq!(vm_graph.deadlocks, 1);
        assert_eq!(vm_graph.invariant_violations.get("State::inv_small"), Some(&10));

        #[cfg(not(target_family = "wasm"))]
        {
            let native_opts =
                GraphOptions { backend: Backend::MachineCode, ..GraphOptions::default() };
            let (native_graph, native_promoted) =
                explore_here_with_stats(&program, &native_opts).expect("Native explore_graph");
            assert!(
                native_promoted,
                "small-state heavy-action model should promote on generated transitions / time"
            );
            assert_graphs_identical(&native_graph, &vm_graph);
        }
    }

    #[test]
    fn explore_graph_depth_cap_parity_without_unwrap() {
        let src = r#"
struct State { x: 0..=5 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State {
        require self.x < 5;
        State { x: self.x + 1 }
    }
}
model m {
    init = State::init;
    next = State::next;
}
"#;
        let program = load_model(src, "m");
        let vm_opts =
            GraphOptions { max_depth: Some(3), backend: Backend::Vm, ..GraphOptions::default() };
        let vm_graph = explore_graph(&program, &vm_opts).expect("VM explore_graph");
        assert!(vm_graph.truncated);
        assert_eq!(vm_graph.truncation_reason.as_deref(), Some("max_depth (3)"));
        assert_eq!(vm_graph.state_count(), 3);

        #[cfg(not(target_family = "wasm"))]
        {
            let native_opts = GraphOptions {
                max_depth: Some(3),
                backend: Backend::MachineCode,
                ..GraphOptions::default()
            };
            let native_graph = explore_graph(&program, &native_opts).expect("Native explore_graph");
            assert_graphs_identical(&native_graph, &vm_graph);
        }
    }
}

/// Copies a single `Word` (and any transitively referenced compound entries) from `src` into
/// `dst`, preserving DAG sharing via `memo`. Immediate words and leaf bit/string blobs are
/// handled directly; compound collections keep their canonical sorted word order because
/// Spock's value order never depends on store IDs.
fn compact_word(
    src: &Store,
    dst: &mut StoreWriter<'_>,
    w: Word,
    memo: &mut FxHashMap<Word, Word>,
    scratch: &mut Vec<Word>,
) -> Word {
    if !w.is_compound() {
        return w;
    }
    if let Some(&mapped) = memo.get(&w) {
        return mapped;
    }
    let (kind, words) = src.get(w);
    let mapped = match kind {
        Kind::Big | Kind::BitVec | Kind::String | Kind::Float | Kind::Rational => {
            dst.intern(kind, words)
        }
        Kind::Data | Kind::Tuple | Kind::Set | Kind::Seq | Kind::Map => {
            let base = scratch.len();
            scratch.resize(base + words.len(), Word::FALSE);
            for (i, &child) in words.iter().enumerate() {
                let remapped = compact_word(src, dst, child, memo, scratch);
                scratch[base + i] = remapped;
            }
            let res = dst.intern(kind, &scratch[base..]);
            scratch.truncate(base);
            res
        }
    };
    memo.insert(w, mapped);
    mapped
}

/// Copies only compound values reachable from `state_words` and `layout.domains` into a fresh
/// compact `Store`, allowing the exploration `Store` (and any dead intermediate values from
/// symmetry renamings, `init` comprehensions, or filtered states) to be freed immediately.
fn compact_live_store(
    src: &Store,
    state_words: &mut [Word],
    layout: &mut Layout,
) -> Option<Arc<Store>> {
    if src.len() == 0 {
        return None;
    }
    let dst = Store::try_new_with_chunk(SESSION_LOG2, 1, SESSION_FIRST_CHUNK).ok()?;
    {
        let mut writer = dst.writer(0);
        let mut memo: FxHashMap<Word, Word> = FxHashMap::default();
        let mut scratch: Vec<Word> = Vec::new();
        for w in state_words.iter_mut() {
            *w = compact_word(src, &mut writer, *w, &mut memo, &mut scratch);
        }
        for domain in &mut layout.domains {
            for k in &mut domain.keys {
                *k = compact_word(src, &mut writer, *k, &mut memo, &mut scratch);
            }
        }
    }
    Some(Arc::new(dst))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load_spec(source: &str, model: &str) -> Program {
        spock_types::load("graph_unit.spock", source, Some(model))
            .unwrap_or_else(|d| panic!("{}", d.render("graph_unit.spock", source)))
    }

    fn assert_same_graph(a: &ExploredGraph, b: &ExploredGraph) {
        assert_eq!(a.state_count(), b.state_count());
        assert_eq!(a.word_width(), b.word_width());
        assert_eq!(a.field_names(), b.field_names());
        assert_eq!(a.edge_count(), b.edge_count());
        assert_eq!(a.initial_count, b.initial_count);
        assert_eq!(a.depth, b.depth);
        assert_eq!(a.complete_depth, b.complete_depth);
        assert_eq!(a.generated, b.generated);
        assert_eq!(a.deadlocks, b.deadlocks);
        assert_eq!(a.deadlock_states, b.deadlock_states);
        assert_eq!(a.truncated, b.truncated);
        assert_eq!(a.truncation_reason, b.truncation_reason);
        assert_eq!(a.stopped_reason, b.stopped_reason);
        assert_eq!(a.assumptions_failed, b.assumptions_failed);
        assert_eq!(a.invariant_violations, b.invariant_violations);
        assert_eq!(a.type_violations, b.type_violations);
        assert_eq!(a.step_property_violations, b.step_property_violations);
        for u in 0..a.state_count() {
            assert_eq!(a.successors(u), b.successors(u), "successors differ at state {u}");
            assert_eq!(a.depth_of(u), b.depth_of(u), "depth differs at state {u}");
            assert_eq!(a.parent_state(u), b.parent_state(u), "parent differs at state {u}");
            assert_eq!(a.decode_state(u), b.decode_state(u), "decoded state differs at state {u}");
            assert_eq!(a.state_words(u).len(), a.word_width());
        }
    }

    #[test]
    fn word_arena_index_forced_zero_hash_collision_never_merges() {
        let const_hash = |_: &[Word]| -> u64 { 0 };
        let width = 3;
        let mut arena: Vec<Word> = Vec::new();
        let mut index = WordArenaIndex::new();

        // Insert 300 distinct width-3 rows under constant hash 0, triggering multiple grows
        // (64 -> 128 -> 256 -> 512) while every entry lands in slot 0 first.
        for i in 0..300u32 {
            let row =
                [Word::int(i as i32), Word::int((i as i32) * 3 - 7), Word::bool((i & 1) == 1)];
            assert_eq!(index.get(&arena, width, &row, const_hash(&row)), None);
            arena.extend_from_slice(&row);
            index.insert(&arena, width, i, const_hash(&row), &const_hash);
        }

        assert_eq!(index.len, 300);
        for i in 0..300u32 {
            let row =
                [Word::int(i as i32), Word::int((i as i32) * 3 - 7), Word::bool((i & 1) == 1)];
            assert_eq!(index.get(&arena, width, &row, const_hash(&row)), Some(i));
        }

        // Uninserted rows that still hash to 0 must NOT match any stored row.
        let missing = [Word::int(999), Word::int(0), Word::FALSE];
        assert_eq!(index.get(&arena, width, &missing, const_hash(&missing)), None);

        // Width-0 empty slices must also deduplicate cleanly without dividing by zero.
        let mut empty_index = WordArenaIndex::new();
        let empty_arena: Vec<Word> = Vec::new();
        assert_eq!(empty_index.get(&empty_arena, 0, &[], 0), None);
        empty_index.insert(&empty_arena, 0, 0, 0, &const_hash);
        assert_eq!(empty_index.get(&empty_arena, 0, &[], 0), Some(0));
    }

    #[test]
    fn explore_graph_forced_zero_hash_matches_normal_for_unkeyed_symmetry_and_view() {
        let rich_unkeyed = r#"
type Proc;
struct Meta { label: String, ok: Bool }
struct State {
    x: 0..=5,
    scores: Map<Proc, Int>,
    seen: Set<Int>,
    log: Seq<Int>,
    meta: Meta,
}
impl State {
    action init() -> State {
        State {
            x: 0,
            scores: { p -> 0 for p: Proc },
            seen: {},
            log: [],
            meta: Meta { label: "init", ok: true },
        }
    }
    action next(self) -> State {
        any p: Proc {
            require self.x < 5;
            State {
                x: self.x + 1,
                scores: self.scores.update(p, self.x + 1),
                seen: self.seen | {self.x},
                log: self.log.push(self.x),
                meta: Meta { label: "step", ok: self.x % 2 == 0 },
            }
        }
    }
}
model m {
    type Proc = {a, b};
    init = State::init;
    next = State::next;
}
"#;
        let sym_and_view = r#"
type Proc;
type Pc = | Idle | Wait | Crit
struct State { pc: Map<Proc, Pc>, clk: 0..=3 }
impl State {
    action init() -> State {
        State { pc: { p -> Idle for p: Proc }, clk: 0 }
    }
    action step(self, p: Proc) -> State {
        any {
            {
                require self.pc[p] == Idle;
                State { pc: self.pc.update(p, Wait), clk: (self.clk + 1) % 4 }
            },
            {
                require self.pc[p] == Wait && all q: Proc { self.pc[q] != Crit };
                State { pc: self.pc.update(p, Crit), clk: (self.clk + 1) % 4 }
            },
            {
                require self.pc[p] == Crit;
                State { pc: self.pc.update(p, Idle), clk: (self.clk + 1) % 4 }
            },
        }
    }
    action next(self) -> State {
        any p: Proc { self.step(p) }
    }
    fn v(self) -> Map<Proc, Pc> { self.pc }
}
model exact { type Proc = {a, b, c}; init = State::init; next = State::next; }
model sym { ..exact; symmetry = [Proc]; }
model vw { ..exact; view = State::v; }
model sym_vw { ..exact; symmetry = [Proc]; view = State::v; }
"#;

        let cases = [
            (rich_unkeyed, "m"),
            (sym_and_view, "exact"),
            (sym_and_view, "sym"),
            (sym_and_view, "vw"),
            (sym_and_view, "sym_vw"),
        ];
        let opts = GraphOptions::default();
        for (src, model) in cases {
            let prog = load_spec(src, model);
            let normal = explore_graph(&prog, &opts).expect("normal explore_graph");
            let collided =
                explore_here_with_hash(&prog, &opts, |_| 0).expect("collided explore_graph");
            assert!(normal.state_count() > 0);
            assert_same_graph(&normal, &collided);
        }
    }

    #[test]
    fn compact_live_store_preserves_tuple_domains_and_rich_compound_values() {
        let source = r#"
type Proc;
struct Info { tag: String, n: Int }
struct State {
    grid: Map<(Proc, Bool), Int>,
    bag: Set<Info>,
    nums: Seq<Int>,
    big: Int,
}
impl State {
    action init() -> State {
        let tmp = { Info { tag: "discard", n: k } for k in 0..=20 };
        require tmp.len() == 21;
        State {
            grid: { (p, b) -> 0 for p: Proc, b: Bool },
            bag: { Info { tag: "keep", n: 1 } },
            nums: [10, 20],
            big: 1000000000000000000,
        }
    }
    action next(self) -> State {
        any p: Proc {
            require self.nums.len() < 3;
            State {
                grid: self.grid.update((p, true), 42),
                bag: self.bag | { Info { tag: "next", n: 2 } },
                nums: self.nums.push(30),
                big: self.big + 7,
            }
        }
    }
}
model m {
    type Proc = {p1, p2};
    init = State::init;
    next = State::next;
}
"#;
        let prog = load_spec(source, "m");
        let g = explore_graph(&prog, &GraphOptions::default()).expect("explore_graph");
        assert_eq!(g.state_count(), 3);
        assert_eq!(g.field_names(), &["grid", "bag", "nums", "big"]);

        let s0 = g.decode_state(0);
        assert_eq!(s0[3], Value::Int(1_000_000_000_000_000_000));
        let grid0 = g.decode_field(0, 0).expect("grid field").show(&prog);
        assert!(grid0.contains("(p1, false) -> 0") && grid0.contains("(p2, true) -> 0"), "{grid0}");
        let bag0 = g.decode_field(0, 1).expect("bag field").show(&prog);
        assert!(bag0.contains("keep"), "{bag0}");

        let s1 = g.decode_state(1);
        assert_eq!(s1[3], Value::Int(1_000_000_000_000_000_007));
        let grid1 = g.decode_field(1, 0).expect("grid field").show(&prog);
        assert!(grid1.contains("-> 42"), "{grid1}");
        assert_eq!(g.decode_field(1, 2).expect("nums").show(&prog), "[10, 20, 30]");
    }
}
