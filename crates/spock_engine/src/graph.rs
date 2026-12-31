//! Exact explicit transition-system exploration for `spock diff`.
//!
//! Unlike [`crate::check`], this runs with COI, POR, and automatic symmetry disabled, does not
//! stop early on invariant or deadlock violations, and returns the full explored state graph
//! (up to `max_states` / `max_depth`) along with per-property check outcomes.
//!
//! States are kept in a single flat row-major `Vec<Word>` arena backed by a hash-consed
//! [`Store`], and outgoing transitions are stored in Compressed Sparse Row (CSR) layout so
//! large graphs avoid eager `Vec<Value>` un-sharing and per-state heap allocations.

use std::{
    cell::UnsafeCell,
    collections::BTreeMap,
    fmt,
    num::NonZeroU32,
    panic::AssertUnwindSafe,
    sync::{
        Arc, Barrier, Condvar, Mutex, PoisonError,
        atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering},
    },
};

use rustc_hash::{FxHashMap, FxHashSet};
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
    store::{
        FIRST_LOG2, Kind, REHASH_RUN, SESSION_FIRST_CHUNK, SESSION_LOG2, Store, StoreWriter,
        in_parallel, put_rehashed, try_zeroed_chunks, zeroed_slots,
    },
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
    /// Number of worker threads for level-synchronous parallel BFS (`0` or `1` = single-threaded
    /// inline execution; `> 1` = deterministic parallel BFS matching `workers = 1` bit-for-bit).
    pub workers: usize,
}

impl Default for GraphOptions {
    fn default() -> Self {
        Self { max_states: 1_000_000, max_depth: None, backend: Backend::default(), workers: 1 }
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
    /// Builds a topology-only [`ExploredGraph`] (no encoded state payloads) from pre-sorted,
    /// deduplicated adjacency lists, for external reference graphs (e.g. TLC DOT exports).
    pub fn from_topology(
        initial_count: usize,
        state_depth: Vec<u32>,
        depth: u32,
        deadlock_states: Vec<u32>,
        succs: &[Vec<u32>],
    ) -> Self {
        let state_count = state_depth.len();
        assert_eq!(succs.len(), state_count, "succs length must match state_depth length");
        let total_edges: usize = succs.iter().map(Vec::len).sum();
        let mut succ_offsets = Vec::with_capacity(state_count + 1);
        let mut succ_targets = Vec::with_capacity(total_edges);
        succ_offsets.push(0);
        for row in succs {
            succ_targets.extend_from_slice(row);
            succ_offsets.push(succ_targets.len());
        }
        Self {
            state_words: Vec::new(),
            word_width: 0,
            succ_offsets,
            succ_targets,
            store: Arc::new(Store::new(4, 1)),
            decode: Arc::new(DecodeSchema {
                tys: Vec::new(),
                types: Vec::new(),
                state: TypeId(0),
                layout: Layout::default(),
                field_names: Vec::new(),
            }),
            initial_count,
            state_depth,
            parent: vec![None; state_count],
            depth,
            complete_depth: depth,
            generated: 0,
            deadlocks: deadlock_states.len() as u64,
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

    /// Ensures the hash table has room for `additional` more entries at <= 70% load in a single
    /// resize, avoiding repeated rehashing during batch level commits.
    fn reserve_for(
        &mut self,
        additional: usize,
        arena: &[Word],
        width: usize,
        rehash: &impl Fn(&[Word]) -> u64,
    ) {
        let needed = self.len.saturating_add(additional);
        if needed.saturating_mul(10) < self.slots.len().saturating_mul(7) {
            return;
        }
        let mut new_cap = self.slots.len();
        while needed.saturating_mul(10) >= new_cap.saturating_mul(7) {
            new_cap = new_cap.saturating_mul(2);
        }
        self.grow_to(new_cap, arena, width, rehash);
    }

    /// Inserts `idx` with precomputed `hash` when capacity was already ensured via [`Self::reserve_for`].
    #[inline]
    fn insert_pre_reserved(&mut self, idx: u32, hash: u64) {
        let mask = self.slots.len() - 1;
        let packed = Self::pack(Self::tag(hash), idx);
        let mut pos = (hash as usize) & mask;
        while self.slots[pos] != 0 {
            pos = (pos + 1) & mask;
        }
        self.slots[pos] = packed;
        self.len += 1;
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
            self.grow_to(self.slots.len() * 2, arena, width, rehash);
        }
        self.insert_pre_reserved(idx, hash);
    }

    fn grow_to(
        &mut self,
        new_cap: usize,
        arena: &[Word],
        width: usize,
        rehash: &impl Fn(&[Word]) -> u64,
    ) {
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

/// Three-guard inline threshold matching `search.rs`: small or low-fanout frontiers execute
/// directly on the coordinator without spawning workers or paying barrier synchronization.
const INLINE_FRONTIER_MAX: usize = 128;
const INLINE_GEN_MAX: u64 = 4_096;
const INLINE_LEVEL_US_MAX: u128 = 200;

/// Worker stack size matching `threads::BIG_STACK` for deeply recursive specifications.
const WORKER_STACK_BYTES: usize = 256 << 20;

const LEVEL_CHUNK_LEN: usize = 1024;
const MAX_LEVEL_CHUNKS: usize = 16_384;
const LEVEL_INDEX_BITS: u32 = 40;
const LEVEL_INDEX_MASK: u64 = (1u64 << LEVEL_INDEX_BITS) - 1;
const LEVEL_TAG_SHIFT: u32 = 48;
const LEVEL_ID_MASK: u64 = (1u64 << LEVEL_TAG_SHIFT) - 1;

const ACTION_NONE: u32 = 0x3FFF_FFFF;
const ACTION_MASK: u32 = 0x3FFF_FFFF;
const ACTION_OVERFLOW_BIT: u32 = 1u32 << 31;

#[inline]
fn pack_action(action: Option<ActionId>, had_overflow: bool) -> u32 {
    let base = action.map_or(ACTION_NONE, |a| a.0 & ACTION_MASK);
    if had_overflow { base | ACTION_OVERFLOW_BIT } else { base }
}

#[inline]
fn unpack_action(packed: u32) -> Option<ActionId> {
    let base = packed & ACTION_MASK;
    if base == ACTION_NONE { None } else { Some(ActionId(base)) }
}

#[inline]
fn action_had_overflow(packed: u32) -> bool {
    (packed & ACTION_OVERFLOW_BIT) != 0
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct LevelId(u64);

impl LevelId {
    #[inline]
    fn new(worker: usize, index: usize) -> Self {
        Self(((worker as u64) << LEVEL_INDEX_BITS) | (index as u64))
    }

    #[inline]
    fn worker(self) -> usize {
        (self.0 >> LEVEL_INDEX_BITS) as usize
    }

    #[inline]
    fn index(self) -> usize {
        (self.0 & LEVEL_INDEX_MASK) as usize
    }
}

/// Encoded transition target emitted during a parallel BFS level:
/// high bit `0` = already-assigned global state ID from a prior BFS level;
/// high bit `1` = [`LevelId`] newly discovered in the current BFS level.
#[derive(Clone, Copy, Debug)]
struct EdgeTarget(u64);

impl EdgeTarget {
    const LEVEL_FLAG: u64 = 1u64 << 63;

    #[inline]
    fn prior(global_idx: u32) -> Self {
        Self(u64::from(global_idx))
    }

    #[inline]
    fn level(id: LevelId) -> Self {
        Self(Self::LEVEL_FLAG | id.0)
    }

    #[inline]
    fn as_level(self) -> Option<LevelId> {
        if (self.0 & Self::LEVEL_FLAG) != 0 {
            Some(LevelId(self.0 & !Self::LEVEL_FLAG))
        } else {
            None
        }
    }

    #[inline]
    fn as_prior(self) -> u32 {
        debug_assert!((self.0 & Self::LEVEL_FLAG) == 0);
        self.0 as u32
    }
}

struct LevelChunk {
    words: *mut Word,
    words_len: usize,
    keys: *mut Word,
    keys_len: usize,
    hashes: *mut u64,
    actions: *mut u32,
    marks: Box<[AtomicU64]>,
}

// SAFETY: Disjoint entry offsets in `words`, `keys`, `hashes`, and `actions` are written
// exclusively by the owning worker prior to Release CAS publication and read-only afterward;
// `marks` is exclusively accessed through atomic operations.
unsafe impl Send for LevelChunk {}
unsafe impl Sync for LevelChunk {}

impl LevelChunk {
    fn new(word_width: usize, keyed: bool, key_width: usize) -> Self {
        let words_len = LEVEL_CHUNK_LEN * word_width;
        let words = if words_len > 0 {
            Box::into_raw(vec![Word::FALSE; words_len].into_boxed_slice()) as *mut Word
        } else {
            std::ptr::null_mut()
        };
        let keys_len = if keyed { LEVEL_CHUNK_LEN * key_width } else { 0 };
        let keys = if keys_len > 0 {
            Box::into_raw(vec![Word::FALSE; keys_len].into_boxed_slice()) as *mut Word
        } else {
            std::ptr::null_mut()
        };
        let hashes = Box::into_raw(vec![0u64; LEVEL_CHUNK_LEN].into_boxed_slice()) as *mut u64;
        let actions = Box::into_raw(vec![0u32; LEVEL_CHUNK_LEN].into_boxed_slice()) as *mut u32;
        let marks: Box<[AtomicU64]> = (0..LEVEL_CHUNK_LEN).map(|_| AtomicU64::new(0)).collect();
        Self { words, words_len, keys, keys_len, hashes, actions, marks }
    }
}

impl Drop for LevelChunk {
    fn drop(&mut self) {
        if !self.words.is_null() {
            // SAFETY: `self.words` came from `Box::into_raw` with length `self.words_len`.
            unsafe {
                drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(self.words, self.words_len)))
            };
        }
        if !self.keys.is_null() {
            // SAFETY: `self.keys` came from `Box::into_raw` with length `self.keys_len`.
            unsafe {
                drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(self.keys, self.keys_len)))
            };
        }
        // SAFETY: `self.hashes` and `self.actions` came from `Box::into_raw` with length
        // `LEVEL_CHUNK_LEN`.
        unsafe {
            drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(self.hashes, LEVEL_CHUNK_LEN)));
            drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(self.actions, LEVEL_CHUNK_LEN)));
        }
    }
}

#[repr(align(128))]
struct LevelArena {
    chunks: Box<[AtomicPtr<LevelChunk>]>,
    published: AtomicUsize,
    made: AtomicUsize,
}

/// Compact concurrent open-addressing hash table for deduplicating newly discovered states
/// within a single parallel BFS level (dropped at level end so peak RSS stays bounded).
struct LevelTable {
    word_width: usize,
    keyed: bool,
    key_width: usize,
    slots: UnsafeCell<Box<[AtomicU64]>>,
    mask: UnsafeCell<usize>,
    arenas: Box<[LevelArena]>,
}

// SAFETY: Concurrent workers access `slots` atomically and write only to their own arena's
// unpublished offsets; `grow` runs exclusively while all workers are parked at `GrowGate`.
unsafe impl Send for LevelTable {}
unsafe impl Sync for LevelTable {}

enum LevelInsert {
    New(LevelId),
    Seen(LevelId),
    NeedGrow(usize),
    Full,
}

struct LevelWriter<'t> {
    table: &'t LevelTable,
    worker: usize,
    len: usize,
    cur_chunk_idx: usize,
    cur_chunk: *const LevelChunk,
}

impl LevelTable {
    fn new(word_width: usize, keyed: bool, key_width: usize, log2: u32, workers: usize) -> Self {
        let arenas = (0..workers)
            .map(|_| LevelArena {
                chunks: try_zeroed_chunks(MAX_LEVEL_CHUNKS).unwrap_or_else(|no| panic!("{no}")),
                published: AtomicUsize::new(0),
                made: AtomicUsize::new(0),
            })
            .collect();
        Self {
            word_width,
            keyed,
            key_width,
            slots: UnsafeCell::new(zeroed_slots(log2)),
            mask: UnsafeCell::new((1usize << log2) - 1),
            arenas,
        }
    }

    fn writer(&self, worker: usize) -> LevelWriter<'_> {
        LevelWriter {
            table: self,
            worker,
            len: 0,
            cur_chunk_idx: usize::MAX,
            cur_chunk: std::ptr::null(),
        }
    }

    #[inline]
    fn table(&self) -> (&[AtomicU64], usize) {
        // SAFETY: `slots` and `mask` are only replaced in `grow` when all workers are parked.
        unsafe { (&*self.slots.get(), *self.mask.get()) }
    }

    #[inline]
    fn capacity(&self) -> usize {
        self.table().1 + 1
    }

    #[inline]
    fn len(&self) -> usize {
        self.arenas.iter().map(|a| a.published.load(Ordering::Relaxed)).sum()
    }

    #[inline]
    fn arena_len(&self, worker: usize) -> usize {
        self.arenas[worker].published.load(Ordering::Acquire)
    }

    #[inline]
    fn chunk_and_offset(&self, id: LevelId) -> (&LevelChunk, usize) {
        let idx = id.index();
        let chunk_idx = idx / LEVEL_CHUNK_LEN;
        let offset = idx % LEVEL_CHUNK_LEN;
        // SAFETY: `id` was loaded with Acquire from a published slot (or comes from this worker),
        // which happens-after the Release store of `chunks[chunk_idx]`.
        let ptr = self.arenas[id.worker()].chunks[chunk_idx].load(Ordering::Relaxed);
        debug_assert!(!ptr.is_null());
        // SAFETY: allocated chunk stays live for the lifetime of `self`.
        (unsafe { &*ptr }, offset)
    }

    #[inline]
    fn state_slice(&self, id: LevelId) -> &[Word] {
        if self.word_width == 0 {
            return &[];
        }
        let (chunk, offset) = self.chunk_and_offset(id);
        // SAFETY: `id` is published, so `words[offset * word_width..]` is immutable.
        unsafe {
            std::slice::from_raw_parts(chunk.words.add(offset * self.word_width), self.word_width)
        }
    }

    #[inline]
    fn key_slice(&self, id: LevelId) -> &[Word] {
        if self.key_width == 0 {
            return &[];
        }
        if !self.keyed {
            return self.state_slice(id);
        }
        let (chunk, offset) = self.chunk_and_offset(id);
        // SAFETY: `id` is published, so `keys[offset * key_width..]` is immutable.
        unsafe {
            std::slice::from_raw_parts(chunk.keys.add(offset * self.key_width), self.key_width)
        }
    }

    #[inline]
    fn entry_hash(&self, id: LevelId) -> u64 {
        let (chunk, offset) = self.chunk_and_offset(id);
        // SAFETY: `id` is published, so `hashes[offset]` is immutable.
        unsafe { *chunk.hashes.add(offset) }
    }

    #[inline]
    fn entry_packed_action(&self, id: LevelId) -> u32 {
        let (chunk, offset) = self.chunk_and_offset(id);
        // SAFETY: `id` is published, so `actions[offset]` is immutable.
        unsafe { *chunk.actions.add(offset) }
    }

    #[inline]
    fn entry_action(&self, id: LevelId) -> Option<ActionId> {
        unpack_action(self.entry_packed_action(id))
    }

    #[inline]
    fn had_overflow(&self, id: LevelId) -> bool {
        action_had_overflow(self.entry_packed_action(id))
    }

    #[inline]
    fn mark(&self, id: LevelId) -> u64 {
        let (chunk, offset) = self.chunk_and_offset(id);
        chunk.marks[offset].load(Ordering::Acquire)
    }

    #[inline]
    fn lower_mark(&self, id: LevelId, pos: u64) -> bool {
        let (chunk, offset) = self.chunk_and_offset(id);
        chunk.marks[offset].fetch_min(pos, Ordering::AcqRel) > pos
    }

    /// Grows the open-addressing table to at least `min_cap` slots while all workers are parked.
    ///
    /// # Safety
    /// No other thread may access `self` while this runs.
    unsafe fn grow_to(&self, min_cap: usize, threads: usize) {
        let cur_cap = self.capacity();
        if cur_cap >= min_cap {
            return;
        }
        let target_cap = min_cap.next_power_of_two();
        let log2 = target_cap.trailing_zeros();
        let new_slots = zeroed_slots(log2);
        let new_mask = (1usize << log2) - 1;
        let runs: Vec<(usize, usize, usize)> = self
            .arenas
            .iter()
            .enumerate()
            .flat_map(|(w, arena)| {
                let n = arena.published.load(Ordering::Acquire);
                (0..n).step_by(REHASH_RUN).map(move |at| (w, at, (at + REHASH_RUN).min(n)))
            })
            .collect();
        in_parallel(threads, runs.len(), |run| {
            let (w, from, to) = runs[run];
            for idx in from..to {
                let id = LevelId::new(w, idx);
                let h = self.entry_hash(id);
                let tag = (h >> LEVEL_TAG_SHIFT) | 1;
                put_rehashed(&new_slots, new_mask, h, (tag << LEVEL_TAG_SHIFT) | id.0);
            }
        });
        // SAFETY: caller guarantees exclusive access to `self`.
        unsafe {
            *self.slots.get() = new_slots;
            *self.mask.get() = new_mask;
        }
    }
}

impl Drop for LevelTable {
    fn drop(&mut self) {
        for arena in &mut self.arenas {
            let made = *arena.made.get_mut();
            for cell in &mut arena.chunks[..made] {
                let ptr = *cell.get_mut();
                if !ptr.is_null() {
                    // SAFETY: allocated via `Box::into_raw(Box::new(LevelChunk::new(...)))`.
                    unsafe { drop(Box::from_raw(ptr)) };
                }
            }
        }
    }
}

impl LevelWriter<'_> {
    #[inline]
    fn stage(
        &mut self,
        state: &[Word],
        key: &[Word],
        hash: u64,
        pos: u64,
        packed_action: u32,
    ) -> bool {
        let table = self.table;
        let chunk_idx = self.len / LEVEL_CHUNK_LEN;
        let offset = self.len % LEVEL_CHUNK_LEN;
        let chunk_ptr = if !self.cur_chunk.is_null() && self.cur_chunk_idx == chunk_idx {
            self.cur_chunk
        } else {
            if chunk_idx >= MAX_LEVEL_CHUNKS {
                return false;
            }
            let arena = &table.arenas[self.worker];
            let cell = &arena.chunks[chunk_idx];
            let mut ptr = cell.load(Ordering::Acquire);
            if ptr.is_null() {
                ptr = Box::into_raw(Box::new(LevelChunk::new(
                    table.word_width,
                    table.keyed,
                    table.key_width,
                )));
                cell.store(ptr, Ordering::Release);
                arena.made.store(chunk_idx + 1, Ordering::Release);
            }
            self.cur_chunk_idx = chunk_idx;
            self.cur_chunk = ptr;
            ptr
        };
        // SAFETY: `offset` is unpublished and written exclusively by this worker.
        unsafe {
            let chunk = &*chunk_ptr;
            if table.word_width > 0 {
                std::ptr::copy_nonoverlapping(
                    state.as_ptr(),
                    chunk.words.add(offset * table.word_width),
                    table.word_width,
                );
            }
            if table.keyed && table.key_width > 0 {
                std::ptr::copy_nonoverlapping(
                    key.as_ptr(),
                    chunk.keys.add(offset * table.key_width),
                    table.key_width,
                );
            }
            chunk.hashes.add(offset).write(hash);
            chunk.actions.add(offset).write(packed_action);
            chunk.marks[offset].store(pos, Ordering::Relaxed);
        }
        true
    }

    #[inline]
    fn try_insert(
        &mut self,
        state: &[Word],
        key: &[Word],
        hash: u64,
        pos: u64,
        packed_action: u32,
    ) -> LevelInsert {
        let table = self.table;
        let (slots, mask) = table.table();
        let cap = mask + 1;
        if (self.len & 63) == 63 && table.len() * 2 >= cap {
            return LevelInsert::NeedGrow(cap * 2);
        }
        let tag = (hash >> LEVEL_TAG_SHIFT) | 1;
        let mut i = (hash as usize) & mask;
        let mut copied = false;
        let mut probes = 0usize;
        loop {
            let mut slot = slots[i].load(Ordering::Acquire);
            if slot == 0 {
                if !copied {
                    if !self.stage(state, key, hash, pos, packed_action) {
                        return LevelInsert::Full;
                    }
                    copied = true;
                }
                let id = LevelId::new(self.worker, self.len);
                match slots[i].compare_exchange(
                    0,
                    (tag << LEVEL_TAG_SHIFT) | id.0,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => {
                        self.len += 1;
                        table.arenas[self.worker].published.store(self.len, Ordering::Release);
                        return LevelInsert::New(id);
                    }
                    Err(winner) => slot = winner,
                }
            }
            if (slot >> LEVEL_TAG_SHIFT) == tag {
                let id = LevelId(slot & LEVEL_ID_MASK);
                if table.key_slice(id) == key {
                    return LevelInsert::Seen(id);
                }
            }
            i = (i + 1) & mask;
            probes += 1;
            if probes >= (mask >> 1).max(1) || (probes >= 128 && table.len() * 2 >= cap) {
                return LevelInsert::NeedGrow(cap * 2);
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParentStop {
    None,
    /// Stopped on an unconditional runtime error (`next`, constraints, view, step prop, terminal),
    /// an invariant evaluation error, or a sound `max_states` worker cutoff.
    Incomplete,
}

struct ParentRecord {
    u: u32,
    raw_succs: u64,
    edge_start: usize,
    edge_len: usize,
    step_fail_start: usize,
    step_fail_len: usize,
    deadlock: bool,
    hit_depth_cap: bool,
    stop: ParentStop,
}

struct KeptEntry {
    id: LevelId,
    pos: u64,
    action: Option<ActionId>,
    /// Populated only when `keyed` (explicit `symmetry` or `view`).
    words: Vec<Word>,
    /// Populated only when `recheck_type` is true.
    type_fail: Option<String>,
    recheck_type: bool,
}

#[derive(Default)]
struct WorkerLevelOut {
    parents: Vec<ParentRecord>,
    edges: Vec<EdgeTarget>,
    step_prop_fails: Vec<(String, EdgeTarget)>,
    type_fails: Vec<(u32, String)>,
    inv_fails: Vec<(u32, u32)>,
    kept: Vec<KeptEntry>,
    unchecked_budget_ids: Vec<LevelId>,
}

impl WorkerLevelOut {
    fn clear(&mut self) {
        self.parents.clear();
        self.edges.clear();
        self.step_prop_fails.clear();
        self.type_fails.clear();
        self.inv_fails.clear();
        self.kept.clear();
        self.unchecked_budget_ids.clear();
    }
}

/// One-shot startup gate so already-spawned workers exit cleanly without touching
/// `PoolShared::start` when spawning a later worker fails.
struct StartupGate {
    ready: Mutex<Option<bool>>,
    cv: Condvar,
}

impl StartupGate {
    fn new() -> Self {
        Self { ready: Mutex::new(None), cv: Condvar::new() }
    }

    fn set_ready(&self, ok: bool) {
        let mut ready = self.ready.lock().unwrap_or_else(PoisonError::into_inner);
        *ready = Some(ok);
        self.cv.notify_all();
    }

    fn wait_ready(&self) -> bool {
        let mut ready = self.ready.lock().unwrap_or_else(PoisonError::into_inner);
        loop {
            match *ready {
                Some(ok) => return ok,
                None => ready = self.cv.wait(ready).unwrap_or_else(PoisonError::into_inner),
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct GateState {
    active: usize,
    parked: usize,
    generation: u64,
    aborted: bool,
}

struct GrowGate {
    requested: AtomicBool,
    target_cap: AtomicUsize,
    state: Mutex<GateState>,
    cv: Condvar,
}

impl GrowGate {
    fn new() -> Self {
        Self {
            requested: AtomicBool::new(false),
            target_cap: AtomicUsize::new(0),
            state: Mutex::new(GateState { active: 0, parked: 0, generation: 0, aborted: false }),
            cv: Condvar::new(),
        }
    }

    fn reset(&self, active_workers: usize) {
        self.requested.store(false, Ordering::Release);
        self.target_cap.store(0, Ordering::Release);
        *self.state.lock().unwrap_or_else(PoisonError::into_inner) =
            GateState { active: active_workers, parked: 0, generation: 0, aborted: false };
    }

    fn request(&self, min_cap: usize) {
        self.target_cap.fetch_max(min_cap, Ordering::Release);
        self.requested.store(true, Ordering::Release);
    }

    fn abort(&self) {
        self.requested.store(false, Ordering::Release);
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        state.aborted = true;
        state.parked = 0;
        state.generation = state.generation.wrapping_add(1);
        self.cv.notify_all();
    }

    fn run_grow(
        &self,
        state: &mut GateState,
        level_table: &LevelTable,
        threads: usize,
    ) -> std::thread::Result<()> {
        let target = self.target_cap.load(Ordering::Acquire);
        // SAFETY: every other active worker in the level is parked here and the rest left.
        let res = std::panic::catch_unwind(AssertUnwindSafe(|| unsafe {
            level_table.grow_to(target, threads);
        }));
        self.requested.store(false, Ordering::Release);
        state.parked = 0;
        state.generation = state.generation.wrapping_add(1);
        if res.is_err() {
            state.aborted = true;
        }
        self.cv.notify_all();
        res
    }

    /// Parks until a pending table grow completes. Returns `false` if the gate was aborted.
    fn park(&self, level_table: &LevelTable, threads: usize) -> bool {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if state.aborted {
            return false;
        }
        if !self.requested.load(Ordering::Acquire) {
            return true;
        }
        state.parked += 1;
        if state.parked == state.active {
            let res = self.run_grow(&mut state, level_table, threads);
            drop(state);
            if let Err(payload) = res {
                std::panic::resume_unwind(payload);
            }
            return true;
        }
        let generation = state.generation;
        while state.generation == generation && !state.aborted {
            state = self.cv.wait(state).unwrap_or_else(PoisonError::into_inner);
        }
        !state.aborted
    }

    fn leave(&self, level_table: &LevelTable, threads: usize) {
        let mut state = self.state.lock().unwrap_or_else(PoisonError::into_inner);
        if state.aborted {
            return;
        }
        state.active = state.active.saturating_sub(1);
        if self.requested.load(Ordering::Acquire)
            && state.active > 0
            && state.parked == state.active
        {
            let res = self.run_grow(&mut state, level_table, threads);
            drop(state);
            if let Err(payload) = res {
                std::panic::resume_unwind(payload);
            }
        }
    }
}

struct LeaveGuard<'a> {
    grow: &'a GrowGate,
    level_table: &'a LevelTable,
    threads: usize,
}

impl Drop for LeaveGuard<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            self.grow.abort();
        } else {
            self.grow.leave(self.level_table, self.threads);
        }
    }
}

/// Owned exploration state moved by value into the scoped worker pool for each parallel BFS
/// level and recovered via `Arc::try_unwrap` after `end.wait()`.
struct ParallelLevelTask {
    st: ExploreState,
    prior_inv_violated: Vec<bool>,
    level_start: usize,
    frontier_len: usize,
    depth_cap: Option<u32>,
    remaining: usize,
    claim: AtomicUsize,
    /// Inclusive upper bound on reachable frontier offset `p` (`usize::MAX` = uncapped).
    cut: AtomicUsize,
    /// Maximum frontier offset `p` of any state newly inserted into `level_table`.
    max_new_parent: AtomicUsize,
    /// Total distinct new states inserted into `level_table` across all workers.
    new_count: AtomicUsize,
    level_table: LevelTable,
}

struct PoolShared<'a, H: Fn(&[Word]) -> u64 + Sync> {
    workers: usize,
    compiled: &'a Compiled,
    store: &'a Store,
    hash_fn: &'a H,
    startup: StartupGate,
    start: Barrier,
    end: Barrier,
    done: AtomicBool,
    panicked: AtomicBool,
    grow: GrowGate,
    task: Mutex<Option<Arc<ParallelLevelTask>>>,
    outs: Vec<Mutex<WorkerLevelOut>>,
}

impl<'a, H: Fn(&[Word]) -> u64 + Sync> PoolShared<'a, H> {
    fn new(workers: usize, compiled: &'a Compiled, store: &'a Store, hash_fn: &'a H) -> Self {
        let outs = (0..workers).map(|_| Mutex::new(WorkerLevelOut::default())).collect();
        Self {
            workers,
            compiled,
            store,
            hash_fn,
            startup: StartupGate::new(),
            start: Barrier::new(workers + 1),
            end: Barrier::new(workers + 1),
            done: AtomicBool::new(false),
            panicked: AtomicBool::new(false),
            grow: GrowGate::new(),
            task: Mutex::new(None),
            outs,
        }
    }
}

struct PoolShutdown<'a, H: Fn(&[Word]) -> u64 + Sync>(&'a PoolShared<'a, H>);

impl<H: Fn(&[Word]) -> u64 + Sync> Drop for PoolShutdown<'_, H> {
    fn drop(&mut self) {
        self.0.done.store(true, Ordering::Release);
        self.0.start.wait();
    }
}

fn parallel_worker_loop<H: Fn(&[Word]) -> u64 + Sync>(
    shared: &PoolShared<'_, H>,
    worker_idx: usize,
) {
    if !shared.startup.wait_ready() {
        return;
    }
    let mut heap = Heap::new(shared.store.writer(worker_idx + 1));
    let mut walk = Vm::new(&shared.compiled.code, shared.compiled.vars);
    let mut checks = Vm::new(&shared.compiled.code, shared.compiled.vars);
    let mut renamer = Renamer::default();
    let mut view_slot = [Word::FALSE; 1];

    loop {
        shared.start.wait();
        if shared.done.load(Ordering::Acquire) {
            return;
        }
        let task = {
            let guard = shared.task.lock().unwrap_or_else(PoisonError::into_inner);
            guard.clone()
        };
        if let Some(task) = task {
            let res = std::panic::catch_unwind(AssertUnwindSafe(|| {
                let _leave = LeaveGuard {
                    grow: &shared.grow,
                    level_table: &task.level_table,
                    threads: shared.workers,
                };
                let mut out =
                    shared.outs[worker_idx].lock().unwrap_or_else(PoisonError::into_inner);
                out.clear();
                expand_level_worker(
                    shared,
                    &task,
                    worker_idx,
                    &mut heap,
                    &mut walk,
                    &mut checks,
                    &mut renamer,
                    &mut view_slot,
                    &mut out,
                );
            }));
            if res.is_err() {
                shared.panicked.store(true, Ordering::Release);
                task.cut.store(0, Ordering::Release);
                shared.grow.abort();
            }
        }
        shared.end.wait();
    }
}

#[allow(clippy::too_many_arguments)]
fn expand_level_worker<'s, H: Fn(&[Word]) -> u64 + Sync>(
    shared: &PoolShared<'_, H>,
    task: &ParallelLevelTask,
    worker_idx: usize,
    heap: &mut Heap<'s>,
    walk: &mut Vm<'_, 's>,
    checks: &mut Vm<'_, 's>,
    renamer: &mut Renamer,
    view_slot: &mut [Word; 1],
    out: &mut WorkerLevelOut,
) {
    let compiled = shared.compiled;
    let hash_fn = shared.hash_fn;
    let seen = &task.st.seen;
    let prior_inv_violated = &task.prior_inv_violated;
    let mut writer = task.level_table.writer(worker_idx);
    let mut local_distinct: usize = 0;

    let eff = task.frontier_len.min(task.remaining.max(1));
    let claim = (eff / (shared.workers * 8)).clamp(1, 32);

    loop {
        if shared.grow.requested.load(Ordering::Relaxed)
            && !shared.grow.park(&task.level_table, shared.workers)
        {
            return;
        }
        let start = task.claim.fetch_add(claim, Ordering::Relaxed);
        if start >= task.frontier_len || start > task.cut.load(Ordering::Acquire) {
            return;
        }
        let end = (start + claim).min(task.frontier_len);

        for p in start..end {
            if p > task.cut.load(Ordering::Acquire) {
                return;
            }
            if shared.grow.requested.load(Ordering::Relaxed)
                && !shared.grow.park(&task.level_table, shared.workers)
            {
                return;
            }

            let u_usize = task.level_start + p;
            let u = u_usize as u32;
            let cur = seen.state_slice(u_usize);

            let edge_start = out.edges.len();
            let step_fail_start = out.step_prop_fails.len();
            let mut raw_succs: u64 = 0;
            let mut hit_depth_cap = false;
            let mut stop = ParentStop::None;
            let mut unconditional_err = false;

            let step_res = walk.run(heap, &compiled.next, cur, &mut |heap, succ, emit| {
                if shared.grow.requested.load(Ordering::Relaxed)
                    && !shared.grow.park(&task.level_table, shared.workers)
                {
                    stop = ParentStop::Incomplete;
                    return Ok(false);
                }
                let succ_idx = raw_succs;
                raw_succs += 1;

                if !in_model(compiled, checks, heap, Some(cur), succ, emit.overflow)? {
                    return Ok(true);
                }

                let key = state_key_slice(compiled, checks, heap, renamer, succ, view_slot)?;
                let h = hash_fn(key);

                let target = if let Some(existing) = seen.get(key, h) {
                    EdgeTarget::prior(existing)
                } else if task.depth_cap.is_some() {
                    hit_depth_cap = true;
                    return Ok(true);
                } else {
                    let Ok(succ_idx_u32) = u32::try_from(succ_idx) else {
                        stop = ParentStop::Incomplete;
                        return Ok(false);
                    };
                    let pos = (u64::from(u) << 32) | u64::from(succ_idx_u32);
                    let action =
                        compiled.code.sites.get(emit.site as usize).map(|s| ActionId(s.action));
                    let packed_action = pack_action(action, emit.overflow.is_some());

                    let inserted = loop {
                        match writer.try_insert(succ, key, h, pos, packed_action) {
                            LevelInsert::New(id) => break Some(Ok(id)),
                            LevelInsert::Seen(id) => break Some(Err(id)),
                            LevelInsert::NeedGrow(min_cap) => {
                                shared.grow.request(min_cap);
                                if !shared.grow.park(&task.level_table, shared.workers) {
                                    break None;
                                }
                            }
                            LevelInsert::Full => break None,
                        }
                    };
                    let Some(inserted) = inserted else {
                        stop = ParentStop::Incomplete;
                        return Ok(false);
                    };

                    match inserted {
                        Ok(id) => {
                            // Record `p` in `max_new_parent` BEFORE incrementing `new_count` so
                            // any thread observing `new_count > remaining` sees a sound upper
                            // bound covering all `remaining + 1` distinct keys.
                            task.max_new_parent.fetch_max(p, Ordering::Release);
                            let prev = task.new_count.fetch_add(1, Ordering::AcqRel);
                            local_distinct += 1;

                            if local_distinct > task.remaining {
                                task.cut.fetch_min(p, Ordering::Release);
                                out.unchecked_budget_ids.push(id);
                                stop = ParentStop::Incomplete;
                                return Ok(false);
                            }
                            if prev >= task.remaining {
                                let bound = task.max_new_parent.load(Ordering::Acquire);
                                task.cut.fetch_min(bound, Ordering::Release);
                                if p >= bound {
                                    out.unchecked_budget_ids.push(id);
                                    stop = ParentStop::Incomplete;
                                    return Ok(false);
                                }
                            }

                            let type_fail = match emit.overflow {
                                Some(ov) => compiled.types.overflowing(heap.store, succ, ov),
                                None => compiled.types.failing(heap.store, succ, None),
                            };
                            if let Some(name) = type_fail {
                                out.type_fails.push((id.index() as u32, name.to_owned()));
                            }
                            for (inv_idx, inv) in compiled.invariants.iter().enumerate() {
                                if prior_inv_violated[inv_idx] {
                                    continue;
                                }
                                match checks.holds(heap, &inv.entry, succ, None) {
                                    Ok(true) => {}
                                    Ok(false) => {
                                        out.inv_fails.push((id.index() as u32, inv_idx as u32));
                                    }
                                    Err(_) => {
                                        // Do NOT lower `task.cut`: an earlier parent in this level
                                        // may already have seen this key or falsified `inv`, making
                                        // this invariant evaluation unreachable in sequential BFS.
                                        // Record `id` as unchecked in case an earlier parent also
                                        // emits this key and adopts it via `lower_mark`.
                                        out.unchecked_budget_ids.push(id);
                                        stop = ParentStop::Incomplete;
                                        return Ok(false);
                                    }
                                }
                            }
                            EdgeTarget::level(id)
                        }
                        Err(id) => {
                            if task.level_table.lower_mark(id, pos) {
                                let recheck_type = seen.keyed
                                    || emit.overflow.is_some()
                                    || task.level_table.had_overflow(id);
                                let type_fail = if recheck_type {
                                    match emit.overflow {
                                        Some(ov) => compiled
                                            .types
                                            .overflowing(heap.store, succ, ov)
                                            .map(str::to_owned),
                                        None => compiled
                                            .types
                                            .failing(heap.store, succ, None)
                                            .map(str::to_owned),
                                    }
                                } else {
                                    None
                                };
                                out.kept.push(KeptEntry {
                                    id,
                                    pos,
                                    action,
                                    words: if seen.keyed { succ.to_vec() } else { Vec::new() },
                                    type_fail,
                                    recheck_type,
                                });
                            }
                            EdgeTarget::level(id)
                        }
                    }
                };

                out.edges.push(target);

                if let Some(props) = &compiled.step_properties
                    && succ != cur
                {
                    match failing_step(checks, heap, props, cur, succ) {
                        Ok(Some(name)) => out.step_prop_fails.push((name, target)),
                        Ok(None) => {}
                        Err(_) => {
                            stop = ParentStop::Incomplete;
                            unconditional_err = true;
                            return Ok(false);
                        }
                    }
                }

                Ok(true)
            });

            if step_res.is_err() {
                stop = ParentStop::Incomplete;
                unconditional_err = true;
            }

            let mut deadlock = false;
            if stop == ParentStop::None && raw_succs == 0 {
                match &compiled.terminal {
                    Some(term) => match checks.holds(heap, &term.entry, cur, None) {
                        Ok(true) => {}
                        Ok(false) => deadlock = true,
                        Err(_) => {
                            stop = ParentStop::Incomplete;
                            unconditional_err = true;
                        }
                    },
                    None => deadlock = true,
                }
            }

            if unconditional_err {
                task.cut.fetch_min(p, Ordering::Release);
            }

            out.parents.push(ParentRecord {
                u,
                raw_succs,
                edge_start,
                edge_len: out.edges.len() - edge_start,
                step_fail_start,
                step_fail_len: out.step_prop_fails.len() - step_fail_start,
                deadlock,
                hit_depth_cap,
                stop,
            });

            if unconditional_err || p > task.cut.load(Ordering::Acquire) {
                return;
            }
        }
    }
}

/// Checks state constraints on `succ` and, when `cur` is provided, step constraints on
/// `(cur, succ)`, forwarding overflow overrides when present.
#[inline]
fn in_model<'s>(
    compiled: &Compiled,
    checks: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
    cur: Option<&[Word]>,
    succ: &[Word],
    overflow: Option<&[Option<Word>]>,
) -> Result<bool, Error> {
    if compiled.constraints.is_empty() && (cur.is_none() || compiled.step_constraints.is_empty()) {
        return Ok(true);
    }
    let state_ok = match overflow {
        Some(ov) => checks
            .with_overflow(crate::code::Src::Cur, ov, |vm| {
                failing(vm, heap, &compiled.constraints, succ, None, Fields::ALL)
            })?
            .is_none(),
        None => failing(checks, heap, &compiled.constraints, succ, None, Fields::ALL)?.is_none(),
    };
    if !state_ok {
        return Ok(false);
    }
    let Some(cur) = cur else {
        return Ok(true);
    };
    let step_ok = match overflow {
        Some(ov) => checks
            .with_overflow(crate::code::Src::Next, ov, |vm| {
                failing(vm, heap, &compiled.step_constraints, cur, Some(succ), Fields::ALL)
            })?
            .is_none(),
        None => failing(checks, heap, &compiled.step_constraints, cur, Some(succ), Fields::ALL)?
            .is_none(),
    };
    Ok(step_ok)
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

/// Lockstep flat state/key word arenas paired with their collision-checked hash index.
struct SeenKeys {
    word_width: usize,
    keyed: bool,
    key_width: usize,
    index: WordArenaIndex,
    state_words: Vec<Word>,
    key_words: Vec<Word>,
}

impl SeenKeys {
    fn new(word_width: usize, keyed: bool, key_width: usize) -> Self {
        Self {
            word_width,
            keyed,
            key_width,
            index: WordArenaIndex::new(),
            state_words: Vec::new(),
            key_words: Vec::new(),
        }
    }

    #[inline]
    fn key_arena(&self) -> &[Word] {
        if self.keyed { &self.key_words } else { &self.state_words }
    }

    #[inline]
    fn state_slice(&self, idx: usize) -> &[Word] {
        let start = idx * self.word_width;
        &self.state_words[start..start + self.word_width]
    }

    #[inline]
    fn get(&self, key: &[Word], hash: u64) -> Option<u32> {
        self.index.get(self.key_arena(), self.key_width, key, hash)
    }

    #[inline]
    fn insert(
        &mut self,
        state: &[Word],
        key: &[Word],
        idx: u32,
        hash: u64,
        rehash: &impl Fn(&[Word]) -> u64,
    ) {
        self.state_words.extend_from_slice(state);
        if self.keyed {
            self.key_words.extend_from_slice(key);
        }
        let arena: &[Word] = if self.keyed { &self.key_words } else { &self.state_words };
        self.index.insert(arena, self.key_width, idx, hash, rehash);
    }

    fn reserve_for(&mut self, additional: usize, rehash: &impl Fn(&[Word]) -> u64) {
        let arena: &[Word] = if self.keyed { &self.key_words } else { &self.state_words };
        self.index.reserve_for(additional, arena, self.key_width, rehash);
        self.state_words.reserve(additional * self.word_width);
        if self.keyed {
            self.key_words.reserve(additional * self.key_width);
        }
    }

    #[inline]
    fn insert_pre_reserved(&mut self, state: &[Word], key: &[Word], idx: u32, hash: u64) {
        self.state_words.extend_from_slice(state);
        if self.keyed {
            self.key_words.extend_from_slice(key);
        }
        self.index.insert_pre_reserved(idx, hash);
    }
}

/// Mutable exploration state owned by the coordinator thread between BFS level barriers.
struct ExploreState {
    seen: SeenKeys,
    state_depth: Vec<u32>,
    parent: Vec<Option<(u32, Option<ActionId>)>>,
    succ_offsets: Vec<usize>,
    succ_targets: Vec<u32>,
    assumptions_failed: Vec<String>,
    invariant_violations: BTreeMap<String, u32>,
    type_violations: BTreeMap<String, u32>,
    step_property_violations: BTreeMap<String, (u32, u32)>,
    generated: u64,
    deadlocks: u64,
    deadlock_states: Vec<u32>,
    truncated: bool,
    truncation_reason: Option<String>,
    stopped_reason: Option<String>,
}

impl ExploreState {
    fn truncate(&mut self, reason: String) {
        self.truncated = true;
        self.truncation_reason = Some(reason);
    }

    fn fail_or_stop(
        &mut self,
        compiled: &Compiled,
        err_msg: String,
    ) -> Result<ParentStepOutcome, String> {
        if let Some(prior) = prior_violation_summary(
            compiled,
            &self.assumptions_failed,
            &self.invariant_violations,
            &self.type_violations,
            &self.step_property_violations,
            self.deadlocks,
        ) {
            let reason =
                format!("stopped during post-violation exploration (after {prior}): {err_msg}");
            self.truncate(reason.clone());
            self.stopped_reason = Some(reason);
            return Ok(ParentStepOutcome::BreakLevel);
        }
        Err(err_msg)
    }
}

enum ParentStepOutcome {
    Continue,
    BreakLevel,
}

/// Expands a single frontier state `u_usize` sequentially, matching `workers = 1` semantics
/// exactly. Used by the inline fast path and by Phase B cutoff/error replay at the tail of a
/// parallel BFS level.
#[allow(clippy::too_many_arguments)]
fn expand_single_parent<'s>(
    compiled: &Compiled,
    options: &GraphOptions,
    hash_fn: &impl Fn(&[Word]) -> u64,
    st: &mut ExploreState,
    heap: &mut Heap<'s>,
    walk: &mut Vm<'_, 's>,
    checks: &mut Vm<'_, 's>,
    renamer: &mut Renamer,
    view_slot: &mut [Word; 1],
    cur: &mut Vec<Word>,
    out: &mut Vec<u32>,
    u_usize: usize,
    cur_depth: u32,
    depth_cap: Option<u32>,
) -> Result<ParentStepOutcome, String> {
    let u = u_usize as u32;
    cur.clear();
    cur.extend_from_slice(st.seen.state_slice(u_usize));
    let mut raw_succs: u64 = 0;
    out.clear();
    let mut step_err: Option<String> = None;

    let step_res = walk.run(heap, &compiled.next, cur, &mut |heap, succ, emit| {
        raw_succs += 1;
        st.generated += 1;

        if !in_model(compiled, checks, heap, Some(cur), succ, emit.overflow)? {
            return Ok(true);
        }

        let key = state_key_slice(compiled, checks, heap, renamer, succ, view_slot)?;
        let h = hash_fn(key);
        let target_idx = if let Some(existing) = st.seen.get(key, h) {
            existing
        } else {
            if let Some(cap) = depth_cap {
                st.truncate(format!("max_depth ({cap})"));
                return Ok(true);
            }
            if st.state_depth.len() as u64 >= options.max_states {
                st.truncate(format!("max_states ({})", options.max_states));
                return Ok(false);
            }
            let Ok(idx) = u32::try_from(st.state_depth.len()) else {
                st.truncate(format!("max_states ({})", u32::MAX));
                return Ok(false);
            };
            let action = compiled.code.sites.get(emit.site as usize).map(|s| ActionId(s.action));
            st.seen.insert(succ, key, idx, h, hash_fn);
            st.state_depth.push(cur_depth + 1);
            st.parent.push(Some((u, action)));
            if let Err(e) = check_state_props(
                compiled,
                idx,
                succ,
                emit.overflow,
                checks,
                heap,
                &mut st.type_violations,
                &mut st.invariant_violations,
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
            match failing_step(checks, heap, props, cur, succ) {
                Ok(Some(name)) => {
                    st.step_property_violations.entry(name).or_insert((u, target_idx));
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
        return st.fail_or_stop(compiled, err_msg);
    }

    out.sort_unstable();
    out.dedup();
    st.succ_targets.extend_from_slice(out);
    st.succ_offsets.push(st.succ_targets.len());

    if st.truncated && depth_cap.is_none() {
        // Stopped mid-state due to max_states; do not classify this state as deadlock.
        return Ok(ParentStepOutcome::BreakLevel);
    }

    // Deadlock check: 0 raw successors from `next`, unless valid `terminal` holds.
    if raw_succs == 0 {
        let is_terminal = match &compiled.terminal {
            Some(term) => match checks.holds(heap, &term.entry, cur, None) {
                Ok(b) => b,
                Err(e) => {
                    let err_msg = format!("evaluating terminal {}: {}", term.name, e.message);
                    return st.fail_or_stop(compiled, err_msg);
                }
            },
            None => false,
        };
        if !is_terminal {
            st.deadlocks += 1;
            st.deadlock_states.push(u);
        }
    }

    Ok(ParentStepOutcome::Continue)
}

fn commit_state_global_id(global_id: u32) -> Result<NonZeroU32, String> {
    NonZeroU32::new(global_id).ok_or_else(|| "parallel level state id must be non-zero".to_owned())
}

fn merge_first_violation(
    map: &mut BTreeMap<String, u32>,
    name: String,
    mapped: Option<NonZeroU32>,
) {
    if let Some(id) = mapped {
        let global_id = id.get();
        map.entry(name).and_modify(|prev| *prev = (*prev).min(global_id)).or_insert(global_id);
    }
}

/// Evaluates all invariants not yet violated prior to this level on `words`.
/// Returns `Err(())` if any invariant raises a runtime error (triggering exact sequential replay
/// of the owning parent in Phase B).
fn eval_level_invariants<'s>(
    compiled: &Compiled,
    prior_inv_violated: &[bool],
    words: &[Word],
    checks: &mut Vm<'_, 's>,
    heap: &mut Heap<'s>,
) -> Result<Vec<u32>, ()> {
    let mut fails = Vec::new();
    for (inv_idx, inv) in compiled.invariants.iter().enumerate() {
        if prior_inv_violated[inv_idx] {
            continue;
        }
        match checks.holds(heap, &inv.entry, words, None) {
            Ok(true) => {}
            Ok(false) => fails.push(inv_idx as u32),
            Err(_) => return Err(()),
        }
    }
    Ok(fails)
}

/// Deterministic two-phase commit of a completed parallel BFS level:
/// - Phase A commits the exact completed prefix `level_start .. level_start + fast_end` in
///   strict `(parent_idx, succ_idx)` discovery order (applying `kept` symmetry/view winners and
///   monotonic `max_states` cutoff).
/// - Phase B replays the tail starting at `level_start + fast_end` sequentially (normally 0
///   parents, or 1 parent when hitting `max_states` or a runtime error), guaranteeing bit-for-bit
///   identity with `workers = 1`.
#[allow(clippy::too_many_arguments)]
fn commit_parallel_level<'s>(
    compiled: &Compiled,
    options: &GraphOptions,
    hash_fn: &impl Fn(&[Word]) -> u64,
    st: &mut ExploreState,
    heap: &mut Heap<'s>,
    walk: &mut Vm<'_, 's>,
    checks: &mut Vm<'_, 's>,
    renamer: &mut Renamer,
    view_slot: &mut [Word; 1],
    cur: &mut Vec<Word>,
    out: &mut Vec<u32>,
    level_start: usize,
    level_end: usize,
    cur_depth: u32,
    depth_cap: Option<u32>,
    prior_inv_violated: &[bool],
    remaining: u64,
    level_table: LevelTable,
    worker_outs: &mut [std::sync::MutexGuard<'_, WorkerLevelOut>],
) -> Result<(), String> {
    let frontier_len = level_end - level_start;

    // 1. Index every claimed parent and find the first incomplete/unclaimed frontier offset.
    let mut parent_loc: Vec<(u16, u32)> = vec![(u16::MAX, 0); frontier_len];
    for (w_idx, wout) in worker_outs.iter().enumerate() {
        for (rec_idx, rec) in wout.parents.iter().enumerate() {
            let p = (rec.u as usize) - level_start;
            parent_loc[p] = (w_idx as u16, rec_idx as u32);
        }
    }
    let mut first_incomplete = frontier_len;
    for (p, &(w_idx, rec_idx)) in parent_loc.iter().enumerate() {
        if w_idx == u16::MAX
            || worker_outs[w_idx as usize].parents[rec_idx as usize].stop != ParentStop::None
        {
            first_incomplete = p;
            break;
        }
    }

    // 2. Resolve `kept` winners (minimum `(parent_idx, succ_idx)` representatives) and any
    //    `unchecked_budget_ids` adopted by an earlier parent.
    let mut kept_entries: Vec<KeptEntry> = Vec::new();
    for wout in worker_outs.iter_mut() {
        for entry in wout.kept.drain(..) {
            if level_table.mark(entry.id) == entry.pos {
                let p_win = ((entry.pos >> 32) as usize) - level_start;
                if p_win < first_incomplete {
                    kept_entries.push(entry);
                }
            }
        }
    }
    kept_entries.sort_unstable_by_key(|e| e.pos);

    let mut kept_actions: FxHashMap<LevelId, Option<ActionId>> = FxHashMap::default();
    let mut kept_words: FxHashMap<LevelId, Vec<Word>> = FxHashMap::default();
    let mut replaced_type_ids: FxHashSet<LevelId> = FxHashSet::default();
    let mut replaced_inv_ids: FxHashSet<LevelId> = FxHashSet::default();
    let mut override_type_fails: Vec<(LevelId, String)> = Vec::new();
    let mut override_inv_fails: Vec<(LevelId, u32)> = Vec::new();

    for entry in kept_entries {
        let p_win = ((entry.pos >> 32) as usize) - level_start;
        if p_win >= first_incomplete {
            break;
        }
        kept_actions.insert(entry.id, entry.action);
        if entry.recheck_type {
            replaced_type_ids.insert(entry.id);
            if let Some(name) = entry.type_fail {
                override_type_fails.push((entry.id, name));
            }
        }
        if st.seen.keyed {
            replaced_inv_ids.insert(entry.id);
            match eval_level_invariants(compiled, prior_inv_violated, &entry.words, checks, heap) {
                Ok(fails) => {
                    for inv_idx in fails {
                        override_inv_fails.push((entry.id, inv_idx));
                    }
                    kept_words.insert(entry.id, entry.words);
                }
                Err(()) => {
                    first_incomplete = first_incomplete.min(p_win);
                    break;
                }
            }
        }
    }

    // Re-check any candidate whose original inserter stopped before checking types/invariants
    // (either due to worker budget cutoff or an invariant error) if an earlier parent adopted it.
    let mut unchecked: Vec<(u64, LevelId)> = Vec::new();
    for wout in worker_outs.iter() {
        for &id in &wout.unchecked_budget_ids {
            let pos = level_table.mark(id);
            let p_win = ((pos >> 32) as usize) - level_start;
            if p_win < first_incomplete {
                unchecked.push((pos, id));
            }
        }
    }
    if !unchecked.is_empty() {
        unchecked.sort_unstable_by_key(|&(pos, _)| pos);
        unchecked.dedup_by_key(|&mut (_, id)| id);
        for (pos, id) in unchecked {
            let p_win = ((pos >> 32) as usize) - level_start;
            if p_win >= first_incomplete {
                break;
            }
            if !replaced_type_ids.contains(&id) {
                replaced_type_ids.insert(id);
                let words = kept_words
                    .get(&id)
                    .map(Vec::as_slice)
                    .unwrap_or_else(|| level_table.state_slice(id));
                if let Some(name) = compiled.types.failing(heap.store, words, None) {
                    override_type_fails.push((id, name.to_owned()));
                }
            }
            if !replaced_inv_ids.contains(&id) {
                replaced_inv_ids.insert(id);
                let words = kept_words
                    .get(&id)
                    .map(Vec::as_slice)
                    .unwrap_or_else(|| level_table.state_slice(id));
                match eval_level_invariants(compiled, prior_inv_violated, words, checks, heap) {
                    Ok(fails) => {
                        for inv_idx in fails {
                            override_inv_fails.push((id, inv_idx));
                        }
                    }
                    Err(()) => {
                        first_incomplete = first_incomplete.min(p_win);
                        break;
                    }
                }
            }
        }
    }

    // 3. Collect all new `LevelId`s owned by parents `< first_incomplete` in exact discovery order
    //    and apply the exact monotonic `max_states` cutoff.
    let mut new_states: Vec<(u64, LevelId)> = Vec::new();
    let fast_end: usize = if depth_cap.is_none() {
        let total_published = level_table.len();
        new_states.reserve(total_published);
        for w in 0..worker_outs.len() {
            let n = level_table.arena_len(w);
            for idx in 0..n {
                let id = LevelId::new(w, idx);
                let pos = level_table.mark(id);
                let p_win = ((pos >> 32) as usize) - level_start;
                if p_win < first_incomplete {
                    new_states.push((pos, id));
                }
            }
        }
        new_states.sort_unstable_by_key(|&(pos, _)| pos);
        if (new_states.len() as u64) > remaining {
            let overflow_pos = new_states[remaining as usize].0;
            let cutoff_p = ((overflow_pos >> 32) as usize) - level_start;
            let end = cutoff_p.min(first_incomplete);
            new_states.retain(|&(pos, _)| (((pos >> 32) as usize) - level_start) < end);
            end
        } else {
            first_incomplete
        }
    } else {
        first_incomplete
    };

    // 4. Phase A: Commit all new states for `level_start .. level_start + fast_end` in exact
    //    `(parent_idx, succ_idx)` discovery order.
    let mut level_to_global: Vec<Vec<Option<NonZeroU32>>> = if new_states.is_empty() {
        Vec::new()
    } else {
        (0..worker_outs.len()).map(|w| vec![None; level_table.arena_len(w)]).collect()
    };

    if !new_states.is_empty() {
        let n_new = new_states.len();
        st.seen.reserve_for(n_new, hash_fn);
        st.state_depth.reserve(n_new);
        st.parent.reserve(n_new);

        for &(pos, id) in &new_states {
            let global_id = st.state_depth.len() as u32;
            let nz_id = commit_state_global_id(global_id)?;
            level_to_global[id.worker()][id.index()] = Some(nz_id);
            let words = kept_words
                .get(&id)
                .map(Vec::as_slice)
                .unwrap_or_else(|| level_table.state_slice(id));
            let key = if st.seen.keyed { level_table.key_slice(id) } else { words };
            st.seen.insert_pre_reserved(words, key, global_id, level_table.entry_hash(id));
            st.state_depth.push(cur_depth + 1);
            let parent_u = (pos >> 32) as u32;
            let action =
                kept_actions.get(&id).copied().unwrap_or_else(|| level_table.entry_action(id));
            st.parent.push(Some((parent_u, action)));
        }

        // Merge first type and invariant violations by exact minimum `global_id`.
        for (w, wout) in worker_outs.iter().enumerate() {
            for (local_idx, name) in &wout.type_fails {
                let id = LevelId::new(w, *local_idx as usize);
                if replaced_type_ids.contains(&id) {
                    continue;
                }
                merge_first_violation(
                    &mut st.type_violations,
                    name.clone(),
                    level_to_global[w][*local_idx as usize],
                );
            }
            for &(local_idx, inv_idx) in &wout.inv_fails {
                let id = LevelId::new(w, local_idx as usize);
                if replaced_inv_ids.contains(&id) {
                    continue;
                }
                let inv_name = &compiled.invariants[inv_idx as usize].name;
                merge_first_violation(
                    &mut st.invariant_violations,
                    inv_name.clone(),
                    level_to_global[w][local_idx as usize],
                );
            }
        }
        for (id, name) in override_type_fails {
            merge_first_violation(
                &mut st.type_violations,
                name,
                level_to_global[id.worker()][id.index()],
            );
        }
        for (id, inv_idx) in override_inv_fails {
            let inv_name = &compiled.invariants[inv_idx as usize].name;
            merge_first_violation(
                &mut st.invariant_violations,
                inv_name.clone(),
                level_to_global[id.worker()][id.index()],
            );
        }
    }

    // 5. Phase A: Assemble CSR rows, `generated`, `deadlocks`, `step_property_violations`, and
    //    `max_depth` truncation in exact parent order `0..fast_end`.
    for (p, &(w_idx, rec_idx)) in parent_loc[..fast_end].iter().enumerate() {
        let u = (level_start + p) as u32;
        let wout = &worker_outs[w_idx as usize];
        let rec = &wout.parents[rec_idx as usize];

        st.generated += rec.raw_succs;
        if rec.hit_depth_cap
            && let Some(cap) = depth_cap
        {
            st.truncate(format!("max_depth ({cap})"));
        }

        out.clear();
        let edges = &wout.edges[rec.edge_start..rec.edge_start + rec.edge_len];
        for &e in edges {
            let target = match e.as_level() {
                Some(id) => level_to_global[id.worker()][id.index()]
                    .map(NonZeroU32::get)
                    .ok_or_else(|| "missing global id for committed level state".to_owned())?,
                None => e.as_prior(),
            };
            out.push(target);
        }
        out.sort_unstable();
        out.dedup();
        st.succ_targets.extend_from_slice(out);
        st.succ_offsets.push(st.succ_targets.len());

        if rec.step_fail_len > 0 {
            let fails =
                &wout.step_prop_fails[rec.step_fail_start..rec.step_fail_start + rec.step_fail_len];
            for (name, e) in fails {
                let target = match e.as_level() {
                    Some(id) => level_to_global[id.worker()][id.index()]
                        .map(NonZeroU32::get)
                        .ok_or_else(|| "missing global id for committed level state".to_owned())?,
                    None => e.as_prior(),
                };
                st.step_property_violations.entry(name.clone()).or_insert((u, target));
            }
        }

        if rec.deadlock {
            st.deadlocks += 1;
            st.deadlock_states.push(u);
        }
    }

    // Drop per-level temporary allocations before Phase B tail replay.
    drop(level_to_global);
    drop(new_states);
    drop(level_table);

    // 6. Phase B: Replay any cutoff/error tail sequentially (typically 0 or 1 parent).
    for u_usize in (level_start + fast_end)..level_end {
        match expand_single_parent(
            compiled, options, hash_fn, st, heap, walk, checks, renamer, view_slot, cur, out,
            u_usize, cur_depth, depth_cap,
        )? {
            ParentStepOutcome::Continue => {}
            ParentStepOutcome::BreakLevel => break,
        }
    }

    Ok(())
}

/// Runs a sequential BFS level and reclaims any retired `Store` tables when running after the
/// store has transitioned into shared mode.
#[allow(clippy::too_many_arguments)]
fn expand_inline_level<'s>(
    compiled: &Compiled,
    options: &GraphOptions,
    hash_fn: &impl Fn(&[Word]) -> u64,
    st: &mut ExploreState,
    store: &Store,
    store_is_shared: bool,
    heap: &mut Heap<'s>,
    walk: &mut Vm<'_, 's>,
    checks: &mut Vm<'_, 's>,
    renamer: &mut Renamer,
    view_slot: &mut [Word; 1],
    cur: &mut Vec<Word>,
    out: &mut Vec<u32>,
    level_start: usize,
    level_end: usize,
    cur_depth: u32,
    depth_cap: Option<u32>,
    started: Instant,
) -> Result<(), String> {
    let inline_res = (|| -> Result<(), String> {
        for u_usize in level_start..level_end {
            if u_usize > level_start {
                maybe_promote_native(
                    &compiled.code,
                    heap.store,
                    st.state_depth.len(),
                    st.generated,
                    started,
                );
            }
            match expand_single_parent(
                compiled, options, hash_fn, st, heap, walk, checks, renamer, view_slot, cur, out,
                u_usize, cur_depth, depth_cap,
            )? {
                ParentStepOutcome::Continue => {}
                ParentStepOutcome::BreakLevel => break,
            }
        }
        Ok(())
    })();
    if store_is_shared {
        // SAFETY: all parallel workers are parked at `start.wait()` during inline levels,
        // so any tables retired by `grow_live` can be reclaimed now.
        unsafe { store.reclaim_old_tables() };
    }
    inline_res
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
    hash_fn: impl Fn(&[Word]) -> u64 + Sync,
) -> Result<ExploredGraph, String> {
    explore_here_with_hash_stats(program, options, hash_fn).map(|(graph, _)| graph)
}

fn explore_here_with_hash_stats(
    program: &Program,
    options: &GraphOptions,
    hash_fn: impl Fn(&[Word]) -> u64 + Sync,
) -> Result<(ExploredGraph, bool), String> {
    let started = Instant::now();
    let max_workers = threads::workers(options.workers);
    let store_writers = if max_workers > 1 { max_workers + 1 } else { 1 };
    let store = Arc::new(Store::new(FIRST_LOG2, store_writers));
    store.set_single_threaded(true);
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
    let mut st = ExploreState {
        seen: SeenKeys::new(word_width, keyed, key_width),
        state_depth: Vec::new(),
        parent: Vec::new(),
        succ_offsets: vec![0],
        succ_targets: Vec::new(),
        assumptions_failed,
        invariant_violations: BTreeMap::new(),
        type_violations: BTreeMap::new(),
        step_property_violations: BTreeMap::new(),
        generated: 0,
        deadlocks: 0,
        deadlock_states: Vec::new(),
        truncated: false,
        truncation_reason: None,
        stopped_reason: None,
    };

    // 1. Initial states (depth 1).
    let mut init_err: Option<String> = None;
    let init_res = walk.run(&mut heap, &compiled.init, &[], &mut |heap, state, emit| {
        st.generated += 1;
        if st.generated.is_multiple_of(256) {
            maybe_promote_native(
                &compiled.code,
                heap.store,
                st.state_depth.len(),
                st.generated,
                started,
            );
        }
        if let Some(0) = options.max_depth {
            st.truncate("max_depth (0)".to_owned());
            return Ok(false);
        }
        if !in_model(&compiled, &mut checks, heap, None, state, emit.overflow)? {
            return Ok(true);
        }
        let key =
            state_key_slice(&compiled, &mut checks, heap, &mut renamer, state, &mut view_slot)?;
        let h = hash_fn(key);
        if st.seen.get(key, h).is_none() {
            if st.state_depth.len() as u64 >= options.max_states {
                st.truncate(format!("max_states ({})", options.max_states));
                return Ok(false);
            }
            let Ok(idx) = u32::try_from(st.state_depth.len()) else {
                st.truncate(format!("max_states ({})", u32::MAX));
                return Ok(false);
            };
            st.seen.insert(state, key, idx, h, &hash_fn);
            st.state_depth.push(1);
            st.parent.push(None);
            if let Err(e) = check_state_props(
                &compiled,
                idx,
                state,
                emit.overflow,
                &mut checks,
                heap,
                &mut st.type_violations,
                &mut st.invariant_violations,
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

    let initial_count = st.state_depth.len();
    let mut depth: u32 = u32::from(initial_count > 0);
    let mut complete_depth: u32 = 0;

    // 2. Level-by-level exact BFS with 3-guard inline fast path and lazy scoped worker pool.
    let mut level_start: usize = 0;
    let mut level_end: usize = initial_count;
    let mut cur: Vec<Word> = Vec::with_capacity(word_width);
    let mut out: Vec<u32> = Vec::new();
    let mut prev_generated: u64 = 0;
    let mut prev_level_us: u128 = 0;

    let pool_shared =
        (max_workers > 1).then(|| PoolShared::new(max_workers, &compiled, &store, &hash_fn));
    let mut st = std::thread::scope(|scope| {
        let mut pool_guard: Option<PoolShutdown<'_, _>> = None;

        while !st.truncated && level_start < level_end {
            let cur_depth = st.state_depth[level_start];
            let depth_cap = options.max_depth.filter(|&cap| cur_depth >= cap);
            let frontier_len = level_end - level_start;

            // Tier 0 (VM) -> Tier 1 (Cranelift JIT) promotion aligned with `search.rs`.
            // Runs at the quiescent level barrier so every parallel worker shares the native code.
            maybe_promote_native(
                &compiled.code,
                &store,
                st.state_depth.len(),
                st.generated,
                started,
            );

            let level_started = Instant::now();
            let gen_before = st.generated;

            let run_inline = max_workers <= 1
                || frontier_len <= 1
                || (frontier_len <= INLINE_FRONTIER_MAX
                    && prev_generated <= INLINE_GEN_MAX
                    && prev_level_us <= INLINE_LEVEL_US_MAX);

            if run_inline {
                expand_inline_level(
                    &compiled,
                    options,
                    &hash_fn,
                    &mut st,
                    &store,
                    pool_guard.is_some(),
                    &mut heap,
                    &mut walk,
                    &mut checks,
                    &mut renamer,
                    &mut view_slot,
                    &mut cur,
                    &mut out,
                    level_start,
                    level_end,
                    cur_depth,
                    depth_cap,
                    started,
                )?;
            } else {
                let shared = pool_shared.as_ref().expect("pool shared when max_workers > 1");
                if pool_guard.is_none() {
                    // Transition `Store` and coordinator writer from single-threaded to shared
                    // mode together before lazily spawning worker threads.
                    heap.make_shared();
                    for w in 0..max_workers {
                        let spawned = std::thread::Builder::new()
                            .name(format!("spock-graph-{w}"))
                            .stack_size(WORKER_STACK_BYTES)
                            .spawn_scoped(scope, move || parallel_worker_loop(shared, w));
                        if let Err(e) = spawned {
                            shared.startup.set_ready(false);
                            return Err(format!("failed to spawn graph worker {w}: {e}"));
                        }
                    }
                    shared.startup.set_ready(true);
                    pool_guard = Some(PoolShutdown(shared));
                }

                let max_u32_states = u64::from(u32::MAX) + 1;
                let remaining_u64 = options
                    .max_states
                    .min(max_u32_states)
                    .saturating_sub(st.state_depth.len() as u64);
                let remaining_usize = remaining_u64.min(usize::MAX as u64) as usize;

                let level_log2 = if depth_cap.is_some() {
                    4u32
                } else {
                    let est = frontier_len
                        .min(remaining_usize.max(1))
                        .saturating_mul(2)
                        .clamp(1024, 1 << 20);
                    est.next_power_of_two().trailing_zeros().max(10)
                };

                let prior_inv_violated: Vec<bool> = compiled
                    .invariants
                    .iter()
                    .map(|inv| st.invariant_violations.contains_key(&inv.name))
                    .collect();

                let task = Arc::new(ParallelLevelTask {
                    st,
                    prior_inv_violated,
                    level_start,
                    frontier_len,
                    depth_cap,
                    remaining: remaining_usize,
                    claim: AtomicUsize::new(0),
                    cut: AtomicUsize::new(usize::MAX),
                    max_new_parent: AtomicUsize::new(0),
                    new_count: AtomicUsize::new(0),
                    level_table: LevelTable::new(
                        word_width,
                        keyed,
                        key_width,
                        level_log2,
                        max_workers,
                    ),
                });

                shared.grow.reset(max_workers);
                *shared.task.lock().unwrap_or_else(PoisonError::into_inner) = Some(task);
                shared.start.wait();
                shared.end.wait();

                // Workers are now quiescently parked at `start.wait()`.
                let completed_task = shared
                    .task
                    .lock()
                    .unwrap_or_else(PoisonError::into_inner)
                    .take()
                    .ok_or_else(|| "missing completed parallel level task".to_owned())?;

                // Reclaim any `Store::old_tables` retired during mid-level `grow_live` and
                // proactively grow `Store` in parallel while workers are parked.
                if store.len() * 2 > store.capacity() {
                    let next_log2 = store.capacity().trailing_zeros() + 1;
                    // SAFETY: all parallel workers are parked at the level barrier.
                    if let Err(no) = unsafe { store.try_grow(next_log2, max_workers) } {
                        // SAFETY: all parallel workers are parked at the level barrier.
                        unsafe { store.reclaim_old_tables() };
                        return Err(no.to_string());
                    }
                } else {
                    // SAFETY: all parallel workers are parked at the level barrier.
                    unsafe { store.reclaim_old_tables() };
                }

                if shared.panicked.load(Ordering::Acquire) {
                    return Err("the engine panicked during graph exploration".to_owned());
                }

                let owned_task = Arc::try_unwrap(completed_task)
                    .map_err(|_| "parallel level task still referenced".to_owned())?;
                st = owned_task.st;
                let prior_inv_violated = owned_task.prior_inv_violated;
                let mut worker_outs: Vec<_> = shared
                    .outs
                    .iter()
                    .map(|m| m.lock().unwrap_or_else(PoisonError::into_inner))
                    .collect();

                let commit_res = commit_parallel_level(
                    &compiled,
                    options,
                    &hash_fn,
                    &mut st,
                    &mut heap,
                    &mut walk,
                    &mut checks,
                    &mut renamer,
                    &mut view_slot,
                    &mut cur,
                    &mut out,
                    level_start,
                    level_end,
                    cur_depth,
                    depth_cap,
                    &prior_inv_violated,
                    remaining_u64,
                    owned_task.level_table,
                    &mut worker_outs,
                );
                // SAFETY: all parallel workers remain parked at `start.wait()` during Phase B
                // sequential replay, so any tables retired by `grow_live` can be reclaimed now.
                unsafe { store.reclaim_old_tables() };
                commit_res?;
            }

            if !st.truncated {
                complete_depth = cur_depth;
            }
            let next_end = st.state_depth.len();
            if next_end > level_end {
                depth = cur_depth + 1;
            }
            prev_generated = st.generated.saturating_sub(gen_before);
            prev_level_us = level_started.elapsed().as_micros();
            level_start = level_end;
            level_end = next_end;
        }

        drop(pool_guard);
        Ok(st)
    })?;

    // Pad CSR offsets for any unexpanded frontier/tail states with empty successor slices.
    let state_count = st.state_depth.len();
    st.succ_offsets.resize(state_count + 1, st.succ_targets.len());

    // Free exploration-only allocations (seen hash table, symmetry/view key arena, VM, JIT code)
    // before retaining only the compact graph + lazy decode schema.
    drop(pool_shared);
    let mut state_words = st.seen.state_words;
    drop(st.seen.index);
    drop(st.seen.key_words);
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
    st.succ_offsets.shrink_to_fit();
    st.succ_targets.shrink_to_fit();
    st.state_depth.shrink_to_fit();
    st.parent.shrink_to_fit();

    Ok((
        ExploredGraph {
            state_words,
            word_width,
            succ_offsets: st.succ_offsets,
            succ_targets: st.succ_targets,
            store,
            decode,
            initial_count,
            state_depth: st.state_depth,
            parent: st.parent,
            depth,
            complete_depth,
            generated: st.generated,
            deadlocks: st.deadlocks,
            deadlock_states: st.deadlock_states,
            truncated: st.truncated,
            truncation_reason: st.truncation_reason,
            stopped_reason: st.stopped_reason,
            assumptions_failed: st.assumptions_failed,
            invariant_violations: st.invariant_violations,
            type_violations: st.type_violations,
            step_property_violations: st.step_property_violations,
        },
        promoted,
    ))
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
        // Multi-state single-level frontier (10 initial states, self-loops only -> depth == 1,
        // no second BFS level barrier) so JIT tier-up must trigger via the per-state mid-level
        // `u_usize > level_start` check inside `expand_inline_level`.
        let src = r#"
struct State {
    x: 0..=9,
}
impl State {
    action init() -> State {
        any x in 0..=9 {
            State { x }
        }
    }
    action next(self) -> State {
        require self.x < 9;
        any k in 0..=400 {
            State { x: self.x }
        }
    }
    fn inv_small(self) -> Bool {
        self.x < 9
    }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv_small];
}
"#;
        let program = load_model(src, "m");
        let vm_opts = GraphOptions { backend: Backend::Vm, workers: 1, ..GraphOptions::default() };
        let (vm_graph, vm_promoted) =
            explore_here_with_stats(&program, &vm_opts).expect("VM explore_graph");
        assert!(!vm_promoted);
        assert_eq!(vm_graph.state_count(), 10);
        assert_eq!(vm_graph.depth, 1);
        assert_eq!(vm_graph.deadlocks, 1);
        assert_eq!(vm_graph.invariant_violations.get("State::inv_small"), Some(&9));

        #[cfg(not(target_family = "wasm"))]
        {
            let native_opts = GraphOptions {
                backend: Backend::MachineCode,
                workers: 1,
                ..GraphOptions::default()
            };
            let (native_graph, native_promoted) =
                explore_here_with_stats(&program, &native_opts).expect("Native explore_graph");
            assert!(
                native_promoted,
                "single-level multi-state heavy-action model should promote mid-level on generated transitions"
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

    #[test]
    fn parallel_level_table_forced_zero_hash_collision_matches_sequential() {
        // 160 initial states (> INLINE_FRONTIER_MAX=128) producing >600 distinct next-level
        // states under constant hash 0, forcing LevelTable probe-length growth across 4 workers.
        let source = r#"
struct State { x: Int, phase: Int }
impl State {
    action init() -> State {
        any x in 0..=159 {
            State { x: x, phase: 0 }
        }
    }
    action next(self) -> State {
        require self.phase == 0;
        any k in 0..=3 {
            State { x: self.x * 4 + k, phase: 1 }
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
        let prog = load_spec(source, "m");
        let seq = explore_graph(&prog, &GraphOptions { workers: 1, ..Default::default() })
            .expect("sequential explore");
        let par_zero = explore_here_with_hash(
            &prog,
            &GraphOptions { workers: 4, ..Default::default() },
            |_| 0,
        )
        .expect("parallel zero-hash explore");
        assert_eq!(seq.state_count(), 160 + 640);
        assert_same_graph(&seq, &par_zero);
    }

    #[test]
    fn startup_gate_abort_releases_spawned_workers_without_hanging() {
        let gate = Arc::new(StartupGate::new());
        let (tx, rx) = std::sync::mpsc::channel();
        let handles: Vec<_> = (0..3)
            .map(|w| {
                let gate = Arc::clone(&gate);
                let tx = tx.clone();
                std::thread::spawn(move || {
                    let ok = gate.wait_ready();
                    let _ = tx.send((w, ok));
                })
            })
            .collect();
        drop(tx);

        // Simulate partial spawn failure signaling abort before any worker reaches `start.wait()`.
        gate.set_ready(false);

        let mut seen = Vec::new();
        for _ in 0..3 {
            let msg = rx
                .recv_timeout(std::time::Duration::from_secs(5))
                .expect("worker blocked in StartupGate::wait_ready");
            assert!(!msg.1, "worker {} expected ready=false", msg.0);
            seen.push(msg.0);
        }
        for h in handles {
            h.join().expect("worker join");
        }
        assert_eq!(seen.len(), 3);
    }

    #[test]
    fn grow_gate_abort_wakes_all_parked_peers_without_poison_cascade() {
        let gate = Arc::new(GrowGate::new());
        let table = Arc::new(LevelTable::new(1, false, 1, 4, 4));
        gate.reset(3);
        gate.request(64);

        let (entered_tx, entered_rx) = std::sync::mpsc::channel();
        let (exited_tx, exited_rx) = std::sync::mpsc::channel();

        let peers: Vec<_> = (0..2)
            .map(|w| {
                let gate = Arc::clone(&gate);
                let table = Arc::clone(&table);
                let entered_tx = entered_tx.clone();
                let exited_tx = exited_tx.clone();
                std::thread::spawn(move || {
                    let _ = entered_tx.send(w);
                    let ok = gate.park(&table, 3);
                    let _ = exited_tx.send((w, ok));
                })
            })
            .collect();
        drop(entered_tx);
        drop(exited_tx);

        for _ in 0..2 {
            entered_rx
                .recv_timeout(std::time::Duration::from_secs(5))
                .expect("peer failed to enter GrowGate::park");
        }

        // Wait until both peers are parked inside the condvar wait loop.
        let deadline = Instant::now() + std::time::Duration::from_secs(5);
        while gate.state.lock().unwrap_or_else(PoisonError::into_inner).parked < 2 {
            assert!(Instant::now() < deadline, "peers never parked in GrowGate");
            std::thread::yield_now();
        }

        // Simulate a third worker unwinding through LeaveGuard::drop -> abort().
        let gate_panic = Arc::clone(&gate);
        let table_panic = Arc::clone(&table);
        let res = std::panic::catch_unwind(AssertUnwindSafe(|| {
            let _leave = LeaveGuard { grow: &gate_panic, level_table: &table_panic, threads: 3 };
            panic!("simulated worker panic");
        }));
        assert!(res.is_err());

        for _ in 0..2 {
            let (w, ok) = exited_rx
                .recv_timeout(std::time::Duration::from_secs(5))
                .expect("parked peer hung after GrowGate::abort");
            assert!(!ok, "peer {w} expected park() to return false after abort");
        }
        for h in peers {
            h.join().expect("peer join");
        }

        // Subsequent park/leave calls must return cleanly without poisoning or re-running grow.
        assert!(!gate.park(&table, 3));
        gate.leave(&table, 3);
        gate.reset(2);
        assert!(gate.park(&table, 2));
    }

    #[test]
    fn level_writer_stage_returns_full_at_chunk_cap_without_panicking() {
        let table = LevelTable::new(1, false, 1, 4, 1);
        let mut writer = table.writer(0);
        writer.len = MAX_LEVEL_CHUNKS * LEVEL_CHUNK_LEN;
        let state = [Word::int(7)];
        assert!(!writer.stage(&state, &state, 0x1234, 0, pack_action(None, false)));
        assert!(matches!(
            writer.try_insert(&state, &state, 0x1234, 0, pack_action(None, false)),
            LevelInsert::Full
        ));
    }

    #[test]
    fn nonzero_u32_mapping_preserves_u32_max_violations_without_collision() {
        assert!(commit_state_global_id(0).is_err());
        let max_id = commit_state_global_id(u32::MAX).expect("u32::MAX must be valid NonZeroU32");
        assert_eq!(max_id.get(), u32::MAX);

        let mut violations = BTreeMap::new();
        merge_first_violation(&mut violations, "unmapped".to_owned(), None);
        assert!(violations.is_empty());

        merge_first_violation(&mut violations, "boundary".to_owned(), Some(max_id));
        assert_eq!(violations.get("boundary"), Some(&u32::MAX));

        let earlier = commit_state_global_id(42).expect("42 must be non-zero");
        merge_first_violation(&mut violations, "boundary".to_owned(), Some(earlier));
        assert_eq!(violations.get("boundary"), Some(&42));
    }

    #[test]
    fn post_parallel_inline_tail_level_reclaims_retired_store_tables() {
        let source = r#"
struct State { x: 0..=2, bag: Set<Int> }
impl State {
    action init() -> State { State { x: 0, bag: {0} } }
    action next(self) -> State {
        require self.x < 2;
        State { x: self.x + 1, bag: self.bag | {self.x + 1} }
    }
}
model m { init = State::init; next = State::next; }
"#;
        let prog = load_spec(source, "m");
        let store = Arc::new(Store::new(4, 2));
        store.set_single_threaded(true);
        let mut heap = Heap::new(store.writer(0));

        let compiled = compile_with_options(
            &prog,
            &[],
            &[],
            &mut heap,
            Backend::default(),
            false,
            false,
            false,
        )
        .expect("compile");

        // Switch coordinator writer + store into shared mode, then intern enough entries to
        // trigger `grow_live` and leave retired tables behind.
        heap.make_shared();
        for i in 0..64i64 {
            let w = Word::int(i as i32);
            let _ = heap.intern_raw(Kind::Seq, &[w, Word::int((i + 1) as i32)]);
            if store.retired_table_count() > 0 {
                break;
            }
        }
        assert!(store.retired_table_count() > 0, "expected grow_live to retire at least one table");

        let mut walk = Vm::new(&compiled.code, compiled.vars);
        let mut checks = Vm::new(&compiled.code, compiled.vars);
        let mut renamer = Renamer::default();
        let mut view_slot = [Word::FALSE; 1];
        let mut st = ExploreState {
            seen: SeenKeys::new(compiled.vars, compiled.keyed(), compiled.vars),
            state_depth: Vec::new(),
            parent: Vec::new(),
            succ_offsets: vec![0],
            succ_targets: Vec::new(),
            assumptions_failed: Vec::new(),
            invariant_violations: BTreeMap::new(),
            type_violations: BTreeMap::new(),
            step_property_violations: BTreeMap::new(),
            generated: 0,
            deadlocks: 0,
            deadlock_states: Vec::new(),
            truncated: false,
            truncation_reason: None,
            stopped_reason: None,
        };
        let hash_fn = hash::state_words;
        walk.run(&mut heap, &compiled.init, &[], &mut |_heap, state, _emit| {
            let h = hash_fn(state);
            st.seen.insert(state, state, 0, h, &hash_fn);
            st.state_depth.push(1);
            st.parent.push(None);
            Ok(true)
        })
        .expect("init");

        let mut cur = Vec::new();
        let mut out = Vec::new();
        let opts = GraphOptions::default();
        expand_inline_level(
            &compiled,
            &opts,
            &hash_fn,
            &mut st,
            &store,
            true,
            &mut heap,
            &mut walk,
            &mut checks,
            &mut renamer,
            &mut view_slot,
            &mut cur,
            &mut out,
            0,
            1,
            1,
            None,
            Instant::now(),
        )
        .expect("post-parallel inline tail level");

        assert_eq!(store.retired_table_count(), 0);
        assert_eq!(st.state_depth.len(), 2);
    }

    #[test]
    fn in_model_fail_or_stop_and_seen_keys_parity_across_workers() {
        let source = r#"
type Proc;
struct State { stage: 0..=2, x: Int, who: Proc }
impl State {
    action init() -> State {
        any p: Proc, x in 0..=159 {
            State { stage: 0, x: x, who: p }
        }
    }
    action next(self) -> State {
        any p: Proc, k in 0..=2 {
            require self.stage < 2;
            State { stage: self.stage + 1, x: self.x + k, who: p }
        }
    }
    fn c_ok(self) -> Bool { self.x <= 161 }
    fn sc_ok(self, next: State) -> Bool { next.x != self.x + 2 || self.x % 2 == 0 }
    fn v(self) -> (Int, Int) { (self.stage, self.x) }
    fn bad_after_viol(self) -> Bool {
        !(self.stage == 0 && self.x == 10)
    }
    fn crash_after_viol(self) -> Bool {
        if self.stage == 2 && self.x == 150 { 1 / 0 == 0 } else { true }
    }
}
model m {
    type Proc = {p1, p2};
    init = State::init;
    next = State::next;
    constraints = [State::c_ok];
    step_constraints = [State::sc_ok];
    view = State::v;
    invariants = [State::bad_after_viol, State::crash_after_viol];
}
"#;
        let prog = load_spec(source, "m");
        let seq = explore_graph(&prog, &GraphOptions { workers: 1, ..Default::default() })
            .expect("workers=1");
        assert!(seq.stopped_reason.is_some());
        assert!(seq.invariant_violations.contains_key("State::bad_after_viol"));
        for workers in [2, 4, 8] {
            let par = explore_graph(&prog, &GraphOptions { workers, ..Default::default() })
                .unwrap_or_else(|e| panic!("workers={workers}: {e}"));
            assert_same_graph(&seq, &par);
        }
    }
}
