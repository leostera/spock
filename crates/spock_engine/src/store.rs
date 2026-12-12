//! The compound values a check makes, each stored once (hash-consing, RFD0004).
//!
//! An entry is a kind and an array of words: a struct's fields, a set's elements sorted in
//! spock's order ([`crate::order`]), a map's keys and values sorted by key, and so on
//! ([`Kind`]). Interning an array returns the word of the one entry equal to it, so two
//! values are equal exactly when their words are.
//!
//! The index is an open-addressing table like the seen set's: a slot holds 16 bits of the
//! entry's hash and its id. Entries live in per-writer arenas of chunks that never move, so
//! an entry's words stay valid for the store's life. Publishing a slot with Release makes
//! the entry's words visible to a reader that loads it with Acquire.
//!
//! The table grows only when no other thread uses the store ([`Store::grow`]): the search
//! grows it between levels, while its workers wait.

use std::{
    alloc::{Layout, alloc_zeroed, dealloc},
    cell::UnsafeCell,
    sync::{
        Condvar, Mutex, PoisonError,
        atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering},
    },
};

use crate::word::{Tag, Word};

/// What an entry is.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
#[repr(u8)]
pub enum Kind {
    /// An integer too large for a word's payload: `[n]`, its bits.
    Big = 0,
    /// A constructor with a payload: its `Ctor` word, then its fields.
    Data = 1,
    /// A struct or a tuple: its fields in order.
    Tuple = 2,
    /// A set: its elements, sorted in spock's order.
    Set = 3,
    /// A sequence: its elements in order.
    Seq = 4,
    /// A map: its keys and values, alternating, sorted by key.
    Map = 5,
    /// A fixed-width scalar: `[type_code, raw_bits]` (neither is a tagged word).
    BitVec = 6,
    /// A UTF-8 string: `[byte_len, packed_le_u64s...]`.
    String = 7,
    /// A sized floating-point scalar: `[type_code, canonical_bits]`.
    Float = 8,
    /// An exact canonical rational: `[num_bits, den_bits]`.
    Rational = 9,
}

impl Kind {
    const ALL: [Kind; 10] = [
        Kind::Big,
        Kind::Data,
        Kind::Tuple,
        Kind::Set,
        Kind::Seq,
        Kind::Map,
        Kind::BitVec,
        Kind::String,
        Kind::Float,
        Kind::Rational,
    ];

    pub fn tag(self) -> Tag {
        match self {
            Kind::Big => Tag::Big,
            Kind::Data => Tag::Data,
            Kind::Tuple => Tag::Tuple,
            Kind::Set => Tag::Set,
            Kind::Seq => Tag::Seq,
            Kind::Map => Tag::Map,
            Kind::BitVec => Tag::BitVec,
            Kind::String => Tag::String,
            Kind::Float => Tag::Float,
            Kind::Rational => Tag::Rational,
        }
    }
}

/// Words per chunk. A value longer than a chunk gets a chunk of its own.
const CHUNK: usize = 1 << OFFSET_BITS;
/// An id is its writer, its chunk and its offset in the chunk, from the high bits down.
/// Machine code reads entries by them ([`Store::chunk_tables`]). Chunks are smaller in wasm,
/// where a chunk's memory is taken whole when it is made, not page by page as it is used
/// (RFD0011): there 2^13 chunks of 2^16 words make 4 GiB, all that wasm32 has.
pub(crate) const OFFSET_BITS: u32 = if cfg!(target_family = "wasm") { 16 } else { 20 };
pub(crate) const CHUNK_BITS: u32 = if cfg!(target_family = "wasm") { 13 } else { 16 };
/// The log2 of the slots a check's store and seen set start with. They grow as they fill,
/// and in wasm they start small, since a table's memory is taken whole there too.
pub(crate) const FIRST_LOG2: u32 = if cfg!(target_family = "wasm") { 14 } else { 20 };
const CHUNKS: usize = 1 << CHUNK_BITS;
pub(crate) const WRITER_SHIFT: u32 = OFFSET_BITS + CHUNK_BITS;
const ID_BITS: u32 = 48;
const ID_MASK: u64 = (1 << ID_BITS) - 1;
/// An entry's header holds its length in these bits, under its kind.
pub(crate) const LEN_MASK: u64 = (1 << 32) - 1;

#[repr(align(128))]
struct Arena {
    chunks: Box<[AtomicPtr<u64>]>,
    /// Each chunk's length in words, for freeing it.
    sizes: Box<[AtomicUsize]>,
    /// Entries this arena's writer published.
    count: AtomicUsize,
    claimed: AtomicBool,
    /// Where the arena's last writer left off, for the next one: a [`StoreWriter`]'s chunk,
    /// offset and next chunk.
    left: Mutex<(Option<usize>, usize, usize)>,
    /// `true` while this writer is probing `Store::slots` inside `StoreWriter::intern`.
    in_intern: AtomicBool,
}

pub struct Store {
    /// Replaced only by `grow` (or `grow_live`, which quiesces all `in_intern` writers first).
    slots: UnsafeCell<Box<[AtomicU64]>>,
    /// Atomic mirror of `slots.len()`, safe to read outside `in_intern` (e.g. `needs_growth`).
    capacity: AtomicUsize,
    arenas: Box<[Arena]>,
    /// Each arena's table of chunks, by writer, for machine code to read entries without a
    /// call: the tables never move. Wasm has no machine code to read it.
    #[cfg_attr(target_family = "wasm", expect(dead_code, reason = "only machine code reads it"))]
    tables: Box<[*const AtomicPtr<u64>]>,
    /// Set while `grow_live` is quiescing writers and rehashing `slots`.
    growing: AtomicBool,
    grow_mu: Mutex<()>,
    grow_cv: Condvar,
}

// SAFETY: every field but `slots` and `tables` is Sync. `slots` is read through shared
// references, and replaced only by `grow`, whose caller guarantees no other thread uses the
// store meanwhile. `tables` points into `arenas`, which are Sync, and is never written.
unsafe impl Sync for Store {}
// SAFETY: as above; nothing in the store belongs to a thread.
unsafe impl Send for Store {}

/// A table there was no memory for: its length, and what it holds.
#[derive(Clone, Copy, Debug)]
pub struct NoMemory {
    len: usize,
    of: &'static str,
}

impl std::fmt::Display for NoMemory {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "out of memory for a table of {} {}", self.len, self.of)
    }
}

/// A table of `len` zeroed `T`s, which hold `of`, or the memory there wasn't for it. Zeroed
/// pages come from the OS untouched, so a large table costs memory only where it is used.
///
/// # Safety
///
/// Zero is a valid `T`, `T` isn't zero-sized, and `len` isn't 0.
unsafe fn zeroed<T>(len: usize, of: &'static str) -> Result<Box<[T]>, NoMemory> {
    let no = NoMemory { len, of };
    #[cfg(test)]
    if tests::NO_MEMORY.get() == Some(of) {
        return Err(no);
    }
    let layout = Layout::array::<T>(len).map_err(|_| no)?;
    // SAFETY: the layout isn't empty, by the caller's word.
    let ptr = unsafe { alloc_zeroed(layout) }.cast::<T>();
    if ptr.is_null() {
        return Err(no);
    }
    // SAFETY: `ptr` is `len` zeroed `T`s from the global allocator, laid out as an array, and
    // zero is a valid `T`.
    Ok(unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(ptr, len)) })
}

pub(crate) fn zeroed_slots(log2: u32) -> Box<[AtomicU64]> {
    // SAFETY: zero is a valid AtomicU64, which has 8 bytes, and 2^log2 isn't 0.
    unsafe { zeroed(1 << log2, "slots") }.unwrap_or_else(|no| panic!("{no}"))
}

impl Store {
    /// A store with `2^log2` slots and an arena for each of `writers` writers.
    ///
    /// # Panics
    ///
    /// If there's no memory for its tables, which [`Store::try_new`] says instead.
    pub fn new(log2: u32, writers: usize) -> Store {
        Store::try_new(log2, writers).unwrap_or_else(|no| panic!("{no}"))
    }

    /// [`Store::new`], or the table there was no memory for: a system that keeps many trace
    /// sessions may run out of it for a new one's store.
    pub fn try_new(log2: u32, writers: usize) -> Result<Store, NoMemory> {
        assert!(writers > 0 && writers <= 256, "1 to 256 writers");
        // SAFETY: zero is a valid AtomicU64, which has 8 bytes, and 2^log2 isn't 0.
        let slots = unsafe { zeroed(1 << log2, "slots") }?;
        let arena = || {
            Ok(Arena {
                // SAFETY: zero is a null AtomicPtr and a 0 AtomicUsize, neither is zero-sized,
                // and CHUNKS isn't 0.
                chunks: unsafe { zeroed(CHUNKS, "chunks") }?,
                sizes: unsafe { zeroed(CHUNKS, "chunks' sizes") }?,
                count: AtomicUsize::new(0),
                claimed: AtomicBool::new(false),
                left: Mutex::new((None, 0, 0)),
                in_intern: AtomicBool::new(false),
            })
        };
        let arenas = (0..writers).map(|_| arena()).collect::<Result<Box<[Arena]>, _>>()?;
        let tables = arenas.iter().map(|a| a.chunks.as_ptr()).collect();
        Ok(Store {
            slots: UnsafeCell::new(slots),
            capacity: AtomicUsize::new(1usize << log2),
            arenas,
            tables,
            growing: AtomicBool::new(false),
            grow_mu: Mutex::new(()),
            grow_cv: Condvar::new(),
        })
    }

    /// Each writer's table of chunks: an entry with id `id` has its header at word
    /// `id & (2^OFFSET_BITS - 1)` of chunk `(id >> OFFSET_BITS) & (2^CHUNK_BITS - 1)` of
    /// writer `id >> WRITER_SHIFT`, and its words after the header. A reader that has an
    /// entry's id may read the chunk's pointer without Acquire: the id came to it after the
    /// pointer was stored, by a load that did.
    #[cfg_attr(target_family = "wasm", expect(dead_code, reason = "only machine code reads it"))]
    pub(crate) fn chunk_tables(&self) -> *const *const AtomicPtr<u64> {
        self.tables.as_ptr()
    }

    fn slots(&self) -> &[AtomicU64] {
        // SAFETY: `grow` is the only writer of the box, and it runs alone.
        unsafe { &*self.slots.get() }
    }

    /// The writer for arena `writer`, from where its last one left off, so the entries it
    /// appends are where a writer that lived on would put them. Panics if the arena has a
    /// writer now.
    pub fn writer(&self, writer: usize) -> StoreWriter<'_> {
        let arena = &self.arenas[writer];
        let claimed = arena.claimed.swap(true, Ordering::AcqRel);
        assert!(!claimed, "store arena {writer} has a writer already");
        let (chunk, offset, next_chunk) = *arena.left.lock().expect("the arena's position");
        StoreWriter { store: self, writer, chunk, offset, next_chunk }
    }

    /// How many entries the store holds.
    pub fn len(&self) -> usize {
        self.arenas.iter().map(|a| a.count.load(Ordering::Relaxed)).sum()
    }

    pub fn capacity(&self) -> usize {
        self.capacity.load(Ordering::Acquire)
    }

    /// The kind and words of the entry `word` names.
    ///
    /// # Panics
    ///
    /// If `word` names no entry: a Bool, a small integer, an atom or a constructor without a
    /// payload. Its bits would be read as an entry's id, and whatever memory that names as an
    /// entry. The types rule it out, and this makes a mistake about them a panic, which a
    /// check reports, instead of a read of that memory.
    #[inline]
    pub fn get(&self, word: Word) -> (Kind, &[Word]) {
        assert!(word.is_compound(), "a word that names no entry of the store");
        self.entry(word.id())
    }

    /// The words of a compound value.
    #[inline]
    pub fn words(&self, word: Word) -> &[Word] {
        self.get(word).1
    }

    #[inline]
    fn entry(&self, id: u64) -> (Kind, &[Word]) {
        let writer = (id >> WRITER_SHIFT) as usize;
        let chunk = ((id >> OFFSET_BITS) as usize) & (CHUNKS - 1);
        let offset = (id as usize) & (CHUNK - 1);
        let base = self.arenas[writer].chunks[chunk].load(Ordering::Acquire);
        debug_assert!(!base.is_null());
        // SAFETY: `id` came from a published slot (or this writer's own staged entry), so
        // the header and words were written before it was published, and chunks never move.
        unsafe {
            let header = *base.add(offset);
            let kind = Kind::ALL[(header >> 56) as usize];
            let len = (header & LEN_MASK) as usize;
            let words = std::slice::from_raw_parts(base.add(offset + 1).cast::<Word>(), len);
            (kind, words)
        }
    }

    /// Doubles the table until it has `2^log2` slots or more, rehashing every entry on up to
    /// `threads` threads.
    ///
    /// # Safety
    ///
    /// No other thread may use the store while this runs.
    pub unsafe fn grow(&self, log2: u32, threads: usize) {
        if self.slots().len() >= 1 << log2 {
            return;
        }
        let new = zeroed_slots(log2);
        let mask = new.len() - 1;
        let old = self.slots();
        in_parallel(threads, old.len().div_ceil(REHASH_RUN), |run| {
            let end = (run * REHASH_RUN + REHASH_RUN).min(old.len());
            for slot in &old[run * REHASH_RUN..end] {
                let raw = slot.load(Ordering::Relaxed);
                if raw != 0 {
                    let (kind, words) = self.entry(raw & ID_MASK);
                    put_rehashed(&new, mask, entry_hash(kind, words), raw);
                }
            }
        });
        let new_len = new.len();
        // SAFETY: the caller guarantees nothing else reads the slots meanwhile.
        unsafe { *self.slots.get() = new };
        self.capacity.store(new_len, Ordering::Release);
    }

    /// Blocks while another thread is running [`Self::grow_live`].
    fn wait_for_grow(&self) {
        let mut guard = self.grow_mu.lock().expect("store grow lock");
        while self.growing.load(Ordering::Acquire) {
            guard = self.grow_cv.wait(guard).expect("store grow lock");
        }
    }

    /// Safely grows the slot table on demand from inside `StoreWriter::intern`, even while
    /// other writers are actively computing in parallel. Quiesces only active `in_intern`
    /// probes (bounded hash lookups, never VM loops or barriers), so this cannot deadlock.
    fn grow_live(&self, target_log2: u32) {
        let _guard = self.grow_mu.lock().expect("store grow lock");
        if self.slots().len() >= (1usize << target_log2) {
            return;
        }
        self.growing.store(true, Ordering::SeqCst);
        for arena in &self.arenas {
            while arena.in_intern.load(Ordering::SeqCst) {
                std::hint::spin_loop();
            }
        }
        let threads = self.arenas.len().min(8);
        // SAFETY: `growing` is true (blocking new entries into `intern`) and every arena has
        // `in_intern == false`, so no other thread can access `self.slots`.
        unsafe { self.grow(target_log2, threads) };
        self.growing.store(false, Ordering::Release);
        self.grow_cv.notify_all();
    }
}

impl Drop for Store {
    fn drop(&mut self) {
        for arena in &mut self.arenas {
            // An arena's writers make its chunks in order, and the last one left off before
            // chunk `made`. The cells from it on were never written, and macOS brings a page
            // into memory when it is first read: half a MiB an arena, for nothing.
            let (_, _, made) = *arena.left.get_mut().unwrap_or_else(PoisonError::into_inner);
            for (cell, size) in arena.chunks[..made].iter_mut().zip(&mut arena.sizes[..made]) {
                #[cfg(test)]
                tests::READ.set(tests::READ.get() + 1);
                let base = *cell.get_mut();
                if !base.is_null() {
                    let layout = Layout::array::<u64>(*size.get_mut())
                        .expect("`alloc_chunk` allocated this many words, so their layout fits");
                    // SAFETY: `alloc_chunk` allocated `base` with this layout.
                    unsafe { dealloc(base.cast(), layout) };
                }
            }
        }
    }
}

/// Entries or slots one thread rehashes at a time while a table grows.
pub(crate) const REHASH_RUN: usize = 1 << 14;

/// Runs `job` on each of `0..jobs`, on up to `threads` threads, this one included: a table
/// grows while every worker waits, so the waiting cores do the work. A few jobs run here, and
/// all of them where there are no threads (RFD0011).
pub(crate) fn in_parallel(threads: usize, jobs: usize, job: impl Fn(usize) + Sync) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        loop {
            let j = next.fetch_add(1, Ordering::Relaxed);
            if j >= jobs {
                return;
            }
            job(j);
        }
    };
    let threads = threads.min(jobs / 4).max(1);
    if threads == 1 || !crate::threads::THREADS {
        return work();
    }
    std::thread::scope(|s| {
        for _ in 1..threads {
            s.spawn(work);
        }
        work();
    });
}

/// Puts `raw`, whose hash is `hash`, in the first free slot from its own, in a table that
/// several threads fill at once with distinct entries.
pub(crate) fn put_rehashed(slots: &[AtomicU64], mask: usize, hash: u64, raw: u64) {
    let mut i = hash as usize & mask;
    while slots[i].compare_exchange(0, raw, Ordering::Relaxed, Ordering::Relaxed).is_err() {
        i = (i + 1) & mask;
    }
}

/// The right to append to one arena. An arena has at most one at a time, and it borrows its
/// store.
pub struct StoreWriter<'s> {
    store: &'s Store,
    writer: usize,
    /// The chunk small entries go to, once there is one, and the next free word in it.
    chunk: Option<usize>,
    offset: usize,
    next_chunk: usize,
}

impl Drop for StoreWriter<'_> {
    /// Gives the arena back, with where this writer left off.
    fn drop(&mut self) {
        let arena = &self.store.arenas[self.writer];
        *arena.left.lock().expect("the arena's position") =
            (self.chunk, self.offset, self.next_chunk);
        arena.claimed.store(false, Ordering::Release);
    }
}

/// The hash of an entry.
#[inline]
pub fn entry_hash(kind: Kind, words: &[Word]) -> u64 {
    let seed = 0xa076_1d64_78bd_642f ^ ((kind as u64) << 32) ^ words.len() as u64;
    crate::hash::words64(seed, words.len(), |i| words[i].raw())
}

impl<'s> StoreWriter<'s> {
    pub fn store(&self) -> &'s Store {
        self.store
    }

    /// The word of the value `kind` and `words` make, stored once.
    pub fn intern(&mut self, kind: Kind, words: &[Word]) -> Word {
        let hash = entry_hash(kind, words);
        let tag = (hash >> ID_BITS) | 1;
        let store = self.store;
        let arena = &store.arenas[self.writer];
        let mut staged: Option<u64> = None;

        loop {
            if store.growing.load(Ordering::Acquire) {
                store.wait_for_grow();
            }
            arena.in_intern.store(true, Ordering::SeqCst);
            if store.growing.load(Ordering::SeqCst) {
                arena.in_intern.store(false, Ordering::Release);
                store.wait_for_grow();
                continue;
            }

            let slots = store.slots();
            let mask = slots.len() - 1;
            let mut i = hash as usize & mask;
            let mut probes = 0usize;
            let mut need_grow = false;

            let result = loop {
                let mut slot = slots[i].load(Ordering::Acquire);
                if slot == 0 {
                    let id = *staged.get_or_insert_with(|| self.stage(kind, words));
                    match slots[i].compare_exchange(
                        0,
                        (tag << ID_BITS) | id,
                        Ordering::AcqRel,
                        Ordering::Acquire,
                    ) {
                        Ok(_) => {
                            self.commit(words.len());
                            let prev = arena.count.fetch_add(1, Ordering::Relaxed);
                            if (prev & 0xfff) == 0xfff && store.len() * 2 > slots.len() {
                                need_grow = true;
                            }
                            break Some(Word::compound(kind.tag(), id));
                        }
                        Err(winner) => slot = winner,
                    }
                }
                if slot >> ID_BITS == tag {
                    let id = slot & ID_MASK;
                    let (k, w) = store.entry(id);
                    if k == kind && w == words {
                        if let Some(staged) = staged.take() {
                            self.abandon(staged);
                        }
                        break Some(Word::compound(kind.tag(), id));
                    }
                }
                i = (i + 1) & mask;
                probes += 1;
                if probes >= (mask >> 1).max(1) || (probes >= 256 && store.len() * 2 > slots.len())
                {
                    need_grow = true;
                    break None;
                }
            };

            let target_log2 = slots.len().trailing_zeros() + 1;
            arena.in_intern.store(false, Ordering::Release);

            if need_grow {
                store.grow_live(target_log2);
            }
            if let Some(word) = result {
                return word;
            }
        }
    }

    /// Writes an entry where the next one goes, unpublished, and returns its id.
    fn stage(&mut self, kind: Kind, words: &[Word]) -> u64 {
        let need = words.len() + 1;
        let arena = &self.store.arenas[self.writer];
        let (chunk, offset) = if need > CHUNK {
            // A chunk of its own.
            (self.alloc_chunk(need), 0)
        } else {
            let chunk = match self.chunk {
                Some(chunk) if self.offset + need <= CHUNK => chunk,
                _ => {
                    let chunk = self.alloc_chunk(CHUNK);
                    self.chunk = Some(chunk);
                    self.offset = 0;
                    chunk
                }
            };
            (chunk, self.offset)
        };
        let base = arena.chunks[chunk].load(Ordering::Relaxed);
        // SAFETY: only this writer writes its arena, at words no published id names yet,
        // and the chunk has room for the header and the words.
        unsafe {
            *base.add(offset) = ((kind as u64) << 56) | words.len() as u64;
            std::ptr::copy_nonoverlapping(
                words.as_ptr().cast::<u64>(),
                base.add(offset + 1),
                words.len(),
            );
        }
        ((self.writer as u64) << WRITER_SHIFT) | ((chunk as u64) << OFFSET_BITS) | offset as u64
    }

    /// Keeps the entry just staged.
    fn commit(&mut self, len: usize) {
        if len < CHUNK {
            self.offset += len + 1;
        }
    }

    /// Forgets an entry staged but found already there. A small entry is overwritten by the
    /// next one. A large value's chunk of its own stays unused until the store is dropped.
    fn abandon(&mut self, _id: u64) {}

    fn alloc_chunk(&mut self, words: usize) -> usize {
        let chunk = self.next_chunk;
        assert!(chunk < CHUNKS, "store arena {} is full", self.writer);
        self.next_chunk += 1;
        let layout = Layout::array::<u64>(words).expect("a chunk this size");
        // SAFETY: the layout isn't empty.
        let base = unsafe { alloc_zeroed(layout) }.cast::<u64>();
        assert!(!base.is_null(), "out of memory for a chunk of {words} words");
        let arena = &self.store.arenas[self.writer];
        arena.sizes[chunk].store(words, Ordering::Relaxed);
        arena.chunks[chunk].store(base, Ordering::Release);
        chunk
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! {
        /// The table this thread's stores find no memory for, by what it holds.
        pub(crate) static NO_MEMORY: Cell<Option<&'static str>> = const { Cell::new(None) };
        /// How many cells of their chunk tables this thread's stores read as they drop.
        pub(crate) static READ: Cell<usize> = const { Cell::new(0) };
    }

    #[test]
    fn a_store_with_no_memory_for_a_table_says_which() {
        // 2^61 slots take 16 EiB, more than an address space holds.
        let no = Store::try_new(61, 1).err().expect("no memory for 16 EiB");
        assert_eq!(no.to_string(), format!("out of memory for a table of {} slots", 1u64 << 61));
        for (table, len) in [("slots", 256), ("chunks", CHUNKS), ("chunks' sizes", CHUNKS)] {
            NO_MEMORY.set(Some(table));
            let no = Store::try_new(8, 2).err().expect("no memory");
            NO_MEMORY.set(None);
            assert_eq!(no.to_string(), format!("out of memory for a table of {len} {table}"));
        }
        let store = Store::try_new(8, 1).expect("memory");
        assert_eq!(store_one(&store), store_one(&store));
        assert_eq!(store.len(), 1);
    }

    /// The word of `[1]` in `store`.
    fn store_one(store: &Store) -> Word {
        store.writer(0).intern(Kind::Seq, &[Word::int(1)])
    }

    #[test]
    fn a_dropped_store_reads_only_the_chunks_it_made() {
        let store = Store::new(8, 2);
        store_one(&store);
        READ.set(0);
        drop(store);
        assert_eq!(READ.get(), 1, "one chunk made, of {CHUNKS} in each of two arenas");
    }

    #[test]
    fn equal_values_get_one_word() {
        let store = Store::new(8, 1);
        let mut w = store.writer(0);
        let a = w.intern(Kind::Seq, &[Word::int(1), Word::int(2)]);
        let b = w.intern(Kind::Seq, &[Word::int(1), Word::int(2)]);
        let c = w.intern(Kind::Set, &[Word::int(1), Word::int(2)]);
        assert_eq!(a, b);
        assert_ne!(a, c, "the kind is part of the value");
        assert_eq!(store.get(a), (Kind::Seq, &[Word::int(1), Word::int(2)][..]));
        assert_eq!(store.len(), 2);
    }

    #[test]
    fn a_writer_taken_again_appends_where_the_last_one_left_off() {
        let values: Vec<Vec<Word>> = (0..40).map(|i| vec![Word::int(i), Word::TRUE]).collect();
        let big: Vec<Word> = (0..(CHUNK as i32 + 5)).map(Word::int).collect();
        let all = |store: &Store, split: usize| {
            let mut words = Vec::new();
            let mut w = store.writer(0);
            for (i, v) in values.iter().enumerate() {
                if i == split {
                    // A writer given back and taken again, as a trace session takes one for
                    // each event.
                    drop(w);
                    w = store.writer(0);
                }
                words.push(w.intern(Kind::Seq, v));
                if i == 20 {
                    words.push(w.intern(Kind::Seq, &big));
                }
            }
            words
        };
        let (one, two) = (Store::new(8, 1), Store::new(8, 1));
        assert_eq!(all(&one, usize::MAX), all(&two, 10), "the same words, one writer or two");
        let three = Store::new(8, 1);
        assert_eq!(all(&one, usize::MAX), all(&three, 21), "after a chunk of its own too");
    }

    #[test]
    #[should_panic(expected = "has a writer already")]
    fn an_arena_has_one_writer_at_a_time() {
        let store = Store::new(8, 1);
        let _w = store.writer(0);
        let _again = store.writer(0);
    }

    #[test]
    fn a_large_value_gets_a_chunk_of_its_own() {
        let store = Store::new(8, 1);
        let mut w = store.writer(0);
        let big: Vec<Word> = (0..(CHUNK as i32 + 5)).map(Word::int).collect();
        let small = w.intern(Kind::Seq, &[Word::TRUE]);
        let a = w.intern(Kind::Seq, &big);
        assert_eq!(w.intern(Kind::Seq, &big), a);
        assert_eq!(store.words(a).len(), big.len());
        assert_eq!(store.words(small), &[Word::TRUE]);
    }

    #[test]
    fn a_small_value_after_a_large_one_gets_its_own_chunk() {
        let store = Store::new(8, 1);
        let mut w = store.writer(0);
        let big: Vec<Word> = (0..(CHUNK as i32 + 5)).map(Word::int).collect();
        let a = w.intern(Kind::Seq, &big);
        let small = w.intern(Kind::Seq, &[Word::TRUE]);
        assert_eq!(store.words(a), &big[..], "the small value didn't overwrite the large one");
        assert_eq!(store.words(small), &[Word::TRUE]);
    }

    #[test]
    fn threads_filling_a_table_at_once_lose_no_entry_that_collides() {
        // Every entry starts probing at slot 0, so the threads race for the same slots.
        let slots = zeroed_slots(14);
        let mask = slots.len() - 1;
        std::thread::scope(|s| {
            for t in 0..8u64 {
                let slots = &slots;
                s.spawn(move || {
                    for i in 0..1_000 {
                        put_rehashed(slots, mask, 0, t << 32 | (i + 1));
                    }
                });
            }
        });
        let mut found: Vec<u64> =
            slots.iter().map(|s| s.load(Ordering::Relaxed)).filter(|r| *r != 0).collect();
        found.sort_unstable();
        let mut put: Vec<u64> =
            (0..8u64).flat_map(|t| (1..=1_000).map(move |i| t << 32 | i)).collect();
        put.sort_unstable();
        assert_eq!(found, put);
    }

    #[test]
    fn growing_on_several_threads_keeps_every_value() {
        let store = Store::new(20, 1);
        let mut w = store.writer(0);
        let n = 300_000;
        let words: Vec<Word> =
            (0..n).map(|i| w.intern(Kind::Seq, &[Word::int(i), Word::int(-i)])).collect();
        // SAFETY: nothing else uses the store.
        unsafe { store.grow(21, 4) };
        assert_eq!(store.capacity(), 1 << 21);
        for (i, word) in words.iter().enumerate() {
            let i = i as i32;
            assert_eq!(w.intern(Kind::Seq, &[Word::int(i), Word::int(-i)]), *word);
        }
        assert_eq!(store.len(), n as usize);
    }

    #[test]
    fn growing_keeps_every_value() {
        let store = Store::new(4, 1);
        let mut w = store.writer(0);
        let words: Vec<Word> =
            (0..6).map(|i| w.intern(Kind::Seq, &[Word::int(i), Word::int(i * 7)])).collect();
        // SAFETY: nothing else uses the store.
        unsafe { store.grow(12, 1) };
        assert_eq!(store.capacity(), 1 << 12);
        for (i, word) in words.iter().enumerate() {
            let i = i as i32;
            assert_eq!(w.intern(Kind::Seq, &[Word::int(i), Word::int(i * 7)]), *word);
        }
        assert_eq!(store.len(), 6);
    }

    #[test]
    fn writers_racing_store_each_value_once() {
        let store = Store::new(16, 8);
        let words: Vec<Vec<Word>> = std::thread::scope(|s| {
            let handles: Vec<_> = (0..8)
                .map(|t| {
                    let store = &store;
                    s.spawn(move || {
                        let mut w = store.writer(t);
                        (0..2000)
                            .map(|i| {
                                let k = (i * 7919 + t as i32 * 104_729) % 2000;
                                (k, w.intern(Kind::Set, &[Word::int(k), Word::int(-k)]))
                            })
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    let mut v = h.join().unwrap();
                    v.sort_by_key(|(k, _)| *k);
                    v.into_iter().map(|(_, w)| w).collect()
                })
                .collect()
        });
        assert_eq!(store.len(), 2000);
        for other in &words[1..] {
            assert_eq!(other, &words[0], "every writer got the same words");
        }
    }
}
