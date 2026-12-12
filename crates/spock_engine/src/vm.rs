//! Runs compiled code (RFD0004): the machine code Cranelift makes of it ([`native`]), or
//! the VM's loop ([`Vm::exec`]), where no code may be made at run time (RFD0011).
//!
//! An instruction means the same on both because both do it with the same functions: the
//! loop calls them, and machine code calls them through its helpers. What machine code does
//! inline, such as moves, jumps and loops, the loop does in a line, and machine code's fast
//! paths must agree with the functions they skip. `tests/backends.rs` compares the backends
//! on the models in `specs/`, and `redteam/engine/backend_diff.py` on every one in full.

#[cfg(not(target_family = "wasm"))]
mod native;

#[cfg(not(target_family = "wasm"))]
pub(crate) use native::Native;

use crate::{
    code::*,
    layout::Domain,
    rt::{Arith, Error, Heap, MAX_ELEMENTS, Result, SetOp},
    split::{Enter, Splitter},
    word::Word,
};

/// Machine code, which wasm can't make: there the loop runs everything.
#[cfg(target_family = "wasm")]
pub(crate) enum Native {}

#[cfg(target_family = "wasm")]
impl Native {
    fn run<'c, 's>(
        &self,
        _: &mut Vm<'c, 's>,
        _: &mut Heap<'s>,
        _: usize,
        _: &[Word],
        _: Sink<'_, 's>,
        _: usize,
    ) -> Result<bool> {
        match *self {}
    }
}

/// The map fields of a state that hold a key outside their slots, each held whole. The
/// state is outside its types then (`crate::layout`).
struct Overflow {
    fields: Vec<Option<Word>>,
    /// Whether any field may be held whole: false on the fast path.
    any: bool,
}

impl Overflow {
    fn new(fields: usize) -> Overflow {
        Overflow { fields: vec![None; fields], any: false }
    }

    #[inline]
    fn get(&self, field: u32) -> Option<Word> {
        if self.any { self.fields[field as usize] } else { None }
    }

    fn set(&mut self, field: u32, map: Option<Word>) {
        if map.is_some() || self.any {
            self.fields[field as usize] = map;
            self.any |= map.is_some();
        }
    }

    #[inline]
    fn clear(&mut self) {
        if self.any {
            self.fields.fill(None);
            self.any = false;
        }
    }

    /// The fields held whole, if any are.
    fn fields(&self) -> Option<&[Option<Word>]> {
        (self.any && self.fields.iter().any(Option::is_some)).then_some(&self.fields[..])
    }
}

/// Where the VM hands each state it emits, with what made it. It returns whether to go on.
pub(crate) type Sink<'a, 's> =
    &'a mut dyn FnMut(&mut Heap<'s>, &[Word], Emitted<'_>) -> Result<bool>;

/// What made an emitted state.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Emitted<'o> {
    /// Where it was emitted: `code.sites[site]`.
    pub site: u32,
    /// Its position among `init`'s states, when `init` is split among workers; 0 otherwise.
    pub pos: u64,
    /// For a state outside its types, whose map field holds a key its slots don't: each
    /// field's whole map, for the fields that do.
    pub overflow: Option<&'o [Option<Word>]>,
    /// The registers, which hold the arguments of the action that emitted it
    /// (`code.sites[site].args`).
    pub regs: &'o [Word],
}

/// How deep recursive calls may go before it is an error (RFD0001).
pub(crate) const MAX_DEPTH: usize = 100_000;

/// A loop's place in what it goes over: a store entry's words, or small integers from `lo`.
/// Machine code steps through it at these offsets ([`native`]).
#[repr(C)]
struct Iter<'s> {
    pos: usize,
    n: usize,
    /// The words gone over, or null for small integers.
    words: *const Word,
    /// The first small integer, when `words` is null.
    lo: i64,
    _words: std::marker::PhantomData<&'s [Word]>,
}

impl<'s> Iter<'s> {
    fn empty() -> Self {
        Iter::range(0, 0)
    }

    fn slice(words: &'s [Word]) -> Self {
        let _words = std::marker::PhantomData;
        Iter { pos: 0, n: words.len(), words: words.as_ptr(), lo: 0, _words }
    }

    /// The `n` small integers from `lo`, every one of which is small.
    fn range(lo: i64, n: usize) -> Self {
        let _words = std::marker::PhantomData;
        Iter { pos: 0, n, words: std::ptr::null(), lo, _words }
    }

    /// The next word, as machine code's `IterNext` steps: a store entry's next word, or the
    /// next small integer.
    #[inline]
    fn next(&mut self) -> Option<Word> {
        if self.pos == self.n {
            return None;
        }
        let i = self.pos;
        self.pos += 1;
        Some(if self.words.is_null() {
            Word::small(self.lo + i as i64).expect("a small integer")
        } else {
            // SAFETY: `words` holds `n` words of a store entry, which lives as long as `'s`.
            unsafe { *self.words.add(i) }
        })
    }
}

/// A call: where to return, and, for a call to a function already running, the running
/// call's values the new one's body overwrites.
struct Frame<'s> {
    func: u32,
    ret: usize,
    dst: Reg,
    saved: Option<Saved<'s>>,
}

/// A function's registers, loops and builders, of a call another call to it interrupts.
struct Saved<'s> {
    regs: Vec<Word>,
    iters: Vec<Iter<'s>>,
    builders: Vec<Builder>,
}

/// The words a `BuildStart` to `BuildFinish` collects. Machine code pushes a word itself
/// while there is room, at these fields' offsets: the words are `buf`'s, whose first `len`
/// are written, and whose own length stays 0 but while [`Builder::with_words`] runs. `cap`
/// is `buf`'s capacity, or less for a builder that may hold no more words
/// ([`Vm::build_room`]).
#[repr(C)]
pub(crate) struct Builder {
    ptr: *mut Word,
    len: usize,
    cap: usize,
    buf: Vec<Word>,
}

// SAFETY: `ptr` points into `buf`, which the builder owns.
unsafe impl Send for Builder {}

impl Default for Builder {
    fn default() -> Self {
        let mut buf = Vec::new();
        Builder { ptr: buf.as_mut_ptr(), len: 0, cap: buf.capacity(), buf }
    }
}

impl Builder {
    /// Forgets the words pushed, as machine code's `BuildStart` does.
    fn clear(&mut self) {
        self.len = 0;
    }

    /// Whether the next word needs room made for it first.
    #[inline]
    fn full(&self) -> bool {
        self.len == self.cap
    }

    /// Puts `w` after the words pushed. The builder isn't full.
    #[inline]
    fn put(&mut self, w: Word) {
        debug_assert!(self.len < self.cap);
        // SAFETY: `len` is below `cap`, which is at most `buf`'s capacity.
        unsafe { self.ptr.add(self.len).write(w) };
        self.len += 1;
    }

    /// Makes room for more words, up to `max` in all. The builder holds fewer.
    fn grow(&mut self, max: usize) {
        let more = self.len.max(8).min(max - self.len);
        self.with_words(|words| words.reserve(more));
        self.cap = self.cap.min(max);
    }

    /// The words pushed.
    fn words(&self) -> &[Word] {
        // SAFETY: the first `len` words of `buf` are written.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }

    /// Runs `f` on the words pushed, as a vector it may change.
    fn with_words<R>(&mut self, f: impl FnOnce(&mut Vec<Word>) -> R) -> R {
        // SAFETY: the first `len` words of `buf` are written, and words need no drop.
        unsafe { self.buf.set_len(self.len) };
        let r = f(&mut self.buf);
        self.len = self.buf.len();
        self.ptr = self.buf.as_mut_ptr();
        self.cap = self.buf.capacity();
        // SAFETY: as above.
        unsafe { self.buf.set_len(0) };
        r
    }
}

pub(crate) struct Vm<'c, 's> {
    code: &'c Code,
    pub regs: Vec<Word>,
    iters: Vec<Iter<'s>>,
    /// How many times each loop has started: a value cached in a loop's iterations is good
    /// until it starts again.
    epochs: Vec<u64>,
    builders: Vec<Builder>,
    stack: Vec<u32>,
    frames: Vec<Frame<'s>>,
    /// How many of the frames are calls to each function.
    running: Vec<u32>,
    args: Vec<Word>,
    /// The state being built, or the next state of a step being checked.
    pub next: Vec<Word>,
    /// The map fields of the next state that hold a key outside their slots.
    next_overflow: Overflow,
    /// The same for the current state, when checking a state outside its types.
    cur_overflow: Overflow,
    /// When running `init` on several workers: which of its units are this worker's.
    pub split: Option<Splitter<'c>>,
}

impl<'c, 's> Vm<'c, 's> {
    /// A machine for `code`, over states of `vars` words.
    pub fn new(code: &'c Code, vars: usize) -> Self {
        let mut regs = vec![Word::FALSE; code.regs as usize];
        for (reg, w) in &code.consts {
            regs[*reg as usize] = *w;
        }
        Vm {
            code,
            regs,
            iters: (0..code.iters).map(|_| Iter::empty()).collect(),
            epochs: vec![0; code.iters as usize],
            builders: (0..code.builders).map(|_| Builder::default()).collect(),
            stack: Vec::with_capacity(64),
            frames: Vec::new(),
            running: vec![0; code.functions.len()],
            args: Vec::new(),
            next: vec![Word::FALSE; vars],
            next_overflow: Overflow::new(code.layout.fields.len()),
            cur_overflow: Overflow::new(code.layout.fields.len()),
            split: None,
        }
    }

    /// Runs the code at `entry` in the current state `cur`. Returns `false` if `emit` stopped
    /// it.
    pub fn run(
        &mut self,
        heap: &mut Heap<'s>,
        entry: &Entry,
        cur: &[Word],
        emit: Sink<'_, 's>,
    ) -> Result<bool> {
        let base = self.stack.len();
        let code = self.code;
        let pc = code.pos(entry.at);
        let r = match &code.native {
            Some(native) => native.run(self, heap, pc, cur, emit, base),
            None => self.exec(heap, pc, cur, emit, base),
        };
        self.stack.truncate(base);
        for frame in self.frames.drain(..) {
            self.running[frame.func as usize] -= 1;
        }
        r
    }

    /// Calls function `func` with the arguments at `args`, to return to `ret` with the result
    /// in `dst`, and returns where its body starts. Only a function's own body uses its
    /// registers, loops and builders, so they are kept for its return only when the function
    /// is already running: a recursive call.
    pub(crate) fn enter(&mut self, func: u32, args: u32, dst: Reg, ret: usize) -> usize {
        let code = self.code;
        let f = &code.functions[func as usize];
        self.args.clear();
        for i in 0..f.params.len() {
            self.args.push(self.regs[code.args[args as usize + i] as usize]);
        }
        let saved = (self.running[func as usize] > 0).then(|| {
            let (r, i, b) = (f.regs, f.iters, f.builders);
            Saved {
                regs: self.regs[r.0 as usize..r.1 as usize].to_vec(),
                iters: (i.0..i.1)
                    .map(|i| std::mem::replace(&mut self.iters[i as usize], Iter::empty()))
                    .collect(),
                builders: (b.0..b.1)
                    .map(|b| std::mem::take(&mut self.builders[b as usize]))
                    .collect(),
            }
        });
        self.running[func as usize] += 1;
        self.frames.push(Frame { func, ret, dst, saved });
        for (p, v) in f.params.iter().zip(&self.args) {
            self.regs[*p as usize] = *v;
        }
        code.pos(f.at)
    }

    /// `CallFn`: [`Vm::enter`], unless the calls already go [`MAX_DEPTH`] deep.
    fn call_fn(&mut self, func: u32, args: u32, dst: Reg, ret: usize) -> Result<usize> {
        if self.frames.len() >= MAX_DEPTH {
            return Err(Error::new(format!("a recursion deeper than {MAX_DEPTH} calls")));
        }
        Ok(self.enter(func, args, dst, ret))
    }

    /// `Ret`: where to return to, or `None` when the run returns, its subroutine stack back
    /// at `base`.
    fn ret(&mut self, base: usize) -> Option<u32> {
        if self.stack.len() == base {
            return None;
        }
        Some(self.stack.pop().expect("a return address"))
    }

    /// `Fail`: the instruction's error.
    fn fail(&self, message: u32) -> Error {
        Error::new(self.code.messages[message as usize].clone())
    }

    /// `Fresh`: the next state holds no map field whole.
    fn fresh(&mut self) {
        self.next_overflow.clear();
    }

    /// `Split`: whether this worker runs the iteration of loop `it` that starts, when `init`
    /// is split among workers; it runs every one otherwise.
    fn split(&mut self, it: u32, nested: bool) -> Enter {
        let n = self.iters[it as usize].n;
        match &mut self.split {
            Some(split) => split.enter(n, nested),
            None => Enter::Run,
        }
    }

    /// `Unsplit`: the iteration `Split` entered is done.
    fn unsplit(&mut self) {
        if let Some(split) = &mut self.split {
            split.leave();
        }
    }

    /// `Emit`, once the slots of its mask are copied: hands the next state to `emit`.
    /// Returns `false` if the sink or the split stopped the run.
    fn emit(&mut self, heap: &mut Heap<'s>, site: u32, emit: Sink<'_, 's>) -> Result<bool> {
        let mut pos = 0;
        if let Some(split) = &mut self.split {
            match split.emit() {
                Ok(p) => pos = p,
                Err(Enter::Skip) => return Ok(true),
                Err(_) => return Ok(false),
            }
        }
        let overflow = self.next_overflow.fields();
        emit(heap, &self.next, Emitted { site, pos, overflow, regs: &self.regs })
    }

    /// `IterRange`: loop `it` goes over `lo..=hi` (`inclusive`) or `lo..hi`, as small
    /// integers when both ends are, and as the set's words otherwise.
    fn iter_range(
        &mut self,
        heap: &mut Heap<'s>,
        it: u32,
        lo: Word,
        hi: Word,
        inclusive: bool,
    ) -> Result<()> {
        self.epochs[it as usize] += 1;
        let iter = match (lo.as_small(), hi.as_small()) {
            (Some(l), Some(h)) => {
                let n = if inclusive {
                    if h < l { 0 } else { (h - l + 1) as usize }
                } else if h <= l {
                    0
                } else {
                    (h - l) as usize
                };
                Iter::range(l, n)
            }
            _ => {
                let set = if inclusive { heap.range(lo, hi)? } else { heap.range_excl(lo, hi)? };
                Iter::slice(heap.store.words(set))
            }
        };
        self.iters[it as usize] = iter;
        Ok(())
    }

    /// `IterMaps`: loop `it` goes over the indices `0..|vals|^|keys|` of `maps(keys, vals)`.
    fn iter_maps(&mut self, heap: &Heap<'s>, it: u32, keys: Word, vals: Word) -> Result<()> {
        self.epochs[it as usize] += 1;
        let n = heap.maps_count(keys, vals)?;
        self.iters[it as usize] = Iter::range(0, n);
        Ok(())
    }

    /// `IterSubsets`: loop `it` goes over the indices `0..2^|src|` of `src.subsets()`.
    fn iter_subsets(&mut self, heap: &Heap<'s>, it: u32, src: Word) -> Result<()> {
        self.epochs[it as usize] += 1;
        let n = heap.subsets_count(src)?;
        self.iters[it as usize] = Iter::range(0, n);
        Ok(())
    }

    /// `BuildPush`: `w` goes after the words builder `b` holds.
    #[inline]
    fn build_push(&mut self, heap: &Heap<'s>, b: u32, w: Word) -> Result<()> {
        if self.builders[b as usize].full() {
            self.build_room(heap, b)?;
        }
        self.builders[b as usize].put(w);
        Ok(())
    }

    /// Room for a word in builder `b`, which is full.
    ///
    /// A builder whose loops no collection bounds (`Code::limited`) holds at most
    /// [`MAX_WORDS`] words. When it has that many, a set drops its duplicates, and goes on if
    /// what is left is a set the runtime builds, of [`MAX_ELEMENTS`] elements at most: so a
    /// set is refused exactly when it has more, however many times its loops ran, and the
    /// builder's memory stays bounded. A map's keys are distinct as they come, so it is
    /// refused at the key after [`MAX_ELEMENTS`].
    #[cold]
    fn build_room(&mut self, heap: &Heap<'s>, b: u32) -> Result<()> {
        let builder = &mut self.builders[b as usize];
        let Some(kind) = self.code.limited[b as usize] else {
            builder.grow(usize::MAX);
            return Ok(());
        };
        if builder.len >= MAX_WORDS {
            let too_many_already = match kind {
                Build::Set => {
                    builder.with_words(|words| heap.distinct(words));
                    builder.cap = builder.cap.min(MAX_WORDS);
                    builder.len > MAX_ELEMENTS
                }
                // The word to push is a key past the last a map may have.
                _ => true,
            };
            if too_many_already {
                return Err(too_many(kind));
            }
        }
        if builder.full() {
            builder.grow(MAX_WORDS);
        }
        Ok(())
    }

    /// `BuildFinish`: what builder `b` holds, as a `kind`.
    fn build_finish(&mut self, heap: &mut Heap<'s>, b: u32, kind: Build) -> Result<Word> {
        let limited = self.code.limited[b as usize].is_some();
        build(heap, kind, &mut self.builders[b as usize], limited)
    }

    /// `StackMark`: the subroutine stack's depth, as a word.
    fn stack_mark(&self) -> Word {
        Word::int(self.stack.len() as i32)
    }

    /// `StackReset`: the subroutine stack back at the depth `StackMark` gave.
    fn stack_reset(&mut self, depth: Word) {
        let depth = depth.as_small().expect("a stack depth");
        self.stack.truncate(depth as usize);
    }

    /// Returns from the last call with the result in `src`, and returns where to go on.
    pub(crate) fn leave(&mut self, src: Reg) -> usize {
        let v = self.regs[src as usize];
        let frame = self.frames.pop().expect("a frame");
        self.running[frame.func as usize] -= 1;
        if let Some(saved) = frame.saved {
            let f = &self.code.functions[frame.func as usize];
            let (r, i, b) = (f.regs, f.iters, f.builders);
            self.regs[r.0 as usize..r.1 as usize].copy_from_slice(&saved.regs);
            for (k, iter) in (i.0..i.1).zip(saved.iters) {
                self.iters[k as usize] = iter;
            }
            for (k, builder) in (b.0..b.1).zip(saved.builders) {
                self.builders[k as usize] = builder;
            }
        }
        self.regs[frame.dst as usize] = v;
        frame.ret
    }

    /// Whether a check holds: in `cur`, or on the step from `cur` to `next`.
    pub fn holds(
        &mut self,
        heap: &mut Heap<'s>,
        entry: &Entry,
        cur: &[Word],
        next: Option<&[Word]>,
    ) -> Result<bool> {
        if let Some(next) = next {
            self.next.copy_from_slice(next);
        }
        self.run(heap, entry, cur, &mut |_, _, _| Ok(true))?;
        Ok(heap.as_bool(self.regs[entry.result as usize]))
    }

    /// The value of `param` with `args` in its parameters: in `cur`, or on the step from `cur`
    /// to `next`. A domain reads no state; `cur` is then any state.
    pub fn value_with(
        &mut self,
        heap: &mut Heap<'s>,
        param: &Param,
        args: &[Word],
        cur: &[Word],
        next: Option<&[Word]>,
    ) -> Result<Word> {
        if let Some(next) = next {
            self.next.copy_from_slice(next);
        }
        for (reg, arg) in param.params.iter().zip(args) {
            self.regs[*reg as usize] = *arg;
        }
        self.run(heap, &param.entry, cur, &mut |_, _, _| Ok(true))?;
        Ok(self.regs[param.entry.result as usize])
    }

    /// The slots of the map field `field`, and its keys.
    #[inline]
    fn map_field(&self, field: u32) -> (std::ops::Range<usize>, &'c Domain) {
        let layout = &self.code.layout;
        let f = layout.fields[field as usize];
        let domain = &layout.domains[f.keys.expect("a map field with a slot per key") as usize];
        let start = f.slot as usize;
        (start..start + domain.keys.len(), domain)
    }

    /// The map field `field` of the state `src`, if it holds a key outside its slots.
    #[inline]
    fn overflowed(&self, src: Src, field: u32) -> Option<Word> {
        match src {
            Src::Cur => self.cur_overflow.get(field),
            Src::Next => self.next_overflow.get(field),
        }
    }

    /// The slots of the state `src`.
    #[inline]
    fn state<'v>(&'v self, cur: &'v [Word], src: Src) -> &'v [Word] {
        match src {
            Src::Cur => cur,
            Src::Next => &self.next,
        }
    }

    fn get_slot(&self, heap: &Heap, cur: &[Word], src: Src, field: u32, key: Word) -> Result<Word> {
        if let Some(map) = self.overflowed(src, field) {
            return heap.get(map, key);
        }
        let (slots, domain) = self.map_field(field);
        match domain.index(heap.store, key).map(|i| self.state(cur, src)[slots.start + i]) {
            Some(w) if w != Word::ABSENT => Ok(w),
            _ => Err(Error::new("the key isn't in the map")),
        }
    }

    fn has_slot(&self, heap: &Heap, cur: &[Word], src: Src, field: u32, key: Word) -> bool {
        if let Some(map) = self.overflowed(src, field) {
            return heap.has_key(map, key);
        }
        let (slots, domain) = self.map_field(field);
        let state = self.state(cur, src);
        domain.index(heap.store, key).is_some_and(|i| state[slots.start + i] != Word::ABSENT)
    }

    fn put_slot(&mut self, heap: &mut Heap, field: u32, key: Word, v: Word) {
        if let Some(map) = self.next_overflow.get(field) {
            let map = heap.put(map, key, v);
            self.next_overflow.set(field, Some(map));
            return;
        }
        let (slots, domain) = self.map_field(field);
        match domain.index(heap.store, key) {
            Some(i) => self.next[slots.start + i] = v,
            None => {
                // A key outside the slots: the state is outside its types, and this field is
                // kept as a whole map while it is built.
                let map = domain.map(heap, &self.next[slots]);
                let map = heap.put(map, key, v);
                self.next_overflow.set(field, Some(map));
            }
        }
    }

    fn load_field(&self, heap: &mut Heap, cur: &[Word], src: Src, field: u32) -> Word {
        if let Some(map) = self.overflowed(src, field) {
            return map;
        }
        let (slots, domain) = self.map_field(field);
        domain.map(heap, &self.state(cur, src)[slots])
    }

    fn store_map_at(&mut self, heap: &mut Heap<'s>, field: u32, keys: Word, vals: Word, idx: Word) {
        let (slots, domain) = self.map_field(field);
        let ks = heap.store.words(keys);
        if ks == domain.keys.as_slice() {
            let vs = heap.store.words(vals);
            let base = vs.len() as u64;
            let mut rem = heap.as_int(idx) as u64;
            for i in (0..ks.len()).rev() {
                let d = (rem % base) as usize;
                rem /= base;
                self.next[slots.start + i] = vs[d];
            }
            self.next_overflow.set(field, None);
        } else {
            let map = heap.map_at(keys, vals, idx);
            self.store_field(heap, field, map);
        }
    }

    fn store_field(&mut self, heap: &mut Heap, field: u32, map: Word) {
        let (slots, domain) = self.map_field(field);
        let fits = domain.spread(heap.store, map, &mut self.next[slots]);
        self.next_overflow.set(field, (!fits).then_some(map));
    }

    /// Runs `f` with the map fields in `overflow`, which hold a key outside their slots, read
    /// whole in the state `src`: to check a state outside its types.
    pub fn with_overflow<T>(
        &mut self,
        src: Src,
        overflow: &[Option<Word>],
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let table = match src {
            Src::Cur => &mut self.cur_overflow,
            Src::Next => &mut self.next_overflow,
        };
        for (field, map) in overflow.iter().enumerate() {
            table.set(field as u32, *map);
        }
        let result = f(self);
        self.cur_overflow.clear();
        self.next_overflow.clear();
        result
    }

    /// Runs the code from instruction `pc` in the current state `cur`, the subroutine stack at
    /// `base`: what machine code does, an instruction at a time. Returns `false` if `emit`
    /// stopped it.
    ///
    /// Every field of every instruction is named, so a new instruction or a new field doesn't
    /// build until the loop does it too.
    fn exec(
        &mut self,
        heap: &mut Heap<'s>,
        mut pc: usize,
        cur: &[Word],
        emit: Sink<'_, 's>,
        base: usize,
    ) -> Result<bool> {
        let code = self.code;
        loop {
            let at = pc;
            let inst = code.insts[pc];
            pc += 1;
            // An operation that fails reports where its instruction came from.
            macro_rules! tri {
                ($e:expr) => {
                    match $e {
                        Ok(v) => v,
                        Err(e) => return Err(e.at(code.spans[at])),
                    }
                };
            }
            match inst {
                Inst::Const { dst, w } => self.regs[dst as usize] = w,
                Inst::Move { dst, src } => self.regs[dst as usize] = self.regs[src as usize],
                Inst::LoadCur { dst, var } => self.regs[dst as usize] = cur[var as usize],
                Inst::LoadNext { dst, var } => self.regs[dst as usize] = self.next[var as usize],
                Inst::StoreNext { var, src } => self.next[var as usize] = self.regs[src as usize],
                Inst::Fresh => self.fresh(),
                Inst::GetSlot { dst, src, field, key } => {
                    let key = self.regs[key as usize];
                    self.regs[dst as usize] = tri!(self.get_slot(heap, cur, src, field, key));
                }
                Inst::HasSlot { dst, src, field, key } => {
                    let key = self.regs[key as usize];
                    let has = self.has_slot(heap, cur, src, field, key);
                    self.regs[dst as usize] = Word::bool(has);
                }
                Inst::PutSlot { field, key, src } => {
                    let (key, v) = (self.regs[key as usize], self.regs[src as usize]);
                    self.put_slot(heap, field, key, v);
                }
                Inst::LoadField { dst, src, field } => {
                    self.regs[dst as usize] = self.load_field(heap, cur, src, field);
                }
                Inst::StoreField { field, src } => {
                    let map = self.regs[src as usize];
                    self.store_field(heap, field, map);
                }
                Inst::StoreMapAt { field, keys, vals, idx } => {
                    let (keys, vals, idx) = (
                        self.regs[keys as usize],
                        self.regs[vals as usize],
                        self.regs[idx as usize],
                    );
                    self.store_map_at(heap, field, keys, vals, idx);
                }
                Inst::CopyField { field } => {
                    // Slot by slot, as machine code does: `Fresh` let go of every field held
                    // whole, and a field is copied before anything writes it.
                    let layout = &code.layout;
                    let first = layout.fields[field as usize].slot as usize;
                    let slots = first..first + layout.width(field as usize);
                    self.next[slots.clone()].copy_from_slice(&cur[slots]);
                }
                Inst::Jump { to } => pc = to.0 as usize,
                Inst::Test { cond, when, to } => {
                    if (self.regs[cond as usize] == Word::TRUE) == when {
                        pc = to.0 as usize;
                    }
                }
                Inst::Call { to } => {
                    self.stack.push(pc as u32);
                    pc = to.0 as usize;
                }
                Inst::Ret => match self.ret(base) {
                    Some(to) => pc = to as usize,
                    None => return Ok(true),
                },
                Inst::Emit { mask, site } => {
                    for &v in &code.masks[mask as usize] {
                        self.next[v as usize] = cur[v as usize];
                    }
                    if !tri!(self.emit(heap, site, emit)) {
                        return Ok(false);
                    }
                }
                Inst::Split { it, nested, skip } => match self.split(it, nested) {
                    Enter::Run => {}
                    Enter::Skip => pc = skip.0 as usize,
                    Enter::Stop => return Ok(false),
                },
                Inst::Unsplit => self.unsplit(),
                Inst::Fail { message } => return Err(self.fail(message).at(code.spans[at])),
                Inst::IterStart { it, src } => {
                    self.epochs[it as usize] += 1;
                    let words = heap.store.words(self.regs[src as usize]);
                    self.iters[it as usize] = Iter::slice(words);
                }
                Inst::IterRange { it, lo, hi, inclusive } => {
                    let (lo, hi) = (self.regs[lo as usize], self.regs[hi as usize]);
                    tri!(self.iter_range(heap, it, lo, hi, inclusive));
                }
                Inst::IterMaps { it, keys, vals } => {
                    let (keys, vals) = (self.regs[keys as usize], self.regs[vals as usize]);
                    tri!(self.iter_maps(heap, it, keys, vals));
                }
                Inst::IterSubsets { it, src } => {
                    let src = self.regs[src as usize];
                    tri!(self.iter_subsets(heap, it, src));
                }
                Inst::IterNext { it, dst, done } => match self.iters[it as usize].next() {
                    Some(w) => self.regs[dst as usize] = w,
                    None => pc = done.0 as usize,
                },
                Inst::Cached { epoch, it, to } => {
                    // A loop has started at least once inside it, and registers start as
                    // false, raw 0: nothing is cached at first.
                    if self.regs[epoch as usize] == Word::from_bits(self.epochs[it as usize]) {
                        pc = to.0 as usize;
                    }
                }
                Inst::Cache { dst, src, epoch, it } => {
                    self.regs[dst as usize] = self.regs[src as usize];
                    self.regs[epoch as usize] = Word::from_bits(self.epochs[it as usize]);
                }
                Inst::BuildStart { b } => self.builders[b as usize].clear(),
                Inst::BuildPush { b, src } => {
                    let w = self.regs[src as usize];
                    tri!(self.build_push(heap, b, w));
                }
                Inst::BuildFinish { b, dst, kind } => {
                    let w = tri!(self.build_finish(heap, b, kind));
                    self.regs[dst as usize] = w;
                }
                Inst::Op1 { op, dst, a } => {
                    self.regs[dst as usize] = tri!(op1(heap, op, self.regs[a as usize]));
                }
                Inst::Op2 { op, dst, a, b } => {
                    let (a, b) = (self.regs[a as usize], self.regs[b as usize]);
                    self.regs[dst as usize] = tri!(op2(heap, op, a, b));
                }
                Inst::Op3 { op, dst, a, b, c } => {
                    let (a, b, c) =
                        (self.regs[a as usize], self.regs[b as usize], self.regs[c as usize]);
                    self.regs[dst as usize] = tri!(op3(heap, op, a, b, c));
                }
                Inst::BitVec { op, dst, a, b } => {
                    let a = self.regs[a as usize];
                    let b = b.map(|r| self.regs[r as usize]);
                    self.regs[dst as usize] = tri!(crate::bitvec::eval(heap, op, a, b));
                }
                Inst::Float { op, dst, a, b } => {
                    let a = self.regs[a as usize];
                    let b = b.map(|r| self.regs[r as usize]);
                    self.regs[dst as usize] = tri!(crate::float::eval(heap, op, a, b));
                }
                Inst::Rational { op, dst, a, b } => {
                    let a = self.regs[a as usize];
                    let b = b.map(|r| self.regs[r as usize]);
                    self.regs[dst as usize] = tri!(crate::rational::eval(heap, op, a, b));
                }
                Inst::Text { op, dst, a, b, c, option_ty } => {
                    let a = self.regs[a as usize];
                    let b = b.map(|r| self.regs[r as usize]);
                    let c = c.map(|r| self.regs[r as usize]);
                    self.regs[dst as usize] = tri!(crate::text::eval(heap, op, a, b, c, option_ty));
                }
                Inst::Field { dst, src, index } => {
                    self.regs[dst as usize] = heap.field(self.regs[src as usize], index);
                }
                Inst::SetField { dst, src, index, value } => {
                    let (t, v) = (self.regs[src as usize], self.regs[value as usize]);
                    self.regs[dst as usize] = heap.set_field(t, index, v);
                }
                Inst::Payload { dst, src, index } => {
                    self.regs[dst as usize] = heap.payload(self.regs[src as usize], index);
                }
                Inst::CallFn { func, args, dst } => {
                    pc = tri!(self.call_fn(func, args, dst, pc));
                }
                Inst::RetFn { src } => pc = self.leave(src),
                Inst::StackMark { dst } => self.regs[dst as usize] = self.stack_mark(),
                Inst::StackReset { src } => self.stack_reset(self.regs[src as usize]),
            }
        }
    }
}

fn op3(heap: &mut Heap, op: Op3, a: Word, b: Word, c: Word) -> Result<Word> {
    match op {
        Op3::Put => Ok(heap.put(a, b, c)),
        Op3::SetIndex => heap.set_index(a, b, c),
        Op3::Slice => heap.slice(a, b, c),
        Op3::MapAt => Ok(heap.map_at(a, b, c)),
        Op3::InMaps => Ok(Word::bool(heap.in_maps(a, b, c))),
    }
}

/// The most words a builder whose loops no collection bounds holds: a map's keys and values,
/// or twice the elements of a set, whose duplicates go when it gets there.
const MAX_WORDS: usize = 2 * MAX_ELEMENTS;

/// The error for a comprehension that builds more than the runtime does.
fn too_many(kind: Build) -> Error {
    Error::new(match kind {
        Build::Map | Build::SortedMap => "this map has more keys than spock builds",
        _ => "this set has more elements than spock builds",
    })
}

/// What `builder` holds, as a `kind`. A `limited` builder's loops no collection bounds, so
/// what it built may be more than the runtime builds (`Vm::build_room`).
fn build(heap: &mut Heap, kind: Build, builder: &mut Builder, limited: bool) -> Result<Word> {
    if limited {
        if kind == Build::Set {
            builder.with_words(|words| heap.distinct(words));
        }
        if builder.len > kind.words(MAX_ELEMENTS) {
            return Err(too_many(kind));
        }
    }
    let words = builder.words();
    Ok(match kind {
        Build::Set if limited => heap.set_sorted(words),
        Build::Set => builder.with_words(|words| heap.set(words)),
        Build::Seq => heap.seq(words),
        Build::Map => {
            let mut pairs: Vec<(Word, Word)> =
                words.as_chunks::<2>().0.iter().map(|p| (p[0], p[1])).collect();
            heap.map(&mut pairs)?
        }
        Build::SortedMap => heap.map_sorted(words),
        Build::Tuple => heap.tuple(words),
        Build::Data => heap.data(words[0], &words[1..]),
    })
}

fn op1(heap: &mut Heap, op: Op1, a: Word) -> Result<Word> {
    Ok(match op {
        Op1::Not => Word::bool(a != Word::TRUE),
        Op1::Neg => heap.neg(a)?,
        Op1::Len => heap.len(a),
        Op1::Keys => heap.keys(a),
        Op1::Head => heap.head(a)?,
        Op1::Tail => heap.tail(a)?,
        Op1::Elements => heap.elements(a),
        Op1::UnionAll => heap.union_all(a),
        Op1::Subsets => heap.subsets(a)?,
        Op1::Min => heap.min(a)?,
        Op1::Max => heap.max(a)?,
        Op1::CtorOf => heap.ctor_of(a),
        Op1::ToNat => heap.to_nat(a)?,
        Op1::SubsetsLen => heap.subsets_len(a)?,
        Op1::RelClosure => heap.rel_closure(a),
    })
}

fn op2(heap: &mut Heap, op: Op2, a: Word, b: Word) -> Result<Word> {
    let arith = |heap: &mut Heap, op| heap.arith(op, a, b);
    Ok(match op {
        Op2::Eq => Word::bool(a == b),
        Op2::Ne => Word::bool(a != b),
        Op2::Lt => Word::bool(heap.as_int(a) < heap.as_int(b)),
        Op2::Le => Word::bool(heap.as_int(a) <= heap.as_int(b)),
        Op2::Gt => Word::bool(heap.as_int(a) > heap.as_int(b)),
        Op2::Ge => Word::bool(heap.as_int(a) >= heap.as_int(b)),
        Op2::Add => arith(heap, Arith::Add)?,
        Op2::Sub => arith(heap, Arith::Sub)?,
        Op2::Mul => arith(heap, Arith::Mul)?,
        Op2::Div => arith(heap, Arith::Div)?,
        Op2::Rem => arith(heap, Arith::Rem)?,
        Op2::Union => heap.set_op(SetOp::Union, a, b),
        Op2::Intersect => heap.set_op(SetOp::Intersect, a, b),
        Op2::Diff => heap.set_op(SetOp::Diff, a, b),
        Op2::In => Word::bool(heap.contains(b, a)),
        Op2::Subset => Word::bool(heap.subset(a, b)),
        Op2::Concat => heap.concat(a, b),
        Op2::Get => heap.get(a, b)?,
        Op2::HasKey => Word::bool(heap.has_key(a, b)),
        Op2::Remove => heap.remove(a, b),
        Op2::Index => heap.index(a, b)?,
        Op2::Push => heap.push(a, b),
        Op2::Range => heap.range(a, b)?,
        Op2::RangeExcl => heap.range_excl(a, b)?,
        Op2::RangeLen => heap.range_len(a, b, true)?,
        Op2::RangeLenExcl => heap.range_len(a, b, false)?,
        Op2::Maps => heap.maps(a, b)?,
        Op2::With => heap.with_element(a, b),
        Op2::Without => heap.without_element(a, b),
        Op2::SubsetAt => heap.subset_at(a, b),
        Op2::MapsLen => heap.maps_len(a, b)?,
        Op2::RelReachable => heap.rel_reachable(a, b),
        Op2::RelJoin => heap.rel_join(a, b),
    })
}
