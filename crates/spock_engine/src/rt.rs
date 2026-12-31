//! The runtime: what spock's operations do to words (RFD0001, RFD0004).
//!
//! Values are hash-consed in the store, so an operation that makes a compound value interns
//! it, and equality is word equality. The code is typed, so an operation is only ever given
//! values of the types it takes; what can still fail is what RFD0001 says fails, such as an
//! overflow or a missing map key.

use std::cmp::Ordering;

use spock_ir::Span;

use crate::{
    order::{cmp, ctor_of, int_of, payload_of},
    store::{Kind, Store, StoreWriter},
    word::{Tag, Word},
};

/// Returns the canonical sorted elements of set `w` without heap allocation:
/// unpacks unboxed `SmallIntSet`/`SmallAtomSet`/`SmallCtorSet` words into `buf`,
/// and borrows heap `Tag::Set` slices directly from `store`.
#[inline]
pub(crate) fn set_words<'a>(store: &'a Store, w: Word, buf: &'a mut [Word; 56]) -> &'a [Word] {
    if w.is_small_set() { w.unpack_small_set(buf).unwrap() } else { store.words(w) }
}

/// Returns the cardinality of set `w` in O(1) for both unboxed small sets and heap sets.
#[inline]
pub(crate) fn set_len(store: &Store, w: Word) -> usize {
    if let Some((mask, _, _)) = w.small_set_parts() {
        mask.count_ones() as usize
    } else {
        store.words(w).len()
    }
}

/// Why evaluating compiled code failed, and where.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub message: String,
    pub span: Option<Span>,
    pub(crate) contract: Option<Box<ContractFault>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ContractFault {
    pub name: String,
    pub post: bool,
    pub values: Vec<(Word, spock_ir::Ty)>,
}

impl Error {
    pub fn new(message: impl Into<String>) -> Error {
        Error { message: message.into(), span: None, contract: None }
    }

    /// The error, located at `span` unless it already has a location.
    pub fn at(mut self, span: Span) -> Error {
        self.span.get_or_insert(span);
        self
    }

    /// The error, said to have happened while evaluating `what`.
    pub fn context(self, what: &str) -> Error {
        Error { message: format!("evaluating {what}: {}", self.message), ..self }
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}

pub(crate) type Result<T> = std::result::Result<T, Error>;

fn err<T>(message: impl Into<String>) -> Result<T> {
    Err(Error::new(message))
}

/// The most elements a set, map or sequence the runtime builds at once may have: a range, the
/// maps from one set to another, and what a comprehension collects where no collection that
/// exists bounds it (`Code::limited`). A union or a concatenation is as big as its operands.
/// Building more is an error, which another backend that doesn't build them must report too.
pub const MAX_ELEMENTS: usize = 1 << 24;
/// The most elements of a set whose subsets the runtime builds.
pub(crate) const MAX_SUBSETS_OF: usize = 20;
/// Streaming only needs an index for each subset, all of which must be small integers.
const MAX_STREAMED_SUBSET_BITS: usize = 54;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SetOp {
    Union,
    Intersect,
    Diff,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Arith {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

/// A worker's view of the store: it reads every value, and interns into its own arena.
pub(crate) struct Heap<'s> {
    pub store: &'s Store,
    writer: StoreWriter<'s>,
    scratch: Vec<Word>,
}

/// Where `key` is among `items`, sorted by key, if the guess is right: as far from the first
/// key as its distance from it. Maps and sets over a range, an atom type or an enumeration
/// often hold every value in it, and then the guess is always right.
fn guess<T>(items: &[T], key: Word, key_of: impl Fn(&T) -> Word) -> Option<usize> {
    let first = key_of(items.first()?);
    let i = usize::try_from(key.distance(first)?).ok()?;
    (key_of(items.get(i)?) == key).then_some(i)
}

/// The most items [`search_compound`] scans.
const SCAN_MAX: usize = 128;

/// The most items an immediate key is scanned for, before a binary search.
const SCAN_IMMEDIATE: usize = 32;

/// The first of `items` whose key is `key`, comparing words eight items at a time: with no
/// branch inside a block of eight, the compiler makes it vector compares.
#[inline]
fn scan<T>(items: &[T], key: Word, key_of: impl Fn(&T) -> Word) -> Option<usize> {
    let (blocks, rest) = items.as_chunks::<8>();
    for (b, block) in blocks.iter().enumerate() {
        let mut hits = 0u32;
        for (j, item) in block.iter().enumerate() {
            hits |= u32::from(key_of(item) == key) << j;
        }
        if hits != 0 {
            return Some(b * 8 + hits.trailing_zeros() as usize);
        }
    }
    let base = blocks.len() * 8;
    rest.iter().position(|item| key_of(item) == key).map(|i| base + i)
}

/// Where the immediate `key` is among `items`, sorted by key, or where it would go: by its
/// word among a few, and otherwise by a binary search that compares immediates inline.
#[inline]
fn search_immediate<T>(
    store: &Store,
    items: &[T],
    key: Word,
    key_of: impl Fn(&T) -> Word,
    position: Position,
) -> std::result::Result<usize, usize> {
    if items.len() <= SCAN_IMMEDIATE && position == Position::Found {
        return scan(items, key, key_of).ok_or(0);
    }
    items.binary_search_by(|item| {
        let item = key_of(item);
        match (item.as_small(), key.as_small()) {
            (Some(a), Some(b)) => a.cmp(&b),
            _ => match (item.as_small_rational(), key.as_small_rational()) {
                (Some((na, da)), Some((nb, db))) => (na * db).cmp(&(nb * da)),
                _ if item.tag() == Tag::SmallCtor1 && key.tag() == Tag::SmallCtor1 => {
                    item.small_ctor1_order_key().cmp(&key.small_ctor1_order_key())
                }
                _ if item.tag() == key.tag()
                    && matches!(item.tag(), Tag::Bool | Tag::Atom | Tag::Ctor | Tag::Char) =>
                {
                    item.raw().cmp(&key.raw())
                }
                _ => cmp(store, item, key),
            },
        }
    })
}

/// Where the compound `key` is among `items`, sorted by key, or where it would go. Among a
/// few items it is found by its word: equal values have equal words, and comparing words is
/// cheaper than comparing compound values in order, which reads them from the store. Kept
/// out of line, so the search for an immediate key stays small.
#[inline(never)]
fn search_compound<T>(
    store: &Store,
    items: &[T],
    key: Word,
    key_of: impl Fn(&T) -> Word,
    position: Position,
) -> std::result::Result<usize, usize> {
    if items.len() <= SCAN_MAX {
        match scan(items, key, &key_of) {
            Some(i) => return Ok(i),
            // Only an insertion needs to know where the key would go.
            None if position == Position::Found => return Err(0),
            None => {}
        }
    }
    items.binary_search_by(|item| cmp(store, key_of(item), key))
}

/// What a search must say about a key that isn't there.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Position {
    /// Only that it isn't there.
    Found,
    /// Where it would go.
    Insert,
}

impl<'s> Heap<'s> {
    pub fn new(writer: StoreWriter<'s>) -> Heap<'s> {
        Heap { store: writer.store(), writer, scratch: Vec::new() }
    }

    pub(crate) fn make_shared(&mut self) {
        self.writer.make_shared();
    }

    pub fn cmp(&self, a: Word, b: Word) -> Ordering {
        cmp(self.store, a, b)
    }

    /// Interns the scratch buffer's words, keeping the buffer for the next use.
    fn intern_scratch(&mut self, kind: Kind, words: Vec<Word>) -> Word {
        let w = if kind == Kind::Set {
            Word::try_small_set(&words).unwrap_or_else(|| self.writer.intern(Kind::Set, &words))
        } else {
            self.writer.intern(kind, &words)
        };
        self.scratch = words;
        w
    }

    fn take_scratch(&mut self) -> Vec<Word> {
        let mut words = std::mem::take(&mut self.scratch);
        words.clear();
        words
    }

    // Booleans and integers.

    pub fn as_bool(&self, w: Word) -> bool {
        debug_assert!(w.tag() == Tag::Bool, "a boolean, not {w:?}");
        w == Word::TRUE
    }

    pub fn int(&mut self, n: i64) -> Word {
        match Word::small(n) {
            Some(w) => w,
            None => self.writer.intern(Kind::Big, &[Word::from_bits(n as u64)]),
        }
    }

    pub(crate) fn bitvec(&mut self, value: spock_ir::bitvec::BitVec) -> Word {
        self.writer.intern(Kind::BitVec, &crate::bitvec::entry(value))
    }

    pub(crate) fn float(&mut self, value: spock_ir::float::FloatVal) -> Word {
        self.writer.intern(Kind::Float, &crate::float::entry(value))
    }

    pub(crate) fn rational(&mut self, value: spock_ir::Rational) -> Word {
        if let Some(w) = Word::small_rational(value.num(), value.den()) {
            return w;
        }
        self.writer.intern(Kind::Rational, &crate::rational::entry(value))
    }

    pub(crate) fn intern_raw(&mut self, kind: Kind, words: &[Word]) -> Word {
        self.writer.intern(kind, words)
    }

    pub(crate) fn string(&mut self, s: &str) -> Word {
        crate::text::intern_str(self, s)
    }

    pub fn as_int(&self, w: Word) -> i64 {
        int_of(self.store, w)
    }

    /// `a op b`: overflow and division by zero are errors, and `/` and `%` round toward
    /// zero, as in Rust.
    // Each VM opcode supplies a known operation. Specialize here so the
    // interpreter does not dispatch a second time for every integer op.
    #[inline(always)]
    pub fn arith(&mut self, op: Arith, a: Word, b: Word) -> Result<Word> {
        let (x, y) = (self.as_int(a), self.as_int(b));
        if matches!(op, Arith::Div | Arith::Rem) && y == 0 {
            return err("division by zero");
        }
        let n = match op {
            Arith::Add => x.checked_add(y),
            Arith::Sub => x.checked_sub(y),
            Arith::Mul => x.checked_mul(y),
            Arith::Div => x.checked_div(y),
            Arith::Rem => x.checked_rem(y),
        };
        match n {
            Some(n) => Ok(self.int(n)),
            None => err("integer overflow"),
        }
    }

    pub fn neg(&mut self, a: Word) -> Result<Word> {
        match self.as_int(a).checked_neg() {
            Some(n) => Ok(self.int(n)),
            None => err("integer overflow"),
        }
    }

    /// Saturating magnitude sum `mag + |x|` for `try_set_fold_loop`: returns the sum if it fits
    /// in `0..=i64::MAX`, or `-1` as a saturated sentinel. Never errors.
    pub fn add_mag(&mut self, mag: Word, x: Word) -> Word {
        let m = self.as_int(mag);
        if m < 0 {
            return Word::int(-1);
        }
        let ax = self.as_int(x).unsigned_abs();
        match (m as u64).checked_add(ax) {
            Some(sum) if sum <= i64::MAX as u64 => self.int(sum as i64),
            _ => Word::int(-1),
        }
    }

    /// Saturating magnitude product `mag * max(|x|, 1)` for `try_set_fold_loop`: returns the
    /// product if it fits in `1..=i64::MAX`, or `-1` as a saturated sentinel. Never errors.
    pub fn mul_mag(&mut self, mag: Word, x: Word) -> Word {
        let m = self.as_int(mag);
        if m < 0 {
            return Word::int(-1);
        }
        let ax = self.as_int(x).unsigned_abs().max(1);
        match (m as u64).checked_mul(ax) {
            Some(prod) if prod <= i64::MAX as u64 => self.int(prod as i64),
            _ => Word::int(-1),
        }
    }

    /// `a` as a `Nat`: the same word, an error if it is negative. Never clamped or wrapped.
    pub fn to_nat(&self, a: Word) -> Result<Word> {
        match self.as_int(a) {
            n if n >= 0 => Ok(a),
            n => err(format!("{n} is not a Nat: a Nat is never negative")),
        }
    }

    // Sets.

    /// The set of `elements`, which this sorts and dedups.
    pub fn set(&mut self, elements: &mut Vec<Word>) -> Word {
        if let Some(w) = Word::try_small_set(elements) {
            return w;
        }
        self.distinct(elements);
        self.writer.intern(Kind::Set, elements)
    }

    /// Sorts `elements` and drops the duplicates: a set's elements, as [`Heap::set_sorted`]
    /// takes them.
    #[inline]
    pub fn distinct(&self, elements: &mut Vec<Word>) {
        let len = elements.len();
        if len <= 1 {
            return;
        }
        let store = self.store;
        if len == 2 {
            let (a, b) = (elements[0], elements[1]);
            if a == b {
                elements.truncate(1);
            } else if cmp(store, a, b) == Ordering::Greater {
                elements.swap(0, 1);
            }
            return;
        }
        if len == 3 {
            let (mut a, mut b, mut c) = (elements[0], elements[1], elements[2]);
            if cmp(store, a, b) == Ordering::Greater {
                std::mem::swap(&mut a, &mut b);
            }
            if cmp(store, b, c) == Ordering::Greater {
                std::mem::swap(&mut b, &mut c);
                if cmp(store, a, b) == Ordering::Greater {
                    std::mem::swap(&mut a, &mut b);
                }
            }
            elements[0] = a;
            if a == b {
                if b == c {
                    elements.truncate(1);
                } else {
                    elements[1] = c;
                    elements.truncate(2);
                }
            } else if b == c {
                elements[1] = b;
                elements.truncate(2);
            } else {
                elements[1] = b;
                elements[2] = c;
            }
            return;
        }
        elements.sort_unstable_by(|a, b| cmp(store, *a, *b));
        elements.dedup();
    }

    /// The set of `elements`, already sorted and without duplicates.
    pub fn set_sorted(&mut self, elements: &[Word]) -> Word {
        debug_assert!(elements.is_sorted_by(|a, b| self.cmp(*a, *b).is_lt()));
        Word::try_small_set(elements).unwrap_or_else(|| self.writer.intern(Kind::Set, elements))
    }

    #[inline]
    pub fn contains(&self, s: Word, x: Word) -> bool {
        if s.is_small_set() {
            return s.small_set_contains(x);
        }
        let store = self.store;
        let elements = store.words(s);
        if guess(elements, x, |e| *e).is_some() {
            return true;
        }
        if x.is_compound() {
            return search_compound(store, elements, x, |e| *e, Position::Found).is_ok();
        }
        search_immediate(store, elements, x, |e| *e, Position::Found).is_ok()
    }

    /// Whether every element of `a` is in `b`.
    pub fn subset(&self, a: Word, b: Word) -> bool {
        if a == b || a == Word::EMPTY_SET {
            return true;
        }
        if b == Word::EMPTY_SET {
            return false;
        }
        if let (Some((ma, ba, _)), Some((mb, bb, _))) = (a.small_set_parts(), b.small_set_parts()) {
            return ba == bb && (ma & mb) == ma;
        }
        let store = self.store;
        let (mut buf_a, mut buf_b) = ([Word::FALSE; 56], [Word::FALSE; 56]);
        let x = set_words(store, a, &mut buf_a);
        let y = set_words(store, b, &mut buf_b);
        if x.len() > y.len() {
            return false;
        }
        let mut j = 0;
        for e in x {
            loop {
                if j == y.len() {
                    return false;
                }
                match cmp(store, y[j], *e) {
                    Ordering::Less => j += 1,
                    Ordering::Equal => {
                        j += 1;
                        break;
                    }
                    Ordering::Greater => return false,
                }
            }
        }
        true
    }

    /// Whether sets `a` and `b` share no element, `(a & b) == {}`, without building `a & b`.
    ///
    /// Stops at the first shared element. It looks each element of the smaller set up in the
    /// larger, as `contains` does, when that compares less than merging both in canonical
    /// order: when the smaller set is much smaller, or when it holds compound values and the
    /// larger is short enough to scan by word (equal values have equal words, while ordering
    /// compound values reads them from the store).
    pub fn disjoint(&self, a: Word, b: Word) -> bool {
        if a == Word::EMPTY_SET || b == Word::EMPTY_SET {
            return true;
        }
        if let (Some((ma, ba, _)), Some((mb, bb, _))) = (a.small_set_parts(), b.small_set_parts())
            && ba == bb
        {
            return ma & mb == 0;
        }
        let store = self.store;
        let (mut buf_a, mut buf_b) = ([Word::FALSE; 56], [Word::FALSE; 56]);
        let x = set_words(store, a, &mut buf_a);
        let y = set_words(store, b, &mut buf_b);
        let (small, large) = if x.len() <= y.len() { (x, y) } else { (y, x) };
        let (Some(&small_first), Some(&large_first)) = (small.first(), large.first()) else {
            return true;
        };
        // `|small| * log2(|large|) < |large|`: binary searches compare less than a merge.
        let log_large = (usize::BITS - large.len().leading_zeros()) as usize;
        let few = small.len().saturating_mul(log_large) < large.len();
        let scannable = large.len() <= SCAN_MAX && small.iter().any(|e| e.is_compound());
        if few || scannable {
            return small
                .iter()
                .all(|&e| self.search_set_slice(large, e, Position::Found).is_err());
        }
        let (small_last, large_last) = (small[small.len() - 1], large[large.len() - 1]);
        // Canonical order: sets whose ranges don't meet share nothing.
        if cmp(store, small_last, large_first).is_lt()
            || cmp(store, large_last, small_first).is_lt()
        {
            return true;
        }
        let (mut i, mut j) = (0, 0);
        while i < x.len() && j < y.len() {
            match cmp(store, x[i], y[j]) {
                Ordering::Less => i += 1,
                Ordering::Greater => j += 1,
                Ordering::Equal => return false,
            }
        }
        true
    }

    /// Where `x` is among the heap set `s`'s elements, or (with `Position::Insert`) where it
    /// would go.
    #[inline]
    fn search_set_slice(
        &self,
        elements: &[Word],
        x: Word,
        position: Position,
    ) -> std::result::Result<usize, usize> {
        let store = self.store;
        if let Some(i) = guess(elements, x, |e| *e) {
            return Ok(i);
        }
        if x.is_compound() {
            return search_compound(store, elements, x, |e| *e, position);
        }
        search_immediate(store, elements, x, |e| *e, position)
    }

    /// The set `s` with the element `x`, `s | {x}`, without building `{x}` or merging.
    pub fn with_element(&mut self, s: Word, x: Word) -> Word {
        if s == Word::EMPTY_SET {
            return Word::try_small_set(&[x])
                .unwrap_or_else(|| self.writer.intern(Kind::Set, &[x]));
        }
        if let Some((_, base, limit)) = s.small_set_parts() {
            let d = x.raw() ^ base;
            if d < limit {
                return Word::from_bits(s.raw() | (1u64 << d));
            }
            // Element falls outside the small bitset domain: unpack and spill to heap set.
            let mut buf = [Word::FALSE; 56];
            let elements = s.unpack_small_set(&mut buf).unwrap();
            let Err(i) = self.search_set_slice(elements, x, Position::Insert) else {
                return s;
            };
            let mut out = self.take_scratch();
            out.extend_from_slice(&elements[..i]);
            out.push(x);
            out.extend_from_slice(&elements[i..]);
            return self.intern_scratch(Kind::Set, out);
        }
        let elements = self.store.words(s);
        let Err(i) = self.search_set_slice(elements, x, Position::Insert) else {
            return s;
        };
        let n = elements.len();
        if n < 16 {
            let mut buf = [Word::FALSE; 16];
            buf[..i].copy_from_slice(&elements[..i]);
            buf[i] = x;
            buf[i + 1..=n].copy_from_slice(&elements[i..]);
            return self.set_sorted(&buf[..=n]);
        }
        let mut out = self.take_scratch();
        out.extend_from_slice(&elements[..i]);
        out.push(x);
        out.extend_from_slice(&elements[i..]);
        self.intern_scratch(Kind::Set, out)
    }

    /// The set `s` without the element `x`, `s - {x}`.
    pub fn without_element(&mut self, s: Word, x: Word) -> Word {
        if let Some((mask, base, limit)) = s.small_set_parts() {
            let d = x.raw() ^ base;
            if d >= limit {
                return s;
            }
            let next = mask & !(1u64 << d);
            if next == mask {
                return s;
            }
            return if next == 0 {
                Word::EMPTY_SET
            } else {
                Word::from_bits((s.raw() & !mask) | next)
            };
        }
        let elements = self.store.words(s);
        let Ok(i) = self.search_set_slice(elements, x, Position::Found) else {
            return s;
        };
        let n = elements.len();
        if n == 1 {
            return Word::EMPTY_SET;
        }
        if n <= 16 {
            let mut buf = [Word::FALSE; 16];
            buf[..i].copy_from_slice(&elements[..i]);
            buf[i..n - 1].copy_from_slice(&elements[i + 1..]);
            return self.set_sorted(&buf[..n - 1]);
        }
        let mut out = self.take_scratch();
        out.extend_from_slice(&elements[..i]);
        out.extend_from_slice(&elements[i + 1..]);
        self.intern_scratch(Kind::Set, out)
    }

    pub fn set_op(&mut self, op: SetOp, a: Word, b: Word) -> Word {
        if a == b {
            return match op {
                SetOp::Union | SetOp::Intersect => a,
                SetOp::Diff => Word::EMPTY_SET,
            };
        }
        if a == Word::EMPTY_SET {
            return match op {
                SetOp::Union => b,
                SetOp::Intersect | SetOp::Diff => Word::EMPTY_SET,
            };
        }
        if b == Word::EMPTY_SET {
            return match op {
                SetOp::Union | SetOp::Diff => a,
                SetOp::Intersect => Word::EMPTY_SET,
            };
        }
        // O(1) bitwise fast path for same-domain unboxed small sets (proved in
        // `TypedTLA.bitset_mem_{union,inter,diff}`).
        if let (Some((ma, ba, _)), Some((mb, bb, _))) = (a.small_set_parts(), b.small_set_parts())
            && ba == bb
        {
            let m = match op {
                SetOp::Union => ma | mb,
                SetOp::Intersect => ma & mb,
                SetOp::Diff => ma & !mb,
            };
            return if m == 0 { Word::EMPTY_SET } else { Word::from_bits((a.raw() & !ma) | m) };
        }
        let store = self.store;
        let (mut buf_a, mut buf_b) = ([Word::FALSE; 56], [Word::FALSE; 56]);
        let x = set_words(store, a, &mut buf_a);
        let y = set_words(store, b, &mut buf_b);
        if x.len() + y.len() <= 16 {
            let mut buf = [Word::FALSE; 16];
            let mut len = 0usize;
            let (mut i, mut j) = (0, 0);
            while i < x.len() && j < y.len() {
                match cmp(store, x[i], y[j]) {
                    Ordering::Less => {
                        if op != SetOp::Intersect {
                            buf[len] = x[i];
                            len += 1;
                        }
                        i += 1;
                    }
                    Ordering::Greater => {
                        if op == SetOp::Union {
                            buf[len] = y[j];
                            len += 1;
                        }
                        j += 1;
                    }
                    Ordering::Equal => {
                        if op != SetOp::Diff {
                            buf[len] = x[i];
                            len += 1;
                        }
                        i += 1;
                        j += 1;
                    }
                }
            }
            if op != SetOp::Intersect {
                let tail = &x[i..];
                buf[len..len + tail.len()].copy_from_slice(tail);
                len += tail.len();
            }
            if op == SetOp::Union {
                let tail = &y[j..];
                buf[len..len + tail.len()].copy_from_slice(tail);
                len += tail.len();
            }
            return self.set_sorted(&buf[..len]);
        }
        let mut out = self.take_scratch();
        let (mut i, mut j) = (0, 0);
        while i < x.len() && j < y.len() {
            match cmp(store, x[i], y[j]) {
                Ordering::Less => {
                    if op != SetOp::Intersect {
                        out.push(x[i]);
                    }
                    i += 1;
                }
                Ordering::Greater => {
                    if op == SetOp::Union {
                        out.push(y[j]);
                    }
                    j += 1;
                }
                Ordering::Equal => {
                    if op != SetOp::Diff {
                        out.push(x[i]);
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        if op != SetOp::Intersect {
            out.extend_from_slice(&x[i..]);
        }
        if op == SetOp::Union {
            out.extend_from_slice(&y[j..]);
        }
        self.intern_scratch(Kind::Set, out)
    }

    /// The union of a set of sets.
    pub fn union_all(&mut self, s: Word) -> Word {
        if s == Word::EMPTY_SET {
            return Word::EMPTY_SET;
        }
        let store = self.store;
        let outer = store.words(s);
        let mut out = self.take_scratch();
        let mut buf = [Word::FALSE; 56];
        for &t in outer {
            out.extend_from_slice(set_words(store, t, &mut buf));
        }
        self.distinct(&mut out);
        self.intern_scratch(Kind::Set, out)
    }

    /// Every subset of `s`.
    pub fn subsets(&mut self, s: Word) -> Result<Word> {
        let store = self.store;
        let mut buf = [Word::FALSE; 56];
        let elements = set_words(store, s, &mut buf);
        if elements.len() > MAX_SUBSETS_OF {
            return err(format!(
                "the subsets of a set of {} elements are more than spock builds (2^{MAX_SUBSETS_OF})",
                elements.len()
            ));
        }
        let mut subsets = Vec::with_capacity(1 << elements.len());
        let mut subset = Vec::with_capacity(elements.len());
        for bits in 0u32..(1 << elements.len()) {
            subset.clear();
            subset
                .extend((0..elements.len()).filter(|i| bits & (1 << i) != 0).map(|i| elements[i]));
            subsets.push(self.set_sorted(&subset));
        }
        Ok(self.set(&mut subsets))
    }

    /// How many subsets `s` has, for streaming iteration without building the powerset.
    /// Capped at 2^54 so every subset index fits in a small integer word and binomial
    /// coefficients `C(n, k)` never overflow `u64`.
    pub fn subsets_count(&self, s: Word) -> Result<usize> {
        let n = set_len(self.store, s);
        if n > MAX_STREAMED_SUBSET_BITS || (1u64 << n) > usize::MAX as u64 {
            return err(format!(
                "the subsets of a set of {n} elements are more than spock builds (2^{MAX_SUBSETS_OF})"
            ));
        }
        Ok(1usize << n)
    }

    /// How many elements `s.subsets()` has, without building it, enforcing the same build
    /// limit as [`Heap::subsets`].
    pub fn subsets_len(&mut self, s: Word) -> Result<Word> {
        let n = set_len(self.store, s);
        if n > MAX_SUBSETS_OF {
            return err(format!(
                "the subsets of a set of {n} elements are more than spock builds (2^{MAX_SUBSETS_OF})"
            ));
        }
        Ok(self.int(1i64 << n))
    }

    /// The `idx`-th subset of `s` in Spock's canonical set order (shorter first, then
    /// lexicographical), matching `self.subsets(s)[idx]` without building the powerset.
    pub fn subset_at(&mut self, s: Word, idx: Word) -> Word {
        let rank = self.as_int(idx) as u64;
        if rank == 0 {
            return Word::EMPTY_SET;
        }
        if let Some((mask, _, _)) = s.small_set_parts() {
            // A nonempty subset has the same tag and type as the original set.
            let selected = subset_mask(mask, rank);
            return Word::from_bits((s.raw() & !mask) | selected);
        }
        let elements = self.store.words(s);
        let mut selected = subset_mask((1u64 << elements.len()) - 1, rank);
        let mut out = self.take_scratch();
        out.reserve(selected.count_ones() as usize);
        while selected != 0 {
            out.push(elements[selected.trailing_zeros() as usize]);
            selected &= selected - 1;
        }
        self.intern_scratch(Kind::Set, out)
    }

    /// How many elements the set `lo..=hi` (`inclusive`) or `lo..hi` has, if it is one the
    /// runtime builds: none when the bounds cross, and an error past [`MAX_ELEMENTS`].
    fn range_count(lo: i64, hi: i64, inclusive: bool) -> Result<usize> {
        let n = i128::from(hi) - i128::from(lo) + i128::from(inclusive);
        if n > MAX_ELEMENTS as i128 {
            let to = if inclusive { "..=" } else { ".." };
            return err(format!("the set {lo}{to}{hi} has more elements than spock builds"));
        }
        Ok(n.max(0) as usize)
    }

    /// How many elements the set `lo..=hi` has, or `lo..hi` if not `inclusive`: what
    /// [`Heap::len`] says of it, without building it, and the error building it is. Counting
    /// a set the runtime doesn't build is no way to have it counted.
    pub fn range_len(&mut self, lo: Word, hi: Word, inclusive: bool) -> Result<Word> {
        let n = Self::range_count(self.as_int(lo), self.as_int(hi), inclusive)?;
        Ok(self.int(n as i64))
    }

    /// The set `lo..=hi`.
    pub fn range(&mut self, lo: Word, hi: Word) -> Result<Word> {
        let (lo, hi) = (self.as_int(lo), self.as_int(hi));
        let count = Self::range_count(lo, hi, true)?;
        if count == 0 {
            return Ok(Word::EMPTY_SET);
        }
        if lo >= 0 && hi < 56 {
            let mask = ((1u64 << count) - 1) << (lo as u32);
            return Ok(Word::small_int_set(mask));
        }
        let mut out = self.take_scratch();
        for k in lo..=hi {
            let w = self.int(k);
            out.push(w);
        }
        Ok(self.intern_scratch(Kind::Set, out))
    }

    /// The set `lo..hi`. Empty whenever `hi <= lo` (including `hi == i64::MIN`).
    pub fn range_excl(&mut self, lo: Word, hi: Word) -> Result<Word> {
        let (lo, hi) = (self.as_int(lo), self.as_int(hi));
        let count = Self::range_count(lo, hi, false)?;
        if count == 0 {
            return Ok(Word::EMPTY_SET);
        }
        if lo >= 0 && hi <= 56 {
            let mask = ((1u64 << count) - 1) << (lo as u32);
            return Ok(Word::small_int_set(mask));
        }
        let mut out = self.take_scratch();
        for k in lo..hi {
            let w = self.int(k);
            out.push(w);
        }
        Ok(self.intern_scratch(Kind::Set, out))
    }

    pub fn min(&self, s: Word) -> Result<Word> {
        if let Some((mask, base, _)) = s.small_set_parts() {
            return if mask == 0 {
                err("min of an empty set")
            } else {
                Ok(Word::from_bits(base | (mask.trailing_zeros() as u64)))
            };
        }
        match self.store.words(s).first() {
            Some(w) => Ok(*w),
            None => err("min of an empty set"),
        }
    }

    pub fn max(&self, s: Word) -> Result<Word> {
        if let Some((mask, base, _)) = s.small_set_parts() {
            return if mask == 0 {
                err("max of an empty set")
            } else {
                Ok(Word::from_bits(base | ((63 - mask.leading_zeros()) as u64)))
            };
        }
        match self.store.words(s).last() {
            Some(w) => Ok(*w),
            None => err("max of an empty set"),
        }
    }

    /// The number of elements of a set or a sequence, or of keys of a map.
    pub fn len(&mut self, w: Word) -> Word {
        if let Some((mask, _, _)) = w.small_set_parts() {
            return self.int(mask.count_ones() as i64);
        }
        let n = self.store.words(w).len();
        let n = if w.tag() == Tag::Map { n / 2 } else { n };
        self.int(n as i64)
    }

    /// Every map whose keys are exactly `keys` and whose values are in `values`.
    pub fn maps(&mut self, keys: Word, values: Word) -> Result<Word> {
        let store = self.store;
        let (mut kbuf, mut vbuf) = ([Word::FALSE; 56], [Word::FALSE; 56]);
        let (ks, vs) = (set_words(store, keys, &mut kbuf), set_words(store, values, &mut vbuf));
        let count = (vs.len() as f64).powi(ks.len() as i32);
        if count > MAX_ELEMENTS as f64 {
            return err("there are more such maps than spock builds");
        }
        if !ks.is_empty() && vs.is_empty() {
            return Ok(self.set_sorted(&[]));
        }
        // An odometer whose last key turns fastest gives the maps in order: they have the same
        // keys, so they compare by their values, key by key.
        let mut digits = vec![0usize; ks.len()];
        let mut maps = Vec::with_capacity(count as usize);
        let mut pairs = Vec::with_capacity(2 * ks.len());
        loop {
            pairs.clear();
            for (k, d) in ks.iter().zip(&digits) {
                pairs.extend([*k, vs[*d]]);
            }
            maps.push(self.writer.intern(Kind::Map, &pairs));
            let mut i = ks.len();
            loop {
                if i == 0 {
                    return Ok(self.set_sorted(&maps));
                }
                i -= 1;
                digits[i] += 1;
                if digits[i] < vs.len() {
                    break;
                }
                digits[i] = 0;
            }
        }
    }

    /// How many maps `maps(keys, values)` has, for streaming iteration without building the
    /// set. Capped at [`crate::word::SMALL_MAX`] so every index fits in a small integer word.
    pub fn maps_count(&self, keys: Word, values: Word) -> Result<usize> {
        let (ks, vs) = (set_len(self.store, keys), set_len(self.store, values));
        if ks == 0 {
            return Ok(1);
        }
        if vs == 0 {
            return Ok(0);
        }
        if vs == 1 {
            return Ok(1);
        }
        let Ok(exp) = u32::try_from(ks) else {
            return err("there are more such maps than spock builds");
        };
        match (vs as u64).checked_pow(exp) {
            Some(n) if n <= crate::word::SMALL_MAX as u64 && n <= usize::MAX as u64 => {
                Ok(n as usize)
            }
            _ => err("there are more such maps than spock builds"),
        }
    }

    /// How many elements `maps(keys, values)` has, without building it, enforcing the same
    /// build limit as [`Heap::maps`].
    pub fn maps_len(&mut self, keys: Word, values: Word) -> Result<Word> {
        let (ks, vs) = (set_len(self.store, keys), set_len(self.store, values));
        let count = (vs as f64).powi(ks as i32);
        if count > MAX_ELEMENTS as f64 {
            return err("there are more such maps than spock builds");
        }
        let n = if ks == 0 {
            1i64
        } else if vs == 0 {
            0i64
        } else {
            (vs as i64).pow(ks as u32)
        };
        Ok(self.int(n))
    }

    /// The `idx`-th map of `maps(keys, values)` in Spock's canonical map order (last key
    /// turns fastest), matching `self.maps(keys, values)[idx]` without building the set.
    pub fn map_at(&mut self, keys: Word, values: Word, idx: Word) -> Word {
        let store = self.store;
        let (mut kbuf, mut vbuf) = ([Word::FALSE; 56], [Word::FALSE; 56]);
        let (ks, vs) = (set_words(store, keys, &mut kbuf), set_words(store, values, &mut vbuf));
        let mut out = self.take_scratch();
        out.resize(2 * ks.len(), Word::FALSE);
        let base = vs.len() as u64;
        let mut rem = self.as_int(idx) as u64;
        for i in (0..ks.len()).rev() {
            let d = (rem % base) as usize;
            rem /= base;
            out[2 * i] = ks[i];
            out[2 * i + 1] = vs[d];
        }
        self.intern_scratch(Kind::Map, out)
    }

    /// Whether map `m` is in `maps(keys, values)`, without building `maps(keys, values)`.
    pub fn in_maps(&self, m: Word, keys: Word, values: Word) -> bool {
        let store = self.store;
        let pairs = store.words(m).as_chunks::<2>().0;
        let mut kbuf = [Word::FALSE; 56];
        let ks = set_words(store, keys, &mut kbuf);
        if pairs.len() != ks.len() {
            return false;
        }
        pairs.iter().zip(ks).all(|(p, k)| p[0] == *k && self.contains(values, p[1]))
    }

    // Maps.

    /// The map of `pairs`, which this sorts by key. A key given twice is an error.
    pub fn map(&mut self, pairs: &mut [(Word, Word)]) -> Result<Word> {
        let store = self.store;
        let n = pairs.len();
        if n == 0 {
            return Ok(self.writer.intern(Kind::Map, &[]));
        }
        if n == 1 {
            return Ok(self.writer.intern(Kind::Map, &[pairs[0].0, pairs[0].1]));
        }
        if n == 2 {
            let (mut a, mut b) = (pairs[0], pairs[1]);
            if a.0 == b.0 {
                return err("a map literal with a key twice");
            }
            if cmp(store, a.0, b.0) == Ordering::Greater {
                std::mem::swap(&mut a, &mut b);
            }
            return Ok(self.writer.intern(Kind::Map, &[a.0, a.1, b.0, b.1]));
        }
        if n == 3 {
            let (mut a, mut b, mut c) = (pairs[0], pairs[1], pairs[2]);
            if cmp(store, a.0, b.0) == Ordering::Greater {
                std::mem::swap(&mut a, &mut b);
            }
            if cmp(store, b.0, c.0) == Ordering::Greater {
                std::mem::swap(&mut b, &mut c);
                if cmp(store, a.0, b.0) == Ordering::Greater {
                    std::mem::swap(&mut a, &mut b);
                }
            }
            if a.0 == b.0 || b.0 == c.0 {
                return err("a map literal with a key twice");
            }
            return Ok(self.writer.intern(Kind::Map, &[a.0, a.1, b.0, b.1, c.0, c.1]));
        }
        pairs.sort_unstable_by(|a, b| cmp(store, a.0, b.0));
        if pairs.windows(2).any(|w| w[0].0 == w[1].0) {
            return err("a map literal with a key twice");
        }
        if n <= 8 {
            let mut buf = [Word::FALSE; 16];
            for (i, &(k, v)) in pairs.iter().enumerate() {
                buf[2 * i] = k;
                buf[2 * i + 1] = v;
            }
            return Ok(self.writer.intern(Kind::Map, &buf[..2 * n]));
        }
        let mut out = self.take_scratch();
        out.extend(pairs.iter().flat_map(|(k, v)| [*k, *v]));
        Ok(self.intern_scratch(Kind::Map, out))
    }

    /// Where the key `k` is among the map `m`'s pairs, or, with `Position::Insert`, where it
    /// would go.
    #[inline]
    fn search(&self, m: Word, k: Word, position: Position) -> std::result::Result<usize, usize> {
        let store = self.store;
        let pairs = store.words(m).as_chunks::<2>().0;
        // A compound key has no distance, so the guess misses it at once.
        if let Some(i) = guess(pairs, k, |p| p[0]) {
            return Ok(i);
        }
        if k.is_compound() {
            return search_compound(store, pairs, k, |p| p[0], position);
        }
        search_immediate(store, pairs, k, |p| p[0], position)
    }

    /// Where the key `k` is among the map `m`'s pairs, or where it would go.
    #[inline]
    fn find(&self, m: Word, k: Word) -> std::result::Result<usize, usize> {
        self.search(m, k, Position::Insert)
    }

    /// Where the key `k` is among the map `m`'s pairs, if it is there.
    #[inline]
    fn lookup(&self, m: Word, k: Word) -> Option<usize> {
        self.search(m, k, Position::Found).ok()
    }

    pub fn get(&self, m: Word, k: Word) -> Result<Word> {
        match self.lookup(m, k) {
            Some(i) => Ok(self.store.words(m)[2 * i + 1]),
            None => err("the key isn't in the map"),
        }
    }

    pub fn has_key(&self, m: Word, k: Word) -> bool {
        self.lookup(m, k).is_some()
    }

    pub fn keys(&mut self, m: Word) -> Word {
        let words = self.store.words(m);
        let n = words.len() / 2;
        if n <= 16 {
            let mut buf = [Word::FALSE; 16];
            for (dst, pair) in buf[..n].iter_mut().zip(words.as_chunks::<2>().0) {
                *dst = pair[0];
            }
            return self.set_sorted(&buf[..n]);
        }
        let mut out = self.take_scratch();
        out.extend(words.iter().step_by(2));
        self.intern_scratch(Kind::Set, out)
    }

    /// `m` with `k` mapped to `v`, added if it isn't a key.
    pub fn put(&mut self, m: Word, k: Word, v: Word) -> Word {
        let store = self.store;
        let words = store.words(m);
        let found = self.find(m, k);
        if let Ok(i) = found
            && words[2 * i + 1] == v
        {
            return m;
        }
        match found {
            Ok(i) if words.len() <= 16 => {
                let mut buf = [Word::FALSE; 16];
                buf[..words.len()].copy_from_slice(words);
                buf[2 * i + 1] = v;
                return self.writer.intern(Kind::Map, &buf[..words.len()]);
            }
            Err(i) if words.len() <= 14 => {
                let mut buf = [Word::FALSE; 16];
                let p = 2 * i;
                buf[..p].copy_from_slice(&words[..p]);
                buf[p] = k;
                buf[p + 1] = v;
                buf[p + 2..words.len() + 2].copy_from_slice(&words[p..]);
                return self.writer.intern(Kind::Map, &buf[..words.len() + 2]);
            }
            _ => {}
        }
        let mut out = self.take_scratch();
        match found {
            Ok(i) => {
                out.extend_from_slice(words);
                out[2 * i + 1] = v;
            }
            Err(i) => {
                out.extend_from_slice(&words[..2 * i]);
                out.extend([k, v]);
                out.extend_from_slice(&words[2 * i..]);
            }
        }
        self.intern_scratch(Kind::Map, out)
    }

    /// `m` without the key `k`; `m` itself if `k` isn't a key.
    pub fn remove(&mut self, m: Word, k: Word) -> Word {
        let Some(i) = self.lookup(m, k) else {
            return m;
        };
        let store = self.store;
        let words = store.words(m);
        let n = words.len();
        if n <= 16 {
            let mut buf = [Word::FALSE; 16];
            let p = 2 * i;
            buf[..p].copy_from_slice(&words[..p]);
            buf[p..n - 2].copy_from_slice(&words[p + 2..]);
            return self.writer.intern(Kind::Map, &buf[..n - 2]);
        }
        let mut out = self.take_scratch();
        out.extend_from_slice(&words[..2 * i]);
        out.extend_from_slice(&words[2 * i + 2..]);
        self.intern_scratch(Kind::Map, out)
    }

    /// The map of `words`, keys and values alternating, sorted by key without duplicates.
    pub fn map_sorted(&mut self, words: &[Word]) -> Word {
        self.writer.intern(Kind::Map, words)
    }

    // Sequences.

    pub fn seq(&mut self, elements: &[Word]) -> Word {
        self.writer.intern(Kind::Seq, elements)
    }

    fn position(&self, s: Word, i: Word) -> Result<usize> {
        let (i, n) = (self.as_int(i), self.store.words(s).len());
        if i < 0 || i as u64 >= n as u64 {
            return err(format!("index {i} is out of range for a sequence of length {n}"));
        }
        Ok(i as usize)
    }

    /// `s[i]`, from 0.
    pub fn index(&self, s: Word, i: Word) -> Result<Word> {
        let at = self.position(s, i)?;
        Ok(self.store.words(s)[at])
    }

    /// `s` with `s[i]` replaced by `v`.
    pub fn set_index(&mut self, s: Word, i: Word, v: Word) -> Result<Word> {
        let at = self.position(s, i)?;
        let words = self.store.words(s);
        if words[at] == v {
            return Ok(s);
        }
        let n = words.len();
        if n <= 16 {
            let mut buf = [Word::FALSE; 16];
            buf[..n].copy_from_slice(words);
            buf[at] = v;
            return Ok(self.writer.intern(Kind::Seq, &buf[..n]));
        }
        let mut out = self.take_scratch();
        out.extend_from_slice(words);
        out[at] = v;
        Ok(self.intern_scratch(Kind::Seq, out))
    }

    pub fn push(&mut self, s: Word, x: Word) -> Word {
        let words = self.store.words(s);
        let n = words.len();
        if n < 16 {
            let mut buf = [Word::FALSE; 16];
            buf[..n].copy_from_slice(words);
            buf[n] = x;
            return self.writer.intern(Kind::Seq, &buf[..=n]);
        }
        let mut out = self.take_scratch();
        out.extend_from_slice(words);
        out.push(x);
        self.intern_scratch(Kind::Seq, out)
    }

    pub fn head(&self, s: Word) -> Result<Word> {
        match self.store.words(s).first() {
            Some(w) => Ok(*w),
            None => err("head of an empty sequence"),
        }
    }

    pub fn tail(&mut self, s: Word) -> Result<Word> {
        let store = self.store;
        match store.words(s) {
            [] => err("tail of an empty sequence"),
            [_, rest @ ..] => Ok(self.seq(rest)),
        }
    }

    /// The elements `from..to` of `s`.
    pub fn slice(&mut self, s: Word, from: Word, to: Word) -> Result<Word> {
        let store = self.store;
        let words = store.words(s);
        let (from, to) = (self.as_int(from), self.as_int(to));
        if from < 0 || to < from || to as u64 > words.len() as u64 {
            return err(format!(
                "the slice {from}..{to} is out of range for a sequence of length {}",
                words.len()
            ));
        }
        Ok(self.seq(&words[from as usize..to as usize]))
    }

    pub fn concat(&mut self, a: Word, b: Word) -> Word {
        let store = self.store;
        let (wa, wb) = (store.words(a), store.words(b));
        if wa.is_empty() {
            return b;
        }
        if wb.is_empty() {
            return a;
        }
        let n = wa.len() + wb.len();
        if n <= 16 {
            let mut buf = [Word::FALSE; 16];
            buf[..wa.len()].copy_from_slice(wa);
            buf[wa.len()..n].copy_from_slice(wb);
            return self.writer.intern(Kind::Seq, &buf[..n]);
        }
        let mut out = self.take_scratch();
        out.extend_from_slice(wa);
        out.extend_from_slice(wb);
        self.intern_scratch(Kind::Seq, out)
    }

    /// The set of a sequence's elements.
    pub fn elements(&mut self, s: Word) -> Word {
        let mut out = self.take_scratch();
        out.extend_from_slice(self.store.words(s));
        let w = self.set(&mut out);
        self.scratch = out;
        w
    }

    // Structs, tuples and constructors.

    pub fn tuple(&mut self, fields: &[Word]) -> Word {
        self.writer.intern(Kind::Tuple, fields)
    }

    /// Field `i` of the struct or tuple `t`, as machine code's `Field` reads it.
    pub fn field(&self, t: Word, i: u32) -> Word {
        self.store.words(t)[i as usize]
    }

    pub fn set_field(&mut self, t: Word, i: u32, v: Word) -> Word {
        let words = self.store.words(t);
        if words[i as usize] == v {
            return t;
        }
        let n = words.len();
        if n <= 8 {
            let mut buf = [Word::FALSE; 8];
            buf[..n].copy_from_slice(words);
            buf[i as usize] = v;
            return self.writer.intern(Kind::Tuple, &buf[..n]);
        }
        let mut out = self.take_scratch();
        out.extend_from_slice(words);
        out[i as usize] = v;
        self.intern_scratch(Kind::Tuple, out)
    }

    /// Interns a constructor whose `ctor` and payload fields are already contiguous in `words`.
    #[inline]
    pub fn data_words(&mut self, words: &[Word]) -> Word {
        if words.len() == 2
            && let Some(small) = Word::try_small_ctor1(words[0], words[1])
        {
            return small;
        }
        self.writer.intern(Kind::Data, words)
    }

    /// The constructor `ctor` (a `Ctor` word) with a payload.
    pub fn data(&mut self, ctor: Word, fields: &[Word]) -> Word {
        if fields.len() == 1 {
            return Word::try_small_ctor1(ctor, fields[0])
                .unwrap_or_else(|| self.writer.intern(Kind::Data, &[ctor, fields[0]]));
        }
        if fields.len() <= 7 {
            let mut buf = [Word::FALSE; 8];
            buf[0] = ctor;
            buf[1..=fields.len()].copy_from_slice(fields);
            return self.writer.intern(Kind::Data, &buf[..=fields.len()]);
        }
        let mut out = self.take_scratch();
        out.push(ctor);
        out.extend_from_slice(fields);
        self.intern_scratch(Kind::Data, out)
    }

    /// A constructor value's `Ctor` word.
    pub fn ctor_of(&self, w: Word) -> Word {
        ctor_of(self.store, w)
    }

    /// Field `i` of a constructor's payload.
    pub fn payload(&self, w: Word, i: u32) -> Word {
        payload_of(self.store, w, i)
    }

    /// Fast transitive closure `r+` of a binary relation `Set<(A, A)>`:
    /// uses a 64-bit bitset adjacency matrix + Warshall when `|V| <= 64`, falling back to
    /// exact graph BFS for larger relations.
    pub(crate) fn rel_closure(&mut self, rel: Word) -> Word {
        if rel == Word::EMPTY_SET {
            return rel;
        }
        let pairs = self.store.words(rel);
        if pairs.len() <= 1 {
            return rel;
        }
        // Collect distinct vertices in first-seen order (up to 64 for the bitset fast path).
        let mut verts: Vec<Word> = Vec::with_capacity(pairs.len().min(64));
        let mut edges: Vec<(usize, usize)> = Vec::with_capacity(pairs.len());
        let mut overflow = false;
        for &pair in pairs {
            let tup = self.store.words(pair);
            let (u, v) = (tup[0], tup[1]);
            let ui = match verts.iter().position(|&w| w == u) {
                Some(i) => i,
                None => {
                    if verts.len() == 64 {
                        overflow = true;
                        break;
                    }
                    verts.push(u);
                    verts.len() - 1
                }
            };
            let vi = match verts.iter().position(|&w| w == v) {
                Some(i) => i,
                None => {
                    if verts.len() == 64 {
                        overflow = true;
                        break;
                    }
                    verts.push(v);
                    verts.len() - 1
                }
            };
            edges.push((ui, vi));
        }
        if !overflow {
            let n = verts.len();
            let mut adj = [0u64; 64];
            for (u, v) in edges {
                adj[u] |= 1u64 << v;
            }
            for k in 0..n {
                let bit = 1u64 << k;
                let row_k = adj[k];
                for row in &mut adj[..n] {
                    if (*row & bit) != 0 {
                        *row |= row_k;
                    }
                }
            }
            let mut out = Vec::new();
            for (i, &row) in adj[..n].iter().enumerate() {
                let mut m = row;
                let u = verts[i];
                while m != 0 {
                    let j = m.trailing_zeros() as usize;
                    m &= m - 1;
                    out.push(self.tuple(&[u, verts[j]]));
                }
            }
            return self.set(&mut out);
        }
        // Generic fallback for >64 vertices: exact BFS from each source vertex.
        let mut graph: std::collections::HashMap<Word, Vec<Word>> =
            std::collections::HashMap::new();
        for &pair in pairs {
            let tup = self.store.words(pair);
            graph.entry(tup[0]).or_default().push(tup[1]);
        }
        let mut out = Vec::new();
        let sources: Vec<Word> = graph.keys().copied().collect();
        for src in sources {
            let mut visited: std::collections::HashSet<Word> = std::collections::HashSet::new();
            let mut stack: Vec<Word> = graph.get(&src).cloned().unwrap_or_default();
            while let Some(v) = stack.pop() {
                if visited.insert(v) {
                    out.push(self.tuple(&[src, v]));
                    if let Some(nexts) = graph.get(&v) {
                        stack.extend(nexts.iter().copied());
                    }
                }
            }
        }
        self.set(&mut out)
    }

    /// Fast reflexive-transitive reachability `r*(roots)` over relation `Set<(A, A)>`:
    /// uses bit-parallel `u64` BFS when `|V| <= 64`, falling back to exact BFS otherwise.
    pub(crate) fn rel_reachable(&mut self, rel: Word, roots: Word) -> Word {
        if roots == Word::EMPTY_SET || rel == Word::EMPTY_SET {
            return roots;
        }
        let mut rbuf = [Word::FALSE; 56];
        let root_words = set_words(self.store, roots, &mut rbuf);
        let pairs = self.store.words(rel);
        if pairs.is_empty() {
            return roots;
        }
        let mut verts: Vec<Word> = Vec::with_capacity((pairs.len() + root_words.len()).min(64));
        let mut edges: Vec<(usize, usize)> = Vec::with_capacity(pairs.len());
        let mut overflow = false;
        for &pair in pairs {
            let tup = self.store.words(pair);
            let (u, v) = (tup[0], tup[1]);
            let ui = match verts.iter().position(|&w| w == u) {
                Some(i) => i,
                None => {
                    if verts.len() == 64 {
                        overflow = true;
                        break;
                    }
                    verts.push(u);
                    verts.len() - 1
                }
            };
            let vi = match verts.iter().position(|&w| w == v) {
                Some(i) => i,
                None => {
                    if verts.len() == 64 {
                        overflow = true;
                        break;
                    }
                    verts.push(v);
                    verts.len() - 1
                }
            };
            edges.push((ui, vi));
        }
        if !overflow {
            let mut adj = [0u64; 64];
            for (u, v) in edges {
                adj[u] |= 1u64 << v;
            }
            let mut visited = 0u64;
            let mut extra_roots = Vec::new();
            for &rw in root_words {
                if let Some(i) = verts.iter().position(|&w| w == rw) {
                    visited |= 1u64 << i;
                } else {
                    extra_roots.push(rw);
                }
            }
            let mut frontier = visited;
            while frontier != 0 {
                let mut next = 0u64;
                let mut f = frontier;
                while f != 0 {
                    let u = f.trailing_zeros() as usize;
                    f &= f - 1;
                    next |= adj[u];
                }
                frontier = next & !visited;
                visited |= frontier;
            }
            let mut out = extra_roots;
            let mut m = visited;
            while m != 0 {
                let i = m.trailing_zeros() as usize;
                m &= m - 1;
                out.push(verts[i]);
            }
            return self.set(&mut out);
        }
        let mut graph: std::collections::HashMap<Word, Vec<Word>> =
            std::collections::HashMap::new();
        for &pair in pairs {
            let tup = self.store.words(pair);
            graph.entry(tup[0]).or_default().push(tup[1]);
        }
        let mut visited: std::collections::HashSet<Word> = root_words.iter().copied().collect();
        let mut stack: Vec<Word> = root_words.to_vec();
        while let Some(u) = stack.pop() {
            if let Some(nexts) = graph.get(&u) {
                for &v in nexts {
                    if visited.insert(v) {
                        stack.push(v);
                    }
                }
            }
        }
        let mut out: Vec<Word> = visited.into_iter().collect();
        self.set(&mut out)
    }

    /// Linear-time relational composition `lhs.join(rhs)`: `{(a, c) | (a, b) ∈ lhs, (b, c) ∈ rhs}`.
    pub(crate) fn rel_join(&mut self, lhs: Word, rhs: Word) -> Word {
        if lhs == Word::EMPTY_SET {
            return lhs;
        }
        if rhs == Word::EMPTY_SET {
            return rhs;
        }
        let left = self.store.words(lhs);
        let right = self.store.words(rhs);
        if right.is_empty() {
            return rhs;
        }
        let mut out = Vec::new();
        if right.len() <= 8 {
            for &lp in left {
                let lt = self.store.words(lp);
                let (a, b) = (lt[0], lt[1]);
                for &rp in right {
                    let rt = self.store.words(rp);
                    if rt[0] == b {
                        out.push(self.tuple(&[a, rt[1]]));
                    }
                }
            }
            return self.set(&mut out);
        }
        let mut index: std::collections::HashMap<Word, Vec<Word>> =
            std::collections::HashMap::with_capacity(right.len());
        for &rp in right {
            let rt = self.store.words(rp);
            index.entry(rt[0]).or_default().push(rt[1]);
        }
        for &lp in left {
            let lt = self.store.words(lp);
            let (a, b) = (lt[0], lt[1]);
            if let Some(cs) = index.get(&b) {
                for &c in cs {
                    out.push(self.tuple(&[a, c]));
                }
            }
        }
        self.set(&mut out)
    }
}

/// Pascal's triangle for the streamed powerset. Each row sums to at most 2^54.
static BINOM: [[u64; MAX_STREAMED_SUBSET_BITS + 1]; MAX_STREAMED_SUBSET_BITS + 1] = {
    let mut rows = [[0; MAX_STREAMED_SUBSET_BITS + 1]; MAX_STREAMED_SUBSET_BITS + 1];
    let mut n = 0;
    while n <= MAX_STREAMED_SUBSET_BITS {
        rows[n][0] = 1;
        let mut k = 1;
        while k <= n {
            rows[n][k] = rows[n - 1][k - 1] + rows[n - 1][k];
            k += 1;
        }
        n += 1;
    }
    rows
};

/// Select a subset of the set bits, in cardinality then lexicographic order.
/// IterSubsets checks the cardinality and supplies ranks below 2^n.
fn subset_mask(mut available: u64, mut rank: u64) -> u64 {
    let mut n = available.count_ones() as usize;
    let row = &BINOM[n];
    let mut k = 0;
    while rank >= row[k] {
        rank -= row[k];
        k += 1;
    }
    let mut selected = 0;
    while k != 0 {
        if k == n {
            return selected | available;
        }
        // The first C(n-1,k-1) subsets of this size include the least element.
        n -= 1;
        let with_least = BINOM[n][k - 1];
        if rank < with_least {
            selected |= available & available.wrapping_neg();
            k -= 1;
        } else {
            rank -= with_least;
        }
        available &= available - 1;
    }
    selected
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Store;

    fn int(n: i32) -> Word {
        Word::int(n)
    }

    #[test]
    fn disjoint_agrees_with_an_empty_intersection() {
        // Every pair of subsets of each universe, covering unboxed small sets (same and
        // different domains), heap sets of immediates and of compound values, the empty set,
        // the probing path (one set much smaller) and the merging path.
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let row = |heap: &mut Heap, k: i32, v: i32| heap.tuple(&[int(k), int(v)]);
        let wrap =
            |heap: &mut Heap, n: i64| heap.data(Word::ctor(1, 1), &[Word::small(n).unwrap()]);
        let mut universes: Vec<Vec<Word>> = vec![
            vec![int(0), int(3), int(55), int(56), int(-1), int(1000)],
            vec![Word::atom(0, 0), Word::atom(0, 5), Word::atom(0, 31), int(4), int(9)],
            vec![Word::ctor(1, 0), Word::ctor(1, 2), int(7), Word::ctor(2, 0)],
        ];
        let rows = (0..6).map(|i| row(&mut heap, i % 3, i / 3)).collect();
        universes.push(rows);
        let wraps = [-1i64, 0, 1, 1 << 40]
            .into_iter()
            .map(|n| wrap(&mut heap, n))
            .chain([Word::ctor(1, 0), int(2)])
            .collect();
        universes.push(wraps);
        let mut pairs = 0;
        for universe in universes {
            let n = universe.len();
            let sets: Vec<Word> = (0u32..1 << n)
                .map(|bits| {
                    let mut elements =
                        (0..n).filter(|i| bits >> i & 1 == 1).map(|i| universe[i]).collect();
                    heap.set(&mut elements)
                })
                .collect();
            for &a in &sets {
                for &b in &sets {
                    let expected = heap.set_op(SetOp::Intersect, a, b) == Word::EMPTY_SET;
                    assert_eq!(heap.disjoint(a, b), expected, "{a:?} {b:?}");
                    pairs += 1;
                }
            }
        }
        // A large heap set against a small one, both ways: probes, and merges.
        let mut evens: Vec<Word> = (0..400).map(|i| row(&mut heap, 2 * i, 0)).collect();
        let evens = heap.set(&mut evens);
        for (k, shared) in [(1, false), (399, false), (0, true), (798, true), (400, true)] {
            let mut few = vec![row(&mut heap, k, 0), row(&mut heap, 1001, 0)];
            let few = heap.set(&mut few);
            assert_eq!(heap.disjoint(evens, few), !shared, "{k}");
            assert_eq!(heap.disjoint(few, evens), !shared, "{k}");
            assert_eq!(heap.set_op(SetOp::Intersect, few, evens) == Word::EMPTY_SET, !shared);
        }
        // Two long sets of compound values of about the same size: merges.
        let long = |heap: &mut Heap, ks: &mut dyn Iterator<Item = i32>| {
            let mut rows: Vec<Word> = ks.map(|k| row(heap, k, 0)).collect();
            heap.set(&mut rows)
        };
        let evens = long(&mut heap, &mut (0..150).map(|i| 2 * i));
        for (ks, shared) in [
            ((0..150).map(|i| 2 * i + 1).collect::<Vec<_>>(), false),
            ((0..149).map(|i| 2 * i + 1).chain([298]).collect(), true),
            ((0..149).map(|i| 2 * i + 1).chain([0]).collect(), true),
            ((1000..1150).collect(), false),
            ((-150..0).collect(), false),
            ((-149..1).collect(), true),
        ] {
            let other = long(&mut heap, &mut ks.into_iter());
            assert_eq!(heap.disjoint(evens, other), !shared);
            assert_eq!(heap.disjoint(other, evens), !shared);
            assert_eq!(heap.set_op(SetOp::Intersect, evens, other) == Word::EMPTY_SET, !shared);
        }
        assert!(pairs > 4000, "{pairs}");
    }

    #[test]
    fn packed_constructor_search_agrees_with_sorted_set_and_map_order() {
        // #90. Include the signed endpoints and their heap-backed neighbors.
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let bound = 1i64 << 33;
        let key = |heap: &mut Heap, n| heap.data(Word::ctor(1, 0), &[Word::small(n).unwrap()]);
        let minus_one = key(&mut heap, -1);
        let zero = key(&mut heap, 0);
        let pair = heap.set(&mut vec![minus_one, zero]);
        let singleton = heap.set(&mut vec![minus_one]);
        assert_eq!(heap.set_op(SetOp::Union, pair, singleton), pair);
        let map = heap.map(&mut [(minus_one, int(1)), (zero, int(2))]).unwrap();
        let updated = heap.put(map, minus_one, int(9));
        assert_eq!(heap.get(updated, minus_one).unwrap(), int(9));
        assert_eq!(heap.remove(updated, minus_one), heap.remove(map, minus_one));

        let mut keys = (-32..=32)
            .chain([-bound - 1, -bound, bound - 1, bound])
            .map(|n| key(&mut heap, n))
            .collect::<Vec<_>>();
        let set = heap.set(&mut keys);
        for &k in &keys {
            assert!(heap.contains(set, k), "{k:?}");
        }
    }

    #[test]
    fn packed_constructor_sort_keys_preserve_constructor_and_unsigned_payload_order() {
        let store = Store::new(8, 1);
        for (a, b) in [
            (Word::atom(0, 0), Word::atom(8192, 1)),
            (Word::ctor(0, 0), Word::ctor(8192, 1)),
            (int(-1), int(0)),
            (int(0), int(-1)),
        ] {
            let pack =
                |index, payload| Word::try_small_ctor1(Word::ctor(1, index), payload).unwrap();
            for (x, y) in [(pack(0, a), pack(0, b)), (pack(0, b), pack(1, a))] {
                assert_eq!(
                    x.small_ctor1_order_key().cmp(&y.small_ctor1_order_key()),
                    cmp(&store, x, y)
                );
            }
        }
    }

    #[test]
    fn a_map_with_gaps_finds_each_key_and_no_other() {
        let store = Store::new(8, 1);
        let mut heap = Heap::new(store.writer(0));
        // Key 3 is where a gapless run would hold 4, and 4 lies past the end of the run.
        let m = heap.map(&mut [(int(4), int(40)), (int(1), int(10)), (int(3), int(30))]).unwrap();
        assert_eq!(heap.get(m, int(1)).unwrap(), int(10));
        assert_eq!(heap.get(m, int(3)).unwrap(), int(30));
        assert_eq!(heap.get(m, int(4)).unwrap(), int(40));
        for absent in [0, 2, 5, -1] {
            assert!(!heap.has_key(m, int(absent)), "{absent} isn't a key");
        }
        let m = heap.put(m, int(3), int(33));
        assert_eq!(heap.get(m, int(3)).unwrap(), int(33));
        assert_eq!(heap.get(m, int(4)).unwrap(), int(40));
        let m = heap.remove(m, int(1));
        assert!(!heap.has_key(m, int(1)));
        assert_eq!(heap.get(m, int(4)).unwrap(), int(40));
    }

    #[test]
    fn a_set_with_gaps_holds_its_elements_and_no_other() {
        let store = Store::new(8, 1);
        let mut heap = Heap::new(store.writer(0));
        let atom = |i| Word::atom(2, i);
        let s = heap.set(&mut vec![atom(0), atom(2), atom(3)]);
        for (i, held) in [(0, true), (1, false), (2, true), (3, true), (4, false)] {
            assert_eq!(heap.contains(s, atom(i)), held, "atom {i}");
        }
        assert!(!heap.contains(s, Word::atom(3, 2)), "an atom of another type");
    }

    #[test]
    fn compound_elements_are_found_in_sets_both_short_and_long() {
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        // Short sets are scanned for the element's word, long ones searched in order.
        for n in [3, SCAN_MAX as i32, SCAN_MAX as i32 + 1, 3 * SCAN_MAX as i32] {
            let pair = |heap: &mut Heap, i: i32| heap.tuple(&[int(i), int(-i)]);
            let mut elements: Vec<Word> = (0..n).map(|i| pair(&mut heap, 2 * i)).collect();
            let s = heap.set(&mut elements);
            for i in [0, 1, n - 1, n, 2 * n - 2, 2 * n - 1, -2] {
                let held = i >= 0 && i % 2 == 0 && i < 2 * n;
                let x = pair(&mut heap, i);
                assert_eq!(heap.contains(s, x), held, "({i}, {}) in {n}", -i);
            }
        }
    }

    #[test]
    fn a_set_with_or_without_one_element_is_the_union_or_difference() {
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        // Immediate and compound elements, in sets scanned and searched, held or not, at
        // either end or between: set_op says what each must be.
        for n in [0, 1, 3, SCAN_MAX as i32, SCAN_MAX as i32 + 1, 3 * SCAN_MAX as i32] {
            let pair = |heap: &mut Heap, i: i32| heap.tuple(&[int(i), int(-i)]);
            for compound in [false, true] {
                let element =
                    |heap: &mut Heap, i: i32| if compound { pair(heap, i) } else { int(i) };
                let mut elements: Vec<Word> = (0..n).map(|i| element(&mut heap, 2 * i)).collect();
                let s = heap.set(&mut elements);
                for i in [-2, -1, 0, 1, n - 1, n, 2 * n - 2, 2 * n - 1, 2 * n, 2 * n + 1] {
                    let x = element(&mut heap, i);
                    let one = heap.set(&mut vec![x]);
                    let union = heap.set_op(SetOp::Union, s, one);
                    let diff = heap.set_op(SetOp::Diff, s, one);
                    let what = format!("{x:?} and a set of {n}");
                    assert_eq!(heap.with_element(s, x), union, "with {what}");
                    assert_eq!(heap.without_element(s, x), diff, "without {what}");
                }
            }
        }
    }

    #[test]
    fn compound_keys_are_found_in_maps_both_short_and_long() {
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        for n in [3, SCAN_MAX as i32, SCAN_MAX as i32 + 1, 3 * SCAN_MAX as i32] {
            let key = |heap: &mut Heap, i: i32| heap.tuple(&[int(i), int(i % 3)]);
            let mut pairs: Vec<(Word, Word)> =
                (0..n).map(|i| (key(&mut heap, 2 * i), int(i))).collect();
            let m = heap.map(&mut pairs.clone()).unwrap();
            for i in 0..n {
                let k = key(&mut heap, 2 * i);
                assert_eq!(heap.get(m, k).unwrap(), int(i), "key {} of {n}", 2 * i);
                let absent = key(&mut heap, 2 * i + 1);
                assert!(!heap.has_key(m, absent), "key {} of {n}", 2 * i + 1);
                assert_eq!(heap.remove(m, absent), m, "removing key {} of {n}", 2 * i + 1);
            }
            // A new key goes where its order puts it: the map is the one built with it.
            let (new, last) = (key(&mut heap, 5), key(&mut heap, 2 * (n - 1)));
            let grown = heap.put(m, new, int(-5));
            pairs.push((new, int(-5)));
            assert_eq!(grown, heap.map(&mut pairs.clone()).unwrap(), "inserting into {n}");
            let replaced = heap.put(grown, last, int(-1));
            assert_eq!(heap.get(replaced, last).unwrap(), int(-1));
            let removed = heap.remove(replaced, new);
            assert!(!heap.has_key(removed, new) && heap.has_key(removed, last));
        }
    }

    #[test]
    fn map_at_and_in_maps_match_maps_exactly() {
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let keys = heap.range_excl(int(0), int(4)).unwrap();
        let vals = heap.range_excl(int(10), int(13)).unwrap();
        let all = heap.maps(keys, vals).unwrap();
        let expected = store.words(all).to_vec();
        assert_eq!(heap.maps_count(keys, vals).unwrap(), expected.len());
        assert_eq!(heap.maps_len(keys, vals).unwrap(), int(expected.len() as i32));
        for (i, &m) in expected.iter().enumerate() {
            assert_eq!(heap.map_at(keys, vals, int(i as i32)), m);
            assert!(heap.in_maps(m, keys, vals));
        }
        let bad_val = heap.put(expected[0], int(0), int(99));
        assert!(!heap.in_maps(bad_val, keys, vals));
        let bad_key = heap.put(expected[0], int(99), int(10));
        assert!(!heap.in_maps(bad_key, keys, vals));
        let empty = heap.set_sorted(&[]);
        assert_eq!(heap.maps_count(empty, vals).unwrap(), 1);
        assert_eq!(
            heap.map_at(empty, vals, int(0)),
            store.words(heap.maps(empty, vals).unwrap())[0]
        );
        assert_eq!(heap.maps_count(keys, empty).unwrap(), 0);
    }

    #[test]
    fn subset_at_matches_subsets_canonical_order() {
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        for n in 0..=6 {
            let s = heap.range_excl(int(0), int(n)).unwrap();
            let all = heap.subsets(s).unwrap();
            let expected = store.words(all).to_vec();
            assert_eq!(heap.subsets_count(s).unwrap(), expected.len());
            assert_eq!(heap.subsets_len(s).unwrap(), int(expected.len() as i32));
            for (i, &sub) in expected.iter().enumerate() {
                assert_eq!(heap.subset_at(s, int(i as i32)), sub, "n={n}, idx={i}");
            }
        }
    }

    #[test]
    fn streamed_subsets_preserve_sparse_masks_tags_and_heap_order() {
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        for set in [
            Word::small_int_set((1 << 55) | 0b10110101),
            Word::small_atom_set(42, (1 << 31) | 0b10110101),
            Word::small_ctor_set(77, (1 << 31) | 0b10110101),
            heap.set_sorted(&[int(-1), int(0), int(2), int(84)]),
        ] {
            let built = heap.subsets(set).unwrap();
            for (i, &expected) in store.words(built).iter().enumerate() {
                assert_eq!(heap.subset_at(set, int(i as i32)), expected, "set={set:?}, rank={i}");
            }
        }
    }

    #[test]
    fn streamed_subset_rank_at_the_limit() {
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        let all = Word::small_int_set((1 << 54) - 1);
        let last = heap.int((1 << 54) - 1);
        let before = heap.int((1 << 54) - 2);
        assert_eq!(heap.subset_at(all, last), all);
        assert_eq!(heap.subset_at(all, before), Word::small_int_set((1 << 54) - 2));
        assert_eq!(heap.subset_at(all, int(55)), Word::small_int_set(3));
        assert!(heap.subsets_count(Word::small_int_set((1 << 55) - 1)).is_err());
    }

    #[test]
    fn small_bitset_canonical_uniqueness_and_order_agreement() {
        let store = Store::new(12, 1);
        let mut heap = Heap::new(store.writer(0));
        // Empty set is universally Word::EMPTY_SET regardless of how it was constructed.
        let e0 = heap.set(&mut vec![]);
        let e1 = heap.set_sorted(&[]);
        let e2 = heap.range_excl(int(5), int(5)).unwrap();
        let a_one = heap.set(&mut vec![Word::atom(1, 0)]);
        let e3 = heap.without_element(a_one, Word::atom(1, 0));
        let c_one = heap.set(&mut vec![Word::ctor(2, 3)]);
        let e4 = heap.set_op(SetOp::Diff, c_one, c_one);
        assert_eq!(e0, Word::EMPTY_SET);
        assert_eq!(e1, Word::EMPTY_SET);
        assert_eq!(e2, Word::EMPTY_SET);
        assert_eq!(e3, Word::EMPTY_SET);
        assert_eq!(e4, Word::EMPTY_SET);

        // Spill-to-heap at boundary 56 and -1, then re-box back to SmallIntSet upon removal!
        let s = heap.set(&mut vec![int(0), int(55)]);
        assert_eq!(s.tag(), Tag::SmallIntSet);
        let spilled = heap.with_element(s, int(56));
        assert_eq!(spilled.tag(), Tag::Set);
        assert!(heap.contains(spilled, int(56)));
        assert_eq!(heap.without_element(spilled, int(56)), s);
        let spilled_neg = heap.with_element(s, int(-1));
        assert_eq!(spilled_neg.tag(), Tag::Set);
        assert_eq!(heap.without_element(spilled_neg, int(-1)), s);

        // Atoms (0..32) and ctors (0..32) pack unboxed; index 32 spills and re-boxes cleanly.
        let as_small = heap.set(&mut vec![Word::atom(4, 1), Word::atom(4, 31)]);
        assert_eq!(as_small.tag(), Tag::SmallAtomSet);
        let as_spill = heap.with_element(as_small, Word::atom(4, 32));
        assert_eq!(as_spill.tag(), Tag::Set);
        assert_eq!(heap.without_element(as_spill, Word::atom(4, 32)), as_small);

        let cs_small = heap.set(&mut vec![Word::ctor(7, 0), Word::ctor(7, 31)]);
        assert_eq!(cs_small.tag(), Tag::SmallCtorSet);
        let cs_spill = heap.with_element(cs_small, Word::ctor(7, 32));
        assert_eq!(cs_spill.tag(), Tag::Set);
        assert_eq!(heap.without_element(cs_spill, Word::ctor(7, 32)), cs_small);

        // Exhaustive order agreement across all 64 subsets of 0..6: unboxed SmallIntSet
        // ordering matches element-wise (len, lex) ordering of unpacked sorted slices.
        let sets: Vec<Word> = (0u64..64).map(Word::small_int_set).collect();
        let mut ba = [Word::FALSE; 56];
        let mut bb = [Word::FALSE; 56];
        for &a in &sets {
            for &b in &sets {
                let got = cmp(&store, a, b);
                let xa = a.unpack_small_set(&mut ba).unwrap();
                let xb = b.unpack_small_set(&mut bb).unwrap();
                let want = xa.len().cmp(&xb.len()).then_with(|| {
                    xa.iter()
                        .zip(xb.iter())
                        .find_map(|(&u, &v)| {
                            let o = cmp(&store, u, v);
                            o.is_ne().then_some(o)
                        })
                        .unwrap_or(Ordering::Equal)
                });
                assert_eq!(got, want, "a={a:?} b={b:?}");
            }
        }
    }
}
