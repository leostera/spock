//! The state's layout in slots (RFD0004, slice 4).
//!
//! A state is an array of slots, one word each, and each field of the state struct has its
//! own. A field gets one slot for its value, unless it is a map whose key type is finite and
//! small: then it gets a slot for each value of the key type, in the type's order, holding
//! the map's value at that key, or `Word::ABSENT` where the map lacks it. Reading or updating
//! a key is then one load or one store, without searching the map or making a new one.
//!
//! Such a field can only hold a map whose keys are its key type's values. A state that would
//! hold another, with a key outside a range, is outside its types (RFD0001): the code keeps
//! that field's map whole while it builds the state, and the search reports the state.

use spock_ir::{Program, Ty, Type, TypeDefKind};

use crate::{
    code::Fields,
    order::int_of,
    rt::Heap,
    store::Store,
    word::{Tag, Word},
};

/// The most keys a map field may have and get a slot for each.
pub(crate) const MAX_KEYS: usize = 64;

/// Where a field of the state lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FieldLayout {
    /// The field's first slot.
    pub slot: u32,
    /// For a map with a slot per key, its keys: `Layout::domains[keys]`.
    pub keys: Option<u32>,
}

/// The keys of a map field with a slot per key.
#[derive(Clone)]
pub(crate) struct Domain {
    /// Every value of the key type, in order: the key at index `i` has the field's slot `i`.
    pub keys: Vec<Word>,
    index: Index,
}

/// How a key's word gives its index.
#[derive(Clone)]
enum Index {
    /// An integer: its distance from `lo`.
    Range {
        lo: i64,
    },
    /// An atom, or a constructor without a payload, of one type: its index.
    Named {
        tag: Tag,
        ty: u32,
    },
    Bool,
    /// A tuple: its components' indexes, the first the most significant, each with how many
    /// values its component has.
    Tuple(Vec<(Index, usize)>),
}

/// The state's layout: each field's slots.
#[derive(Clone, Default)]
pub(crate) struct Layout {
    pub fields: Vec<FieldLayout>,
    pub domains: Vec<Domain>,
    /// The slots in a state.
    pub slots: usize,
    /// The bit of each slot's field in `Fields`.
    owners: Vec<u8>,
}

impl Layout {
    /// The layout of `program`'s state, with `consts` the constants' values.
    pub(crate) fn new(program: &Program, heap: &mut Heap, consts: &[Word]) -> Layout {
        let mut layout = Layout::default();
        for (i, field) in program.state_fields().iter().enumerate() {
            let slot = layout.slots as u32;
            let keys = match program.ty(field.ty) {
                Type::Map(k, _) => domain(program, heap, consts, *k),
                _ => None,
            };
            match keys {
                Some(domain) => {
                    layout.slots += domain.keys.len();
                    layout
                        .fields
                        .push(FieldLayout { slot, keys: Some(layout.domains.len() as u32) });
                    layout.domains.push(domain);
                }
                None => {
                    layout.slots += 1;
                    layout.fields.push(FieldLayout { slot, keys: None });
                }
            }
            layout.owners.resize(layout.slots, Fields::of(i).0.trailing_zeros() as u8);
        }
        layout
    }

    /// The slots of field `field` in `state`.
    pub(crate) fn slots<'w>(&self, field: usize, state: &'w [Word]) -> &'w [Word] {
        let f = self.fields[field];
        &state[f.slot as usize..][..self.width(field)]
    }

    /// The fields whose slots differ between the states `a` and `b`.
    #[inline]
    pub(crate) fn changed(&self, a: &[Word], b: &[Word]) -> Fields {
        let slots = a.iter().zip(b).zip(&self.owners);
        Fields(slots.fold(0, |bits, ((x, y), owner)| bits | (u64::from(x != y) << owner)))
    }

    /// How many slots field `field` has.
    pub(crate) fn width(&self, field: usize) -> usize {
        self.fields[field].keys.map_or(1, |d| self.domains[d as usize].keys.len())
    }
}

/// How a key's index follows from its word alone, without the store: the keys machine code
/// finds slots for itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(target_family = "wasm", expect(dead_code, reason = "only machine code uses it"))]
pub(crate) enum Immediate {
    /// A small integer: its distance from `lo`.
    Range { lo: i64 },
    /// An atom, or a constructor without a payload, of one type: the word's high 32 bits are
    /// `high`, and its low 32 its index.
    Named { high: u64 },
    /// A boolean: `true` is 1.
    Bool,
}

impl Domain {
    /// How the index of a key follows from its word, if it does without the store.
    #[cfg_attr(target_family = "wasm", expect(dead_code, reason = "only machine code uses it"))]
    pub(crate) fn immediate(&self) -> Option<Immediate> {
        match self.index {
            Index::Range { lo } => Some(Immediate::Range { lo }),
            Index::Named { tag, ty } => {
                Some(Immediate::Named { high: (tag as u64) << 24 | u64::from(ty) })
            }
            Index::Bool => Some(Immediate::Bool),
            Index::Tuple(_) => None,
        }
    }

    /// The index of `key` among the keys, if it is one of the key type's values.
    #[inline]
    pub(crate) fn index(&self, store: &Store, key: Word) -> Option<usize> {
        let i = match self.index {
            // An integer below `lo` wraps to an index past the keys.
            Index::Range { lo } => key.as_small()?.wrapping_sub(lo) as usize,
            _ => self.index.of(store, key)?,
        };
        (i < self.keys.len()).then_some(i)
    }

    /// The map that slots `slots` hold (stack-buffered: `slots.len() <= MAX_KEYS`, zero heap alloc).
    pub(crate) fn map(&self, heap: &mut Heap, slots: &[Word]) -> Word {
        debug_assert!(slots.len() <= MAX_KEYS);
        let mut buf = [Word::FALSE; 2 * MAX_KEYS];
        let mut len = 0usize;
        for (&k, &v) in self.keys.iter().zip(slots) {
            if v != Word::ABSENT {
                buf[len] = k;
                buf[len + 1] = v;
                len += 2;
            }
        }
        // The keys are in the key type's order, which is spock's order on its values.
        heap.map_sorted(&buf[..len])
    }

    /// Lays `map` out in `slots`, or returns false if one of its keys isn't one of the key
    /// type's values.
    pub(crate) fn spread(&self, store: &Store, map: Word, slots: &mut [Word]) -> bool {
        slots.fill(Word::ABSENT);
        for [k, v] in store.words(map).as_chunks::<2>().0 {
            match self.index(store, *k) {
                Some(i) => slots[i] = *v,
                None => return false,
            }
        }
        true
    }
}

impl Index {
    #[inline]
    fn of(&self, store: &Store, key: Word) -> Option<usize> {
        match self {
            Index::Range { lo } => usize::try_from(key.as_small()?.checked_sub(*lo)?).ok(),
            Index::Named { tag, ty } => {
                (key.tag() == *tag && key.type_id() == *ty).then_some(key.index() as usize)
            }
            Index::Bool => Some(usize::from(key == Word::TRUE)),
            Index::Tuple(parts) => {
                let mut i = 0;
                for ((part, n), w) in parts.iter().zip(store.words(key)) {
                    let j = part.of(store, *w)?;
                    if j >= *n {
                        return None;
                    }
                    i = i * n + j;
                }
                Some(i)
            }
        }
    }
}

/// The values of `ty`, if it is finite, has at most `MAX_KEYS` of them, and a value's word
/// gives its index: a range, an atom type, a variant whose constructors have no payload,
/// `Bool`, or a tuple of these.
fn domain(program: &Program, heap: &mut Heap, consts: &[Word], ty: Ty) -> Option<Domain> {
    let named = |tag, ty: u32, n: usize, word: fn(u32, u32) -> Word| {
        (1..=MAX_KEYS).contains(&n).then(|| Domain {
            keys: (0..n as u32).map(|i| word(ty, i)).collect(),
            index: Index::Named { tag, ty },
        })
    };
    match program.ty(ty) {
        Type::Range { lo, hi } => {
            let store = heap.store;
            let (lo, hi) = (int_of(store, consts[lo.index()]), int_of(store, consts[hi.index()]));
            let n = hi.checked_sub(lo)?.checked_add(1)?;
            if !(1..=MAX_KEYS as i64).contains(&n) {
                return None;
            }
            let keys = (lo..=hi).map(Word::small).collect::<Option<Vec<_>>>()?;
            Some(Domain { keys, index: Index::Range { lo } })
        }
        Type::Bool => Some(Domain { keys: vec![Word::FALSE, Word::TRUE], index: Index::Bool }),
        Type::Def(id) => match &program.def(*id).kind {
            TypeDefKind::Atoms(atoms) => named(Tag::Atom, id.0, atoms.len(), Word::atom),
            TypeDefKind::Variant(ctors) if ctors.iter().all(|c| c.fields.is_empty()) => {
                named(Tag::Ctor, id.0, ctors.len(), Word::ctor)
            }
            _ => None,
        },
        Type::Tuple(items) => {
            let parts: Vec<Domain> =
                items.iter().map(|t| domain(program, heap, consts, *t)).collect::<Option<_>>()?;
            let n = parts.iter().try_fold(1usize, |n, d| n.checked_mul(d.keys.len()))?;
            if !(1..=MAX_KEYS).contains(&n) {
                return None;
            }
            // Every combination, the first component varying slowest: spock's order on tuples.
            let mut keys = Vec::with_capacity(n);
            let mut digits = vec![0; parts.len()];
            for _ in 0..n {
                let fields: Vec<Word> =
                    parts.iter().zip(&digits).map(|(d, i)| d.keys[*i]).collect();
                keys.push(heap.tuple(&fields));
                for (digit, d) in digits.iter_mut().zip(&parts).rev() {
                    *digit += 1;
                    if *digit < d.keys.len() {
                        break;
                    }
                    *digit = 0;
                }
            }
            let index = Index::Tuple(parts.into_iter().map(|d| (d.index, d.keys.len())).collect());
            Some(Domain { keys, index })
        }
        _ => None,
    }
}
