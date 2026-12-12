//! Spock's order on values (RFD0001), on words: `false < true`; integers by number; atoms
//! and constructors by index, then a constructor's fields in order; structs and tuples field
//! by field; sets, maps and sequences shorter first, then element by element, a map as its
//! sorted `(key, value)` pairs.
//!
//! Equal words are equal values, so only words that differ are looked into. A word's bits
//! never decide the order of two compound values: the store's ids depend on which worker
//! interned a value first, and the order must not.

use std::cmp::Ordering;

use crate::{
    store::Store,
    word::{Tag, Word},
};

/// The integer `w` is: in its payload, or in the store.
pub(crate) fn int_of(store: &Store, w: Word) -> i64 {
    match w.as_small() {
        Some(n) => n,
        None => store.words(w)[0].raw() as i64,
    }
}

/// A constructor value's `Ctor` word and its fields.
pub(crate) fn data_of(store: &Store, w: Word) -> (Word, &[Word]) {
    if w.tag() == Tag::Ctor {
        (w, &[])
    } else {
        let words = store.words(w);
        (words[0], &words[1..])
    }
}

pub(crate) fn cmp(store: &Store, a: Word, b: Word) -> Ordering {
    if a == b {
        return Ordering::Equal;
    }
    match (a.tag(), b.tag()) {
        (Tag::Bool, Tag::Bool) | (Tag::Atom, Tag::Atom) | (Tag::Ctor, Tag::Ctor) => {
            a.raw().cmp(&b.raw())
        }
        (Tag::Int | Tag::Big, Tag::Int | Tag::Big) => int_of(store, a).cmp(&int_of(store, b)),
        (Tag::Ctor | Tag::Data, Tag::Ctor | Tag::Data) => {
            let ((ca, fa), (cb, fb)) = (data_of(store, a), data_of(store, b));
            ca.raw().cmp(&cb.raw()).then_with(|| cmp_all(store, fa, fb))
        }
        (Tag::BitVec, Tag::BitVec) => {
            crate::bitvec::read(store, a).cmp(&crate::bitvec::read(store, b))
        }
        (Tag::Float, Tag::Float) => {
            crate::float::read(store, a).total_cmp(crate::float::read(store, b))
        }
        (Tag::Rational | Tag::SmallRat, Tag::Rational | Tag::SmallRat) => {
            crate::rational::read(store, a).cmp(&crate::rational::read(store, b))
        }
        (Tag::Char, Tag::Char) => a.as_char().cmp(&b.as_char()),
        (Tag::String, Tag::String) => crate::text::cmp_str(store, a, b),
        (Tag::Tuple, Tag::Tuple) => cmp_all(store, store.words(a), store.words(b)),
        (Tag::Set, Tag::Set) | (Tag::Seq, Tag::Seq) | (Tag::Map, Tag::Map) => {
            let (x, y) = (store.words(a), store.words(b));
            x.len().cmp(&y.len()).then_with(|| cmp_all(store, x, y))
        }
        // Values of different types are never compared; this keeps the order total.
        (ta, tb) => ta.cmp(&tb),
    }
}

fn cmp_all(store: &Store, x: &[Word], y: &[Word]) -> Ordering {
    for (a, b) in x.iter().zip(y) {
        let o = cmp(store, *a, *b);
        if o.is_ne() {
            return o;
        }
    }
    x.len().cmp(&y.len())
}
