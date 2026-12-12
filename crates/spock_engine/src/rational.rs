//! Runtime representation and evaluation for exact [`spock_ir::Rational`] values.

use spock_ir::{Rational, RationalOp};

use crate::rt::{Error, Heap, Result};
use crate::store::Store;
use crate::word::{Tag, Word};

/// Encodes a canonical [`Rational`] into 2 store words `[num_bits, den_bits]`.
pub(crate) fn entry(r: Rational) -> [Word; 2] {
    [Word::from_bits(r.num() as u64), Word::from_bits(r.den() as u64)]
}

/// Reads a [`Rational`] back from an unboxed `Tag::SmallRat` word or `store` (`Tag::Rational`).
#[inline]
pub(crate) fn read(store: &Store, w: Word) -> Rational {
    if let Some((num, den)) = w.as_small_rational() {
        return Rational::from_parts_unchecked(num, den);
    }
    debug_assert_eq!(w.tag(), Tag::Rational);
    let words = store.words(w);
    Rational::from_parts_unchecked(words[0].raw() as i64, words[1].raw() as i64)
}

/// Evaluates one [`RationalOp`] instruction in both the bytecode VM and the Cranelift JIT.
pub(crate) fn eval(heap: &mut Heap, op: RationalOp, a: Word, b: Option<Word>) -> Result<Word> {
    use RationalOp as RO;
    match op {
        RO::New => {
            let num = heap.as_int(a);
            let den = heap.as_int(b.expect("Rational::new denominator"));
            if den == 0 {
                return Err(Error::new("division by zero"));
            }
            let r = Rational::new(num as i128, den as i128)
                .ok_or_else(|| Error::new("rational overflow"))?;
            Ok(heap.rational(r))
        }
        RO::FromInt => {
            let n = heap.as_int(a);
            Ok(heap.rational(Rational::from_i64(n)))
        }
        RO::Num => Ok(heap.int(read(heap.store, a).num())),
        RO::Den => Ok(heap.int(read(heap.store, a).den())),
        RO::Add => {
            let lhs = read(heap.store, a);
            let rhs = read(heap.store, b.expect("rational add rhs"));
            let out = lhs.checked_add(rhs).ok_or_else(|| Error::new("rational overflow"))?;
            Ok(heap.rational(out))
        }
        RO::Sub => {
            let lhs = read(heap.store, a);
            let rhs = read(heap.store, b.expect("rational sub rhs"));
            let out = lhs.checked_sub(rhs).ok_or_else(|| Error::new("rational overflow"))?;
            Ok(heap.rational(out))
        }
        RO::Mul => {
            let lhs = read(heap.store, a);
            let rhs = read(heap.store, b.expect("rational mul rhs"));
            let out = lhs.checked_mul(rhs).ok_or_else(|| Error::new("rational overflow"))?;
            Ok(heap.rational(out))
        }
        RO::Div => {
            let lhs = read(heap.store, a);
            let rhs = read(heap.store, b.expect("rational div rhs"));
            if rhs.num() == 0 {
                return Err(Error::new("division by zero"));
            }
            let out = lhs.checked_div(rhs).ok_or_else(|| Error::new("rational overflow"))?;
            Ok(heap.rational(out))
        }
        RO::Neg => {
            let lhs = read(heap.store, a);
            let out = lhs.checked_neg().ok_or_else(|| Error::new("rational overflow"))?;
            Ok(heap.rational(out))
        }
        RO::Abs => {
            let lhs = read(heap.store, a);
            let out = lhs.abs().ok_or_else(|| Error::new("rational overflow"))?;
            Ok(heap.rational(out))
        }
        RO::Lt => Ok(Word::bool(read(heap.store, a) < read(heap.store, b.expect("rhs")))),
        RO::Le => Ok(Word::bool(read(heap.store, a) <= read(heap.store, b.expect("rhs")))),
        RO::Gt => Ok(Word::bool(read(heap.store, a) > read(heap.store, b.expect("rhs")))),
        RO::Ge => Ok(Word::bool(read(heap.store, a) >= read(heap.store, b.expect("rhs")))),
        RO::Floor => Ok(heap.int(read(heap.store, a).floor())),
        RO::Ceil => {
            let out = read(heap.store, a).ceil().ok_or_else(|| Error::new("rational overflow"))?;
            Ok(heap.int(out))
        }
        RO::Trunc => Ok(heap.int(read(heap.store, a).trunc())),
        RO::Round => {
            let out = read(heap.store, a).round().ok_or_else(|| Error::new("rational overflow"))?;
            Ok(heap.int(out))
        }
        RO::IsInt => Ok(Word::bool(read(heap.store, a).is_int())),
    }
}
