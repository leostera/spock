//! Values as machine words (RFD0004).
//!
//! A word is an 8-bit tag and a 56-bit payload. Booleans, integers of magnitude under 2^55,
//! atoms and constructors without a payload are the payload itself. Every other value is an
//! id into the [`crate::store::Store`], which keeps one copy of each distinct value, so two
//! values are equal exactly when their words are. Types are static, so a word says how to
//! read it, not what type it has.

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct Word(u64);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[repr(u8)]
pub enum Tag {
    Bool = 0,
    /// An integer of magnitude under 2^55, in the payload.
    Int = 1,
    /// An atom: its type's id and its index.
    Atom = 2,
    /// A constructor without a payload: its type's id and its index.
    Ctor = 3,
    /// An integer too large for the payload, in the store.
    Big = 4,
    /// A constructor with a payload, in the store: its `Ctor` word, then its fields.
    Data = 5,
    /// A struct or a tuple: its fields in order.
    Tuple = 6,
    /// A set: its elements, sorted.
    Set = 7,
    /// A sequence: its elements in order.
    Seq = 8,
    /// A map: its keys and values, alternating, sorted by key.
    Map = 9,
    /// A fixed-width scalar, in the store.
    BitVec = 10,
    /// A Unicode scalar value, unboxed in the payload.
    Char = 11,
    /// A UTF-8 string, packed in the store.
    String = 12,
    /// A sized floating-point scalar (`f8`, `f16`, `f32`, `f64`), in the store.
    Float = 13,
    /// An exact canonical rational number (`num / den`), in the store (overflowing small range).
    Rational = 14,
    /// An exact canonical small rational (`|num| < 2^27`, `1 <= den < 2^28`), unboxed in payload.
    SmallRat = 15,
}

const TAG_SHIFT: u32 = 56;
const PAYLOAD: u64 = (1 << TAG_SHIFT) - 1;
/// The least integer a payload holds.
pub const SMALL_MIN: i64 = -(1 << 55);
/// The greatest integer a payload holds.
pub const SMALL_MAX: i64 = (1 << 55) - 1;
/// Bounds for unboxed inline [`Tag::SmallRat`] (`num` signed 28-bit, `den` unsigned 28-bit).
pub const SMALL_RAT_NUM_MIN: i64 = -(1 << 27);
pub const SMALL_RAT_NUM_MAX: i64 = (1 << 27) - 1;
pub const SMALL_RAT_DEN_MAX: i64 = (1 << 28) - 1;
const SMALL_RAT_MASK: u64 = (1 << 28) - 1;

impl Word {
    pub const FALSE: Word = Word(0);
    pub const TRUE: Word = Word(1);
    /// The slot of a key that a map field with a slot per key lacks (`crate::layout`). No
    /// value has this word.
    pub const ABSENT: Word = Word(2);

    pub const fn bool(b: bool) -> Word {
        Word(b as u64)
    }

    /// An integer of 32 bits, which always fits in the payload.
    pub const fn int(n: i32) -> Word {
        Word(((Tag::Int as u64) << TAG_SHIFT) | (n as i64 as u64 & PAYLOAD))
    }

    /// An integer, if it fits in the payload. Every integer that fits must be written this
    /// way, so each integer has one word.
    pub const fn small(n: i64) -> Option<Word> {
        if n < SMALL_MIN || n > SMALL_MAX {
            return None;
        }
        Some(Word(((Tag::Int as u64) << TAG_SHIFT) | (n as u64 & PAYLOAD)))
    }

    /// The atom `index` of the atom type `ty`.
    pub const fn atom(ty: u32, index: u32) -> Word {
        Word(((Tag::Atom as u64) << TAG_SHIFT) | ((ty as u64) << 32) | index as u64)
    }

    /// The constructor `index` of the variant `ty`, without its payload.
    pub const fn ctor(ty: u32, index: u32) -> Word {
        Word(((Tag::Ctor as u64) << TAG_SHIFT) | ((ty as u64) << 32) | index as u64)
    }

    /// A Unicode scalar character, unboxed in the payload.
    pub const fn char(c: char) -> Word {
        Word(((Tag::Char as u64) << TAG_SHIFT) | (c as u32 as u64))
    }

    /// An exact canonical rational, unboxed in the payload when `num` fits in signed 28 bits
    /// and `den` fits in unsigned 28 bits (`1..=2^28-1`). Every canonical rational in range
    /// must use this representation so each rational has one unique `Word`.
    pub const fn small_rational(num: i64, den: i64) -> Option<Word> {
        if num < SMALL_RAT_NUM_MIN || num > SMALL_RAT_NUM_MAX || den <= 0 || den > SMALL_RAT_DEN_MAX
        {
            return None;
        }
        let n_bits = (num as u64) & SMALL_RAT_MASK;
        let d_bits = (den as u64) & SMALL_RAT_MASK;
        Some(Word(((Tag::SmallRat as u64) << TAG_SHIFT) | (n_bits << 28) | d_bits))
    }

    /// The `(num, den)` of an unboxed small rational word, if this word is `Tag::SmallRat`.
    #[inline]
    pub const fn as_small_rational(self) -> Option<(i64, i64)> {
        if (self.0 >> TAG_SHIFT) != Tag::SmallRat as u64 {
            return None;
        }
        let num = ((self.0 << 8) as i64) >> 36;
        let den = (self.0 & SMALL_RAT_MASK) as i64;
        Some((num, den))
    }

    /// A word of raw bits: a large integer's, inside its store entry. Never a value.
    pub(crate) const fn from_bits(bits: u64) -> Word {
        Word(bits)
    }

    /// A word for a value in the store.
    pub(crate) const fn compound(tag: Tag, id: u64) -> Word {
        Word(((tag as u64) << TAG_SHIFT) | id)
    }

    pub fn tag(self) -> Tag {
        match self.0 >> TAG_SHIFT {
            0 => Tag::Bool,
            1 => Tag::Int,
            2 => Tag::Atom,
            3 => Tag::Ctor,
            4 => Tag::Big,
            5 => Tag::Data,
            6 => Tag::Tuple,
            7 => Tag::Set,
            8 => Tag::Seq,
            9 => Tag::Map,
            10 => Tag::BitVec,
            11 => Tag::Char,
            12 => Tag::String,
            13 => Tag::Float,
            14 => Tag::Rational,
            15 => Tag::SmallRat,
            tag => unreachable!("a word with tag {tag}"),
        }
    }

    pub fn as_bool(self) -> Option<bool> {
        match self.0 {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    /// The integer in the payload, if the word is a small integer.
    pub fn as_small(self) -> Option<i64> {
        (self.tag() == Tag::Int).then_some(((self.0 << 8) as i64) >> 8)
    }

    /// The Unicode scalar value in the payload of a `Tag::Char` word.
    pub fn as_char(self) -> char {
        debug_assert_eq!(self.tag(), Tag::Char);
        char::from_u32(self.0 as u32).expect("Tag::Char word holds a valid Unicode scalar")
    }

    /// The index of an atom or of a constructor.
    pub fn index(self) -> u32 {
        self.0 as u32
    }

    /// The type id of an atom or of a constructor.
    pub fn type_id(self) -> u32 {
        ((self.0 & PAYLOAD) >> 32) as u32
    }

    /// The store id of a compound value.
    pub(crate) fn id(self) -> u64 {
        self.0 & PAYLOAD
    }

    /// How far `self` lies after `first` in their type's order, when both are immediate
    /// words of one kind: two integers, two booleans, or two atoms or two constructors of
    /// one type. A sorted, gapless run of such keys holds `self` that far after `first`.
    #[inline]
    pub fn distance(self, first: Word) -> Option<i64> {
        const BOOL: u64 = Tag::Bool as u64;
        const INT: u64 = Tag::Int as u64;
        const ATOM: u64 = Tag::Atom as u64;
        const CTOR: u64 = Tag::Ctor as u64;
        let (a, b) = (self.0, first.0);
        if (a ^ b) >> TAG_SHIFT != 0 {
            return None;
        }
        // The payload, sign-extended from its 56 bits.
        let int = |w: u64| ((w << (64 - TAG_SHIFT)) as i64) >> (64 - TAG_SHIFT);
        match a >> TAG_SHIFT {
            BOOL => Some(a as i64 - b as i64),
            INT => Some(int(a) - int(b)),
            // The tag and the type id are the high 32 bits, the index the low 32.
            ATOM | CTOR if (a ^ b) >> 32 == 0 => Some(i64::from(a as u32) - i64::from(b as u32)),
            _ => None,
        }
    }

    pub fn is_compound(self) -> bool {
        !matches!(
            self.tag(),
            Tag::Bool | Tag::Int | Tag::Atom | Tag::Ctor | Tag::Char | Tag::SmallRat
        )
    }

    pub const fn raw(self) -> u64 {
        self.0
    }
}

impl std::fmt::Debug for Word {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(n) = self.as_small() {
            return write!(f, "{n}");
        }
        match self.tag() {
            Tag::Bool if *self == Word::ABSENT => write!(f, "absent"),
            Tag::Bool => write!(f, "{}", self.0 == 1),
            Tag::Atom => write!(f, "atom{}#{}", self.type_id(), self.index()),
            Tag::Ctor => write!(f, "ctor{}#{}", self.type_id(), self.index()),
            tag => write!(f, "{tag:?}#{}", self.id()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_integers_round_trip() {
        for n in [0, 1, -1, i64::from(i32::MAX), i64::from(i32::MIN), SMALL_MIN, SMALL_MAX] {
            let w = Word::small(n).expect("it fits");
            assert_eq!(w.as_small(), Some(n));
            assert_eq!(w.tag(), Tag::Int);
        }
        assert_eq!(Word::int(-7), Word::small(-7).unwrap());
    }

    #[test]
    fn large_integers_dont_fit() {
        for n in [SMALL_MIN - 1, SMALL_MAX + 1, i64::MIN, i64::MAX] {
            assert_eq!(Word::small(n), None);
        }
    }

    #[test]
    fn atoms_and_constructors_keep_their_type_and_index() {
        let a = Word::atom(3, 7);
        assert_eq!((a.tag(), a.type_id(), a.index()), (Tag::Atom, 3, 7));
        let c = Word::ctor(4, 1);
        assert_eq!((c.tag(), c.type_id(), c.index()), (Tag::Ctor, 4, 1));
        assert_ne!(Word::atom(3, 7), Word::ctor(3, 7));
        assert!(!a.is_compound() && !c.is_compound());
        assert_eq!(Word::TRUE.as_bool(), Some(true));
        assert_eq!(Word::bool(false), Word::FALSE);
    }

    #[test]
    fn small_rationals_round_trip_and_spill_at_bounds() {
        for (n, d) in [
            (0, 1),
            (1, 3),
            (-1, 3),
            (5, 3),
            (-7, 4),
            (SMALL_RAT_NUM_MIN, 1),
            (SMALL_RAT_NUM_MAX, 1),
            (SMALL_RAT_NUM_MIN, SMALL_RAT_DEN_MAX),
            (SMALL_RAT_NUM_MAX, SMALL_RAT_DEN_MAX),
        ] {
            let w = Word::small_rational(n, d).expect("fits inline");
            assert_eq!(w.tag(), Tag::SmallRat);
            assert!(!w.is_compound());
            assert_eq!(w.as_small_rational(), Some((n, d)));
        }
        for (n, d) in [
            (SMALL_RAT_NUM_MIN - 1, 1),
            (SMALL_RAT_NUM_MAX + 1, 1),
            (1, SMALL_RAT_DEN_MAX + 1),
            (1, 0),
            (1, -2),
        ] {
            assert_eq!(Word::small_rational(n, d), None);
        }
    }

    #[test]
    fn a_distance_is_between_immediate_words_of_one_kind() {
        let int = |n| Word::small(n).unwrap();
        assert_eq!(int(5).distance(int(1)), Some(4));
        assert_eq!(int(-3).distance(int(2)), Some(-5));
        assert_eq!(int(SMALL_MAX).distance(int(SMALL_MIN)), Some(SMALL_MAX - SMALL_MIN));
        assert_eq!(Word::TRUE.distance(Word::FALSE), Some(1));
        assert_eq!(Word::atom(3, 7).distance(Word::atom(3, 2)), Some(5));
        assert_eq!(Word::ctor(4, 0).distance(Word::ctor(4, 2)), Some(-2));
        assert_eq!(Word::atom(3, 7).distance(Word::atom(4, 2)), None);
        assert_eq!(Word::atom(3, 7).distance(Word::ctor(3, 2)), None);
        assert_eq!(int(1).distance(Word::TRUE), None);
    }
}
