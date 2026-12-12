//! Fixed-width bit-packed state and type layout for `spock_gpu` (RFD0010).
//!
//! Every eligible `spock_ir::Type` is assigned a deterministic bit width and exact pack/unpack
//! mapping into `[u32; W]` words. Unbounded `Type::Int` fields are stored as signed biased
//! `int_bits`-wide integers with runtime overflow detection so values never wrap silently.

use std::cmp::Ordering;
use std::fmt;

use spock_ir::{ConstId, Program, Rational, Ty, Type, TypeDefKind, TypeId, Value, float::{FloatType, FloatVal}};

/// Maximum universe size for a finite `Set<T>` bitset or finite `Map<K, V>` key domain.
pub const MAX_BITSET_ELEMS: usize = 512;

pub(crate) const BITVEC_REQUIRES_CPU: &str = "fixed-width integers require the CPU check";

/// Why the GPU declines `Nat` (RFD0018): a negative value at a `Nat` boundary must stop the
/// check with an error at its source, and the GPU's packed integers have only an overflow flag
/// that reruns a model on the CPU, so it would not report the boundary faithfully.
pub(crate) const NAT_REQUIRES_CPU: &str =
    "Nat requires the CPU check: the GPU has no Nat boundary check yet";

/// Spock's canonical total order on `Value` (matches `spock_engine::order::cmp`, RFD0001):
/// `false < true`; integers by value; atoms/ctors by index then fields; structs/tuples field by
/// field; sets, seqs, and maps shorter-first then element-by-element.
pub fn cmp_value(a: &Value, b: &Value) -> Ordering {
    let rank = |v: &Value| -> u8 {
        match v {
            Value::Bool(_) => 0,
            Value::Int(_) => 1,
            Value::Atom(_, _) => 2,
            Value::Ctor(_, _, _) => 3,
            Value::Struct(_, _) => 4,
            Value::Tuple(_) => 5,
            Value::Set(_) => 6,
            Value::Seq(_) => 7,
            Value::Map(_) => 8,
            Value::BitVec(_) => 9,
            Value::Char(_) => 10,
            Value::String(_) => 11,
            Value::Float(_) => 12,
            Value::Rational(_) => 13,
        }
    };
    let cmp_slice = |xs: &[Value], ys: &[Value]| -> Ordering {
        for (x, y) in xs.iter().zip(ys) {
            let o = cmp_value(x, y);
            if o.is_ne() {
                return o;
            }
        }
        xs.len().cmp(&ys.len())
    };
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
        (Value::Int(x), Value::Int(y)) => x.cmp(y),
        (Value::BitVec(x), Value::BitVec(y)) => {
            x.ty().cmp(&y.ty()).then_with(|| x.to_int().cmp(&y.to_int()))
        }
        (Value::Char(x), Value::Char(y)) => x.cmp(y),
        (Value::String(x), Value::String(y)) => x.cmp(y),
        (Value::Float(x), Value::Float(y)) => x.total_cmp(*y),
        (Value::Rational(x), Value::Rational(y)) => x.cmp(y),
        (Value::Atom(_, x), Value::Atom(_, y)) => x.cmp(y),
        (Value::Ctor(_, cx, fx), Value::Ctor(_, cy, fy)) => {
            cx.cmp(cy).then_with(|| cmp_slice(fx, fy))
        }
        (Value::Struct(_, fx), Value::Struct(_, fy)) | (Value::Tuple(fx), Value::Tuple(fy)) => {
            cmp_slice(fx, fy)
        }
        (Value::Set(xs), Value::Set(ys)) | (Value::Seq(xs), Value::Seq(ys)) => {
            xs.len().cmp(&ys.len()).then_with(|| cmp_slice(xs, ys))
        }
        (Value::Map(xs), Value::Map(ys)) => xs.len().cmp(&ys.len()).then_with(|| {
            for ((kx, vx), (ky, vy)) in xs.iter().zip(ys) {
                let o = cmp_value(kx, ky).then_with(|| cmp_value(vx, vy));
                if o.is_ne() {
                    return o;
                }
            }
            Ordering::Equal
        }),
        _ => rank(a).cmp(&rank(b)),
    }
}

/// Construct a canonically sorted and deduplicated `Value::Set` (P0-V).
pub fn canonical_set(mut vals: Vec<Value>) -> Value {
    vals.sort_by(cmp_value);
    vals.dedup();
    Value::Set(vals)
}

/// Construct a canonically key-sorted `Value::Map`.
pub fn canonical_map(mut pairs: Vec<(Value, Value)>) -> Value {
    pairs.sort_by(|(kx, _), (ky, _)| cmp_value(kx, ky));
    Value::Map(pairs)
}

/// Check that a `Value::Set` payload is strictly sorted in Spock's canonical order.
pub fn is_canonical_set(vals: &[Value]) -> bool {
    vals.windows(2).all(|w| cmp_value(&w[0], &w[1]) == Ordering::Less)
}
/// Maximum number of entries in a packed map.
pub const MAX_MAP_KEYS: usize = 64;
/// Maximum packed state size in 32-bit words (128 words = 512 bytes = 4,096 bits).
pub const MAX_STATE_WORDS: usize = 128;

/// Why a model cannot be lowered into the fixed-width bit-packed / GPU engine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ineligible {
    pub reason: String,
}

impl Ineligible {
    pub fn new(reason: impl Into<String>) -> Self {
        Self { reason: reason.into() }
    }
}

impl fmt::Display for Ineligible {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.reason)
    }
}

impl std::error::Error for Ineligible {}

/// Minimum number of bits needed to represent `0..count` (at least 1 bit for `count <= 1`).
pub fn bits_for_count(count: u64) -> u32 {
    if count <= 1 { 1 } else { 64 - (count - 1).leading_zeros() }
}

/// Packs a canonical [`Rational`] into 64 bits: high 32 = `num as i32`, low 32 = `den as u32`.
/// Returns `None` if `num` doesn't fit in `i32` or `den` doesn't fit in `1..=u32::MAX`.
pub fn pack_rational_u64(r: Rational) -> Option<u64> {
    let n = i32::try_from(r.num()).ok()?;
    let d = u32::try_from(r.den()).ok()?;
    if d == 0 {
        return None;
    }
    Some((u64::from(n as u32) << 32) | u64::from(d))
}

/// Unpacks a 64-bit GPU rational word `(num: i32, den: u32)` back into a [`Rational`].
pub fn unpack_rational_u64(bits: u64) -> Rational {
    let n = ((bits >> 32) as u32 as i32) as i64;
    let d = (bits as u32) as i64;
    Rational::from_parts_unchecked(n, d)
}

/// Bit-packed representation of one `spock_ir::Ty`.
#[derive(Clone, Debug)]
pub enum PackedTy {
    Bool,
    /// Unicode scalar value (`0..=0x10FFFF`) stored unsigned in 21 bits.
    Char,
    /// Sized IEEE-754 floating-point scalar (`f16` = 16 bits, `f32` = 32 bits) stored as
    /// canonical raw IEEE-754 bits.
    Float(FloatType),
    /// Exact canonical rational packed in 64 bits: high 32 = `num: i32`, low 32 = `den: u32`.
    Rational,
    /// `lo..=hi` stored unsigned as `(v - lo)` in `bits` bits.
    Range {
        lo: i64,
        hi: i64,
        bits: u32,
    },
    /// Unbounded `Type::Int` stored biased unsigned as `(v + (1 << (bits - 1)))` in `bits` bits.
    /// Any write outside `[-(1 << (bits - 1)), (1 << (bits - 1)) - 1]` triggers `overflow_flag`.
    SignedInt {
        bits: u32,
    },
    /// Non-negative unbounded `Type::Int` hint stored unsigned `[0, (1 << bits) - 1]`.
    /// Any write `< 0` or `>= (1 << bits)` triggers `overflow_flag` (widening to `SignedInt`).
    UnsignedInt {
        bits: u32,
    },
    /// Atom type `Atoms(k)` or unit-only `Variant(k)` stored as `0..k` in `bits` bits.
    Enum {
        type_id: TypeId,
        is_variant: bool,
        count: u32,
        bits: u32,
    },
    /// Struct with fields packed consecutively at relative bit offsets.
    Struct {
        type_id: TypeId,
        fields: Vec<PackedField>,
        bits: u32,
    },
    /// Tuple with elements packed consecutively at relative bit offsets.
    Tuple {
        elems: Vec<PackedField>,
        bits: u32,
    },
    /// Algebraic variant with payloads: `tag_bits` followed by union of constructor fields.
    Variant {
        type_id: TypeId,
        tag_bits: u32,
        ctors: Vec<Vec<PackedField>>,
        bits: u32,
    },
    /// Finite `Set<T>` packed as a `domain.len()`-bit bitset.
    BitSet {
        elem_ty: Ty,
        domain: Vec<Value>,
        bits: u32,
    },
    /// Fixed-domain total `Map<K, V>`: flat array of `keys.len()` contiguous `val` slots.
    TotalMap {
        key_ty: Ty,
        val_ty: Ty,
        keys: Vec<Value>,
        val: Box<PackedTy>,
        stride_bits: u32,
        bits: u32,
    },
    /// Partial `Map<K, V>`: `keys.len()` slots, each `1` presence bit + `val.bits()` value bits.
    PartialMap {
        key_ty: Ty,
        val_ty: Ty,
        keys: Vec<Value>,
        val: Box<PackedTy>,
        slot_bits: u32,
        bits: u32,
    },
    /// Auto-widening bounded `Seq<T>`: `len_bits` length header (`0..=cap`) followed by `cap`
    /// fixed `elem` slots. Unused slots `len..cap` are ALWAYS zeroed for canonical equality.
    BoundedSeq {
        elem_ty: Ty,
        elem: Box<PackedTy>,
        cap: u32,
        len_bits: u32,
        stride_bits: u32,
        bits: u32,
    },
}

#[derive(Clone, Debug)]
pub struct PackedField {
    pub name: String,
    pub ty_id: Ty,
    pub ty: PackedTy,
    /// Bit offset relative to the enclosing struct/tuple/variant payload.
    pub bit_offset: u32,
}

impl PackedTy {
    pub fn bits(&self) -> u32 {
        match self {
            PackedTy::Bool => 1,
            PackedTy::Char => 21,
            PackedTy::Float(ft) => ft.bits(),
            PackedTy::Rational => 64,
            PackedTy::Range { bits, .. }
            | PackedTy::SignedInt { bits }
            | PackedTy::UnsignedInt { bits }
            | PackedTy::Enum { bits, .. }
            | PackedTy::Struct { bits, .. }
            | PackedTy::Tuple { bits, .. }
            | PackedTy::Variant { bits, .. }
            | PackedTy::BitSet { bits, .. }
            | PackedTy::TotalMap { bits, .. }
            | PackedTy::PartialMap { bits, .. }
            | PackedTy::BoundedSeq { bits, .. } => *bits,
        }
    }
}

/// Complete packed layout for `program.state`.
#[derive(Clone, Debug)]
pub struct StateLayout {
    pub fields: Vec<PackedField>,
    pub total_bits: u32,
    pub words: usize,
    pub int_bits: u32,
    pub default_int_hint: IntHint,
    pub seq_cap: u32,
    pub has_unbounded_int: bool,
    pub has_seq: bool,
}

/// Per-field integer packing hint (always runtime-checked; overflow widens cleanly).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntHint {
    Signed(u32),
    Unsigned(u32),
}

impl StateLayout {
    /// Plans a fixed-width bit layout for `program.state`.
    /// `total_map_fields[i]` indicates whether state field `i` (if a `Map`) is guaranteed total
    /// across `init` and `next` so presence bits can be omitted.
    pub fn build(
        program: &Program,
        consts: &[Value],
        int_bits: u32,
        default_int_hint: IntHint,
        seq_cap: u32,
        total_map_fields: &[bool],
        field_int_hints: &[IntHint],
    ) -> Result<Self, Ineligible> {
        let TypeDefKind::Struct(state_fields) = &program.def(program.state).kind else {
            return Err(Ineligible::new("state type is not a struct"));
        };
        let mut fields = Vec::with_capacity(state_fields.len());
        let mut bit_offset = 0u32;
        let mut has_unbounded_int = false;
        let mut has_seq = false;
        for (i, f) in state_fields.iter().enumerate() {
            let prefer_total = total_map_fields.get(i).copied().unwrap_or(false);
            let hint = field_int_hints.get(i).copied().unwrap_or(default_int_hint);
            let pty = plan_ty(
                program,
                consts,
                f.ty,
                hint,
                seq_cap,
                prefer_total,
                &mut has_unbounded_int,
                &mut has_seq,
            )?;
            let w = pty.bits();
            fields.push(PackedField { name: f.name.clone(), ty_id: f.ty, ty: pty, bit_offset });
            bit_offset = bit_offset
                .checked_add(w)
                .ok_or_else(|| Ineligible::new("packed state exceeds u32 bit offset"))?;
        }
        let words = (bit_offset as usize).div_ceil(32).max(1);
        if words > MAX_STATE_WORDS {
            return Err(Ineligible::new(format!(
                "packed state needs {words} u32 words ({bit_offset} bits), exceeding limit {MAX_STATE_WORDS}"
            )));
        }
        Ok(StateLayout {
            fields,
            total_bits: bit_offset,
            words,
            int_bits,
            default_int_hint,
            seq_cap,
            has_unbounded_int,
            has_seq,
        })
    }

    /// Packs a state's field values into `self.words` `u32` words.
    /// Returns `Err` if an unbounded `Int` exceeds `self.int_bits` or a value doesn't fit.
    pub fn pack_state(&self, values: &[Value]) -> Result<Vec<u32>, PackError> {
        let mut buf = vec![0u32; self.words];
        for (field, val) in self.fields.iter().zip(values) {
            pack_value(&mut buf, field.bit_offset, &field.ty, val)?;
        }
        Ok(buf)
    }

    /// Precomputes which state fields can be bit-packed straight from `spock_engine::RawSeed`
    /// slotted map words without decoding into `Value::Map`.
    pub fn direct_total_map_fields(&self, raw: &spock_engine::RawSeed<'_>) -> Vec<bool> {
        self.fields
            .iter()
            .enumerate()
            .map(|(i, f)| {
                let PackedTy::TotalMap { keys, val, .. } = &f.ty else {
                    return false;
                };
                if !is_direct_scalar_ty(val) {
                    return false;
                }
                raw.slotted_map_keys(i).as_ref() == Some(keys)
            })
            .collect()
    }

    /// Packs initial state `state_idx` directly from `raw` into `self.words` `u32` words,
    /// avoiding `spock_ir::Value` / `BTreeMap` allocations for scalars and slotted total maps.
    pub fn pack_state_raw(
        &self,
        raw: &spock_engine::RawSeed<'_>,
        state_idx: usize,
        direct_total_maps: &[bool],
    ) -> Result<Vec<u32>, PackError> {
        let mut buf = vec![0u32; self.words];
        for (i, field) in self.fields.iter().enumerate() {
            if direct_total_maps.get(i).copied().unwrap_or(false)
                && let PackedTy::TotalMap { keys, val, stride_bits, .. } = &field.ty
            {
                for k_idx in 0..keys.len() {
                    let s = raw.slotted_map_entry(state_idx, i, k_idx);
                    pack_scalar(
                        &mut buf,
                        field.bit_offset + (k_idx as u32) * *stride_bits,
                        val,
                        s,
                    )?;
                }
                continue;
            }
            if is_direct_scalar_ty(&field.ty) {
                let s = raw.scalar_field(state_idx, i);
                if !matches!(s, spock_engine::RawScalar::Compound) {
                    pack_scalar(&mut buf, field.bit_offset, &field.ty, s)?;
                    continue;
                }
            }
            let val = raw.decode_state_field(state_idx, i);
            pack_value(&mut buf, field.bit_offset, &field.ty, &val)?;
        }
        Ok(buf)
    }

    /// Unpacks `self.words` `u32` words back into `spock_ir::Value` fields.
    pub fn unpack_state(&self, words: &[u32]) -> Vec<Value> {
        self.fields.iter().map(|f| unpack_value(words, f.bit_offset, &f.ty)).collect()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PackError {
    IntOverflow { value: i64, bits: u32 },
    SeqOverflow { len: usize, cap: u32 },
    RangeViolation { value: i64, lo: i64, hi: i64 },
    Unsupported(String),
}

/// Evaluates the finite domain of `ty` in canonical value order, if `ty` is small and finite.
pub fn finite_domain(
    program: &Program,
    consts: &[Value],
    ty: Ty,
    limit: usize,
) -> Result<Vec<Value>, Ineligible> {
    match program.ty(ty) {
        Type::Bool => Ok(vec![Value::Bool(false), Value::Bool(true)]),
        Type::Range { lo, hi } => {
            let lo_v = const_int(consts, *lo)?;
            let hi_v = const_int(consts, *hi)?;
            if hi_v < lo_v {
                return Ok(Vec::new());
            }
            let len = hi_v.checked_sub(lo_v).and_then(|d| d.checked_add(1));
            let Some(len) = len else {
                return Err(Ineligible::new("range domain overflows i64"));
            };
            if len as usize > limit {
                return Err(Ineligible::new(format!(
                    "finite range {lo_v}..={hi_v} ({len} elems) exceeds GPU domain limit {limit}"
                )));
            }
            Ok((lo_v..=hi_v).map(Value::Int).collect())
        }
        Type::Def(id) => match &program.def(*id).kind {
            TypeDefKind::Atoms(atoms) => {
                if atoms.len() > limit {
                    return Err(Ineligible::new(format!(
                        "atom type {} has {} values (> limit {limit})",
                        program.def(*id).name,
                        atoms.len()
                    )));
                }
                Ok((0..atoms.len() as u32).map(|i| Value::Atom(*id, i)).collect())
            }
            TypeDefKind::Variant(ctors) => {
                let mut out = Vec::new();
                for (ci, ctor) in ctors.iter().enumerate() {
                    let mut combos = vec![Vec::new()];
                    for f in &ctor.fields {
                        let dom = finite_domain(program, consts, f.ty, limit)?;
                        let mut next = Vec::new();
                        for prefix in &combos {
                            for v in &dom {
                                if next.len() + out.len() >= limit {
                                    return Err(Ineligible::new(format!(
                                        "variant domain {} exceeds limit {limit}",
                                        program.def(*id).name
                                    )));
                                }
                                let mut p = prefix.clone();
                                p.push(v.clone());
                                next.push(p);
                            }
                        }
                        combos = next;
                    }
                    for fields in combos {
                        out.push(Value::Ctor(*id, ci as u32, fields));
                    }
                }
                Ok(out)
            }
            TypeDefKind::Struct(fields) => {
                let mut combos = vec![Vec::new()];
                for f in fields {
                    let dom = finite_domain(program, consts, f.ty, limit)?;
                    let mut next = Vec::new();
                    for prefix in &combos {
                        for v in &dom {
                            if next.len() > limit {
                                return Err(Ineligible::new(format!(
                                    "struct domain {} exceeds limit {limit}",
                                    program.def(*id).name
                                )));
                            }
                            let mut p = prefix.clone();
                            p.push(v.clone());
                            next.push(p);
                        }
                    }
                    combos = next;
                }
                Ok(combos.into_iter().map(|fs| Value::Struct(*id, fs)).collect())
            }
            TypeDefKind::Abstract => Err(Ineligible::new(format!(
                "abstract type {} is unbounded",
                program.def(*id).name
            ))),
        },
        Type::Tuple(tys) => {
            let mut combos = vec![Vec::new()];
            for t in tys {
                let dom = finite_domain(program, consts, *t, limit)?;
                let mut next = Vec::new();
                for prefix in &combos {
                    for v in &dom {
                        if next.len() > limit {
                            return Err(Ineligible::new("tuple domain exceeds GPU limit"));
                        }
                        let mut p = prefix.clone();
                        p.push(v.clone());
                        next.push(p);
                    }
                }
                combos = next;
            }
            Ok(combos.into_iter().map(Value::Tuple).collect())
        }
        Type::Set(elem_ty) => {
            let max_elem = (usize::BITS - limit.leading_zeros()).min(16) as usize;
            let elem_dom = finite_domain(program, consts, *elem_ty, max_elem)?;
            if elem_dom.len() >= 16 || (1usize << elem_dom.len()) > limit {
                return Err(Ineligible::new(format!(
                    "power set of {} elements exceeds GPU domain limit {limit}",
                    elem_dom.len()
                )));
            }
            // Canonical subset enumeration: shorter-first, then lexicographic (matching Spock value order).
            let n = elem_dom.len();
            let mut subsets: Vec<Vec<Value>> = Vec::with_capacity(1usize << n);
            for mask in 0usize..(1usize << n) {
                let mut s = Vec::with_capacity(mask.count_ones() as usize);
                for (i, v) in elem_dom.iter().enumerate() {
                    if ((mask >> i) & 1) != 0 {
                        s.push(v.clone());
                    }
                }
                subsets.push(s);
            }
            let mut out: Vec<Value> = subsets.into_iter().map(canonical_set).collect();
            out.sort_by(cmp_value);
            Ok(out)
        }
        other => Err(Ineligible::new(format!("type {other:?} does not have a finite GPU domain"))),
    }
}

pub fn const_int(consts: &[Value], id: ConstId) -> Result<i64, Ineligible> {
    match consts.get(id.index()) {
        Some(Value::Int(n)) => Ok(*n),
        other => Err(Ineligible::new(format!("expected Int const #{}, got {other:?}", id.0))),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn plan_ty(
    program: &Program,
    consts: &[Value],
    ty: Ty,
    hint: IntHint,
    seq_cap: u32,
    prefer_total_map: bool,
    has_unbounded_int: &mut bool,
    has_seq: &mut bool,
) -> Result<PackedTy, Ineligible> {
    match program.ty(ty) {
        Type::Bool => Ok(PackedTy::Bool),
        Type::BitVec(_) => Err(Ineligible::new(BITVEC_REQUIRES_CPU)),
        Type::Float(ft @ (FloatType::F16 | FloatType::F32)) => Ok(PackedTy::Float(*ft)),
        Type::Float(_) => Err(Ineligible::new("f8 and f64 require CPU checking")),
        Type::Rational => Ok(PackedTy::Rational),
        Type::Char => Ok(PackedTy::Char),
        Type::String => Err(Ineligible::new("String requires CPU checking")),
        Type::Nat => Err(Ineligible::new(NAT_REQUIRES_CPU)),
        Type::Int => {
            *has_unbounded_int = true;
            Ok(match hint {
                IntHint::Signed(bits) => PackedTy::SignedInt { bits },
                IntHint::Unsigned(bits) => PackedTy::UnsignedInt { bits },
            })
        }
        Type::Range { lo, hi } => {
            let lo_v = const_int(consts, *lo)?;
            let hi_v = const_int(consts, *hi)?;
            if hi_v < lo_v {
                return Err(Ineligible::new(format!("empty range type {lo_v}..={hi_v}")));
            }
            let span = hi_v
                .checked_sub(lo_v)
                .and_then(|d| d.checked_add(1))
                .ok_or_else(|| Ineligible::new("range span overflows i64"))?;
            let bits = bits_for_count(span as u64);
            if bits > 31 {
                return Err(Ineligible::new(format!(
                    "range {lo_v}..={hi_v} needs {bits} bits (> 31-bit packed limit)"
                )));
            }
            Ok(PackedTy::Range { lo: lo_v, hi: hi_v, bits })
        }
        Type::Def(id) => match &program.def(*id).kind {
            TypeDefKind::Atoms(atoms) => {
                let count = atoms.len() as u32;
                let bits = bits_for_count(u64::from(count));
                Ok(PackedTy::Enum { type_id: *id, is_variant: false, count, bits })
            }
            TypeDefKind::Variant(ctors) => {
                let all_unit = ctors.iter().all(|c| c.fields.is_empty());
                let count = ctors.len() as u32;
                let tag_bits = bits_for_count(u64::from(count));
                if all_unit {
                    return Ok(PackedTy::Enum {
                        type_id: *id,
                        is_variant: true,
                        count,
                        bits: tag_bits,
                    });
                }
                let mut packed_ctors = Vec::with_capacity(ctors.len());
                let mut max_payload = 0u32;
                for c in ctors {
                    let mut pfields = Vec::with_capacity(c.fields.len());
                    let mut off = tag_bits;
                    for f in &c.fields {
                        let pty = plan_ty(
                            program,
                            consts,
                            f.ty,
                            hint,
                            seq_cap,
                            false,
                            has_unbounded_int,
                            has_seq,
                        )?;
                        let w = pty.bits();
                        pfields.push(PackedField {
                            name: f.name.clone(),
                            ty_id: f.ty,
                            ty: pty,
                            bit_offset: off,
                        });
                        off += w;
                    }
                    max_payload = max_payload.max(off - tag_bits);
                    packed_ctors.push(pfields);
                }
                Ok(PackedTy::Variant {
                    type_id: *id,
                    tag_bits,
                    ctors: packed_ctors,
                    bits: tag_bits + max_payload,
                })
            }
            TypeDefKind::Struct(fields) => {
                let mut pfields = Vec::with_capacity(fields.len());
                let mut off = 0u32;
                for f in fields {
                    let pty = plan_ty(
                        program,
                        consts,
                        f.ty,
                        hint,
                        seq_cap,
                        false,
                        has_unbounded_int,
                        has_seq,
                    )?;
                    let w = pty.bits();
                    pfields.push(PackedField {
                        name: f.name.clone(),
                        ty_id: f.ty,
                        ty: pty,
                        bit_offset: off,
                    });
                    off += w;
                }
                Ok(PackedTy::Struct { type_id: *id, fields: pfields, bits: off })
            }
            TypeDefKind::Abstract => Err(Ineligible::new(format!(
                "abstract type {} cannot be bit-packed",
                program.def(*id).name
            ))),
        },
        Type::Tuple(tys) => {
            let mut elems = Vec::with_capacity(tys.len());
            let mut off = 0u32;
            for (i, t) in tys.iter().enumerate() {
                let pty =
                    plan_ty(program, consts, *t, hint, seq_cap, false, has_unbounded_int, has_seq)?;
                let w = pty.bits();
                elems.push(PackedField {
                    name: i.to_string(),
                    ty_id: *t,
                    ty: pty,
                    bit_offset: off,
                });
                off += w;
            }
            Ok(PackedTy::Tuple { elems, bits: off })
        }
        Type::Set(elem_ty) => {
            let domain = finite_domain(program, consts, *elem_ty, MAX_BITSET_ELEMS)?;
            let bits = domain.len() as u32;
            Ok(PackedTy::BitSet { elem_ty: *elem_ty, domain, bits })
        }
        Type::Map(k, v) => {
            let keys = finite_domain(program, consts, *k, MAX_MAP_KEYS)?;
            let val = plan_ty(
                program,
                consts,
                *v,
                hint,
                seq_cap,
                prefer_total_map,
                has_unbounded_int,
                has_seq,
            )?;
            let val_bits = val.bits();
            if prefer_total_map {
                let total = val_bits
                    .checked_mul(keys.len() as u32)
                    .ok_or_else(|| Ineligible::new("packed map bit size overflow"))?;
                Ok(PackedTy::TotalMap {
                    key_ty: *k,
                    val_ty: *v,
                    keys,
                    val: Box::new(val),
                    stride_bits: val_bits,
                    bits: total,
                })
            } else {
                let slot_bits = 1 + val_bits;
                let total = slot_bits
                    .checked_mul(keys.len() as u32)
                    .ok_or_else(|| Ineligible::new("packed partial map bit size overflow"))?;
                Ok(PackedTy::PartialMap {
                    key_ty: *k,
                    val_ty: *v,
                    keys,
                    val: Box::new(val),
                    slot_bits,
                    bits: total,
                })
            }
        }
        Type::Seq(elem_ty) => {
            *has_seq = true;
            let elem = plan_ty(
                program,
                consts,
                *elem_ty,
                hint,
                seq_cap,
                false,
                has_unbounded_int,
                has_seq,
            )?;
            let stride_bits = elem.bits();
            let len_bits = bits_for_count(u64::from(seq_cap) + 1);
            let data_bits = stride_bits
                .checked_mul(seq_cap)
                .ok_or_else(|| Ineligible::new("packed seq bit size overflow"))?;
            let total = len_bits
                .checked_add(data_bits)
                .ok_or_else(|| Ineligible::new("packed seq bit size overflow"))?;
            Ok(PackedTy::BoundedSeq {
                elem_ty: *elem_ty,
                elem: Box::new(elem),
                cap: seq_cap,
                len_bits,
                stride_bits,
                bits: total,
            })
        }
    }
}

/// Writes the low `width` bits (`0 < width <= 32`) of `val` into `buf` starting at `bit_offset`.
#[inline]
pub fn write_bits(buf: &mut [u32], bit_offset: u32, width: u32, val: u32) {
    if width == 0 {
        return;
    }
    let word_idx = (bit_offset / 32) as usize;
    let bit_in_word = bit_offset % 32;
    let mask: u32 = if width == 32 { u32::MAX } else { (1u32 << width) - 1 };
    let v = val & mask;
    if bit_in_word + width <= 32 {
        buf[word_idx] = (buf[word_idx] & !(mask << bit_in_word)) | (v << bit_in_word);
    } else {
        let low_bits = 32 - bit_in_word;
        let low_mask = (1u32 << low_bits) - 1;
        buf[word_idx] =
            (buf[word_idx] & !(low_mask << bit_in_word)) | ((v & low_mask) << bit_in_word);
        let high_bits = width - low_bits;
        let high_mask = (1u32 << high_bits) - 1;
        buf[word_idx + 1] = (buf[word_idx + 1] & !high_mask) | (v >> low_bits);
    }
}

/// Reads `width` bits (`0 < width <= 32`) from `buf` starting at `bit_offset`.
#[inline]
pub fn read_bits(buf: &[u32], bit_offset: u32, width: u32) -> u32 {
    if width == 0 {
        return 0;
    }
    let word_idx = (bit_offset / 32) as usize;
    let bit_in_word = bit_offset % 32;
    let mask: u32 = if width == 32 { u32::MAX } else { (1u32 << width) - 1 };
    if bit_in_word + width <= 32 {
        (buf[word_idx] >> bit_in_word) & mask
    } else {
        let low_bits = 32 - bit_in_word;
        let low = buf[word_idx] >> bit_in_word;
        let high = buf[word_idx + 1] << low_bits;
        (low | high) & mask
    }
}

#[inline]
fn is_direct_scalar_ty(ty: &PackedTy) -> bool {
    matches!(
        ty,
        PackedTy::Bool
            | PackedTy::Range { .. }
            | PackedTy::SignedInt { .. }
            | PackedTy::UnsignedInt { .. }
            | PackedTy::Enum { .. }
    )
}

#[inline]
fn pack_scalar(
    buf: &mut [u32],
    offset: u32,
    ty: &PackedTy,
    scalar: spock_engine::RawScalar,
) -> Result<(), PackError> {
    use spock_engine::RawScalar;
    match (ty, scalar) {
        (PackedTy::Bool, RawScalar::Bool(b)) => {
            write_bits(buf, offset, 1, u32::from(b));
            Ok(())
        }
        (PackedTy::Range { lo, hi, bits }, RawScalar::Int(n)) => {
            if n < *lo || n > *hi {
                return Err(PackError::RangeViolation { value: n, lo: *lo, hi: *hi });
            }
            write_bits(buf, offset, *bits, (n - *lo) as u32);
            Ok(())
        }
        (PackedTy::SignedInt { bits }, RawScalar::Int(n)) => {
            let bias = 1i64 << (*bits - 1);
            if n < -bias || n >= bias {
                return Err(PackError::IntOverflow { value: n, bits: *bits });
            }
            write_bits(buf, offset, *bits, (n + bias) as u32);
            Ok(())
        }
        (PackedTy::UnsignedInt { bits }, RawScalar::Int(n)) => {
            let limit = 1i64 << *bits;
            if n < 0 || n >= limit {
                return Err(PackError::IntOverflow { value: n, bits: *bits });
            }
            write_bits(buf, offset, *bits, n as u32);
            Ok(())
        }
        (PackedTy::Enum { is_variant: false, bits, .. }, RawScalar::Atom(idx)) => {
            write_bits(buf, offset, *bits, idx);
            Ok(())
        }
        (PackedTy::Enum { is_variant: true, bits, .. }, RawScalar::Ctor(idx)) => {
            write_bits(buf, offset, *bits, idx);
            Ok(())
        }
        (_, RawScalar::Absent) => Err(PackError::Unsupported("missing key in total map".into())),
        _ => Err(PackError::Unsupported("scalar type mismatch while packing raw seed".into())),
    }
}

pub fn pack_value(
    buf: &mut [u32],
    offset: u32,
    ty: &PackedTy,
    val: &Value,
) -> Result<(), PackError> {
    match (ty, val) {
        (PackedTy::Bool, Value::Bool(b)) => {
            write_bits(buf, offset, 1, u32::from(*b));
            Ok(())
        }
        (PackedTy::Char, Value::Char(c)) => {
            write_bits(buf, offset, 21, *c as u32);
            Ok(())
        }
        (PackedTy::Float(ft), Value::Float(fv)) if fv.ty == *ft => {
            write_bits(buf, offset, ft.bits(), fv.bits as u32);
            Ok(())
        }
        (PackedTy::Rational, Value::Rational(r)) => {
            let bits = pack_rational_u64(*r).ok_or_else(|| {
                PackError::Unsupported(format!(
                    "rational {r} exceeds 32-bit GPU numerator/denominator range"
                ))
            })?;
            write_bits(buf, offset, 32, bits as u32);
            write_bits(buf, offset + 32, 32, (bits >> 32) as u32);
            Ok(())
        }
        (PackedTy::Range { lo, hi, bits }, Value::Int(n)) => {
            if *n < *lo || *n > *hi {
                return Err(PackError::RangeViolation { value: *n, lo: *lo, hi: *hi });
            }
            write_bits(buf, offset, *bits, (*n - *lo) as u32);
            Ok(())
        }
        (PackedTy::SignedInt { bits }, Value::Int(n)) => {
            let bias = 1i64 << (*bits - 1);
            if *n < -bias || *n >= bias {
                return Err(PackError::IntOverflow { value: *n, bits: *bits });
            }
            write_bits(buf, offset, *bits, (*n + bias) as u32);
            Ok(())
        }
        (PackedTy::UnsignedInt { bits }, Value::Int(n)) => {
            let limit = 1i64 << *bits;
            if *n < 0 || *n >= limit {
                return Err(PackError::IntOverflow { value: *n, bits: *bits });
            }
            write_bits(buf, offset, *bits, *n as u32);
            Ok(())
        }
        (PackedTy::Enum { is_variant: false, bits, .. }, Value::Atom(_, idx)) => {
            write_bits(buf, offset, *bits, *idx);
            Ok(())
        }
        (PackedTy::Enum { is_variant: true, bits, .. }, Value::Ctor(_, idx, _)) => {
            write_bits(buf, offset, *bits, *idx);
            Ok(())
        }
        (PackedTy::Struct { fields, .. }, Value::Struct(_, vals)) => {
            for (f, v) in fields.iter().zip(vals) {
                pack_value(buf, offset + f.bit_offset, &f.ty, v)?;
            }
            Ok(())
        }
        (PackedTy::Tuple { elems, .. }, Value::Tuple(vals)) => {
            for (f, v) in elems.iter().zip(vals) {
                pack_value(buf, offset + f.bit_offset, &f.ty, v)?;
            }
            Ok(())
        }
        (PackedTy::Variant { tag_bits, ctors, .. }, Value::Ctor(_, ci, vals)) => {
            write_bits(buf, offset, *tag_bits, *ci);
            for (f, v) in ctors[*ci as usize].iter().zip(vals) {
                pack_value(buf, offset + f.bit_offset, &f.ty, v)?;
            }
            Ok(())
        }
        (PackedTy::BitSet { domain, .. }, Value::Set(elems)) => {
            for elem in elems {
                let idx = domain.iter().position(|d| d == elem).ok_or_else(|| {
                    PackError::Unsupported(format!("set element {elem:?} outside domain"))
                })?;
                write_bits(buf, offset + idx as u32, 1, 1);
            }
            Ok(())
        }
        (PackedTy::TotalMap { keys, val: vty, stride_bits, .. }, Value::Map(entries)) => {
            if entries.len() != keys.len() {
                return Err(PackError::Unsupported(format!(
                    "expected total map of {} keys, got {}",
                    keys.len(),
                    entries.len()
                )));
            }
            for (k, v) in entries {
                let idx = keys.iter().position(|dk| dk == k).ok_or_else(|| {
                    PackError::Unsupported(format!("map key {k:?} outside domain"))
                })?;
                pack_value(buf, offset + idx as u32 * *stride_bits, vty, v)?;
            }
            Ok(())
        }
        (PackedTy::PartialMap { keys, val: vty, slot_bits, .. }, Value::Map(entries)) => {
            for (k, v) in entries {
                let idx = keys.iter().position(|dk| dk == k).ok_or_else(|| {
                    PackError::Unsupported(format!("map key {k:?} outside domain"))
                })?;
                let slot_off = offset + idx as u32 * *slot_bits;
                write_bits(buf, slot_off, 1, 1);
                pack_value(buf, slot_off + 1, vty, v)?;
            }
            Ok(())
        }
        (PackedTy::BoundedSeq { elem, cap, len_bits, stride_bits, .. }, Value::Seq(vals)) => {
            if vals.len() > *cap as usize {
                return Err(PackError::SeqOverflow { len: vals.len(), cap: *cap });
            }
            write_bits(buf, offset, *len_bits, vals.len() as u32);
            let base = offset + *len_bits;
            for (i, v) in vals.iter().enumerate() {
                pack_value(buf, base + i as u32 * *stride_bits, elem, v)?;
            }
            // Zero-pad unused slots for canonical equality (in case buf is reused).
            let mut zoff = base + vals.len() as u32 * *stride_bits;
            let mut rem = (*cap - vals.len() as u32) * *stride_bits;
            while rem > 0 {
                let chunk = rem.min(32);
                write_bits(buf, zoff, chunk, 0);
                zoff += chunk;
                rem -= chunk;
            }
            Ok(())
        }
        (t, v) => Err(PackError::Unsupported(format!("cannot pack value {v:?} as {t:?}"))),
    }
}

pub fn unpack_value(words: &[u32], offset: u32, ty: &PackedTy) -> Value {
    match ty {
        PackedTy::Bool => Value::Bool(read_bits(words, offset, 1) != 0),
        PackedTy::Char => {
            Value::Char(char::from_u32(read_bits(words, offset, 21)).unwrap_or('\0'))
        }
        PackedTy::Float(ft) => {
            Value::Float(FloatVal::from_bits(*ft, u64::from(read_bits(words, offset, ft.bits()))))
        }
        PackedTy::Rational => {
            let lo = u64::from(read_bits(words, offset, 32));
            let hi = u64::from(read_bits(words, offset + 32, 32));
            Value::Rational(unpack_rational_u64((hi << 32) | lo))
        }
        PackedTy::Range { lo, bits, .. } => {
            Value::Int(*lo + i64::from(read_bits(words, offset, *bits)))
        }
        PackedTy::SignedInt { bits } => {
            let bias = 1i64 << (*bits - 1);
            Value::Int(i64::from(read_bits(words, offset, *bits)) - bias)
        }
        PackedTy::UnsignedInt { bits } => Value::Int(i64::from(read_bits(words, offset, *bits))),
        PackedTy::Enum { type_id, is_variant: false, bits, .. } => {
            Value::Atom(*type_id, read_bits(words, offset, *bits))
        }
        PackedTy::Enum { type_id, is_variant: true, bits, .. } => {
            Value::Ctor(*type_id, read_bits(words, offset, *bits), Vec::new())
        }
        PackedTy::Struct { type_id, fields, .. } => Value::Struct(
            *type_id,
            fields.iter().map(|f| unpack_value(words, offset + f.bit_offset, &f.ty)).collect(),
        ),
        PackedTy::Tuple { elems, .. } => Value::Tuple(
            elems.iter().map(|f| unpack_value(words, offset + f.bit_offset, &f.ty)).collect(),
        ),
        PackedTy::Variant { type_id, tag_bits, ctors, .. } => {
            let ci = read_bits(words, offset, *tag_bits);
            let fields = ctors[ci as usize]
                .iter()
                .map(|f| unpack_value(words, offset + f.bit_offset, &f.ty))
                .collect();
            Value::Ctor(*type_id, ci, fields)
        }
        PackedTy::BitSet { domain, .. } => {
            let mut out = Vec::new();
            for (i, elem) in domain.iter().enumerate() {
                if read_bits(words, offset + i as u32, 1) != 0 {
                    out.push(elem.clone());
                }
            }
            Value::Set(out)
        }
        PackedTy::TotalMap { keys, val: vty, stride_bits, .. } => {
            let entries = keys
                .iter()
                .enumerate()
                .map(|(i, k)| {
                    (k.clone(), unpack_value(words, offset + i as u32 * *stride_bits, vty))
                })
                .collect();
            Value::Map(entries)
        }
        PackedTy::PartialMap { keys, val: vty, slot_bits, .. } => {
            let mut entries = Vec::new();
            for (i, k) in keys.iter().enumerate() {
                let slot_off = offset + i as u32 * *slot_bits;
                if read_bits(words, slot_off, 1) != 0 {
                    entries.push((k.clone(), unpack_value(words, slot_off + 1, vty)));
                }
            }
            Value::Map(entries)
        }
        PackedTy::BoundedSeq { elem, len_bits, stride_bits, .. } => {
            let len = read_bits(words, offset, *len_bits) as usize;
            let base = offset + *len_bits;
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                out.push(unpack_value(words, base + i as u32 * *stride_bits, elem));
            }
            Value::Seq(out)
        }
    }
}
