//! Lowers a concrete `spock_ir::Program` into a flat, GPU-friendly `PackedProgram` (RFD0010).
//!
//! All non-recursive action calls (`Step::Bind`), `Step::Any`, and finite `Step::OneOf`
//! quantifiers are flattened into a flat table of ground `FlatAction`s so CPU and GPU backends
//! can evaluate an `enabled_mask(state)` bitmask followed by a single shared `build_and_emit`
//! path (avoiding GPU I-cache blowup across many action branches).

use std::collections::HashMap;
use std::rc::Rc;

use spock_ir::{
    BinOp, Builtin, Domain, Expr, ExprKind, FnId, LocalId, PathStep, Pattern, Program, Rational,
    RationalOp, Step, TextOp, Ty, Type, TypeDefKind, UnOp, Value,
    bitvec::{BitVec, BitVecType, BvOp},
    float::{FloatOp, FloatType, FloatVal},
};

use crate::layout::{
    Ineligible, IntHint, MAX_BITSET_ELEMS, PackedField, PackedTy, StateLayout, canonical_map,
    canonical_set, const_int, finite_domain, is_canonical_set, pack_rational_u64, pack_value,
    plan_ty,
};

/// Maximum number of flattened ground actions supported in one GPU kernel.
pub const MAX_FLAT_ACTIONS: usize = 512;
/// Maximum inlining depth for recursive pure functions (e.g. `ewd998::sum`).
const MAX_REC_DEPTH: usize = 16;
/// Maximum constant integer range size materialized into a Value::Set on GPU.
const MAX_CONST_RANGE_MATERIALIZE: i64 = 4096;
/// Maximum constant integer range span lowered to an MSL QuantRange loop (avoids GPU watchdog).
/// A `QuantRange` whose bounds are only known at runtime checks its span against this too and
/// faults to the CPU when it is wider (P1-W).
pub(crate) const MAX_QUANT_RANGE_SPAN: i64 = 65_536;
/// Maximum constant set size unrolled into a quantifier PExpr tree.
const MAX_CONST_QUANT_UNROLL: usize = 512;
/// Most `PExpr` nodes that unrolling quantifiers may produce while lowering one program. Each
/// unrolled body is charged its size, so a nested body is charged once per enclosing unroll and
/// the cost of lowering itself stays bounded. Without it, nested unrolls lowered
/// `|domain|^depth` bodies until memory ran out (P1-V).
const MAX_UNROLL_NODES: usize = 1 << 22;
/// Most `PExpr` nodes in one lowered program. Code size grows linearly with it, so this keeps
/// a program that would blow past the MSL/CUDA source caps from being emitted at all (P1-V).
const MAX_PROGRAM_NODES: usize = 1 << 20;
/// Most expression nodes one GPU thread may evaluate for one state, counting a loop body once
/// per trip (`program_work`). One thread runs one state to completion inside a single dispatch,
/// so this bounds how long a dispatch can run whatever the spec; without it, nested set loops
/// ran one thread for minutes, long enough for the OS GPU watchdog (P1-W). At the measured
/// 10-15 ns per node on an M4 Pro and on a 2080 Ti, the limit is about 50 ms per state; the
/// corpus peaks at about 1.8M (`paxos three_ballots`).
const MAX_THREAD_WORK: u64 = 1 << 22;

/// A thread that processes several levels must stay inside the same watchdog
/// budget as a single state.
pub(crate) fn batch_work_limit(prog: &PackedProgram) -> usize {
    (MAX_THREAD_WORK / program_work(prog).max(1)) as usize
}

/// Most `lower_expr` calls while lowering one program. A body re-lowered once per element of
/// its domain (unrolled `choose`, set comprehensions, quantifiers) grows with the product of
/// the domains it is nested in; this stops the lowering itself before it runs out of memory,
/// whichever construct does the re-lowering, inlined recursive calls included (P1-V
/// residual). The corpus peaks at about 375,000 (`vote_proof three_acceptors`).
const MAX_LOWER_CALLS: usize = 1 << 21;
/// Deepest nesting of `lower_expr`, `lower_step` and `collect_step_yields` calls. Lowering
/// recurses once per level of the spec's expressions and steps, inlined calls included, so a
/// long `else if` chain overflowed the lowering thread's stack and aborted the process (P1-Y).
/// Past this the spec runs on the CPU. The corpus peaks at 66.
const MAX_LOWER_NESTING: usize = 2_000;
/// Deepest `PExpr` (and `FieldWrite::Cond`) nesting in a lowered program. The emitters and the
/// packed evaluator recurse once per level on the caller's threads, which have ordinary stacks,
/// and builders that chain terms (`x in {a, b, ...}`, say) nest deeper than the spec does (P1-Y).
/// The corpus peaks at 115.
const MAX_PEXPR_DEPTH: usize = 2_000;

/// A narrow set must contain exactly one packed chunk; otherwise use the CPU backend.
fn single_chunk(chunks: Vec<PExpr>) -> Result<PExpr, Ineligible> {
    let [chunk] = <[PExpr; 1]>::try_from(chunks)
        .map_err(|_| Ineligible::new("single-chunk set has the wrong number of chunks"))?;
    Ok(chunk)
}

/// Combine associative short-circuiting terms into a balanced tree while preserving
/// their left-to-right evaluation and error order.
fn fold_balanced_bin(op: PBinOp, mut items: Vec<PExpr>, default: PExpr) -> PExpr {
    while items.len() > 1 {
        let mut next = Vec::with_capacity(items.len().div_ceil(2));
        let mut it = items.into_iter();
        while let Some(a) = it.next() {
            if let Some(b) = it.next() {
                let folded = match (op, &a, &b) {
                    (PBinOp::Or, PExpr::Bool(true), _) => Some(PExpr::Bool(true)),
                    (PBinOp::Or, PExpr::Bool(false), _) => Some(b.clone()),
                    (PBinOp::Or, _, PExpr::Bool(false)) => Some(a.clone()),
                    (PBinOp::And, PExpr::Bool(false), _) => Some(PExpr::Bool(false)),
                    (PBinOp::And, PExpr::Bool(true), _) => Some(b.clone()),
                    (PBinOp::And, _, PExpr::Bool(true)) => Some(a.clone()),
                    _ => None,
                };
                next.push(folded.unwrap_or_else(|| PExpr::Bin {
                    op,
                    lhs: Box::new(a),
                    rhs: Box::new(b),
                }));
            } else {
                next.push(a);
            }
        }
        items = next;
    }
    items.pop().unwrap_or(default)
}

/// Which state buffer a scalar read targets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StateRef {
    Cur,
    Next,
}

/// Scalar storage format of a leaf bitfield.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalarKind {
    Bool,
    Range {
        lo: i64,
        hi: i64,
        bits: u32,
    },
    /// Per-field interval-packed `Type::Int` (`[lo, hi]` in `bits` bits; OOB traps `IntOverflow`).
    IntervalInt {
        lo: i64,
        hi: i64,
        bits: u32,
    },
    /// Slot packed inside a 32-bit mixed-radix product word (`TypedTLA.mixedRadix_*`).
    /// Logical value is `lo + ((word / stride) % radix)`; `check`: `0` = RangeViolation, `1` = IntOverflow.
    MixedRadix {
        group_bits: u32,
        stride: u32,
        radix: u32,
        lo: i64,
        check: u8,
    },
    SignedInt {
        bits: u32,
    },
    UnsignedInt {
        bits: u32,
    },
    /// `Type::Nat` stored unsigned in `bits` bits: `< 0` traps `EvalError`, `>= 2^bits`
    /// traps `IntOverflow` (widening the bit-width ladder).
    Nat {
        bits: u32,
    },
    Enum {
        count: u32,
        bits: u32,
    },
    /// Raw packed bitfield up to 32 bits (used for payload `Variant`, `Char`, `f16`, `f32`).
    RawBits {
        bits: u32,
    },
    /// Raw packed 64-bit value (used for exact GPU `Rational` `(num: i32, den: u32)`).
    RawBits64,
    /// Finite bitset up to 64 elements stored directly in `bits` bits (manipulated as `u64`).
    BitSet64 {
        bits: u32,
    },
    /// Dead-bit compacted bitset: only the `bits = live_mask.count_ones()` reachable bits in
    /// `live_mask` are stored contiguously in state, scattered/gathered on read/write.
    MaskedBitSet64 {
        bits: u32,
        live_mask: u64,
    },
}

impl ScalarKind {
    pub fn bits(self) -> u32 {
        match self {
            ScalarKind::Bool => 1,
            ScalarKind::RawBits64 => 64,
            ScalarKind::MixedRadix { group_bits, .. } => group_bits,
            ScalarKind::Range { bits, .. }
            | ScalarKind::IntervalInt { bits, .. }
            | ScalarKind::SignedInt { bits }
            | ScalarKind::UnsignedInt { bits }
            | ScalarKind::Nat { bits }
            | ScalarKind::Enum { bits, .. }
            | ScalarKind::RawBits { bits }
            | ScalarKind::BitSet64 { bits }
            | ScalarKind::MaskedBitSet64 { bits, .. } => bits,
        }
    }

    pub fn from_packed(ty: &PackedTy) -> Result<Self, Ineligible> {
        match ty {
            PackedTy::Bool => Ok(ScalarKind::Bool),
            PackedTy::Char => Ok(ScalarKind::RawBits { bits: 21 }),
            PackedTy::BitVec(bv) if bv.width.bits() <= 32 => {
                Ok(ScalarKind::RawBits { bits: bv.width.bits() })
            }
            PackedTy::BitVec(_) => Ok(ScalarKind::RawBits64),
            PackedTy::Float(ft) if ft.bits() <= 32 => Ok(ScalarKind::RawBits { bits: ft.bits() }),
            PackedTy::Rational => Ok(ScalarKind::RawBits64),
            PackedTy::Range { lo, hi, bits } => {
                Ok(ScalarKind::Range { lo: *lo, hi: *hi, bits: *bits })
            }
            PackedTy::IntervalInt { lo, hi, bits } => {
                Ok(ScalarKind::IntervalInt { lo: *lo, hi: *hi, bits: *bits })
            }
            PackedTy::SignedInt { bits } => Ok(ScalarKind::SignedInt { bits: *bits }),
            PackedTy::UnsignedInt { bits } => Ok(ScalarKind::UnsignedInt { bits: *bits }),
            PackedTy::Nat { bits } => Ok(ScalarKind::Nat { bits: *bits }),
            PackedTy::Enum { count, bits, .. } => {
                Ok(ScalarKind::Enum { count: *count, bits: *bits })
            }
            PackedTy::Variant { bits, .. } if *bits <= 32 => {
                Ok(ScalarKind::RawBits { bits: *bits })
            }
            PackedTy::Struct { bits, .. } | PackedTy::Tuple { bits, .. } if *bits <= 32 => {
                Ok(ScalarKind::RawBits { bits: *bits })
            }
            PackedTy::BitSet { bits, .. } if *bits <= 64 => {
                Ok(ScalarKind::BitSet64 { bits: *bits })
            }
            other => {
                Err(Ineligible::new(format!("non-scalar packed type {other:?} in scalar position")))
            }
        }
    }
}

/// What a single pass over the occupied bits of a set produces.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SetFold {
    Any,
    All,
    /// First value satisfying the body, or a failure if there is none.
    Choose,
    /// Keep each bit in one word exactly when its predicate holds.
    Filter,
    /// A comprehension contributes one mask for the current output word.
    Union,
}

/// Pure, allocation-free bit-op expression evaluated on CPU or GPU (`i64` / `u64` / `bool`).
#[derive(Clone, Debug)]
pub enum PExpr {
    Bool(bool),
    Int(i64),
    /// Bitset literal (up to 64 bits).
    Bits(u64),
    /// Loop binder index (from `ForAll` / `Exists` / `RangeSum` or `Let`).
    Var(u32),
    /// Read a fixed-offset scalar field from `cur` or `next`.
    Read {
        which: StateRef,
        bit_offset: u32,
        kind: ScalarKind,
    },
    /// Read a dynamically indexed scalar slot from a `TotalMap` or `PartialMap`.
    ReadIndexed {
        which: StateRef,
        base_offset: u32,
        stride_bits: u32,
        count: u32,
        is_partial: bool,
        index: Box<PExpr>,
        kind: ScalarKind,
    },
    /// Check presence bit of a `PartialMap` at dynamic `index` (returns `Bool`).
    HasKey {
        which: StateRef,
        base_offset: u32,
        slot_bits: u32,
        count: u32,
        index: Box<PExpr>,
    },
    /// Map cardinality for `PartialMap` (count present slots).
    MapLen {
        which: StateRef,
        base_offset: u32,
        slot_bits: u32,
        count: u32,
    },
    Not(Box<PExpr>),
    Neg(Box<PExpr>),
    /// RFD0018 `Nat` boundary check: evaluates inner integer, traps `EvalError` if `< 0`.
    ToNat(Box<PExpr>),
    Bin {
        op: PBinOp,
        lhs: Box<PExpr>,
        rhs: Box<PExpr>,
    },
    /// `popcount(bits)` returning `Int`.
    BitLen(Box<PExpr>),
    /// `(bits >> idx) & 1 != 0` with bounds check `0 <= idx < domain_len`.
    BitIn {
        idx: Box<PExpr>,
        set: Box<PExpr>,
        domain_len: u32,
    },
    /// `1u64 << idx` (singleton bitset) — sets `FLAG_RANGE_VIOL` if `idx` is outside `0..domain_len`.
    BitSingleton {
        idx: Box<PExpr>,
        domain_len: u32,
    },
    /// Bitset range `lo..=hi` (for `RangeSet` comprehensions).
    BitRange {
        lo: Box<PExpr>,
        hi: Box<PExpr>,
        domain_lo: i64,
        domain_len: u32,
    },
    If {
        cond: Box<PExpr>,
        then: Box<PExpr>,
        otherwise: Box<PExpr>,
    },
    Let {
        var: u32,
        val: Box<PExpr>,
        body: Box<PExpr>,
    },
    /// Bounded integer loop quantifier: `for var in lo..=hi` (inclusive).
    QuantRange {
        exists: bool,
        var: u32,
        lo: Box<PExpr>,
        hi: Box<PExpr>,
        body: Box<PExpr>,
    },
    /// Packs tag + payload sub-fields into a single `<= 32`-bit raw value (for payload `Variant`).
    PackBits {
        parts: Vec<(u32, ScalarKind, PExpr)>,
    },
    /// Extracts a typed sub-field from a packed `<= 32`-bit raw value.
    ExtractBits {
        val: Box<PExpr>,
        bit_offset: u32,
        kind: ScalarKind,
    },
    /// Minimum (`is_max = false`) or maximum (`is_max = true`) element of a non-empty 64-bit bitset.
    BitExtremum {
        is_max: bool,
        set: Box<PExpr>,
        domain_lo: i64,
    },
    /// Fold over the members of a bitset of a linear domain, in ascending order: `var`
    /// receives `domain_lo + idx` for each member index `idx`. `words` hold the set 64 members
    /// at a time (`words[w]` bit `b` is member `64 * w + b`), so
    /// `domain_len <= 64 * words.len()`; the body is emitted once whatever the width (P1-V).
    QuantBits {
        fold: SetFold,
        var: u32,
        words: Vec<PExpr>,
        domain_lo: i64,
        domain_len: u32,
        body: Box<PExpr>,
    },
    /// Runtime sequence capacity check: evaluates `len`; if `len < 0` raises `EvalError`,
    /// if `len > cap` raises `SeqOverflow` (triggering clean `seq_cap` auto-widening),
    /// otherwise returns `len`.
    CheckSeqCap {
        len: Box<PExpr>,
        cap: u32,
    },
    /// GPU fixed-width machine-integer operation (`u8..u64`, `i8..i64`).
    /// `ty` is the operand `BitVecType` (or target type for `BvOp::Cast`), and `src_ty` is
    /// `Some(from)` when `Cast` converts from another `BitVec` rather than `Int`/`Nat`.
    BitVecOp {
        op: BvOp,
        ty: BitVecType,
        src_ty: Option<BitVecType>,
        a: Box<PExpr>,
        b: Option<Box<PExpr>>,
    },
    /// Sized IEEE-754 floating-point operation (`f16` or `f32`, raw canonical IEEE bits in `Val`).
    FloatOp {
        op: FloatOp,
        ty: FloatType,
        a: Box<PExpr>,
        b: Option<Box<PExpr>>,
    },
    /// Exact canonical rational operation (`(num: i32, den: u32)` packed in 64-bit `Val`).
    RationalOp {
        op: RationalOp,
        a: Box<PExpr>,
        b: Option<Box<PExpr>>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PBinOp {
    And,
    Or,
    Implies,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitOr,
    BitAnd,
    BitDiff,
    /// `(lhs & ~rhs) == 0`
    BitSubset,
}

/// One write into `next` state words.
#[derive(Clone, Debug)]
pub enum FieldWrite {
    /// Fixed-offset scalar write (with range/overflow check matching `kind`).
    Scalar {
        bit_offset: u32,
        kind: ScalarKind,
        value: PExpr,
        /// Optional field name for TypeOK range-violation diagnostics.
        field_name: String,
    },
    /// Dynamically indexed map entry write (sets presence bit if `is_partial`).
    Indexed {
        base_offset: u32,
        stride_bits: u32,
        count: u32,
        is_partial: bool,
        index: PExpr,
        kind: ScalarKind,
        value: PExpr,
        field_name: String,
    },
    /// Clears presence bit (and zeros payload bits) of a `PartialMap` entry.
    RemoveKey { base_offset: u32, slot_bits: u32, count: u32, index: PExpr },
    /// Zeroes `width` consecutive bits starting at `bit_offset` (canonical padding for unused seq slots).
    ZeroBits { bit_offset: u32, width: u32 },
    /// Conditional block of field writes (`if (cond) { then } else { otherwise }`).
    Cond { cond: PExpr, then: Vec<FieldWrite>, otherwise: Vec<FieldWrite> },
    /// Binds `var` to `val` for the writes after it in its block, so a value several writes
    /// read, such as a sequence's new length, is computed once (P2-AV). Its errors are those
    /// of the write it replaces, `field_name`'s.
    Let { var: u32, val: PExpr, field_name: String },
}

/// One precondition step of a flattened action, evaluated left-to-right.
#[derive(Clone, Debug)]
pub enum PreStep {
    /// Boolean guard (`require` / branch condition); false skips the action.
    Guard(PExpr),
    /// Eagerly evaluated `let` binding shared across subsequent guards and writes (CSE).
    Let { var: u32, val: PExpr },
}

/// One ground deterministic transition branch.
#[derive(Clone, Debug)]
pub struct FlatAction {
    pub name: String,
    pub pre: Vec<PreStep>,
    pub writes: Vec<FieldWrite>,
}

/// Complete lowered model ready for packed CPU execution or GPU MSL codegen.
/// Lowered liveness plan attached to a `PackedProgram` for GPU liveness checking.
#[derive(Clone, Debug)]
pub struct PackedLiveness {
    /// Lowered `fn(self) -> Bool` expressions for each state atom (len <= 32).
    pub state_preds: Vec<PExpr>,
    /// Lowered `fn(self, next) -> Bool` expressions for each step atom (len <= 32).
    pub step_preds: Vec<PExpr>,
    /// Predicate masks exclusive to model fairness. Property predicates
    /// (including extracted fairness) are always evaluated up front.
    pub deferred_states: u32,
    pub deferred_steps: u32,
    /// Negated GBA automata and fairness instances for every liveness part.
    pub parts: Vec<spock_engine::LivePart>,
}

impl PackedLiveness {
    pub(crate) fn defers_fairness(&self) -> bool {
        self.deferred_states | self.deferred_steps != 0
    }
}

#[derive(Clone, Debug)]
pub struct PackedProgram {
    pub layout: StateLayout,
    pub actions: Vec<FlatAction>,
    pub invariants: Vec<(String, PExpr)>,
    pub step_properties: Vec<(String, PExpr)>,
    pub constraints: Vec<PExpr>,
    pub step_constraints: Vec<PExpr>,
    pub deadlock: bool,
    pub terminal: Option<PExpr>,
    pub liveness: Option<PackedLiveness>,
}

fn is_total_map_value(program: &Program, consts: &[Value], ty: Ty, val: &Value) -> bool {
    match (program.ty(ty), val) {
        (Type::Map(k, v), Value::Map(entries)) => {
            let Ok(keys) = finite_domain(program, consts, *k, crate::layout::MAX_MAP_KEYS) else {
                return false;
            };
            entries.len() == keys.len()
                && entries.iter().all(|(_, ev)| {
                    if matches!(program.ty(*v), Type::Map(..)) {
                        is_total_map_value(program, consts, *v, ev)
                    } else {
                        true
                    }
                })
        }
        _ => false,
    }
}

/// Infers which top-level `Map` state fields are total across `init_states` and never shrink via
/// `Builtin::Remove`. Conservative: falls back to `PartialMap` whenever unsure.
pub fn infer_total_map_fields(
    program: &Program,
    consts: &[Value],
    init_states: &[Vec<Value>],
) -> Vec<bool> {
    let TypeDefKind::Struct(state_fields) = &program.def(program.state).kind else {
        return Vec::new();
    };
    let may_shrink = program_may_shrink_maps(program);
    state_fields
        .iter()
        .enumerate()
        .map(|(i, f)| {
            if may_shrink || !matches!(program.ty(f.ty), Type::Map(..)) {
                return false;
            }
            !init_states.is_empty()
                && init_states
                    .iter()
                    .all(|s| s.get(i).is_some_and(|v| is_total_map_value(program, consts, f.ty, v)))
        })
        .collect()
}

/// Like [`infer_total_map_fields`], scanning [`spock_engine::RawSeed`] slots directly without
/// decoding every initial state into `Vec<Value>`.
pub fn infer_total_map_fields_raw(
    program: &Program,
    consts: &[Value],
    raw: &spock_engine::RawSeed<'_>,
) -> Vec<bool> {
    let TypeDefKind::Struct(state_fields) = &program.def(program.state).kind else {
        return Vec::new();
    };
    if raw.is_empty() {
        return vec![false; state_fields.len()];
    }
    let may_shrink = program_may_shrink_maps(program);
    state_fields
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let Type::Map(k, v) = program.ty(f.ty) else {
                return false;
            };
            if may_shrink {
                return false;
            }
            if !matches!(program.ty(*v), Type::Map(..))
                && let Ok(expected_keys) =
                    finite_domain(program, consts, *k, crate::layout::MAX_MAP_KEYS)
                && let Some(slot_keys) = raw.slotted_map_keys(i)
                && slot_keys.len() == expected_keys.len()
            {
                return raw.slotted_map_all_present(i);
            }
            (0..raw.len()).all(|s| {
                let val = raw.decode_state_field(s, i);
                is_total_map_value(program, consts, f.ty, &val)
            })
        })
        .collect()
}

fn program_may_shrink_maps(program: &Program) -> bool {
    fn expr_may_shrink(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Builtin(Builtin::Remove, _) => true,
            ExprKind::Map(_) => true,
            ExprKind::MapOf { domain, value, .. } => {
                matches!(domain.as_ref(), Domain::Set(_)) || expr_may_shrink(value)
            }
            ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => {
                expr_may_shrink(a)
            }
            ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
                expr_may_shrink(a) || expr_may_shrink(b)
            }
            ExprKind::Builtin(_, args)
            | ExprKind::Call(_, args)
            | ExprKind::Struct(_, args)
            | ExprKind::Ctor(_, _, args)
            | ExprKind::Tuple(args)
            | ExprKind::Set(args)
            | ExprKind::Seq(args)
            | ExprKind::Enabled(_, args) => args.iter().any(expr_may_shrink),
            ExprKind::If { cond, then, otherwise } => {
                expr_may_shrink(cond) || expr_may_shrink(then) || expr_may_shrink(otherwise)
            }
            ExprKind::Match { scrutinee, arms } => {
                expr_may_shrink(scrutinee) || arms.iter().any(|(_, b)| expr_may_shrink(b))
            }
            ExprKind::Let { value, body, .. } => expr_may_shrink(value) || expr_may_shrink(body),
            ExprKind::Update { base, updates } => {
                expr_may_shrink(base)
                    || updates.iter().any(|(p, v)| {
                        expr_may_shrink(v)
                            || p.iter().any(|ps| match ps {
                                PathStep::Index(ix) => expr_may_shrink(ix),
                                _ => false,
                            })
                    })
            }
            ExprKind::Quant { binders, body, .. } => {
                binders.iter().any(|(_, d)| matches!(d, Domain::Set(e) if expr_may_shrink(e)))
                    || expr_may_shrink(body)
            }
            ExprKind::Choose { domain, body, .. } => {
                matches!(domain.as_ref(), Domain::Set(e) if expr_may_shrink(e))
                    || expr_may_shrink(body)
            }
            ExprKind::SetOf { binders, filter, value } => {
                binders.iter().any(|(_, d)| matches!(d, Domain::Set(e) if expr_may_shrink(e)))
                    || filter.as_ref().is_some_and(|f| expr_may_shrink(f))
                    || expr_may_shrink(value)
            }
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Atom(..)
            | ExprKind::Const(_)
            | ExprKind::Local(_) => false,
        }
    }
    fn step_may_shrink(s: &Step) -> bool {
        match s {
            Step::Yield(e) => expr_may_shrink(e),
            Step::Random { domain, outcome, .. } => {
                matches!(domain, Domain::Set(e) if expr_may_shrink(e)) || expr_may_shrink(outcome)
            }
            Step::Stop => false,
            Step::Let { value, then, .. } => expr_may_shrink(value) || step_may_shrink(then),
            Step::OneOf { domain, then, .. } => {
                matches!(domain, Domain::Set(e) if expr_may_shrink(e)) || step_may_shrink(then)
            }
            Step::Any(steps) => steps.iter().any(step_may_shrink),
            Step::If { cond, then, otherwise } => {
                expr_may_shrink(cond) || step_may_shrink(then) || step_may_shrink(otherwise)
            }
            Step::Match { scrutinee, arms } => {
                expr_may_shrink(scrutinee) || arms.iter().any(|(_, b)| step_may_shrink(b))
            }
            Step::Bind { args, then, .. } => {
                args.iter().any(expr_may_shrink) || step_may_shrink(then)
            }
        }
    }
    program.fns.iter().any(|f| expr_may_shrink(&f.body))
        || program
            .actions
            .iter()
            .enumerate()
            .any(|(i, a)| i != program.model.init.index() && step_may_shrink(&a.body))
}

/// A branching-time check needs the full successor relation, not just the states the GPU has seen.
/// Refuse even safety-only lowering: a partial check must not be mistaken for a CTL verdict.
pub(crate) fn branching_eligibility(program: &Program) -> Result<(), Ineligible> {
    if program.model.properties.iter().any(|p| matches!(p.formula, spock_ir::Temporal::Branch(_))) {
        return Err(Ineligible::new("branching-time properties require the CPU reachable graph"));
    }
    if program.model.properties.iter().any(|p| p.formula.past_safety().is_some()) {
        return Err(Ineligible::new("past-time properties require the CPU history check"));
    }
    if program.model.properties.iter().any(|p| p.formula.contains_temporal_ext()) {
        return Err(Ineligible::new(
            "`guarantees`, `exists_var`, and `forall_var` properties require the CPU engine",
        ));
    }
    Ok(())
}

const RANDOM_REQUIRES_CPU: &str = "random models require the CPU probability check";

pub(crate) fn probability_eligibility(program: &Program) -> Result<(), Ineligible> {
    if program.probability_model().map_err(Ineligible::new)? {
        return Err(Ineligible::new(RANDOM_REQUIRES_CPU));
    }
    Ok(())
}

/// Fixed-width integers (`u8..u64`, `i8..i64`) are supported natively on GPU with exact
/// checked/wrapping/saturating arithmetic and overflow/div-zero/shift-bound trapping.
pub(crate) fn bitvec_eligibility(program: &Program) -> Result<(), Ineligible> {
    for &inv in &program.model.invariants {
        if !matches!(program.ty(program.fns[inv.index()].body.ty), Type::Bool) {
            return Err(Ineligible::new("invariant body does not have Bool type"));
        }
    }
    Ok(())
}

/// `Nat` is supported natively on GPU with exact negative-boundary `EvalError` trapping
/// and unsigned auto-widening (mechanized in `TypedTLA.natGpu_*`).
pub(crate) fn nat_eligibility(_program: &Program) -> Result<(), Ineligible> {
    Ok(())
}

/// Checks eligibility and lowers `program` to a `PackedProgram` with `int_bits` signed width
/// and `seq_cap` bounded-sequence capacity.
pub fn lower(
    program: &Program,
    consts: &[Value],
    init_states: &[Vec<Value>],
    int_bits: u32,
    seq_cap: u32,
    skip_liveness: bool,
) -> Result<PackedProgram, Ineligible> {
    let total_maps = infer_total_map_fields(program, consts, init_states);
    lower_with_total_maps(program, consts, total_maps, int_bits, seq_cap, skip_liveness)
}

pub fn lower_with_total_maps(
    program: &Program,
    consts: &[Value],
    total_maps: Vec<bool>,
    int_bits: u32,
    seq_cap: u32,
    skip_liveness: bool,
) -> Result<PackedProgram, Ineligible> {
    lower_with_total_maps_and_live(
        program,
        consts,
        total_maps,
        int_bits,
        seq_cap,
        skip_liveness,
        None,
    )
}

pub fn lower_with_total_maps_and_live(
    program: &Program,
    consts: &[Value],
    total_maps: Vec<bool>,
    int_bits: u32,
    seq_cap: u32,
    skip_liveness: bool,
    live_plan: Option<&spock_engine::LivePlan>,
) -> Result<PackedProgram, Ineligible> {
    bitvec_eligibility(program)?;
    nat_eligibility(program)?;
    probability_eligibility(program)?;
    branching_eligibility(program)?;
    if !skip_liveness && !program.model.properties.is_empty() && live_plan.is_none() {
        return Err(Ineligible::new(
            "temporal liveness properties are checked on CPU (pass skip_liveness for safety-only GPU)",
        ));
    }
    if !program.model.symmetry.is_empty() {
        return Err(Ineligible::new("symmetry reduction is not supported on GPU yet"));
    }
    if program.model.view.is_some() {
        return Err(Ineligible::new("model view is not supported on GPU yet"));
    }
    let default_int_hint =
        if int_bits == 3 { IntHint::Unsigned(3) } else { IntHint::Signed(int_bits) };
    let field_int_bits = infer_field_int_bits(program, consts, default_int_hint);
    let layout = StateLayout::build(
        program,
        consts,
        int_bits,
        default_int_hint,
        seq_cap,
        &total_maps,
        &field_int_bits,
    )?;

    let mut ctx = LowerCtx {
        program,
        consts,
        layout: &layout,
        next_var: 0,
        quant_trip_budget: 1,
        unroll_nodes: 0,
        lower_calls: 0,
        nesting: 0,
        rec_stack: Vec::new(),
        folded_calls: HashMap::new(),
    };

    // Lower `next` into flat ground actions.
    let next_action = &program.actions[program.model.next.index()];
    let mut env = vec![None; next_action.locals.len()];
    env[0] = Some(Rc::new(Sym::State(StateRef::Cur)));
    let mut actions = Vec::new();
    let mut guards: Vec<PreStep> = Vec::new();
    ctx.lower_step(&next_action.body, &env, &next_action.name, &mut guards, &mut actions)?;

    // Lower invariants, step_properties, constraints, step_constraints, terminal.
    let mut invariants = Vec::with_capacity(program.model.invariants.len());
    for &fid in &program.model.invariants {
        let f = &program.fns[fid.index()];
        let expr = ctx.lower_state_pred(fid, StateRef::Cur, None)?;
        invariants.push((f.name.clone(), expr));
    }
    let mut step_properties = Vec::with_capacity(program.model.step_properties.len());
    for &fid in &program.model.step_properties {
        let f = &program.fns[fid.index()];
        let expr = ctx.lower_state_pred(fid, StateRef::Cur, Some(StateRef::Next))?;
        step_properties.push((f.name.clone(), expr));
    }
    let mut constraints = Vec::with_capacity(program.model.constraints.len());
    for &fid in &program.model.constraints {
        constraints.push(ctx.lower_state_pred(fid, StateRef::Cur, None)?);
    }
    let mut step_constraints = Vec::with_capacity(program.model.step_constraints.len());
    for &fid in &program.model.step_constraints {
        step_constraints.push(ctx.lower_state_pred(fid, StateRef::Cur, Some(StateRef::Next))?);
    }
    let terminal = match program.model.terminal {
        Some(fid) => Some(ctx.lower_state_pred(fid, StateRef::Cur, None)?),
        None => None,
    };

    let liveness = if !skip_liveness
        && let Some(plan) = live_plan
        && !plan.parts.is_empty()
    {
        if plan.states.len() > 32 || plan.steps.len() > 32 {
            return Err(Ineligible::new("liveness plan exceeds 32 GPU state/step atom limit"));
        }
        for part in &plan.parts {
            if part.automaton.labels.is_empty()
                || part.automaton.labels.len() > 32
                || part.automaton.accepting.len() > 32
                || part.fair.len() > 32
            {
                return Err(Ineligible::new(
                    "liveness automaton/fairness exceeds 32-bit GPU mask limit",
                ));
            }
            for lits in &part.automaton.labels {
                if lits.iter().any(|l| l.step && l.stutter.is_none()) {
                    return Err(Ineligible::new(
                        "step literal without stutter polarity requires CPU liveness check",
                    ));
                }
            }
        }
        let mut state_preds = Vec::with_capacity(plan.states.len());
        for p in &plan.states {
            state_preds.push(ctx.lower_state_pred_with_args(p.f, StateRef::Cur, None, &p.args)?);
        }
        let mut step_preds = Vec::with_capacity(plan.steps.len());
        for p in &plan.steps {
            step_preds.push(ctx.lower_state_pred_with_args(
                p.f,
                StateRef::Cur,
                Some(StateRef::Next),
                &p.args,
            )?);
        }
        // Use planner provenance, not reachability from the final tableau.
        // Extraction and simplification can remove a demanded formula atom.
        let deferred = |preds: &[spock_engine::LivePred]| {
            preds.iter().enumerate().fold(
                0,
                |bits, (i, p)| {
                    if p.formula { bits } else { bits | (1u32 << i) }
                },
            )
        };
        Some(PackedLiveness {
            state_preds,
            step_preds,
            deferred_states: deferred(&plan.states),
            deferred_steps: deferred(&plan.steps),
            parts: plan.parts.clone(),
        })
    } else {
        None
    };

    let prog = PackedProgram {
        layout,
        actions,
        invariants,
        step_properties,
        constraints,
        step_constraints,
        deadlock: program.model.deadlock,
        terminal,
        liveness,
    };
    // Before any pass that recurses over the program (P1-Y).
    if let Some(depth) = program_depth_over(&prog, MAX_PEXPR_DEPTH) {
        return Err(Ineligible::new(format!(
            "lowered GPU expressions nest {depth} deep, over the limit of {MAX_PEXPR_DEPTH}"
        )));
    }
    let nodes = count_program_nodes(&prog);
    if nodes > MAX_PROGRAM_NODES {
        return Err(Ineligible::new(format!(
            "lowered GPU program has {nodes} expression nodes, over the limit of {MAX_PROGRAM_NODES}"
        )));
    }
    let work = program_work(&prog);
    if work > MAX_THREAD_WORK {
        return Err(Ineligible::new(format!(
            "one state needs up to {work} GPU expression evaluations, over the per-thread limit of {MAX_THREAD_WORK}"
        )));
    }
    Ok(prog)
}

/// Whether a `QuantRange` must check its span at runtime: its bounds are not both constants.
pub(crate) fn quant_range_is_dynamic(lo: &PExpr, hi: &PExpr) -> bool {
    !matches!((lo, hi), (PExpr::Int(_), PExpr::Int(_)))
}

/// Intervals of the loop and `Let` variables in scope, for `value_range`; `None` is unknown.
pub(crate) type VarRanges = Vec<(u32, Option<(i64, i64)>)>;

/// A local's symbolic value in a lowering environment, shared: lowering copies the environment
/// at every binder, and copies that cloned the values took memory cubic in the depth of a nested
/// tuple pattern, one `let` per level (P1-AC).
type Binding = Option<Rc<Sym>>;

/// The values a scalar slot of `kind` can hold.
fn kind_range(kind: ScalarKind) -> Option<(i64, i64)> {
    let pow = |bits: u32| 1i64.checked_shl(bits).filter(|_| bits < 63);
    match kind {
        ScalarKind::Bool => Some((0, 1)),
        ScalarKind::Range { lo, hi, .. } | ScalarKind::IntervalInt { lo, hi, .. } => Some((lo, hi)),
        ScalarKind::MixedRadix { lo, radix, .. } => {
            (radix > 0).then(|| (lo, lo.saturating_add(i64::from(radix) - 1)))
        }
        ScalarKind::SignedInt { bits } => {
            let half = pow(bits.checked_sub(1)?)?;
            Some((-half, half - 1))
        }
        ScalarKind::UnsignedInt { bits }
        | ScalarKind::Nat { bits }
        | ScalarKind::RawBits { bits } => Some((0, pow(bits)? - 1)),
        ScalarKind::Enum { count, .. } => Some((0, i64::from(count.max(1)) - 1)),
        ScalarKind::BitSet64 { .. } | ScalarKind::MaskedBitSet64 { .. } | ScalarKind::RawBits64 => {
            None
        }
    }
}

/// A sound interval for the integer value of `e`, or `None` when none is known, for a canonical
/// state, one whose fields hold values of their kinds (`kind_range`): the initial states and
/// every successor, since each write checks its value or is proven in range by this. It bounds
/// loop trip counts for `program_work`, and the emitters drop the range check of a write whose
/// value it proves fits (P2-AV). Arithmetic that leaves `Val` faults at runtime, and a faulting
/// expression never reaches a write, so exact interval arithmetic covers every value that
/// evaluation can return.
pub(crate) fn value_range(e: &PExpr, vars: &mut VarRanges) -> Option<(i64, i64)> {
    let mag = |(lo, hi): (i64, i64)| lo.checked_abs().map(|l| l.max(hi.saturating_abs()));
    let fit = |lo: i128, hi: i128| -> Option<(i64, i64)> {
        Some((i64::try_from(lo).ok()?, i64::try_from(hi).ok()?))
    };
    match e {
        PExpr::Int(n) => Some((*n, *n)),
        PExpr::Var(id) => vars.iter().rev().find(|(v, _)| v == id)?.1,
        PExpr::Read { kind, .. }
        | PExpr::ReadIndexed { kind, .. }
        | PExpr::ExtractBits { kind, .. } => kind_range(*kind),
        PExpr::MapLen { count, .. } => Some((0, i64::from(*count))),
        PExpr::CheckSeqCap { cap, .. } => Some((0, i64::from(*cap))),
        PExpr::BitVecOp { .. } | PExpr::FloatOp { .. } | PExpr::RationalOp { .. } => None,
        PExpr::BitLen(_) => Some((0, 64)),
        PExpr::BitExtremum { domain_lo, .. } => Some((*domain_lo, domain_lo.checked_add(63)?)),
        PExpr::Bool(_)
        | PExpr::Not(_)
        | PExpr::HasKey { .. }
        | PExpr::BitIn { .. }
        | PExpr::QuantRange { .. }
        | PExpr::QuantBits { fold: SetFold::All | SetFold::Any, .. } => Some((0, 1)),
        PExpr::QuantBits { fold: SetFold::Choose, domain_lo, domain_len, .. } => {
            Some((*domain_lo, domain_lo.checked_add(i64::from(*domain_len) - 1)?))
        }
        PExpr::QuantBits { fold: SetFold::Union | SetFold::Filter, .. } => None,
        PExpr::Neg(x) => {
            let (lo, hi) = value_range(x, vars)?;
            Some((hi.checked_neg()?, lo.checked_neg()?))
        }
        PExpr::ToNat(x) => {
            let (lo, hi) = value_range(x, vars)?;
            if hi < 0 { None } else { Some((lo.max(0), hi)) }
        }
        PExpr::Bin { op, lhs, rhs } => match op {
            PBinOp::And
            | PBinOp::Or
            | PBinOp::Implies
            | PBinOp::Eq
            | PBinOp::Ne
            | PBinOp::Lt
            | PBinOp::Le
            | PBinOp::Gt
            | PBinOp::Ge
            | PBinOp::BitSubset => Some((0, 1)),
            PBinOp::Add | PBinOp::Sub | PBinOp::Mul | PBinOp::Div | PBinOp::Rem => {
                let (a, b) = (value_range(lhs, vars)?, value_range(rhs, vars)?);
                let (a0, a1, b0, b1) = (a.0 as i128, a.1 as i128, b.0 as i128, b.1 as i128);
                match op {
                    PBinOp::Add => fit(a0 + b0, a1 + b1),
                    PBinOp::Sub => fit(a0 - b1, a1 - b0),
                    PBinOp::Mul => {
                        let p = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
                        fit(*p.iter().min()?, *p.iter().max()?)
                    }
                    // Truncating division never grows the magnitude of the dividend.
                    PBinOp::Div => {
                        let m = mag(a)?;
                        Some((-m, m))
                    }
                    // The remainder is smaller than the divisor and no larger than the dividend.
                    _ => {
                        let m = mag(a)?.min(mag(b)?.saturating_sub(1).max(0));
                        Some((-m, m))
                    }
                }
            }
            PBinOp::BitOr | PBinOp::BitAnd | PBinOp::BitDiff => None,
        },
        PExpr::If { then, otherwise, .. } => {
            let (t, o) = (value_range(then, vars)?, value_range(otherwise, vars)?);
            Some((t.0.min(o.0), t.1.max(o.1)))
        }
        PExpr::Let { var, val, body } => {
            let r = value_range(val, vars);
            vars.push((*var, r));
            let out = value_range(body, vars);
            vars.pop();
            out
        }
        PExpr::Bits(_)
        | PExpr::BitSingleton { .. }
        | PExpr::BitRange { .. }
        | PExpr::PackBits { .. } => None,
    }
}

/// Most times one GPU thread can run a `QuantRange` body: the span of the bounds' intervals,
/// capped by the runtime check that every loop with runtime bounds makes, and the
/// interval its variable takes.
fn quant_range_trips(lo: &PExpr, hi: &PExpr, vars: &mut VarRanges) -> (u64, Option<(i64, i64)>) {
    match (value_range(lo, vars), value_range(hi, vars)) {
        (Some((lo_min, _)), Some((_, hi_max))) if hi_max < lo_min => (0, None),
        (Some((lo_min, _)), Some((_, hi_max))) => {
            let span = i128::from(hi_max) - i128::from(lo_min) + 1;
            (span.min(i128::from(MAX_QUANT_RANGE_SPAN)) as u64, Some((lo_min, hi_max)))
        }
        _ => (MAX_QUANT_RANGE_SPAN as u64, None),
    }
}

/// Upper bound on the expression nodes one GPU thread evaluates for `e`: like
/// `count_pexpr_nodes`, but a loop body counts once per trip.
fn pexpr_work(e: &PExpr, vars: &mut VarRanges) -> u64 {
    match e {
        PExpr::Bool(_)
        | PExpr::Int(_)
        | PExpr::Bits(_)
        | PExpr::Var(_)
        | PExpr::Read { .. }
        | PExpr::MapLen { .. } => 1,
        PExpr::ReadIndexed { index, .. }
        | PExpr::HasKey { index, .. }
        | PExpr::BitSingleton { idx: index, .. }
        | PExpr::Not(index)
        | PExpr::Neg(index)
        | PExpr::ToNat(index)
        | PExpr::BitLen(index)
        | PExpr::BitExtremum { set: index, .. }
        | PExpr::CheckSeqCap { len: index, .. }
        | PExpr::ExtractBits { val: index, .. } => 1 + pexpr_work(index, vars),
        PExpr::Bin { lhs, rhs, .. }
        | PExpr::BitIn { idx: lhs, set: rhs, .. }
        | PExpr::BitRange { lo: lhs, hi: rhs, .. } => {
            1 + pexpr_work(lhs, vars) + pexpr_work(rhs, vars)
        }
        PExpr::BitVecOp { a, b, .. }
        | PExpr::FloatOp { a, b, .. }
        | PExpr::RationalOp { a, b, .. } => {
            1 + pexpr_work(a, vars) + b.as_deref().map_or(0, |rhs| pexpr_work(rhs, vars))
        }
        PExpr::If { cond, then, otherwise } => {
            1 + pexpr_work(cond, vars) + pexpr_work(then, vars) + pexpr_work(otherwise, vars)
        }
        PExpr::Let { var, val, body } => {
            let w = 1 + pexpr_work(val, vars);
            let r = value_range(val, vars);
            vars.push((*var, r));
            let wb = pexpr_work(body, vars);
            vars.pop();
            w.saturating_add(wb)
        }
        PExpr::QuantRange { var, lo, hi, body, .. } => {
            let (trips, r) = quant_range_trips(lo, hi, vars);
            let bounds = 2 + pexpr_work(lo, vars) + pexpr_work(hi, vars);
            vars.push((*var, r));
            let wb = pexpr_work(body, vars);
            vars.pop();
            bounds.saturating_add(trips.saturating_mul(1 + wb))
        }
        PExpr::QuantBits { var, words, body, domain_lo, domain_len, .. } => {
            let words_work: u64 = words.iter().map(|w| pexpr_work(w, vars)).sum();
            let last = domain_lo.checked_add(i64::from(*domain_len) - 1);
            vars.push((*var, last.map(|hi| (*domain_lo, hi))));
            let wb = pexpr_work(body, vars);
            vars.pop();
            (2 + words_work).saturating_add(u64::from(*domain_len).saturating_mul(1 + wb))
        }
        PExpr::PackBits { parts } => {
            1 + parts.iter().map(|(_, _, p)| pexpr_work(p, vars)).sum::<u64>()
        }
    }
}

fn writes_work(writes: &[FieldWrite], vars: &mut VarRanges) -> u64 {
    let mut work = 0u64;
    for w in writes {
        let n = match w {
            FieldWrite::Scalar { value, .. } => 1 + pexpr_work(value, vars),
            FieldWrite::Indexed { index, value, .. } => {
                2 + pexpr_work(index, vars) + pexpr_work(value, vars)
            }
            FieldWrite::RemoveKey { index, .. } => 1 + pexpr_work(index, vars),
            FieldWrite::ZeroBits { .. } => 1,
            FieldWrite::Cond { cond, then, otherwise } => {
                1 + pexpr_work(cond, vars) + writes_work(then, vars) + writes_work(otherwise, vars)
            }
            FieldWrite::Let { var, val, .. } => {
                let n = 1 + pexpr_work(val, vars);
                let r = value_range(val, vars);
                vars.push((*var, r));
                n
            }
        };
        work = work.saturating_add(n);
    }
    work
}

/// An action's guards and `let`s run in order, and its writes see every `let`.
fn action_work(a: &FlatAction) -> u64 {
    let mut vars = VarRanges::new();
    let mut work = 0u64;
    for p in &a.pre {
        match p {
            PreStep::Guard(g) => work = work.saturating_add(pexpr_work(g, &mut vars)),
            PreStep::Let { var, val } => {
                work = work.saturating_add(pexpr_work(val, &mut vars));
                let r = value_range(val, &mut vars);
                vars.push((*var, r));
            }
        }
    }
    work.saturating_add(writes_work(&a.writes, &mut vars))
}

/// Upper bound on the expression nodes one GPU thread evaluates to expand one state: every
/// action, the checks on each successor it may produce, and the terminal predicate.
pub(crate) fn program_work(prog: &PackedProgram) -> u64 {
    let actions: u64 = prog.actions.iter().map(action_work).sum();
    let per_successor: u64 = prog
        .invariants
        .iter()
        .chain(&prog.step_properties)
        .map(|(_, e)| e)
        .chain(&prog.constraints)
        .chain(&prog.step_constraints)
        .map(|e| pexpr_work(e, &mut VarRanges::new()))
        .sum();
    let successors = prog.actions.len().max(1) as u64;
    let terminal = prog.terminal.as_ref().map_or(0, |e| pexpr_work(e, &mut VarRanges::new()));
    actions.saturating_add(successors.saturating_mul(per_successor)).saturating_add(terminal)
}

/// The direct children of `e`.
fn pexpr_children(e: &PExpr) -> Vec<&PExpr> {
    match e {
        PExpr::Bool(_)
        | PExpr::Int(_)
        | PExpr::Bits(_)
        | PExpr::Var(_)
        | PExpr::Read { .. }
        | PExpr::MapLen { .. } => Vec::new(),
        PExpr::ReadIndexed { index, .. }
        | PExpr::HasKey { index, .. }
        | PExpr::BitSingleton { idx: index, .. }
        | PExpr::Not(index)
        | PExpr::Neg(index)
        | PExpr::ToNat(index)
        | PExpr::BitLen(index)
        | PExpr::BitExtremum { set: index, .. }
        | PExpr::CheckSeqCap { len: index, .. }
        | PExpr::ExtractBits { val: index, .. } => vec![index],
        PExpr::Bin { lhs, rhs, .. }
        | PExpr::BitIn { idx: lhs, set: rhs, .. }
        | PExpr::BitRange { lo: lhs, hi: rhs, .. }
        | PExpr::Let { val: lhs, body: rhs, .. } => vec![lhs, rhs],
        PExpr::If { cond, then, otherwise } => vec![cond, then, otherwise],
        PExpr::QuantRange { lo, hi, body, .. } => vec![lo, hi, body],
        PExpr::QuantBits { words, body, .. } => words.iter().chain([&**body]).collect(),
        PExpr::PackBits { parts } => parts.iter().map(|(_, _, p)| p).collect(),
        PExpr::BitVecOp { a, b, .. }
        | PExpr::FloatOp { a, b, .. }
        | PExpr::RationalOp { a, b, .. } => {
            b.as_deref().map_or_else(|| vec![&**a], |rhs| vec![&**a, rhs])
        }
    }
}

/// The depth of the deepest expression in `prog`, counting a `FieldWrite::Cond` as a level,
/// if it is over `cap`. Iterative, so it is safe on any depth (P1-Y).
fn program_depth_over(prog: &PackedProgram, cap: usize) -> Option<usize> {
    let mut exprs: Vec<(&PExpr, usize)> = Vec::new();
    let mut writes: Vec<(&FieldWrite, usize)> = Vec::new();
    for a in &prog.actions {
        for p in &a.pre {
            match p {
                PreStep::Guard(e) | PreStep::Let { val: e, .. } => exprs.push((e, 1)),
            }
        }
        writes.extend(a.writes.iter().map(|w| (w, 1)));
    }
    let preds = prog.invariants.iter().chain(&prog.step_properties).map(|(_, e)| e);
    let preds = preds.chain(&prog.constraints).chain(&prog.step_constraints).chain(&prog.terminal);
    exprs.extend(preds.map(|e| (e, 1)));
    while let Some((w, d)) = writes.pop() {
        if d > cap {
            return Some(d);
        }
        match w {
            FieldWrite::Scalar { value, .. } => exprs.push((value, d + 1)),
            FieldWrite::Indexed { index, value, .. } => {
                exprs.push((index, d + 1));
                exprs.push((value, d + 1));
            }
            FieldWrite::RemoveKey { index, .. } => exprs.push((index, d + 1)),
            FieldWrite::ZeroBits { .. } => {}
            FieldWrite::Cond { cond, then, otherwise } => {
                exprs.push((cond, d + 1));
                writes.extend(then.iter().chain(otherwise).map(|w| (w, d + 1)));
            }
            FieldWrite::Let { val, .. } => exprs.push((val, d + 1)),
        }
    }
    while let Some((e, d)) = exprs.pop() {
        if d > cap {
            return Some(d);
        }
        exprs.extend(pexpr_children(e).into_iter().map(|c| (c, d + 1)));
    }
    None
}

/// Number of `PExpr` nodes in `e`.
pub(crate) fn count_pexpr_nodes(e: &PExpr) -> usize {
    match e {
        PExpr::Bool(_)
        | PExpr::Int(_)
        | PExpr::Bits(_)
        | PExpr::Var(_)
        | PExpr::Read { .. }
        | PExpr::MapLen { .. } => 1,
        PExpr::ReadIndexed { index, .. }
        | PExpr::HasKey { index, .. }
        | PExpr::BitSingleton { idx: index, .. }
        | PExpr::Not(index)
        | PExpr::Neg(index)
        | PExpr::ToNat(index)
        | PExpr::BitLen(index)
        | PExpr::BitExtremum { set: index, .. }
        | PExpr::CheckSeqCap { len: index, .. } => 1 + count_pexpr_nodes(index),
        PExpr::Bin { lhs, rhs, .. }
        | PExpr::BitIn { idx: lhs, set: rhs, .. }
        | PExpr::BitRange { lo: lhs, hi: rhs, .. } => {
            1 + count_pexpr_nodes(lhs) + count_pexpr_nodes(rhs)
        }
        PExpr::BitVecOp { a, b, .. }
        | PExpr::FloatOp { a, b, .. }
        | PExpr::RationalOp { a, b, .. } => {
            1 + count_pexpr_nodes(a) + b.as_deref().map_or(0, count_pexpr_nodes)
        }
        PExpr::If { cond, then, otherwise } => {
            1 + count_pexpr_nodes(cond) + count_pexpr_nodes(then) + count_pexpr_nodes(otherwise)
        }
        PExpr::Let { val, body, .. } => 1 + count_pexpr_nodes(val) + count_pexpr_nodes(body),
        PExpr::QuantRange { lo, hi, body, .. } => {
            2 + count_pexpr_nodes(lo) + count_pexpr_nodes(hi) + count_pexpr_nodes(body)
        }
        PExpr::QuantBits { words, body, .. } => {
            2 + words.iter().map(count_pexpr_nodes).sum::<usize>() + count_pexpr_nodes(body)
        }
        PExpr::PackBits { parts } => {
            1 + parts.iter().map(|(_, _, p)| count_pexpr_nodes(p)).sum::<usize>()
        }
        PExpr::ExtractBits { val, .. } => 1 + count_pexpr_nodes(val),
    }
}

/// Number of `PExpr` nodes in `writes`, plus one per write.
pub(crate) fn count_writes_nodes(writes: &[FieldWrite]) -> usize {
    writes
        .iter()
        .map(|w| match w {
            FieldWrite::Scalar { value, .. } => 1 + count_pexpr_nodes(value),
            FieldWrite::Indexed { index, value, .. } => {
                2 + count_pexpr_nodes(index) + count_pexpr_nodes(value)
            }
            FieldWrite::RemoveKey { index, .. } => 1 + count_pexpr_nodes(index),
            FieldWrite::ZeroBits { .. } => 1,
            FieldWrite::Cond { cond, then, otherwise } => {
                1 + count_pexpr_nodes(cond)
                    + count_writes_nodes(then)
                    + count_writes_nodes(otherwise)
            }
            FieldWrite::Let { val, .. } => 1 + count_pexpr_nodes(val),
        })
        .sum()
}

/// Number of `PExpr` nodes in a flat action's guards, lets and writes.
pub(crate) fn count_action_nodes(a: &FlatAction) -> usize {
    let pre_n: usize = a
        .pre
        .iter()
        .map(|p| match p {
            PreStep::Guard(g) => count_pexpr_nodes(g),
            PreStep::Let { val, .. } => count_pexpr_nodes(val),
        })
        .sum();
    pre_n + count_writes_nodes(&a.writes)
}

fn count_program_nodes(prog: &PackedProgram) -> usize {
    let preds = prog
        .invariants
        .iter()
        .chain(&prog.step_properties)
        .map(|(_, e)| e)
        .chain(&prog.constraints)
        .chain(&prog.step_constraints)
        .chain(&prog.terminal);
    prog.actions.iter().map(count_action_nodes).sum::<usize>()
        + preds.map(count_pexpr_nodes).sum::<usize>()
}

/// Whether `local` occurs in `e`.
fn expr_mentions_local(e: &Expr, local: LocalId) -> bool {
    let mut found = false;
    e.visit(&mut |sub| {
        if matches!(sub.kind, ExprKind::Local(l) if l == local) {
            found = true;
        }
    });
    found
}

/// Symbolic value during lowering (tracks static constants, state slices, and runtime `PExpr`s).
#[derive(Clone, Debug)]
enum Sym {
    State(StateRef),
    Const(Value),
    /// Runtime scalar (`Bool`, `Int`, `Enum`, or 64-bit `BitSet`).
    Expr(PExpr, Ty),
    /// Direct slice of `cur` or `next` state (e.g. `self.token` or `self.counter`).
    Slice {
        which: StateRef,
        bit_offset: u32,
        ty: PackedTy,
        ir_ty: Ty,
    },
    /// Freshly built struct/tuple value (fields may be constants, slices, or `PExpr`s).
    Struct {
        fields: Vec<Sym>,
    },
    /// A map comprehension `{ k -> expr(k) for k: K }` over a finite key domain.
    MapOf {
        key_ty: Ty,
        keys: Vec<Value>,
        entries: Vec<Sym>,
    },
    /// A map slice with pending updates (only appears while lowering `Self { ..self, m: m.update(...) }`).
    MapUpd {
        base: Box<Sym>,
        updates: Vec<(MapOp, String)>,
        ir_ty: Ty,
    },
    /// A bounded sequence `Seq<T>` with runtime length `len` and symbolic element slots `elems[0..cap]`.
    /// Slot `i` is live iff `i < len`.
    Seq {
        elem_ty: Ty,
        len: PExpr,
        elems: Vec<Sym>,
    },
    /// A runtime payload variant constructor (`Ctor(args...)`), kept unpacked until stored
    /// so comparisons (`==`, `!=`, `in`) compare tag + payload fields without `PackBits` range faults (P2-AH).
    Ctor {
        ctor_idx: usize,
        args: Vec<Sym>,
        ir_ty: Ty,
    },
    /// A multi-word finite bitset `Set<T>` with `65 <= domain.len() <= MAX_BITSET_ELEMS`,
    /// stored as `ceil(domain.len() / 64)` 64-bit `BitSet64` chunks (`chunks[c]` holds bits `64*c..`),
    /// plus a sound `possible` upper-bound bitmask per chunk (prunes statically-dead elements!).
    WideSet {
        elem_ty: Ty,
        domain: Vec<Value>,
        chunks: Vec<PExpr>,
        possible: Vec<u64>,
        ir_ty: Ty,
    },
    /// A small runtime set literal `{e0, e1, ...}` whose element type has no finite GPU domain
    /// (e.g. `{i}` of type `Set<Int>` in `(0..N) - {i}`, or `{self.a, self.b}` in `.flatten()`).
    SetElems {
        elem_ty: Ty,
        elems: Vec<Sym>,
        ir_ty: Ty,
    },
}

#[derive(Clone, Debug)]
enum MapOp {
    Set(PExpr, Sym),
    /// Dynamic-key nested update (`m[dyn_k].field = v`) on a `TotalMap`: `per_key[ki]` holds
    /// the updated entry value when `index == ki`.
    SetDynNested {
        index: PExpr,
        per_key: Vec<Sym>,
    },
    Remove(PExpr),
}

/// Signature of one active recursive call's static arguments, used to detect static-unrolling
/// cycles where every argument is either identical or an opaque `PExpr::Var` (which carries no
/// static bounds or constants and therefore cannot trigger a new constant base case).
#[derive(Clone, PartialEq, Eq)]
enum RecArgSig {
    Const(Value),
    State(StateRef),
    RuntimeVar,
    Other,
}

fn rec_arg_sig(sym: &Sym) -> RecArgSig {
    match sym {
        Sym::Const(v) => RecArgSig::Const(v.clone()),
        Sym::State(w) => RecArgSig::State(*w),
        Sym::Expr(PExpr::Var(_), _) => RecArgSig::RuntimeVar,
        _ => RecArgSig::Other,
    }
}

/// Cache only completed pure calls with small, exact keys. In particular a
/// runtime variable is never a key, even when its cycle signature matches.
/// Both dimensions are bounded independently of the size of a user's model.
const MAX_FOLDED_CALLS: usize = 4096;
const MAX_FOLDED_ARGS: usize = 8;

#[derive(PartialEq, Eq, Hash)]
enum Scalar {
    Bool(bool),
    Int(i64),
    Atom(spock_ir::TypeId, u32),
    Char(char),
}

fn scalar(sym: &Sym) -> Option<Scalar> {
    let Sym::Const(value) = sym else { return None };
    match value {
        Value::Bool(b) => Some(Scalar::Bool(*b)),
        Value::Int(i) => Some(Scalar::Int(*i)),
        Value::Atom(ty, i) => Some(Scalar::Atom(*ty, *i)),
        Value::Char(c) => Some(Scalar::Char(*c)),
        _ => None,
    }
}

struct LowerCtx<'a> {
    program: &'a Program,
    consts: &'a [Value],
    layout: &'a StateLayout,
    next_var: u32,
    /// Product of enclosing `QuantRange` trip counts (prevents nested 65536 × 65536 GPU stalls).
    quant_trip_budget: i64,
    /// `PExpr` nodes produced by quantifier unrolling so far, against `MAX_UNROLL_NODES`.
    unroll_nodes: usize,
    /// `lower_expr` calls so far, against `MAX_LOWER_CALLS`.
    lower_calls: usize,
    /// Current depth of `lower_expr`/`lower_step`/`collect_step_yields` calls (P1-Y).
    nesting: usize,
    /// Active recursive calls' static-argument signatures for early cycle detection.
    rec_stack: Vec<(FnId, Vec<RecArgSig>)>,
    /// One table per lowering, so model constants and definitions are fixed.
    folded_calls: HashMap<(FnId, Vec<Scalar>), Value>,
}

impl<'a> LowerCtx<'a> {
    fn alloc_var(&mut self) -> u32 {
        let id = self.next_var;
        self.next_var += 1;
        id
    }

    /// Lowers call arguments into a callee environment. Soundness (P2-AU): the engine evaluates
    /// every argument, but a parameter is substituted only where the body reads it, so a scalar
    /// argument that can fail is bound to a variable, and a composite one is kept for
    /// `finish_args` to run.
    #[allow(clippy::type_complexity)]
    fn bind_args(
        &mut self,
        args: &[Expr],
        locals: usize,
        env: &[Binding],
        depth: usize,
    ) -> Result<(Vec<Binding>, Vec<(u32, PExpr)>, Vec<Sym>), Ineligible> {
        let mut callee_env = vec![None; locals];
        let mut bound = Vec::new();
        let mut kept = Vec::new();
        for (i, a) in args.iter().enumerate() {
            callee_env[i] = Some(Rc::new(match self.lower_expr(a, env, depth)? {
                // Bind non-trivial packed `Sym::Expr` arguments to a `PExpr::Var` so multi-use
                // or recursive callees cannot exponentially duplicate the argument expression
                // tree (e.g. `MCbtree::find_leaf_node` passing `Option<Nodes>` into
                // `child_node_for`). Small non-failing `Int`/`Range`/`Set` expressions stay
                // inline so `int_bounds` and `chunk_possible_mask` keep full precision.
                Sym::Expr(pe, ty)
                    if (can_fail(&pe)
                        && matches!(
                            self.program.ty(a.ty),
                            Type::Bool | Type::Int | Type::Nat | Type::Range { .. }
                        ))
                        || (!is_cheap_pexpr(&pe)
                            && (!matches!(
                                self.program.ty(a.ty),
                                Type::Int | Type::Nat | Type::Range { .. } | Type::Set(_)
                            ) || count_pexpr_nodes_capped(&pe, 33) > 32)) =>
                {
                    let v = self.alloc_var();
                    bound.push((v, pe));
                    Sym::Expr(PExpr::Var(v), ty)
                }
                other => {
                    let fails = match &other {
                        Sym::Expr(pe, _) => can_fail(pe),
                        o => sym_is_composite(o),
                    };
                    if fails && !is_bound(a) {
                        kept.push(other.clone());
                    }
                    other
                }
            }));
        }
        Ok((callee_env, bound, kept))
    }

    /// Wraps a call's result in the bindings and kept arguments from `bind_args`.
    fn finish_args(
        &mut self,
        out: Sym,
        bound: Vec<(u32, PExpr)>,
        kept: &[Sym],
        ty: Ty,
    ) -> Result<Sym, Ineligible> {
        let kept: Vec<&Sym> = kept.iter().collect();
        let mut out = self.keep_errors(&kept, out, ty)?;
        for (v, pe) in bound.into_iter().rev() {
            out = self.bind_let(v, &pe, out, ty)?;
        }
        Ok(out)
    }

    /// Picks part `i` of a literal, still running the other parts' errors (P2-AU).
    fn pick_part(&mut self, mut parts: Vec<Sym>, i: usize, ty: Ty) -> Result<Sym, Ineligible> {
        let picked = parts.swap_remove(i);
        let dropped: Vec<&Sym> = parts.iter().collect();
        self.keep_errors(&dropped, picked, ty)
    }

    /// Binds `var` to `val` around `sym`. Soundness (P2-AU): the engine evaluates a `let`, an
    /// argument or an operand whether or not the result reads it, so a `val` that can fail must
    /// run even when `sym` never reads `var` (a constant, a state slice): such a `sym` becomes an
    /// expression that carries the binding.
    fn bind_let(&self, var: u32, val: &PExpr, sym: Sym, ty: Ty) -> Result<Sym, Ineligible> {
        if pexpr_is_total(val) || sym_carries_expr(&sym) {
            return Ok(wrap_let_sym(var, val, sym));
        }
        if let Ok(body) = self.sym_to_expr_typed(&sym, ty) {
            let e = PExpr::Let { var, val: Box::new(val.clone()), body: Box::new(body) };
            return Ok(Sym::Expr(e, ty));
        }
        // A sequence slice carries the binding in its length.
        if let Sym::Slice { ty: PackedTy::BoundedSeq { .. }, ir_ty, .. } = &sym {
            let (elem_ty, len, elems) = self.sym_as_seq(&sym, *ir_ty)?;
            return Ok(wrap_let_sym(var, val, Sym::Seq { elem_ty, len, elems }));
        }
        // A literal map, struct or tuple carries it in its first part.
        let first_ty = match (&sym, self.program.ty(ty)) {
            (Sym::MapOf { entries, .. }, Type::Map(_, v)) if !entries.is_empty() => Some(*v),
            (Sym::Struct { fields }, Type::Tuple(tys)) if !fields.is_empty() => Some(tys[0]),
            (Sym::Struct { fields }, Type::Def(id)) if !fields.is_empty() => {
                match &self.program.def(*id).kind {
                    TypeDefKind::Struct(fs) => Some(fs[0].ty),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(part_ty) = first_ty {
            let mut sym = sym;
            let (Sym::MapOf { entries: parts, .. } | Sym::Struct { fields: parts }) = &mut sym
            else {
                unreachable!()
            };
            let first = std::mem::replace(&mut parts[0], Sym::Const(Value::Bool(false)));
            parts[0] = self.bind_let(var, val, first, part_ty)?;
            return Ok(sym);
        }
        Err(Ineligible::new("an unused value that can fail has no GPU expression to run in"))
    }

    /// Soundness (P2-AU): runs every part of `dropped` that can fail before `result`, for its
    /// errors only. Lowering is symbolic, so a part is emitted only where its value is used: a
    /// projection drops the other fields, a comparison stops at the first field that differs, an
    /// ignored argument is never read. The engine evaluates literals, operands and arguments
    /// eagerly, and reports their errors whatever the result needs.
    fn keep_errors(&mut self, dropped: &[&Sym], result: Sym, ty: Ty) -> Result<Sym, Ineligible> {
        let mut checks = Vec::new();
        for d in dropped {
            checks.extend(self.error_checks(d));
        }
        let Some(all) = checks.into_iter().reduce(|acc, c| PExpr::Bin {
            op: PBinOp::And,
            lhs: Box::new(acc),
            rhs: Box::new(c),
        }) else {
            return Ok(result);
        };
        let var = self.alloc_var();
        self.bind_let(var, &all, result, ty)
    }

    /// `Bool` checks, each `true`, that run the parts of `sym` that can fail (P2-AU).
    fn error_checks(&mut self, sym: &Sym) -> Vec<PExpr> {
        let mut parts = Vec::new();
        collect_live_parts(sym, &PExpr::Bool(true), &mut parts);
        let mut checks = Vec::with_capacity(parts.len());
        for (live, part) in parts {
            // `true` once `part` ran: the variable is never read.
            let check = PExpr::Let {
                var: self.alloc_var(),
                val: Box::new(part),
                body: Box::new(PExpr::Bool(true)),
            };
            checks.push(match live {
                PExpr::Bool(true) => check,
                cond => PExpr::If {
                    cond: Box::new(cond),
                    then: Box::new(check),
                    otherwise: Box::new(PExpr::Bool(true)),
                },
            });
        }
        checks
    }

    /// Charges one unrolled quantifier body against `MAX_UNROLL_NODES`.
    fn charge_unroll(&mut self, body: &PExpr) -> Result<(), Ineligible> {
        let budget = MAX_UNROLL_NODES.saturating_sub(self.unroll_nodes);
        let n = count_pexpr_nodes_capped(body, budget);
        self.unroll_nodes = self.unroll_nodes.saturating_add(1 + n);
        if self.unroll_nodes > MAX_UNROLL_NODES {
            return Err(Ineligible::new(format!(
                "quantifier unrolling exceeds the GPU limit of {MAX_UNROLL_NODES} expression nodes"
            )));
        }
        Ok(())
    }

    /// Charges a lowered `Sym` (e.g. from an inlined recursive call) against `MAX_UNROLL_NODES`.
    fn charge_sym_unroll(&mut self, sym: &Sym) -> Result<(), Ineligible> {
        match sym {
            Sym::Expr(e, _) => self.charge_unroll(e),
            Sym::Seq { len, elems, .. } => {
                self.charge_unroll(len)?;
                for e in elems {
                    self.charge_sym_unroll(e)?;
                }
                Ok(())
            }
            Sym::WideSet { chunks, .. } => {
                for c in chunks {
                    self.charge_unroll(c)?;
                }
                Ok(())
            }
            Sym::Struct { fields: parts }
            | Sym::Ctor { args: parts, .. }
            | Sym::MapOf { entries: parts, .. }
            | Sym::SetElems { elems: parts, .. } => {
                for p in parts {
                    self.charge_sym_unroll(p)?;
                }
                Ok(())
            }
            Sym::MapUpd { base, updates, .. } => {
                self.charge_sym_unroll(base)?;
                for (op, _) in updates {
                    match op {
                        MapOp::Set(k, v) => {
                            self.charge_unroll(k)?;
                            self.charge_sym_unroll(v)?;
                        }
                        MapOp::SetDynNested { index, per_key } => {
                            self.charge_unroll(index)?;
                            for v in per_key {
                                self.charge_sym_unroll(v)?;
                            }
                        }
                        MapOp::Remove(k) => self.charge_unroll(k)?,
                    }
                }
                Ok(())
            }
            Sym::State(_) | Sym::Const(_) | Sym::Slice { .. } => Ok(()),
        }
    }

    fn lower_state_pred(
        &mut self,
        fid: FnId,
        cur: StateRef,
        next: Option<StateRef>,
    ) -> Result<PExpr, Ineligible> {
        self.lower_state_pred_with_args(fid, cur, next, &[])
    }

    fn lower_state_pred_with_args(
        &mut self,
        fid: FnId,
        cur: StateRef,
        next: Option<StateRef>,
        extra_args: &[Value],
    ) -> Result<PExpr, Ineligible> {
        let f = &self.program.fns[fid.index()];
        let state_params = if next.is_some() { 2 } else { 1 };
        if (f.params as usize) < state_params + extra_args.len() {
            return Err(Ineligible::new(format!(
                "predicate {} expects {} params, got {}",
                f.name,
                f.params,
                state_params + extra_args.len()
            )));
        }
        let mut env = vec![None; f.locals.len()];
        env[0] = Some(Rc::new(Sym::State(cur)));
        if let Some(n) = next {
            env[1] = Some(Rc::new(Sym::State(n)));
        }
        for (i, val) in extra_args.iter().enumerate() {
            env[state_params + i] = Some(Rc::new(Sym::Const(val.clone())));
        }
        let sym = self.lower_expr(&f.body, &env, 0)?;
        self.sym_to_expr(&sym)
    }

    fn lower_step(
        &mut self,
        step: &Step,
        env: &[Binding],
        action_name: &str,
        guards: &mut Vec<PreStep>,
        out: &mut Vec<FlatAction>,
    ) -> Result<(), Ineligible> {
        self.nested(|this| this.lower_step_kind(step, env, action_name, guards, out))
    }

    fn lower_step_kind(
        &mut self,
        step: &Step,
        env: &[Binding],
        action_name: &str,
        guards: &mut Vec<PreStep>,
        out: &mut Vec<FlatAction>,
    ) -> Result<(), Ineligible> {
        if out.len() >= MAX_FLAT_ACTIONS {
            return Err(Ineligible::new(format!(
                "flattened next action exceeds GPU limit of {MAX_FLAT_ACTIONS} ground branches"
            )));
        }
        match step {
            Step::Random { .. } => Err(Ineligible::new(RANDOM_REQUIRES_CPU)),
            Step::Stop => {
                emit_dead_end_if_fallible(guards, action_name, out);
                Ok(())
            }
            Step::Any(branches) => {
                for b in branches {
                    self.lower_step(b, env, action_name, guards, out)?;
                }
                Ok(())
            }
            Step::If { cond, then, otherwise } => {
                let c_sym = self.lower_expr(cond, env, 0)?;
                if let Sym::Const(Value::Bool(b)) = c_sym {
                    return if b {
                        self.lower_step(then, env, action_name, guards, out)
                    } else {
                        self.lower_step(otherwise, env, action_name, guards, out)
                    };
                }
                // Commit-rule totality folding: a deterministic-total `if` tree (no `Stop`,
                // `OneOf`, `Any`, `Bind`, `Match`) folds into conditional writes on a single
                // `FlatAction`, avoiding multiplicative `FlatAction` growth and duplicate guards.
                if step_is_gpu_det_total_if(step) {
                    let mut writes = Vec::new();
                    self.lower_det_total_writes(step, env, &mut writes)?;
                    out.push(FlatAction {
                        name: action_name.to_owned(),
                        pre: guards.clone(),
                        writes,
                    });
                    return Ok(());
                }
                let c_expr = self.sym_to_expr(&c_sym)?;
                let out_before = out.len();
                if !matches!(then.as_ref(), Step::Stop) {
                    guards.push(PreStep::Guard(c_expr.clone()));
                    self.lower_step(then, env, action_name, guards, out)?;
                    guards.pop();
                }
                if !matches!(otherwise.as_ref(), Step::Stop) {
                    guards.push(PreStep::Guard(PExpr::Not(Box::new(c_expr.clone()))));
                    self.lower_step(otherwise, env, action_name, guards, out)?;
                    guards.pop();
                }
                if out.len() == out_before && (!pexpr_is_total(&c_expr) || has_fallible_pre(guards))
                {
                    let mut pre = guards.clone();
                    pre.push(PreStep::Guard(c_expr));
                    pre.push(PreStep::Guard(PExpr::Bool(false)));
                    out.push(FlatAction { name: action_name.to_owned(), pre, writes: Vec::new() });
                }
                Ok(())
            }
            Step::Let { local, value, then } => {
                let v = self.lower_expr(value, env, 0)?;
                let saved = guards.len();
                // Bind non-trivial expressions & WideSet chunks via `PreStep::Let` so they are
                // evaluated eagerly once (P2-AE) and NEVER duplicated across guards/writes (CSE)!
                let bound_v = match v {
                    Sym::Expr(pe, ty) if !is_cheap_pexpr(&pe) => {
                        let tmp = self.alloc_var();
                        guards.push(PreStep::Let { var: tmp, val: pe });
                        Sym::Expr(PExpr::Var(tmp), ty)
                    }
                    Sym::WideSet { elem_ty, domain, chunks, possible, ir_ty } => {
                        let mut new_chunks = Vec::with_capacity(chunks.len());
                        for c in chunks {
                            if is_cheap_pexpr(&c) {
                                new_chunks.push(c);
                            } else {
                                let tmp = self.alloc_var();
                                guards.push(PreStep::Let { var: tmp, val: c });
                                new_chunks.push(PExpr::Var(tmp));
                            }
                        }
                        Sym::WideSet { elem_ty, domain, chunks: new_chunks, possible, ir_ty }
                    }
                    Sym::Seq { elem_ty, len, elems } if !is_cheap_pexpr(&len) => {
                        let tmp = self.alloc_var();
                        guards.push(PreStep::Let { var: tmp, val: len });
                        Sym::Seq { elem_ty, len: PExpr::Var(tmp), elems }
                    }
                    other => {
                        let mut fallible = Vec::new();
                        collect_fallible_sym_exprs(&other, &mut fallible);
                        for fe in fallible {
                            let tmp = self.alloc_var();
                            guards.push(PreStep::Let { var: tmp, val: fe });
                        }
                        other
                    }
                };
                let mut env2 = env.to_vec();
                env2[local.index()] = Some(Rc::new(bound_v));
                let res = self.lower_step(then, &env2, action_name, guards, out);
                guards.truncate(saved);
                res
            }
            Step::OneOf { local, domain, then } => match domain {
                Domain::Type(ty) => {
                    let dom = finite_domain(self.program, self.consts, *ty, 64)?;
                    for val in dom {
                        let mut env2 = env.to_vec();
                        env2[local.index()] = Some(Rc::new(Sym::Const(val)));
                        self.lower_step(then, &env2, action_name, guards, out)?;
                    }
                    Ok(())
                }
                Domain::Set(set_expr) => {
                    // Special case: `any i in lo..hi` or `lo..=hi` with runtime bound bounded by
                    // `int_bounds` (e.g. `any i in 0..self.msg_q.len()` where `0 <= len <= seq_cap`!).
                    if let ExprKind::Builtin(
                        b @ (Builtin::RangeSet | Builtin::RangeSetExcl),
                        args,
                    ) = &set_expr.kind
                    {
                        let lo_s = self.lower_expr(&args[0], env, 0)?;
                        let hi_s = self.lower_expr(&args[1], env, 0)?;
                        if let (Ok(lo_e), Ok(hi_e)) =
                            (self.sym_to_expr(&lo_s), self.sym_to_expr(&hi_s))
                            && let (Some((lo_min, _)), Some((_, hi_max))) =
                                (int_bounds(&lo_e), int_bounds(&hi_e))
                        {
                            let excl = matches!(b, Builtin::RangeSetExcl);
                            let Some(upper) =
                                (if excl { hi_max.checked_sub(1) } else { Some(hi_max) })
                            else {
                                emit_dead_end_if_fallible(guards, action_name, out);
                                return Ok(());
                            };
                            if upper < lo_min {
                                emit_dead_end_if_fallible(guards, action_name, out);
                                return Ok(());
                            }
                            let Some(span) =
                                upper.checked_sub(lo_min).and_then(|d| d.checked_add(1))
                            else {
                                return Err(Ineligible::new("OneOf range span overflow"));
                            };
                            if span > 64 {
                                return Err(Ineligible::new(format!(
                                    "OneOf range span {span} exceeds GPU limit 64"
                                )));
                            }
                            let hi_op = if excl { PBinOp::Lt } else { PBinOp::Le };
                            for v in lo_min..=upper {
                                let saved = guards.len();
                                if !matches!(lo_e, PExpr::Int(lv) if lv <= v) {
                                    guards.push(PreStep::Guard(PExpr::Bin {
                                        op: PBinOp::Le,
                                        lhs: Box::new(lo_e.clone()),
                                        rhs: Box::new(PExpr::Int(v)),
                                    }));
                                }
                                if !matches!(hi_e, PExpr::Int(hv) if if excl { v < hv } else { v <= hv })
                                {
                                    guards.push(PreStep::Guard(PExpr::Bin {
                                        op: hi_op,
                                        lhs: Box::new(PExpr::Int(v)),
                                        rhs: Box::new(hi_e.clone()),
                                    }));
                                }
                                let mut env2 = env.to_vec();
                                env2[local.index()] = Some(Rc::new(Sym::Const(Value::Int(v))));
                                self.lower_step(then, &env2, action_name, guards, out)?;
                                guards.truncate(saved);
                            }
                            return Ok(());
                        }
                        return Err(Ineligible::new(
                            "OneOf over unbounded runtime range is not supported on GPU",
                        ));
                    }
                    // Special case: `any s in subsets(base_set)` for small finite sets (`<= 6` elems).
                    if let ExprKind::Builtin(Builtin::Subsets, args) = &set_expr.kind {
                        let base_sym = self.lower_expr(&args[0], env, 0)?;
                        let Type::Set(elem_ty) = self.program.ty(args[0].ty) else {
                            return Err(Ineligible::new("subsets() arg is not a Set"));
                        };
                        match base_sym {
                            Sym::Const(Value::Set(vals)) => {
                                if vals.len() > 6 {
                                    return Err(Ineligible::new(format!(
                                        "subsets() of {} elements exceeds GPU limit 6",
                                        vals.len()
                                    )));
                                }
                                let n = vals.len();
                                for mask in 0u64..(1u64 << n) {
                                    let sub: Vec<Value> = vals
                                        .iter()
                                        .enumerate()
                                        .filter(|(i, _)| ((mask >> i) & 1) != 0)
                                        .map(|(_, v)| v.clone())
                                        .collect();
                                    let mut env2 = env.to_vec();
                                    env2[local.index()] =
                                        Some(Rc::new(Sym::Const(canonical_set(sub))));
                                    self.lower_step(then, &env2, action_name, guards, out)?;
                                }
                                return Ok(());
                            }
                            other => {
                                let dom = finite_domain(self.program, self.consts, *elem_ty, 6)?;
                                let base_bits = self.sym_to_expr_typed(&other, args[0].ty)?;
                                for mask in 0u64..(1u64 << dom.len()) {
                                    if mask != 0 {
                                        guards.push(PreStep::Guard(PExpr::Bin {
                                            op: PBinOp::BitSubset,
                                            lhs: Box::new(PExpr::Bits(mask)),
                                            rhs: Box::new(base_bits.clone()),
                                        }));
                                    }
                                    let sub: Vec<Value> = dom
                                        .iter()
                                        .enumerate()
                                        .filter(|(i, _)| ((mask >> i) & 1) != 0)
                                        .map(|(_, v)| v.clone())
                                        .collect();
                                    let mut env2 = env.to_vec();
                                    env2[local.index()] =
                                        Some(Rc::new(Sym::Const(canonical_set(sub))));
                                    self.lower_step(then, &env2, action_name, guards, out)?;
                                    if mask != 0 {
                                        guards.pop();
                                    }
                                }
                                return Ok(());
                            }
                        }
                    }
                    // Handle a literal directly, including Set<Int> with no
                    // finite domain. Functions may return the same symbolic form.
                    let s = if let ExprKind::Set(items) = &set_expr.kind {
                        let Type::Set(elem_ty) = self.program.ty(set_expr.ty) else {
                            return Err(Ineligible::new("Set literal without Set type"));
                        };
                        let elems = items
                            .iter()
                            .map(|e| self.lower_expr(e, env, 0))
                            .collect::<Result<_, _>>()?;
                        Sym::SetElems { elem_ty: *elem_ty, elems, ir_ty: set_expr.ty }
                    } else {
                        self.lower_expr(set_expr, env, 0)?
                    };
                    match s {
                        Sym::Const(Value::Set(vals)) => {
                            debug_assert!(
                                is_canonical_set(&vals),
                                "OneOf constant set must be canonically sorted"
                            );
                            if vals.len() > MAX_FLAT_ACTIONS {
                                return Err(Ineligible::new(format!(
                                    "OneOf over {} elements exceeds GPU limit {MAX_FLAT_ACTIONS}",
                                    vals.len()
                                )));
                            }
                            if vals.is_empty() {
                                emit_dead_end_if_fallible(guards, action_name, out);
                            }
                            for val in vals {
                                let mut env2 = env.to_vec();
                                env2[local.index()] = Some(Rc::new(Sym::Const(val)));
                                self.lower_step(then, &env2, action_name, guards, out)?;
                            }
                            Ok(())
                        }
                        Sym::SetElems { elem_ty, elems, .. } => {
                            if elems.is_empty() {
                                emit_dead_end_if_fallible(guards, action_name, out);
                            }
                            // Evaluate the whole set before branching, even
                            // if the action ignores its only member.
                            let before = guards.len();
                            let mut lowered_items = Vec::with_capacity(elems.len());
                            for elem in elems {
                                let item = match elem {
                                    Sym::Expr(val, ty) if can_fail(&val) => {
                                        let var = self.alloc_var();
                                        guards.push(PreStep::Let { var, val });
                                        Sym::Expr(PExpr::Var(var), ty)
                                    }
                                    other => {
                                        guards.extend(
                                            self.error_checks(&other)
                                                .into_iter()
                                                .map(PreStep::Guard),
                                        );
                                        other
                                    }
                                };
                                lowered_items.push(item);
                            }
                            // Emit exactly one successor per distinct member.
                            for (j, item_sym) in lowered_items.iter().enumerate() {
                                let saved = guards.len();
                                let mut dup = false;
                                for prev in &lowered_items[..j] {
                                    if let (Sym::Const(a), Sym::Const(b)) = (item_sym, prev) {
                                        if a == b {
                                            dup = true;
                                            break;
                                        }
                                        continue;
                                    }
                                    let eq = self.lower_eq(item_sym, prev, elem_ty)?;
                                    guards.push(PreStep::Guard(PExpr::Not(Box::new(eq))));
                                }
                                if !dup {
                                    let mut env2 = env.to_vec();
                                    env2[local.index()] = Some(Rc::new(item_sym.clone()));
                                    self.lower_step(then, &env2, action_name, guards, out)?;
                                }
                                guards.truncate(saved);
                            }
                            guards.truncate(before);
                            Ok(())
                        }
                        other => {
                            // Dynamic finite bitset `any x in s`: unroll over `elem_ty` domain
                            // and guard each branch with bit membership (supports <= 512-bit WideSet!).
                            let (_, dom, chunks, possible) =
                                self.sym_as_set_chunks(&other, set_expr.ty, false)?;
                            let dom_len = dom.len();
                            // Soundness (P0-U): bind every fallible chunk upfront so no
                            // `FLAG_SET_OOB` / eval error is dropped by `possible`-mask pruning.
                            let mut bound_chunks = Vec::with_capacity(chunks.len());
                            let mut pushed_lets = 0usize;
                            for c in chunks {
                                if !pexpr_is_total(&c) {
                                    let tmp = self.alloc_var();
                                    guards.push(PreStep::Let { var: tmp, val: c });
                                    pushed_lets += 1;
                                    bound_chunks.push(PExpr::Var(tmp));
                                } else {
                                    bound_chunks.push(c);
                                }
                            }
                            let out_before = out.len();
                            for (i, val) in dom.into_iter().enumerate() {
                                if ((possible[i / 64] >> (i % 64)) & 1) == 0 {
                                    continue;
                                }
                                let Some(mem) = set_chunk_mem(&bound_chunks, dom_len, i) else {
                                    continue;
                                };
                                let pushed = !matches!(mem, PExpr::Bool(true));
                                if pushed {
                                    guards.push(PreStep::Guard(mem));
                                }
                                let mut env2 = env.to_vec();
                                env2[local.index()] = Some(Rc::new(Sym::Const(val)));
                                self.lower_step(then, &env2, action_name, guards, out)?;
                                if pushed {
                                    guards.pop();
                                }
                            }
                            if out.len() == out_before {
                                emit_dead_end_if_fallible(guards, action_name, out);
                            }
                            for _ in 0..pushed_lets {
                                guards.pop();
                            }
                            Ok(())
                        }
                    }
                }
            },
            Step::Match { scrutinee, arms } => {
                let s = self.lower_expr(scrutinee, env, 0)?;
                if let Sym::Const(val) = s {
                    for (pat, body) in arms {
                        let mut env2 = env.to_vec();
                        if match_const_pat(pat, &val, &mut env2) {
                            return self.lower_step(body, &env2, action_name, guards, out);
                        }
                    }
                    return Ok(());
                }
                let se = self.sym_to_expr_typed(&s, scrutinee.ty)?;
                let mut prev_conds: Vec<PExpr> = Vec::new();
                for (pat, body) in arms {
                    let (cond_opt, env2) =
                        self.match_runtime_pat(pat, se.clone(), scrutinee.ty, env)?;
                    let saved_len = guards.len();
                    for pc in &prev_conds {
                        guards.push(PreStep::Guard(PExpr::Not(Box::new(pc.clone()))));
                    }
                    if let Some(c) = &cond_opt {
                        guards.push(PreStep::Guard(c.clone()));
                    }
                    self.lower_step(body, &env2, action_name, guards, out)?;
                    guards.truncate(saved_len);
                    match cond_opt {
                        Some(c) => prev_conds.push(c),
                        None => break, // Wildcard/catch-all arm reached.
                    }
                }
                Ok(())
            }
            Step::Bind { local, action, args, then } => {
                let callee = &self.program.actions[action.index()];
                let mut callee_env = vec![None; callee.locals.len()];
                // Soundness (P2-AU): the engine evaluates every argument, read or not. A scalar
                // one that can fail is bound once; the parts of any other are checked.
                let saved_args = guards.len();
                for (i, arg) in args.iter().enumerate() {
                    callee_env[i] = Some(Rc::new(match self.lower_expr(arg, env, 0)? {
                        Sym::Expr(pe, ty)
                            if can_fail(&pe)
                                && matches!(
                                    self.program.ty(arg.ty),
                                    Type::Bool | Type::Int | Type::Nat | Type::Range { .. }
                                ) =>
                        {
                            let tmp = self.alloc_var();
                            guards.push(PreStep::Let { var: tmp, val: pe });
                            Sym::Expr(PExpr::Var(tmp), ty)
                        }
                        other => {
                            if !is_bound(arg) {
                                let checks = self.error_checks(&other);
                                guards.extend(checks.into_iter().map(PreStep::Guard));
                            }
                            other
                        }
                    }));
                }
                // Tail call (`then` is `Step::Yield(Local(local))`): inline directly!
                if matches!(then.as_ref(), Step::Yield(Expr { kind: ExprKind::Local(id), .. }) if *id == *local)
                {
                    let res = self.lower_step(&callee.body, &callee_env, &callee.name, guards, out);
                    guards.truncate(saved_args);
                    return res;
                }
                // Non-tail bind: collect yielded symbolic states from callee and continue into `then`.
                let mut yields: Vec<(Vec<PExpr>, Sym)> = Vec::new();
                let mut cguards = Vec::new();
                self.collect_step_yields(&callee.body, &callee_env, &mut cguards, &mut yields)?;
                let out_before = out.len();
                for (yg, ysym) in yields {
                    let saved = guards.len();
                    guards.extend(yg.into_iter().map(PreStep::Guard));
                    // A bind evaluates the yielded state before the continuation. A
                    // later guard can discard it without reading a failing update.
                    guards.extend(self.error_checks(&ysym).into_iter().map(PreStep::Guard));
                    let mut env2 = env.to_vec();
                    env2[local.index()] = Some(Rc::new(ysym));
                    self.lower_step(then, &env2, action_name, guards, out)?;
                    guards.truncate(saved);
                }
                if out.len() == out_before {
                    emit_dead_end_if_fallible(guards, action_name, out);
                }
                guards.truncate(saved_args);
                Ok(())
            }
            Step::Yield(expr) => {
                let yielded = self.lower_expr(expr, env, 0)?;
                let mut writes = Vec::new();
                self.collect_state_writes(&yielded, &mut writes)?;
                out.push(FlatAction { name: action_name.to_owned(), pre: guards.clone(), writes });
                Ok(())
            }
        }
    }

    /// Lowers a deterministic-total `If`/`Let`/`Yield` step tree into `FieldWrite::Cond` and
    /// `FieldWrite::Let` on a single `FlatAction` without duplicating outer pre-commit guards.
    fn lower_det_total_writes(
        &mut self,
        step: &Step,
        env: &[Binding],
        writes: &mut Vec<FieldWrite>,
    ) -> Result<(), Ineligible> {
        self.nested(|this| match step {
            Step::Yield(expr) => {
                let yielded = this.lower_expr(expr, env, 0)?;
                this.collect_state_writes(&yielded, writes)
            }
            Step::Let { local, value, then } => {
                let v = this.lower_expr(value, env, 0)?;
                let bound_v = match v {
                    Sym::Expr(pe, ty) if !is_cheap_pexpr(&pe) => {
                        let tmp = this.alloc_var();
                        writes.push(FieldWrite::Let {
                            var: tmp,
                            val: pe,
                            field_name: String::new(),
                        });
                        Sym::Expr(PExpr::Var(tmp), ty)
                    }
                    Sym::WideSet { elem_ty, domain, chunks, possible, ir_ty } => {
                        let mut new_chunks = Vec::with_capacity(chunks.len());
                        for c in chunks {
                            if is_cheap_pexpr(&c) {
                                new_chunks.push(c);
                            } else {
                                let tmp = this.alloc_var();
                                writes.push(FieldWrite::Let {
                                    var: tmp,
                                    val: c,
                                    field_name: String::new(),
                                });
                                new_chunks.push(PExpr::Var(tmp));
                            }
                        }
                        Sym::WideSet { elem_ty, domain, chunks: new_chunks, possible, ir_ty }
                    }
                    Sym::Seq { elem_ty, len, elems } if !is_cheap_pexpr(&len) => {
                        let tmp = this.alloc_var();
                        writes.push(FieldWrite::Let {
                            var: tmp,
                            val: len,
                            field_name: String::new(),
                        });
                        Sym::Seq { elem_ty, len: PExpr::Var(tmp), elems }
                    }
                    other => {
                        let mut fallible = Vec::new();
                        collect_fallible_sym_exprs(&other, &mut fallible);
                        for fe in fallible {
                            let tmp = this.alloc_var();
                            writes.push(FieldWrite::Let {
                                var: tmp,
                                val: fe,
                                field_name: String::new(),
                            });
                        }
                        other
                    }
                };
                let mut env2 = env.to_vec();
                env2[local.index()] = Some(Rc::new(bound_v));
                this.lower_det_total_writes(then, &env2, writes)
            }
            Step::If { cond, then, otherwise } => {
                let c_sym = this.lower_expr(cond, env, 0)?;
                if let Sym::Const(Value::Bool(b)) = c_sym {
                    return if b {
                        this.lower_det_total_writes(then, env, writes)
                    } else {
                        this.lower_det_total_writes(otherwise, env, writes)
                    };
                }
                let c_expr = this.sym_to_expr(&c_sym)?;
                let mut tw = Vec::new();
                let mut ow = Vec::new();
                this.lower_det_total_writes(then, env, &mut tw)?;
                this.lower_det_total_writes(otherwise, env, &mut ow)?;
                writes.push(FieldWrite::Cond { cond: c_expr, then: tw, otherwise: ow });
                Ok(())
            }
            Step::Any(bs) if bs.len() == 1 => this.lower_det_total_writes(&bs[0], env, writes),
            _ => Err(Ineligible::new("non-foldable step in deterministic total write path")),
        })
    }

    fn collect_state_writes(
        &mut self,
        yielded: &Sym,
        writes: &mut Vec<FieldWrite>,
    ) -> Result<(), Ineligible> {
        match yielded {
            Sym::State(StateRef::Cur) => Ok(()),
            Sym::Struct { fields, .. } => {
                for (pf, val_sym) in self.layout.fields.iter().zip(fields) {
                    self.emit_field_writes(pf, pf.bit_offset, &pf.name, val_sym, writes)?;
                }
                Ok(())
            }
            Sym::Const(Value::Struct(_, vals)) => {
                for (pf, val) in self.layout.fields.iter().zip(vals) {
                    self.emit_field_writes(
                        pf,
                        pf.bit_offset,
                        &pf.name,
                        &Sym::Const(val.clone()),
                        writes,
                    )?;
                }
                Ok(())
            }
            other => Err(Ineligible::new(format!(
                "yielded state expression {other:?} is not a State struct or self"
            ))),
        }
    }

    fn emit_field_writes(
        &mut self,
        pf: &PackedField,
        base_offset: u32,
        field_name: &str,
        val: &Sym,
        writes: &mut Vec<FieldWrite>,
    ) -> Result<(), Ineligible> {
        // Unchanged slice from `cur` at exact same offset: no-op!
        if let Sym::Slice { which: StateRef::Cur, bit_offset, .. } = val
            && *bit_offset == base_offset
        {
            return Ok(());
        }
        match &pf.ty {
            PackedTy::BitSet { domain: field_dom, bits, .. } if *bits > 64 => {
                let (_, val_dom, chunks, _) = self.sym_as_set_chunks(val, pf.ty_id, true)?;
                if val_dom != *field_dom {
                    return Err(Ineligible::new(format!(
                        "set write domain mismatch on field {field_name}"
                    )));
                }
                let mut rem = *bits;
                for (ci, chunk) in chunks.into_iter().enumerate() {
                    let cb = rem.min(64);
                    writes.push(FieldWrite::Scalar {
                        bit_offset: base_offset + (ci as u32) * 64,
                        kind: ScalarKind::BitSet64 { bits: cb },
                        value: chunk,
                        field_name: field_name.to_owned(),
                    });
                    rem -= cb;
                }
                Ok(())
            }
            PackedTy::Bool
            | PackedTy::Char
            | PackedTy::BitVec(_)
            | PackedTy::Float(_)
            | PackedTy::Rational
            | PackedTy::Range { .. }
            | PackedTy::IntervalInt { .. }
            | PackedTy::SignedInt { .. }
            | PackedTy::UnsignedInt { .. }
            | PackedTy::Nat { .. }
            | PackedTy::Enum { .. }
            | PackedTy::Variant { .. }
            | PackedTy::BitSet { .. } => {
                let kind = ScalarKind::from_packed(&pf.ty)?;
                let expr = self.sym_to_expr_typed(val, pf.ty_id)?;
                writes.push(FieldWrite::Scalar {
                    bit_offset: base_offset,
                    kind,
                    value: expr,
                    field_name: field_name.to_owned(),
                });
                Ok(())
            }
            PackedTy::Struct { fields, bits, .. } | PackedTy::Tuple { elems: fields, bits } => {
                match val {
                    Sym::Struct { fields: val_fields } => {
                        for (sub, sv) in fields.iter().zip(val_fields) {
                            self.emit_field_writes(
                                sub,
                                base_offset + sub.bit_offset,
                                field_name,
                                sv,
                                writes,
                            )?;
                        }
                        Ok(())
                    }
                    Sym::Slice { which, bit_offset, .. } => {
                        // Copy scalar leaves from another struct slice.
                        for sub in fields {
                            let sub_sym = Sym::Slice {
                                which: *which,
                                bit_offset: bit_offset + sub.bit_offset,
                                ty: sub.ty.clone(),
                                ir_ty: sub.ty_id,
                            };
                            self.emit_field_writes(
                                sub,
                                base_offset + sub.bit_offset,
                                field_name,
                                &sub_sym,
                                writes,
                            )?;
                        }
                        Ok(())
                    }
                    Sym::Const(Value::Struct(_, vs)) | Sym::Const(Value::Tuple(vs)) => {
                        for (sub, v) in fields.iter().zip(vs) {
                            self.emit_field_writes(
                                sub,
                                base_offset + sub.bit_offset,
                                field_name,
                                &Sym::Const(v.clone()),
                                writes,
                            )?;
                        }
                        Ok(())
                    }
                    Sym::Expr(e, _) if *bits <= 32 => {
                        writes.push(FieldWrite::Scalar {
                            bit_offset: base_offset,
                            kind: ScalarKind::RawBits { bits: *bits },
                            value: e.clone(),
                            field_name: field_name.to_owned(),
                        });
                        Ok(())
                    }
                    other => Err(Ineligible::new(format!(
                        "cannot write {other:?} into struct field {field_name}"
                    ))),
                }
            }
            PackedTy::TotalMap { val_ty, keys, val: vty, stride_bits, .. } => {
                let elem_pf = PackedField {
                    name: field_name.to_owned(),
                    ty_id: *val_ty,
                    ty: (**vty).clone(),
                    bit_offset: 0,
                };
                match val {
                    Sym::MapUpd { base, updates, .. } => {
                        // Emit base first if it differs from unchanged self.field.
                        self.emit_field_writes(pf, base_offset, field_name, base, writes)?;
                        for (op, _) in updates {
                            match op {
                                MapOp::Set(idx_expr, v_sym) => {
                                    if let PExpr::Int(k) = idx_expr {
                                        if *k < 0 || (*k as usize) >= keys.len() {
                                            return Err(Ineligible::new(format!(
                                                "static map index {k} out of range on {field_name}"
                                            )));
                                        }
                                        self.emit_field_writes(
                                            &elem_pf,
                                            base_offset + (*k as u32) * *stride_bits,
                                            field_name,
                                            v_sym,
                                            writes,
                                        )?;
                                    } else if let Ok(elem_kind) = ScalarKind::from_packed(vty) {
                                        let val_expr = self.sym_to_expr_typed(v_sym, *val_ty)?;
                                        writes.push(FieldWrite::Indexed {
                                            base_offset,
                                            stride_bits: *stride_bits,
                                            count: keys.len() as u32,
                                            is_partial: false,
                                            index: idx_expr.clone(),
                                            kind: elem_kind,
                                            value: val_expr,
                                            field_name: field_name.to_owned(),
                                        });
                                    } else if keys.len() <= 16 {
                                        // Dynamic-key composite write on small TotalMap: bounds-check
                                        // `index` then conditionally write the matching slot.
                                        writes.push(FieldWrite::Scalar {
                                            bit_offset: 0,
                                            kind: ScalarKind::Range {
                                                lo: 0,
                                                hi: (keys.len() as i64) - 1,
                                                bits: 0,
                                            },
                                            value: idx_expr.clone(),
                                            field_name: field_name.to_owned(),
                                        });
                                        for ki in 0..keys.len() {
                                            let mut sub_writes = Vec::new();
                                            self.emit_field_writes(
                                                &elem_pf,
                                                base_offset + (ki as u32) * *stride_bits,
                                                field_name,
                                                v_sym,
                                                &mut sub_writes,
                                            )?;
                                            if !sub_writes.is_empty() {
                                                writes.push(FieldWrite::Cond {
                                                    cond: PExpr::Bin {
                                                        op: PBinOp::Eq,
                                                        lhs: Box::new(idx_expr.clone()),
                                                        rhs: Box::new(PExpr::Int(ki as i64)),
                                                    },
                                                    then: sub_writes,
                                                    otherwise: Vec::new(),
                                                });
                                            }
                                        }
                                    } else {
                                        return Err(Ineligible::new(format!(
                                            "dynamic composite write on large total map {field_name}"
                                        )));
                                    }
                                }
                                MapOp::SetDynNested { index, per_key } => {
                                    writes.push(FieldWrite::Scalar {
                                        bit_offset: 0,
                                        kind: ScalarKind::Range {
                                            lo: 0,
                                            hi: (keys.len() as i64) - 1,
                                            bits: 0,
                                        },
                                        value: index.clone(),
                                        field_name: field_name.to_owned(),
                                    });
                                    for (ki, v_sym) in per_key.iter().enumerate() {
                                        let mut sub_writes = Vec::new();
                                        self.emit_field_writes(
                                            &elem_pf,
                                            base_offset + (ki as u32) * *stride_bits,
                                            field_name,
                                            v_sym,
                                            &mut sub_writes,
                                        )?;
                                        if !sub_writes.is_empty() {
                                            writes.push(FieldWrite::Cond {
                                                cond: PExpr::Bin {
                                                    op: PBinOp::Eq,
                                                    lhs: Box::new(index.clone()),
                                                    rhs: Box::new(PExpr::Int(ki as i64)),
                                                },
                                                then: sub_writes,
                                                otherwise: Vec::new(),
                                            });
                                        }
                                    }
                                }
                                MapOp::Remove(_) => {
                                    return Err(Ineligible::new(format!(
                                        "remove() on total map field {field_name}"
                                    )));
                                }
                            }
                        }
                        Ok(())
                    }
                    Sym::MapOf { keys: mkeys, entries, .. } => {
                        // Soundness invariant (P0-P): a TotalMap write MUST cover every domain key!
                        if mkeys.len() != keys.len() || !keys.iter().all(|dk| mkeys.contains(dk)) {
                            return Err(Ineligible::new(format!(
                                "non-covering MapOf write on total map field {field_name}"
                            )));
                        }
                        for (k, v_sym) in mkeys.iter().zip(entries) {
                            let idx = keys
                                .iter()
                                .position(|dk| dk == k)
                                .ok_or_else(|| Ineligible::new("MapOf key out of domain"))?;
                            self.emit_field_writes(
                                &elem_pf,
                                base_offset + (idx as u32) * *stride_bits,
                                field_name,
                                v_sym,
                                writes,
                            )?;
                        }
                        Ok(())
                    }
                    Sym::Slice {
                        which,
                        bit_offset: src_off,
                        ty:
                            PackedTy::TotalMap {
                                keys: skeys,
                                val: svty,
                                stride_bits: sstride,
                                val_ty: sval_ty,
                                ..
                            },
                        ..
                    } if skeys.len() == keys.len() => {
                        for i in 0..keys.len() {
                            let src_elem = Sym::Slice {
                                which: *which,
                                bit_offset: src_off + (i as u32) * sstride,
                                ty: (**svty).clone(),
                                ir_ty: *sval_ty,
                            };
                            self.emit_field_writes(
                                &elem_pf,
                                base_offset + (i as u32) * *stride_bits,
                                field_name,
                                &src_elem,
                                writes,
                            )?;
                        }
                        Ok(())
                    }
                    Sym::Const(Value::Map(entries)) => {
                        // Soundness invariant (P0-P): a TotalMap write MUST cover every domain key!
                        if entries.len() != keys.len()
                            || !keys.iter().all(|dk| entries.iter().any(|(ek, _)| ek == dk))
                        {
                            return Err(Ineligible::new(format!(
                                "non-covering const map write on total map field {field_name}"
                            )));
                        }
                        for (k, v) in entries {
                            let idx = keys
                                .iter()
                                .position(|dk| dk == k)
                                .ok_or_else(|| Ineligible::new("const map key out of domain"))?;
                            self.emit_field_writes(
                                &elem_pf,
                                base_offset + (idx as u32) * *stride_bits,
                                field_name,
                                &Sym::Const(v.clone()),
                                writes,
                            )?;
                        }
                        Ok(())
                    }
                    other => Err(Ineligible::new(format!(
                        "unsupported map write {other:?} on total map field {field_name}"
                    ))),
                }
            }
            PackedTy::PartialMap { val_ty, keys, val: vty, slot_bits, .. } => {
                let elem_kind = ScalarKind::from_packed(vty)?;
                match val {
                    Sym::MapUpd { base, updates, .. } => {
                        self.emit_field_writes(pf, base_offset, field_name, base, writes)?;
                        for (op, _) in updates {
                            match op {
                                MapOp::Set(idx_expr, v_sym) => {
                                    let val_expr = self.sym_to_expr_typed(v_sym, *val_ty)?;
                                    writes.push(FieldWrite::Indexed {
                                        base_offset,
                                        stride_bits: *slot_bits,
                                        count: keys.len() as u32,
                                        is_partial: true,
                                        index: idx_expr.clone(),
                                        kind: elem_kind,
                                        value: val_expr,
                                        field_name: field_name.to_owned(),
                                    });
                                }
                                MapOp::Remove(idx_expr) => {
                                    writes.push(FieldWrite::RemoveKey {
                                        base_offset,
                                        slot_bits: *slot_bits,
                                        count: keys.len() as u32,
                                        index: idx_expr.clone(),
                                    });
                                }
                                MapOp::SetDynNested { .. } => {
                                    return Err(Ineligible::new(format!(
                                        "dynamic nested update on partial map field {field_name}"
                                    )));
                                }
                            }
                        }
                        Ok(())
                    }
                    Sym::MapOf { keys: mkeys, entries, .. } => {
                        // Soundness (P0-S residual): every key in `mkeys` MUST be in `keys`!
                        if mkeys.iter().any(|k| !keys.iter().any(|dk| dk == k)) {
                            return Err(Ineligible::new(format!(
                                "MapOf contains out-of-domain key on partial map field {field_name}"
                            )));
                        }
                        for (i, dk) in keys.iter().enumerate() {
                            if let Some(pos) = mkeys.iter().position(|k| k == dk) {
                                let val_expr = self.sym_to_expr_typed(&entries[pos], *val_ty)?;
                                writes.push(FieldWrite::Indexed {
                                    base_offset,
                                    stride_bits: *slot_bits,
                                    count: keys.len() as u32,
                                    is_partial: true,
                                    index: PExpr::Int(i as i64),
                                    kind: elem_kind,
                                    value: val_expr,
                                    field_name: field_name.to_owned(),
                                });
                            } else {
                                writes.push(FieldWrite::RemoveKey {
                                    base_offset,
                                    slot_bits: *slot_bits,
                                    count: keys.len() as u32,
                                    index: PExpr::Int(i as i64),
                                });
                            }
                        }
                        Ok(())
                    }
                    Sym::Const(Value::Map(entries)) => {
                        // Soundness (P0-S residual): every key in `entries` MUST be in `keys`!
                        if entries.iter().any(|(k, _)| !keys.iter().any(|dk| dk == k)) {
                            return Err(Ineligible::new(format!(
                                "const map contains out-of-domain key on partial map field {field_name}"
                            )));
                        }
                        for (i, dk) in keys.iter().enumerate() {
                            if let Some((_, v)) = entries.iter().find(|(k, _)| k == dk) {
                                let val_expr =
                                    self.sym_to_expr_typed(&Sym::Const(v.clone()), *val_ty)?;
                                writes.push(FieldWrite::Indexed {
                                    base_offset,
                                    stride_bits: *slot_bits,
                                    count: keys.len() as u32,
                                    is_partial: true,
                                    index: PExpr::Int(i as i64),
                                    kind: elem_kind,
                                    value: val_expr,
                                    field_name: field_name.to_owned(),
                                });
                            } else {
                                writes.push(FieldWrite::RemoveKey {
                                    base_offset,
                                    slot_bits: *slot_bits,
                                    count: keys.len() as u32,
                                    index: PExpr::Int(i as i64),
                                });
                            }
                        }
                        Ok(())
                    }
                    other => Err(Ineligible::new(format!(
                        "unsupported map write {other:?} on partial map field {field_name}"
                    ))),
                }
            }
            PackedTy::BoundedSeq { elem_ty, elem, cap, len_bits, stride_bits, .. } => {
                let (_, len_expr, elems) = self.sym_as_seq(val, pf.ty_id)?;
                // Every slot's write reads the length: a computed one (a tail's, a push's) is
                // bound once, not copied into `cap` conditions (P2-AV).
                let len_expr = if is_cheap_pexpr(&len_expr) {
                    len_expr
                } else {
                    let var = self.alloc_var();
                    let field_name = field_name.to_owned();
                    writes.push(FieldWrite::Let { var, val: len_expr, field_name });
                    PExpr::Var(var)
                };
                // Write checked length (0..=cap; > cap raises FLAG_SEQ_OVERFLOW -> auto-widens).
                let checked_len = PExpr::CheckSeqCap { len: Box::new(len_expr.clone()), cap: *cap };
                writes.push(FieldWrite::Scalar {
                    bit_offset: base_offset,
                    kind: ScalarKind::UnsignedInt { bits: *len_bits },
                    value: checked_len,
                    field_name: field_name.to_owned(),
                });
                let elem_pf = PackedField {
                    name: field_name.to_owned(),
                    ty_id: *elem_ty,
                    ty: (**elem).clone(),
                    bit_offset: 0,
                };
                let data_base = base_offset + *len_bits;
                for i in 0..*cap {
                    let slot_off = data_base + i * *stride_bits;
                    if let Some(elem_sym) = elems.get(i as usize) {
                        if let PExpr::Int(static_len) = len_expr {
                            if (i as i64) < static_len {
                                self.emit_field_writes(
                                    &elem_pf, slot_off, field_name, elem_sym, writes,
                                )?;
                            } else if *stride_bits > 0 {
                                writes.push(FieldWrite::ZeroBits {
                                    bit_offset: slot_off,
                                    width: *stride_bits,
                                });
                            }
                        } else {
                            let mut slot_writes = Vec::new();
                            self.emit_field_writes(
                                &elem_pf,
                                slot_off,
                                field_name,
                                elem_sym,
                                &mut slot_writes,
                            )?;
                            let zero_writes = if *stride_bits > 0 {
                                vec![FieldWrite::ZeroBits {
                                    bit_offset: slot_off,
                                    width: *stride_bits,
                                }]
                            } else {
                                Vec::new()
                            };
                            writes.push(FieldWrite::Cond {
                                cond: PExpr::Bin {
                                    op: PBinOp::Lt,
                                    lhs: Box::new(PExpr::Int(i as i64)),
                                    rhs: Box::new(len_expr.clone()),
                                },
                                then: slot_writes,
                                otherwise: zero_writes,
                            });
                        }
                    } else if *stride_bits > 0 {
                        writes.push(FieldWrite::ZeroBits {
                            bit_offset: slot_off,
                            width: *stride_bits,
                        });
                    }
                }
                Ok(())
            }
        }
    }

    /// Runs `f` one nesting level deeper, failing past `MAX_LOWER_NESTING` (P1-Y).
    fn nested<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, Ineligible>,
    ) -> Result<T, Ineligible> {
        if self.nesting >= MAX_LOWER_NESTING {
            return Err(Ineligible::new(format!(
                "expressions nest deeper than the GPU lowering limit of {MAX_LOWER_NESTING}"
            )));
        }
        self.nesting += 1;
        let res = f(self);
        self.nesting -= 1;
        res
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        env: &[Binding],
        depth: usize,
    ) -> Result<Sym, Ineligible> {
        self.lower_calls += 1;
        if self.lower_calls > MAX_LOWER_CALLS {
            return Err(Ineligible::new(format!(
                "lowering for the GPU exceeds {MAX_LOWER_CALLS} expression visits"
            )));
        }
        self.nested(|this| this.lower_expr_kind(expr, env, depth))
    }

    fn lower_expr_kind(
        &mut self,
        expr: &Expr,
        env: &[Binding],
        depth: usize,
    ) -> Result<Sym, Ineligible> {
        match &expr.kind {
            ExprKind::Bool(b) => Ok(Sym::Const(Value::Bool(*b))),
            ExprKind::Int(n) => Ok(Sym::Const(Value::Int(*n))),
            ExprKind::BitVec(bv) => Ok(Sym::Const(Value::BitVec(*bv))),
            ExprKind::Float(fv) if matches!(fv.ty, FloatType::F16 | FloatType::F32) => {
                Ok(Sym::Const(Value::Float(*fv)))
            }
            ExprKind::Float(_) => Err(Ineligible::new("f8 and f64 require CPU checking")),
            ExprKind::Rational(r) => Ok(Sym::Const(Value::Rational(*r))),
            ExprKind::Char(c) => Ok(Sym::Const(Value::Char(*c))),
            ExprKind::Str(_) => Err(Ineligible::new("String requires CPU checking")),
            ExprKind::Atom(tid, idx) => Ok(Sym::Const(Value::Atom(*tid, *idx))),
            ExprKind::Const(cid) => Ok(Sym::Const(self.consts[cid.index()].clone())),
            ExprKind::Local(lid) => env
                .get(lid.index())
                .and_then(|s| s.as_deref().cloned())
                .ok_or_else(|| Ineligible::new(format!("unbound local #{}", lid.0))),

            ExprKind::Field(base, fi) => {
                let b = self.lower_expr(base, env, depth)?;
                match b {
                    Sym::State(which) => {
                        let pf = &self.layout.fields[*fi as usize];
                        Ok(Sym::Slice {
                            which,
                            bit_offset: pf.bit_offset,
                            ty: pf.ty.clone(),
                            ir_ty: pf.ty_id,
                        })
                    }
                    Sym::Slice { which, bit_offset, ty, .. } => match ty {
                        PackedTy::Struct { fields, .. } => {
                            let sub = &fields[*fi as usize];
                            Ok(Sym::Slice {
                                which,
                                bit_offset: bit_offset + sub.bit_offset,
                                ty: sub.ty.clone(),
                                ir_ty: sub.ty_id,
                            })
                        }
                        other => Err(Ineligible::new(format!(
                            "field access on non-struct slice {other:?}"
                        ))),
                    },
                    Sym::Struct { fields } if is_bound(base) => Ok(fields[*fi as usize].clone()),
                    Sym::Struct { fields } => self.pick_part(fields, *fi as usize, expr.ty),
                    Sym::Const(Value::Struct(_, vs)) => Ok(Sym::Const(vs[*fi as usize].clone())),
                    Sym::Expr(e, ty) => {
                        let mut has_int = false;
                        let mut has_seq = false;
                        let pty = plan_ty(
                            self.program,
                            self.consts,
                            ty,
                            self.layout.default_int_hint,
                            self.layout.seq_cap,
                            false,
                            &mut has_int,
                            &mut has_seq,
                        )?;
                        let PackedTy::Struct { fields, bits, .. } = pty else {
                            return Err(Ineligible::new("field access on non-struct packed expr"));
                        };
                        if bits > 32 {
                            return Err(Ineligible::new("field access on >32-bit packed struct"));
                        }
                        let sub = &fields[*fi as usize];
                        let kind = ScalarKind::from_packed(&sub.ty)?;
                        Ok(Sym::Expr(
                            PExpr::ExtractBits {
                                val: Box::new(e),
                                bit_offset: sub.bit_offset,
                                kind,
                            },
                            sub.ty_id,
                        ))
                    }
                    other => Err(Ineligible::new(format!("field access on {other:?}"))),
                }
            }

            ExprKind::Component(base, ci) => {
                let b = self.lower_expr(base, env, depth)?;
                match b {
                    Sym::Slice { which, bit_offset, ty: PackedTy::Tuple { elems, .. }, .. } => {
                        let sub = &elems[*ci as usize];
                        Ok(Sym::Slice {
                            which,
                            bit_offset: bit_offset + sub.bit_offset,
                            ty: sub.ty.clone(),
                            ir_ty: sub.ty_id,
                        })
                    }
                    Sym::Struct { fields } if is_bound(base) => Ok(fields[*ci as usize].clone()),
                    Sym::Struct { fields } => self.pick_part(fields, *ci as usize, expr.ty),
                    Sym::Const(Value::Tuple(vs)) => Ok(Sym::Const(vs[*ci as usize].clone())),
                    Sym::Expr(e, ty) => {
                        let mut has_int = false;
                        let mut has_seq = false;
                        let pty = plan_ty(
                            self.program,
                            self.consts,
                            ty,
                            self.layout.default_int_hint,
                            self.layout.seq_cap,
                            false,
                            &mut has_int,
                            &mut has_seq,
                        )?;
                        let PackedTy::Tuple { elems, bits } = pty else {
                            return Err(Ineligible::new(
                                "tuple component on non-tuple packed expr",
                            ));
                        };
                        if bits > 32 {
                            return Err(Ineligible::new("tuple component on >32-bit packed tuple"));
                        }
                        let sub = &elems[*ci as usize];
                        let kind = ScalarKind::from_packed(&sub.ty)?;
                        Ok(Sym::Expr(
                            PExpr::ExtractBits {
                                val: Box::new(e),
                                bit_offset: sub.bit_offset,
                                kind,
                            },
                            sub.ty_id,
                        ))
                    }
                    other => Err(Ineligible::new(format!("tuple component on {other:?}"))),
                }
            }

            ExprKind::Struct(tid, args) => {
                let mut syms = Vec::with_capacity(args.len());
                let mut all_const = true;
                for a in args {
                    let s = self.lower_expr(a, env, depth)?;
                    if !matches!(s, Sym::Const(_)) {
                        all_const = false;
                    }
                    syms.push(s);
                }
                if all_const {
                    let vals = syms
                        .into_iter()
                        .map(|s| match s {
                            Sym::Const(v) => v,
                            _ => unreachable!(),
                        })
                        .collect();
                    return Ok(Sym::Const(Value::Struct(*tid, vals)));
                }
                Ok(Sym::Struct { fields: syms })
            }

            ExprKind::Tuple(args) => {
                let mut syms = Vec::with_capacity(args.len());
                let mut all_const = true;
                for a in args {
                    let s = self.lower_expr(a, env, depth)?;
                    if !matches!(s, Sym::Const(_)) {
                        all_const = false;
                    }
                    syms.push(s);
                }
                if all_const {
                    let vals = syms
                        .into_iter()
                        .map(|s| match s {
                            Sym::Const(v) => v,
                            _ => unreachable!(),
                        })
                        .collect();
                    return Ok(Sym::Const(Value::Tuple(vals)));
                }
                Ok(Sym::Struct { fields: syms })
            }

            ExprKind::Ctor(tid, ci, args) => {
                let mut syms = Vec::with_capacity(args.len());
                let mut all_const = true;
                for a in args {
                    let s = self.lower_expr(a, env, depth)?;
                    if !matches!(s, Sym::Const(_)) {
                        all_const = false;
                    }
                    syms.push(s);
                }
                if all_const {
                    let vals = syms
                        .into_iter()
                        .map(|s| match s {
                            Sym::Const(v) => v,
                            _ => unreachable!(),
                        })
                        .collect();
                    return Ok(Sym::Const(Value::Ctor(*tid, *ci, vals)));
                }
                // Runtime payload constructor: keep unpacked as `Sym::Ctor` until stored so
                // equality/membership comparisons never raise `PackBits` range faults (P2-AH).
                Ok(Sym::Ctor { ctor_idx: *ci as usize, args: syms, ir_ty: expr.ty })
            }

            ExprKind::MapOf { local, domain, value } => {
                let Type::Map(key_ty, _) = self.program.ty(expr.ty) else {
                    return Err(Ineligible::new("MapOf expr without Map type"));
                };
                let keys = match domain.as_ref() {
                    Domain::Type(ty) => finite_domain(self.program, self.consts, *ty, 64)?,
                    Domain::Set(se) => match self.lower_expr(se, env, depth)? {
                        Sym::Const(Value::Set(vs)) => vs,
                        _ => {
                            return Err(Ineligible::new(
                                "runtime domain in MapOf not supported on GPU",
                            ));
                        }
                    },
                };
                let mut entries = Vec::with_capacity(keys.len());
                let mut all_const = true;
                for k in &keys {
                    let mut env2 = env.to_vec();
                    env2[local.index()] = Some(Rc::new(Sym::Const(k.clone())));
                    let vs = self.lower_expr(value, &env2, depth)?;
                    if !matches!(vs, Sym::Const(_)) {
                        all_const = false;
                    }
                    entries.push(vs);
                }
                if all_const {
                    let pairs = keys
                        .into_iter()
                        .zip(entries)
                        .map(|(k, s)| match s {
                            Sym::Const(v) => (k, v),
                            _ => unreachable!(),
                        })
                        .collect();
                    return Ok(Sym::Const(canonical_map(pairs)));
                }
                Ok(Sym::MapOf { key_ty: *key_ty, keys, entries })
            }

            ExprKind::SetOf { binders, filter, value } => {
                let Type::Set(elem_ty) = self.program.ty(expr.ty) else {
                    return Err(Ineligible::new("SetOf expr without Set type"));
                };
                // Fast & general identity-filter path: `{ m for m in S if static_pred(m) }`
                // collapses directly to `S & mask` (1 bitwise AND per chunk, exact `possible` mask!).
                if binders.len() == 1
                    && let (local, Domain::Set(se)) = &binders[0]
                    && matches!(value.kind, ExprKind::Local(l) if l == *local)
                    && let Ok(src_sym) = self.lower_expr(se, env, depth)
                    && !matches!(src_sym, Sym::Const(_))
                    && let Ok((src_elem, src_dom, src_chunks, src_possible)) =
                        self.sym_as_set_chunks(&src_sym, se.ty, false)
                    && src_elem == *elem_ty
                {
                    let n_chunks = src_chunks.len();
                    let mut keep_mask = vec![0u64; n_chunks];
                    let mut all_static = true;
                    for (i, v) in src_dom.iter().enumerate() {
                        if ((src_possible[i / 64] >> (i % 64)) & 1) == 0 {
                            continue;
                        }
                        if let Some(flt) = filter.as_deref() {
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(Sym::Const(v.clone())));
                            match self.lower_expr(flt, &env2, depth)? {
                                Sym::Const(Value::Bool(true)) => {
                                    keep_mask[i / 64] |= 1u64 << ((i % 64) as u32);
                                }
                                Sym::Const(Value::Bool(false)) => {}
                                _ => {
                                    all_static = false;
                                    break;
                                }
                            }
                        } else {
                            keep_mask[i / 64] |= 1u64 << ((i % 64) as u32);
                        }
                    }
                    let filtered = if all_static {
                        let out_chunks: Vec<PExpr> = src_chunks
                            .into_iter()
                            .zip(&keep_mask)
                            .map(|(c, &m)| pexpr_bitand(c, PExpr::Bits(m)))
                            .collect();
                        let out_possible: Vec<u64> =
                            src_possible.into_iter().zip(keep_mask).map(|(p, m)| p & m).collect();
                        Some((out_chunks, out_possible))
                    } else if let Some(predicate) = filter.as_deref()
                        && self.linear_domain(src_elem, &src_dom)
                        && src_dom.len() > 16
                    {
                        // Identity comprehensions preserve the position of every
                        // bit, so each output word needs only its own input word.
                        let (var, body) = self.set_loop_body(
                            *local,
                            src_elem,
                            src_dom.len(),
                            env,
                            |this, env| {
                                let test = this.lower_expr(predicate, env, depth)?;
                                this.sym_to_expr(&test)
                            },
                        )?;
                        let mut words = Vec::with_capacity(n_chunks);
                        for (i, word) in src_chunks.into_iter().enumerate() {
                            self.charge_unroll(&body)?;
                            let offset = i * 64;
                            words.push(PExpr::QuantBits {
                                fold: SetFold::Filter,
                                var,
                                words: vec![word],
                                domain_lo: domain_offset(&src_dom) + offset as i64,
                                domain_len: (src_dom.len() - offset).min(64) as u32,
                                body: Box::new(body.clone()),
                            });
                        }
                        Some((words, src_possible))
                    } else {
                        None
                    };
                    if let Some((out_chunks, out_possible)) = filtered {
                        if n_chunks == 1 {
                            return Ok(Sym::Expr(single_chunk(out_chunks)?, expr.ty));
                        }
                        return Ok(Sym::WideSet {
                            elem_ty: *elem_ty,
                            domain: src_dom,
                            chunks: out_chunks,
                            possible: out_possible,
                            ir_ty: expr.ty,
                        });
                    }
                }
                let out_dom = finite_domain(self.program, self.consts, *elem_ty, MAX_BITSET_ELEMS)?;
                let n_chunks = out_dom.len().div_ceil(64).max(1);
                let mut acc = vec![PExpr::Bits(0); n_chunks];
                if let [(local, Domain::Set(se))] = binders.as_slice()
                    && !matches!(value.kind, ExprKind::Local(l) if l == *local)
                    && let Ok(src) = self.lower_expr(se, env, depth)
                    && !matches!(src, Sym::Const(_))
                    && let Ok((ty, domain, words, _)) = self.sym_as_set_chunks(&src, se.ty, false)
                    && domain.len() > 16
                    && self.linear_domain(ty, &domain)
                {
                    // Each input member contributes a bit to at most one output
                    // word. Reuse the existing leaf lowering, including its lazy
                    // filter and the out-of-domain check on word zero.
                    let (var, ()) =
                        self.set_loop_body(*local, ty, domain.len(), env, |this, env| {
                            this.lower_set_of(
                                &[],
                                filter.as_deref(),
                                value,
                                &out_dom,
                                *elem_ty,
                                env,
                                depth,
                                &mut Vec::new(),
                                &mut acc,
                            )
                        })?;
                    for mask in &mut acc {
                        for word in &words {
                            self.charge_unroll(word)?;
                        }
                        let body = std::mem::replace(mask, PExpr::Bits(0));
                        *mask = PExpr::QuantBits {
                            fold: SetFold::Union,
                            var,
                            words: words.clone(),
                            domain_lo: domain_offset(&domain),
                            domain_len: domain.len() as u32,
                            body: Box::new(body),
                        };
                    }
                } else {
                    self.lower_set_of(
                        binders,
                        filter.as_deref(),
                        value,
                        &out_dom,
                        *elem_ty,
                        env,
                        depth,
                        &mut Vec::new(),
                        &mut acc,
                    )?;
                }
                if acc.iter().all(|c| matches!(c, PExpr::Bits(_))) {
                    let mut vals = Vec::new();
                    for (ci, c) in acc.iter().enumerate() {
                        if let PExpr::Bits(mut mask) = *c {
                            while mask != 0 {
                                let b = mask.trailing_zeros() as usize;
                                mask &= mask - 1;
                                if let Some(v) = out_dom.get(ci * 64 + b) {
                                    vals.push(v.clone());
                                }
                            }
                        }
                    }
                    return Ok(Sym::Const(canonical_set(vals)));
                }
                if n_chunks == 1 {
                    Ok(Sym::Expr(single_chunk(acc)?, expr.ty))
                } else {
                    let possible = chunks_possible_masks(&acc, out_dom.len());
                    Ok(Sym::WideSet {
                        elem_ty: *elem_ty,
                        domain: out_dom,
                        chunks: acc,
                        possible,
                        ir_ty: expr.ty,
                    })
                }
            }

            ExprKind::Set(elems) => {
                let Type::Set(elem_ty) = self.program.ty(expr.ty) else {
                    return Err(Ineligible::new("Set expr without Set type"));
                };
                let mut all_const = true;
                let mut syms = Vec::with_capacity(elems.len());
                for e in elems {
                    let s = self.lower_expr(e, env, depth)?;
                    if !matches!(s, Sym::Const(_)) {
                        all_const = false;
                    }
                    syms.push(s);
                }
                if all_const {
                    let vals: Vec<Value> = syms
                        .into_iter()
                        .map(|s| match s {
                            Sym::Const(v) => v,
                            _ => unreachable!(),
                        })
                        .collect();
                    return Ok(Sym::Const(canonical_set(vals)));
                }
                if matches!(self.program.ty(*elem_ty), Type::Set(_)) {
                    return Ok(Sym::SetElems { elem_ty: *elem_ty, elems: syms, ir_ty: expr.ty });
                }
                let Ok(dom) = finite_domain(self.program, self.consts, *elem_ty, MAX_BITSET_ELEMS)
                else {
                    // Element type has no finite GPU domain (e.g. `{i}` of `Set<Int>` in
                    // `(0..N) - {i}`, or `{self.a, self.b}` in `.flatten()`): keep as `SetElems`.
                    return Ok(Sym::SetElems { elem_ty: *elem_ty, elems: syms, ir_ty: expr.ty });
                };
                let n_chunks = dom.len().div_ceil(64).max(1);
                let mut chunks = vec![PExpr::Bits(0); n_chunks];
                for s in syms {
                    let idx = self.key_index_expr(&dom, *elem_ty, &s)?;
                    self.or_singleton_into_chunks(&mut chunks, dom.len(), idx, None);
                }
                if n_chunks == 1 {
                    Ok(Sym::Expr(single_chunk(chunks)?, expr.ty))
                } else {
                    let possible = chunks_possible_masks(&chunks, dom.len());
                    Ok(Sym::WideSet {
                        elem_ty: *elem_ty,
                        domain: dom,
                        chunks,
                        possible,
                        ir_ty: expr.ty,
                    })
                }
            }

            ExprKind::Seq(items) => {
                let Type::Seq(elem_ty) = self.program.ty(expr.ty) else {
                    return Err(Ineligible::new("Seq literal without Seq type"));
                };
                let mut syms = Vec::with_capacity(items.len());
                let mut all_const = true;
                for it in items {
                    let s = self.lower_expr(it, env, depth)?;
                    if !matches!(s, Sym::Const(_)) {
                        all_const = false;
                    }
                    syms.push(s);
                }
                if all_const {
                    let vals = syms
                        .into_iter()
                        .map(|s| match s {
                            Sym::Const(v) => v,
                            _ => unreachable!(),
                        })
                        .collect();
                    return Ok(Sym::Const(Value::Seq(vals)));
                }
                Ok(Sym::Seq { elem_ty: *elem_ty, len: PExpr::Int(syms.len() as i64), elems: syms })
            }

            ExprKind::Map(pairs) => {
                let Type::Map(key_ty, _) = self.program.ty(expr.ty) else {
                    return Err(Ineligible::new("Map literal without Map type"));
                };
                let mut keys = Vec::with_capacity(pairs.len());
                let mut entries = Vec::with_capacity(pairs.len());
                let mut replaced = Vec::new();
                let mut all_const = true;
                for (ke, ve) in pairs {
                    let ks = self.lower_expr(ke, env, depth)?;
                    let Sym::Const(kv) = ks else {
                        return Err(Ineligible::new(
                            "runtime key in map literal not supported on GPU",
                        ));
                    };
                    let vs = self.lower_expr(ve, env, depth)?;
                    if !matches!(vs, Sym::Const(_)) {
                        all_const = false;
                    }
                    if let Some(pos) = keys.iter().position(|k| k == &kv) {
                        replaced.push(std::mem::replace(&mut entries[pos], vs));
                    } else {
                        keys.push(kv);
                        entries.push(vs);
                    }
                }
                if all_const {
                    let map_vals: Vec<(Value, Value)> = keys
                        .into_iter()
                        .zip(entries)
                        .map(|(k, s)| match s {
                            Sym::Const(v) => (k, v),
                            _ => unreachable!(),
                        })
                        .collect();
                    return Ok(Sym::Const(canonical_map(map_vals)));
                }
                // Soundness (P2-AU): a later value for the same key replaces an earlier one,
                // which the engine still evaluates.
                let map = Sym::MapOf { key_ty: *key_ty, keys, entries };
                let replaced: Vec<&Sym> = replaced.iter().collect();
                self.keep_errors(&replaced, map, expr.ty)
            }

            ExprKind::Index(map_e, key_e) => {
                let m = self.lower_expr(map_e, env, depth)?;
                let k = self.lower_expr(key_e, env, depth)?;
                // Soundness (P2-AU): reading one entry or slot of a literal map or sequence
                // still runs the errors of the others.
                let whole = (sym_is_composite(&m) && !is_bound(map_e)).then(|| m.clone());
                let res = self.index_sym(m, k, map_e.ty)?;
                match whole {
                    Some(m) => self.keep_errors(&[&m], res, expr.ty),
                    None => Ok(res),
                }
            }

            ExprKind::Update { base, updates } => {
                let mut cur = self.lower_expr(base, env, depth)?;
                // Soundness (P2-AU): an update may overwrite a part of the base that can fail.
                let whole = (sym_is_composite(&cur) && !is_bound(base)).then(|| cur.clone());
                for (path, val_e) in updates {
                    let val = self.lower_expr(val_e, env, depth)?;
                    cur = self.apply_update(cur, path, val, env, depth)?;
                }
                match whole {
                    Some(b) => self.keep_errors(&[&b], cur, expr.ty),
                    None => Ok(cur),
                }
            }

            ExprKind::Unary(op, inner) => {
                let s = self.lower_expr(inner, env, depth)?;
                match (op, &s) {
                    (UnOp::Not, Sym::Const(Value::Bool(b))) => {
                        return Ok(Sym::Const(Value::Bool(!b)));
                    }
                    (UnOp::Neg, Sym::Const(Value::Int(n))) => {
                        return Ok(Sym::Const(Value::Int(
                            n.checked_neg().ok_or_else(|| Ineligible::new("const neg overflow"))?,
                        )));
                    }
                    _ => {}
                }
                let pe = self.sym_to_expr(&s)?;
                Ok(Sym::Expr(
                    match op {
                        UnOp::Not => PExpr::Not(Box::new(pe)),
                        UnOp::Neg => PExpr::Neg(Box::new(pe)),
                    },
                    expr.ty,
                ))
            }

            ExprKind::Binary(op, lhs_e, rhs_e) => {
                // Fast & general membership in integer ranges: `x in lo..=hi` / `x in lo..hi`
                // (mirrors `spock_engine::compile::membership` — works for arbitrary runtime bounds!).
                if matches!(op, BinOp::In)
                    && let ExprKind::Builtin(b @ (Builtin::RangeSet | Builtin::RangeSetExcl), args) =
                        &rhs_e.kind
                {
                    let l = self.lower_expr(lhs_e, env, depth)?;
                    let lo = self.lower_expr(&args[0], env, depth)?;
                    let hi = self.lower_expr(&args[1], env, depth)?;
                    let le = self.sym_to_expr(&l)?;
                    // Soundness (P2-AU): `&&` skips `hi` once `lo <= x` fails, but the engine
                    // evaluates both bounds, so bind those that can fail.
                    let mut bounds = Vec::new();
                    let mut bind_bound = |this: &mut Self, e: PExpr| {
                        if !can_fail(&e) {
                            return e;
                        }
                        let v = this.alloc_var();
                        bounds.push((v, e));
                        PExpr::Var(v)
                    };
                    let lo_e = self.sym_to_expr(&lo)?;
                    let lo_e = bind_bound(self, lo_e);
                    let hi_e = self.sym_to_expr(&hi)?;
                    let hi_e = bind_bound(self, hi_e);
                    let xvar = self.alloc_var();
                    let hi_op =
                        if matches!(b, Builtin::RangeSetExcl) { PBinOp::Lt } else { PBinOp::Le };
                    let cond = PExpr::Bin {
                        op: PBinOp::And,
                        lhs: Box::new(PExpr::Bin {
                            op: PBinOp::Le,
                            lhs: Box::new(lo_e),
                            rhs: Box::new(PExpr::Var(xvar)),
                        }),
                        rhs: Box::new(PExpr::Bin {
                            op: hi_op,
                            lhs: Box::new(PExpr::Var(xvar)),
                            rhs: Box::new(hi_e),
                        }),
                    };
                    let mut body = cond;
                    for (v, e) in bounds.into_iter().rev() {
                        body = PExpr::Let { var: v, val: Box::new(e), body: Box::new(body) };
                    }
                    return Ok(Sym::Expr(
                        PExpr::Let { var: xvar, val: Box::new(le), body: Box::new(body) },
                        expr.ty,
                    ));
                }
                // Fast & general membership in set literals: `x in {e0, e1, ...}` -> `x == e0 || x == e1 || ...`!
                if matches!(op, BinOp::In)
                    && let ExprKind::Set(items) = &rhs_e.kind
                {
                    let l = self.lower_expr(lhs_e, env, depth)?;
                    if items.is_empty() {
                        return Ok(Sym::Const(Value::Bool(false)));
                    }
                    // Soundness (P2-AU): `||` stops at the first match, but the engine evaluates
                    // every element: bind scalars that can fail, and keep composite parts.
                    let mut bound = Vec::new();
                    let mut kept = Vec::new();
                    if sym_is_composite(&l) && !is_bound(lhs_e) {
                        kept.push(l.clone());
                    }
                    let mut acc: Option<PExpr> = None;
                    for it in items {
                        let r_it = match self.lower_expr(it, env, depth)? {
                            Sym::Expr(pe, ty) if can_fail(&pe) => {
                                let v = self.alloc_var();
                                bound.push((v, pe));
                                Sym::Expr(PExpr::Var(v), ty)
                            }
                            other => {
                                if sym_is_composite(&other) && !is_bound(it) {
                                    kept.push(other.clone());
                                }
                                other
                            }
                        };
                        let eq = self.lower_eq(&l, &r_it, lhs_e.ty)?;
                        acc = Some(match acc {
                            None => eq,
                            Some(prev) => PExpr::Bin {
                                op: PBinOp::Or,
                                lhs: Box::new(prev),
                                rhs: Box::new(eq),
                            },
                        });
                    }
                    // `items` isn't empty, so neither is the disjunction.
                    let Some(acc) = acc else {
                        return Err(Ineligible::new("nonempty membership has no comparison"));
                    };
                    let kept: Vec<&Sym> = kept.iter().collect();
                    let mut out = self.keep_errors(&kept, Sym::Expr(acc, expr.ty), expr.ty)?;
                    for (v, pe) in bound.into_iter().rev() {
                        out = self.bind_let(v, &pe, out, expr.ty)?;
                    }
                    return Ok(out);
                }
                let l = self.lower_expr(lhs_e, env, depth)?;
                let r = self.lower_expr(rhs_e, env, depth)?;
                let res = self.lower_binary_syms(*op, &l, &r, lhs_e.ty, rhs_e.ty, expr.ty)?;
                // Soundness (P2-AU): composite operands are combined part by part, and a part the
                // result skips (a later field once one differs, the payload once the tags differ)
                // still has to run. `&&`, `||` and `=>` are lazy in the engine too.
                if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                    return Ok(res);
                }
                let mut dropped = Vec::new();
                if sym_is_composite(&l) && !is_bound(lhs_e) {
                    dropped.push(&l);
                }
                if sym_is_composite(&r) && !is_bound(rhs_e) {
                    dropped.push(&r);
                }
                self.keep_errors(&dropped, res, expr.ty)
            }

            ExprKind::If { cond, then, otherwise } => {
                let c = self.lower_expr(cond, env, depth)?;
                if let Sym::Const(Value::Bool(b)) = c {
                    return if b {
                        self.lower_expr(then, env, depth)
                    } else {
                        self.lower_expr(otherwise, env, depth)
                    };
                }
                let ce = self.sym_to_expr(&c)?;
                let te = self.lower_expr(then, env, depth)?;
                let oe = self.lower_expr(otherwise, env, depth)?;
                self.lower_if_sym(&ce, &te, &oe, expr.ty)
            }

            ExprKind::Let { local, value, body } => {
                let v = self.lower_expr(value, env, depth)?;
                // Preserve constants and state slices directly so e.g. `let t = self.token` stays zero-cost!
                match v {
                    Sym::Const(_)
                    | Sym::Slice { .. }
                    | Sym::State(_)
                    | Sym::Struct { .. }
                    | Sym::Ctor { .. }
                    | Sym::MapOf { .. }
                    | Sym::MapUpd { .. }
                    | Sym::SetElems { .. } => {
                        // Soundness (P2-AU): the engine evaluates the value even if the body
                        // never reads it.
                        let whole = (sym_is_composite(&v) && !is_bound(value)).then(|| v.clone());
                        let mut env2 = env.to_vec();
                        env2[local.index()] = Some(Rc::new(v));
                        let b = self.lower_expr(body, &env2, depth)?;
                        match whole {
                            Some(v) => self.keep_errors(&[&v], b, expr.ty),
                            None => Ok(b),
                        }
                    }
                    Sym::Seq { elem_ty, len, elems } => {
                        if !pexpr_is_total(&len) {
                            let lvar = self.alloc_var();
                            let whole = Sym::Seq { elem_ty, len: PExpr::Var(lvar), elems };
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(whole.clone()));
                            let b = self.lower_expr(body, &env2, depth)?;
                            let b = self.keep_errors(&[&whole], b, expr.ty)?;
                            self.bind_let(lvar, &len, b, expr.ty)
                        } else {
                            let whole = Sym::Seq { elem_ty, len, elems };
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(whole.clone()));
                            let b = self.lower_expr(body, &env2, depth)?;
                            if is_bound(value) {
                                Ok(b)
                            } else {
                                self.keep_errors(&[&whole], b, expr.ty)
                            }
                        }
                    }
                    Sym::WideSet { elem_ty, domain, chunks, possible, ir_ty } => {
                        let mut bound = Vec::new();
                        let mut new_chunks = Vec::with_capacity(chunks.len());
                        for c in chunks {
                            if matches!(c, PExpr::Bits(_)) {
                                new_chunks.push(c);
                            } else {
                                let v = self.alloc_var();
                                bound.push((v, c));
                                new_chunks.push(PExpr::Var(v));
                            }
                        }
                        let mut env2 = env.to_vec();
                        env2[local.index()] = Some(Rc::new(Sym::WideSet {
                            elem_ty,
                            domain,
                            chunks: new_chunks,
                            possible,
                            ir_ty,
                        }));
                        let mut b = self.lower_expr(body, &env2, depth)?;
                        for (v, ce) in bound.into_iter().rev() {
                            b = self.bind_let(v, &ce, b, expr.ty)?;
                        }
                        Ok(b)
                    }
                    Sym::Expr(pe, ty) => {
                        let var = self.alloc_var();
                        let mut env2 = env.to_vec();
                        env2[local.index()] = Some(Rc::new(Sym::Expr(PExpr::Var(var), ty)));
                        let b = self.lower_expr(body, &env2, depth)?;
                        self.bind_let(var, &pe, b, expr.ty)
                    }
                }
            }

            ExprKind::Call(fid, args) => {
                let f = &self.program.fns[fid.index()];
                if f.recursive && depth >= MAX_REC_DEPTH {
                    return Err(Ineligible::new(format!(
                        "recursive function {} exceeded GPU unroll depth {MAX_REC_DEPTH}",
                        f.name
                    )));
                }
                let (callee_env, bound, kept) = self.bind_args(args, f.locals.len(), env, depth)?;
                // Always lower arguments first. A hit must never discard an
                // evaluation error or reuse a binding to a caller's registers.
                let key = if f.recursive
                    && args.len() <= MAX_FOLDED_ARGS
                    && bound.is_empty()
                    && kept.is_empty()
                {
                    callee_env[..args.len()]
                        .iter()
                        .map(|binding| scalar(binding.as_deref()?))
                        .collect::<Option<Vec<_>>>()
                        .map(|args| (*fid, args))
                } else {
                    None
                };
                if let Some(value) = key.as_ref().and_then(|key| self.folded_calls.get(key)) {
                    return Ok(Sym::Const(value.clone()));
                }
                let pushed_rec = if f.recursive {
                    let sig: Vec<RecArgSig> = callee_env
                        .iter()
                        .take(args.len())
                        .map(|b| b.as_deref().map_or(RecArgSig::Other, rec_arg_sig))
                        .collect();
                    if sig.iter().all(|s| !matches!(s, RecArgSig::Other))
                        && self.rec_stack.iter().any(|(id, prev)| id == fid && prev == &sig)
                    {
                        return Err(Ineligible::new(format!(
                            "recursive function {} has a runtime-conditioned cycle that cannot statically unroll on GPU",
                            f.name
                        )));
                    }
                    self.rec_stack.push((*fid, sig));
                    true
                } else {
                    false
                };
                let out = self.lower_expr(&f.body, &callee_env, depth + usize::from(f.recursive));
                if pushed_rec {
                    self.rec_stack.pop();
                }
                let res = self.finish_args(out?, bound, &kept, expr.ty)?;
                if f.recursive {
                    self.charge_sym_unroll(&res)?;
                    if let Some(key) = key
                        && self.folded_calls.len() < MAX_FOLDED_CALLS
                        && let Sym::Const(value) = &res
                        && scalar(&res).is_some()
                    {
                        self.folded_calls.insert(key, value.clone());
                    }
                }
                Ok(res)
            }

            ExprKind::Quant { exists, binders, body } => {
                self.lower_quant(*exists, binders, body, env, depth, expr.ty)
            }

            ExprKind::Builtin(b, args) => self.lower_builtin(*b, args, env, depth, expr.ty),

            ExprKind::Match { scrutinee, arms } => {
                let s = self.lower_expr(scrutinee, env, depth)?;
                if let Sym::Const(val) = s {
                    for (pat, body) in arms {
                        let mut env2 = env.to_vec();
                        if match_const_pat(pat, &val, &mut env2) {
                            return self.lower_expr(body, &env2, depth);
                        }
                    }
                    return Err(Ineligible::new("non-exhaustive match"));
                }
                // Runtime match over Bool/Int/Enum/payload Variant patterns -> pointwise If chain
                // (works for both scalar AND composite struct/map arm results!).
                let se = self.sym_to_expr_typed(&s, scrutinee.ty)?;
                let var = self.alloc_var();
                let mut chain: Option<Sym> = None;
                for (pat, body) in arms.iter().rev() {
                    let (cond_opt, env2) =
                        self.match_runtime_pat(pat, PExpr::Var(var), scrutinee.ty, env)?;
                    let b_sym = self.lower_expr(body, &env2, depth)?;
                    chain = Some(match (cond_opt, chain) {
                        (None, _) | (_, None) => b_sym,
                        (Some(c), Some(else_s)) => {
                            self.lower_if_sym(&c, &b_sym, &else_s, expr.ty)?
                        }
                    });
                }
                let chain = chain.ok_or_else(|| Ineligible::new("match with no arms"))?;
                self.bind_let(var, &se, chain, expr.ty)
            }

            ExprKind::Choose { local, domain, body } => {
                // Supports both <= 64-bit sets and WideSet (<= 512 bits) with dead-bit pruning!
                type ChooseSource = (Vec<Value>, Option<Vec<(u32, PExpr)>>, Option<Vec<u64>>);
                let (vals, chunk_vars, possible): ChooseSource = match domain.as_ref() {
                    Domain::Type(ty) => (
                        finite_domain(self.program, self.consts, *ty, MAX_BITSET_ELEMS)?,
                        None,
                        None,
                    ),
                    Domain::Set(se) => match self.lower_expr(se, env, depth)? {
                        Sym::Const(Value::Set(vs)) => {
                            debug_assert!(
                                is_canonical_set(&vs),
                                "Choose constant set must be canonically sorted"
                            );
                            (vs, None, None)
                        }
                        set @ Sym::SetElems { .. } => {
                            let choice = self.int_literal_predicate(
                                &set,
                                *local,
                                env,
                                SetFold::Choose,
                                |this, env| {
                                    let pred = this.lower_expr(body, env, depth)?;
                                    this.sym_to_expr(&pred)
                                },
                            )?;
                            return Ok(Sym::Expr(choice, expr.ty));
                        }
                        other => {
                            let (elem_ty, dom, chunks, poss) =
                                self.sym_as_set_chunks(&other, se.ty, false)?;
                            if dom.len() > 16 && self.linear_domain(elem_ty, &dom) {
                                let (var, predicate) = self.set_loop_body(
                                    *local,
                                    elem_ty,
                                    dom.len(),
                                    env,
                                    |this, env| {
                                        let predicate = this.lower_expr(body, env, depth)?;
                                        this.sym_to_expr(&predicate)
                                    },
                                )?;
                                return Ok(Sym::Expr(
                                    PExpr::QuantBits {
                                        fold: SetFold::Choose,
                                        var,
                                        words: chunks,
                                        domain_lo: domain_offset(&dom),
                                        domain_len: dom.len() as u32,
                                        body: Box::new(predicate),
                                    },
                                    expr.ty,
                                ));
                            }
                            let mut cvars = Vec::with_capacity(chunks.len());
                            for c in chunks {
                                if matches!(c, PExpr::Bits(_)) {
                                    cvars.push((u32::MAX, c));
                                } else {
                                    let v = self.alloc_var();
                                    cvars.push((v, c));
                                }
                            }
                            (dom, Some(cvars), Some(poss))
                        }
                    },
                };
                let mut branches: Vec<(Option<PExpr>, Value)> = Vec::new();
                let vals_len = vals.len();
                for (i, v) in vals.into_iter().enumerate() {
                    if let Some(poss) = &possible
                        && ((poss[i / 64] >> (i % 64)) & 1) == 0
                    {
                        continue;
                    }
                    let mem_cond = match &chunk_vars {
                        None => None,
                        Some(cvars) => {
                            let ci = i / 64;
                            let bi = i % 64;
                            let (cvar, cexpr) = &cvars[ci];
                            if *cvar == u32::MAX {
                                match cexpr {
                                    PExpr::Bits(m) if ((*m >> bi) & 1) == 0 => continue,
                                    PExpr::Bits(_) => None,
                                    _ => unreachable!(),
                                }
                            } else {
                                let cbits = (vals_len - ci * 64).min(64) as u32;
                                Some(PExpr::BitIn {
                                    idx: Box::new(PExpr::Int(bi as i64)),
                                    set: Box::new(PExpr::Var(*cvar)),
                                    domain_len: cbits,
                                })
                            }
                        }
                    };
                    let mut env2 = env.to_vec();
                    env2[local.index()] = Some(Rc::new(Sym::Const(v.clone())));
                    let bs = self.lower_expr(body, &env2, depth)?;
                    match bs {
                        Sym::Const(Value::Bool(false)) => continue,
                        Sym::Const(Value::Bool(true)) => {
                            let is_uncond = mem_cond.is_none();
                            let has_fallible_chunk = chunk_vars
                                .as_ref()
                                .is_some_and(|cv| cv.iter().any(|(_, ce)| !pexpr_is_total(ce)));
                            if is_uncond && branches.is_empty() && !has_fallible_chunk {
                                return Ok(Sym::Const(v));
                            }
                            branches.push((mem_cond, v));
                            if is_uncond {
                                break;
                            }
                        }
                        other => {
                            let be = self.sym_to_expr(&other)?;
                            self.charge_unroll(&be)?;
                            let cond = match mem_cond {
                                None => be,
                                Some(m) => PExpr::Bin {
                                    op: PBinOp::And,
                                    lhs: Box::new(m),
                                    rhs: Box::new(be),
                                },
                            };
                            branches.push((Some(cond), v));
                        }
                    }
                }
                let mut chain = PExpr::Bin {
                    op: PBinOp::Div,
                    lhs: Box::new(PExpr::Int(1)),
                    rhs: Box::new(PExpr::Int(0)),
                };
                for (cond_opt, v) in branches.into_iter().rev() {
                    let ve = self.sym_to_expr_typed(&Sym::Const(v), expr.ty)?;
                    chain = match cond_opt {
                        None => ve,
                        Some(c) => PExpr::If {
                            cond: Box::new(c),
                            then: Box::new(ve),
                            otherwise: Box::new(chain),
                        },
                    };
                }
                let mut out = chain;
                if let Some(cvars) = chunk_vars {
                    for (cv, ce) in cvars.into_iter().rev() {
                        if cv != u32::MAX {
                            out = PExpr::Let { var: cv, val: Box::new(ce), body: Box::new(out) };
                        }
                    }
                }
                Ok(Sym::Expr(out, expr.ty))
            }

            ExprKind::Enabled(action_id, args) => {
                let callee = &self.program.actions[action_id.index()];
                let (callee_env, bound, kept) =
                    self.bind_args(args, callee.locals.len(), env, depth)?;
                let mut yields: Vec<(Vec<PExpr>, Sym)> = Vec::new();
                let mut cguards = Vec::new();
                self.collect_step_yields(&callee.body, &callee_env, &mut cguards, &mut yields)?;
                let mut disjs: Option<PExpr> = None;
                for (yg, ysym) in yields {
                    let mut branch: Option<PExpr> = None;
                    for g in yg {
                        branch = Some(match branch {
                            None => g,
                            Some(prev) => PExpr::Bin {
                                op: PBinOp::And,
                                lhs: Box::new(prev),
                                rhs: Box::new(g),
                            },
                        });
                    }
                    // Mirrors `spock_engine` Yield::Flag: evaluate any fallible expressions inside
                    // the yielded successor once the branch's guards hold (errors propagate!).
                    let mut fallible = Vec::new();
                    collect_fallible_sym_exprs(&ysym, &mut fallible);
                    for fe in fallible {
                        let tmp = self.alloc_var();
                        let check = PExpr::Let {
                            var: tmp,
                            val: Box::new(fe),
                            body: Box::new(PExpr::Bool(true)),
                        };
                        branch = Some(match branch {
                            None => check,
                            Some(prev) => PExpr::Bin {
                                op: PBinOp::And,
                                lhs: Box::new(prev),
                                rhs: Box::new(check),
                            },
                        });
                    }
                    let branch_e = branch.unwrap_or(PExpr::Bool(true));
                    disjs = Some(match disjs {
                        None => branch_e,
                        Some(prev) => PExpr::Bin {
                            op: PBinOp::Or,
                            lhs: Box::new(prev),
                            rhs: Box::new(branch_e),
                        },
                    });
                }
                let out = Sym::Expr(disjs.unwrap_or(PExpr::Bool(false)), expr.ty);
                self.finish_args(out, bound, &kept, expr.ty)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_binary_syms(
        &mut self,
        op: BinOp,
        l: &Sym,
        r: &Sym,
        lhs_ty: Ty,
        rhs_ty: Ty,
        ty: Ty,
    ) -> Result<Sym, Ineligible> {
        if let Some(folded) = fold_const_bin(op, l, r)? {
            return Ok(Sym::Const(folded));
        }
        if matches!(op, BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le)
            && let (Ok(le), Ok(re)) = (self.sym_to_expr(l), self.sym_to_expr(r))
            && let (Some((l_lo, l_hi)), Some((r_lo, r_hi))) = (int_bounds(&le), int_bounds(&re))
        {
            let decided = match op {
                BinOp::Gt if l_lo > r_hi => Some(true),
                BinOp::Gt if l_hi <= r_lo => Some(false),
                BinOp::Ge if l_lo >= r_hi => Some(true),
                BinOp::Ge if l_hi < r_lo => Some(false),
                BinOp::Lt if l_hi < r_lo => Some(true),
                BinOp::Lt if l_lo >= r_hi => Some(false),
                BinOp::Le if l_hi <= r_lo => Some(true),
                BinOp::Le if l_lo > r_hi => Some(false),
                _ => None,
            };
            if let Some(b) = decided {
                return Ok(Sym::Const(Value::Bool(b)));
            }
        }
        if matches!(op, BinOp::In) {
            return self.lower_in(l, r, lhs_ty, rhs_ty);
        }
        if matches!(op, BinOp::Subset)
            && (matches!(l, Sym::SetElems { .. }) || matches!(r, Sym::SetElems { .. }))
        {
            return Ok(Sym::Expr(self.int_literal_relation(l, r, false)?, ty));
        }
        if matches!(op, BinOp::Union | BinOp::Intersect | BinOp::Diff | BinOp::Subset) {
            // Handle `(finite const set) - {e0, e1, ...}` (e.g. `(0..N) - {i}` where
            // the element type is `Int` and has no finite type domain!) by building a
            // `WideSet` over the concrete `base` elements.
            if matches!(op, BinOp::Diff)
                && let Sym::Const(Value::Set(base_vals)) = l
                && let Sym::SetElems { elem_ty, elems, .. } = r
                && base_vals.len() <= MAX_BITSET_ELEMS
            {
                let n_chunks = base_vals.len().div_ceil(64).max(1);
                let mut chunks = vec![PExpr::Bits(0); n_chunks];
                let mut possible = vec![0u64; n_chunks];
                for (bi, bv) in base_vals.iter().enumerate() {
                    let mut keep: Option<PExpr> = None;
                    let bv_sym = Sym::Const(bv.clone());
                    for re in elems {
                        let neq = PExpr::Not(Box::new(self.lower_eq(&bv_sym, re, *elem_ty)?));
                        keep = Some(match keep {
                            None => neq,
                            Some(prev) => PExpr::Bin {
                                op: PBinOp::And,
                                lhs: Box::new(prev),
                                rhs: Box::new(neq),
                            },
                        });
                    }
                    let ci = bi / 64;
                    let bit = 1u64 << ((bi % 64) as u32);
                    possible[ci] |= bit;
                    let term = match keep {
                        None => PExpr::Bits(bit),
                        Some(cond) => PExpr::If {
                            cond: Box::new(cond),
                            then: Box::new(PExpr::Bits(bit)),
                            otherwise: Box::new(PExpr::Bits(0)),
                        },
                    };
                    chunks[ci] = pexpr_bitor(chunks[ci].clone(), term);
                }
                return Ok(Sym::WideSet {
                    elem_ty: *elem_ty,
                    domain: base_vals.clone(),
                    chunks,
                    possible,
                    ir_ty: ty,
                });
            }
            // Handle `(finite const set) - r` when `lhs_ty` is `Set<Int>` (no finite type
            // domain) and `r` has a finite bitset domain (e.g. `(1..=N) - self.unchecked[i]`).
            if matches!(op, BinOp::Diff)
                && let Sym::Const(Value::Set(base_vals)) = l
                && base_vals.len() <= MAX_BITSET_ELEMS
                && let Ok((r_elem_ty, rdom, rchunks, rposs)) =
                    self.sym_as_set_chunks(r, rhs_ty, true)
            {
                let elem_ty = match self.program.ty(ty) {
                    Type::Set(e) => *e,
                    _ => r_elem_ty,
                };
                if base_vals == &rdom {
                    let mut chunks = Vec::with_capacity(rchunks.len());
                    let mut possible = Vec::with_capacity(rchunks.len());
                    for (ci, rc) in rchunks.into_iter().enumerate() {
                        let rem = base_vals.len().saturating_sub(ci * 64);
                        let full = if rem >= 64 {
                            u64::MAX
                        } else if rem == 0 {
                            0
                        } else {
                            (1u64 << (rem as u32)) - 1
                        };
                        possible.push(full);
                        chunks.push(PExpr::Bin {
                            op: PBinOp::BitDiff,
                            lhs: Box::new(PExpr::Bits(full)),
                            rhs: Box::new(rc),
                        });
                    }
                    return Ok(Sym::WideSet {
                        elem_ty,
                        domain: base_vals.clone(),
                        chunks,
                        possible,
                        ir_ty: ty,
                    });
                }
                let n_chunks = base_vals.len().div_ceil(64).max(1);
                let mut chunks = vec![PExpr::Bits(0); n_chunks];
                let mut possible = vec![0u64; n_chunks];
                // Soundness: for single-chunk output (`n_chunks == 1`), bind every fallible or
                // non-trivial rhs chunk once via `Let` around `chunks[0]` so errors in `r` are
                // preserved and never duplicated; for multi-chunk output, track referenced rhs
                // chunks and force any unreferenced fallible rhs chunk via `(rc & 0) | chunks[0]`.
                let mut bound_r: Vec<(u32, PExpr)> = Vec::new();
                let mut r_refs: Vec<PExpr> = Vec::with_capacity(rchunks.len());
                let mut used_r = vec![false; rchunks.len()];
                if n_chunks == 1 {
                    for rc in rchunks {
                        if is_cheap_pexpr(&rc) && pexpr_is_total(&rc) {
                            r_refs.push(rc);
                        } else {
                            let v = self.alloc_var();
                            bound_r.push((v, rc));
                            r_refs.push(PExpr::Var(v));
                        }
                    }
                } else {
                    r_refs = rchunks;
                }
                for (bi, bv) in base_vals.iter().enumerate() {
                    let ci = bi / 64;
                    let bit = 1u64 << ((bi % 64) as u32);
                    possible[ci] |= bit;
                    let term = if let Some(rj) = rdom.iter().position(|v| v == bv) {
                        let rci = rj / 64;
                        let rbit = 1u64 << ((rj % 64) as u32);
                        if (rposs[rci] & rbit) == 0 {
                            PExpr::Bits(bit)
                        } else {
                            used_r[rci] = true;
                            let present = PExpr::Bin {
                                op: PBinOp::Ne,
                                lhs: Box::new(PExpr::Bin {
                                    op: PBinOp::BitAnd,
                                    lhs: Box::new(r_refs[rci].clone()),
                                    rhs: Box::new(PExpr::Bits(rbit)),
                                }),
                                rhs: Box::new(PExpr::Bits(0)),
                            };
                            PExpr::If {
                                cond: Box::new(present),
                                then: Box::new(PExpr::Bits(0)),
                                otherwise: Box::new(PExpr::Bits(bit)),
                            }
                        }
                    } else {
                        PExpr::Bits(bit)
                    };
                    chunks[ci] = pexpr_bitor(chunks[ci].clone(), term);
                }
                if n_chunks == 1 {
                    for (v, rc) in bound_r.into_iter().rev() {
                        chunks[0] = PExpr::Let {
                            var: v,
                            val: Box::new(rc),
                            body: Box::new(chunks[0].clone()),
                        };
                    }
                } else {
                    for (rci, rc) in r_refs.iter().enumerate().rev() {
                        if !used_r[rci] && !pexpr_is_total(rc) {
                            let force = PExpr::Bin {
                                op: PBinOp::BitAnd,
                                lhs: Box::new(rc.clone()),
                                rhs: Box::new(PExpr::Bits(0)),
                            };
                            chunks[0] = PExpr::Bin {
                                op: PBinOp::BitOr,
                                lhs: Box::new(force),
                                rhs: Box::new(chunks[0].clone()),
                            };
                        }
                    }
                }
                return Ok(Sym::WideSet {
                    elem_ty,
                    domain: base_vals.clone(),
                    chunks,
                    possible,
                    ir_ty: ty,
                });
            }
            if matches!(op, BinOp::Diff)
                && let Sym::WideSet { elem_ty, domain, chunks, possible, ir_ty } = l
                && let Sym::Const(Value::Set(rvals)) = r
            {
                let mut clear_masks = vec![0u64; chunks.len()];
                for (bi, bv) in domain.iter().enumerate() {
                    if rvals.iter().any(|rv| rv == bv) {
                        clear_masks[bi / 64] |= 1u64 << ((bi % 64) as u32);
                    }
                }
                let new_chunks: Vec<PExpr> = chunks
                    .iter()
                    .zip(&clear_masks)
                    .map(|(c, &cm)| {
                        if cm == 0 { c.clone() } else { pexpr_bitand(c.clone(), PExpr::Bits(!cm)) }
                    })
                    .collect();
                let new_possible: Vec<u64> =
                    possible.iter().zip(&clear_masks).map(|(&p, &cm)| p & !cm).collect();
                return Ok(Sym::WideSet {
                    elem_ty: *elem_ty,
                    domain: domain.clone(),
                    chunks: new_chunks,
                    possible: new_possible,
                    ir_ty: *ir_ty,
                });
            }
            if matches!(op, BinOp::Diff)
                && let Sym::WideSet { elem_ty, domain, chunks, possible, ir_ty } = l
                && let Sym::SetElems { elems, .. } = r
            {
                let mut new_chunks = chunks.clone();
                for (bi, bv) in domain.iter().enumerate() {
                    let ci = bi / 64;
                    let bit = 1u64 << ((bi % 64) as u32);
                    if (possible[ci] & bit) == 0 {
                        continue;
                    }
                    let bv_sym = Sym::Const(bv.clone());
                    for re in elems {
                        let eq = self.lower_eq(&bv_sym, re, *elem_ty)?;
                        let clr = PExpr::If {
                            cond: Box::new(eq),
                            then: Box::new(PExpr::Bits(bit)),
                            otherwise: Box::new(PExpr::Bits(0)),
                        };
                        new_chunks[ci] = PExpr::Bin {
                            op: PBinOp::BitDiff,
                            lhs: Box::new(new_chunks[ci].clone()),
                            rhs: Box::new(clr),
                        };
                    }
                }
                return Ok(Sym::WideSet {
                    elem_ty: *elem_ty,
                    domain: domain.clone(),
                    chunks: new_chunks,
                    possible: possible.clone(),
                    ir_ty: *ir_ty,
                });
            }
            if let (Ok(le), Ok(re)) =
                (self.sym_to_expr_typed(l, lhs_ty), self.sym_to_expr_typed(r, rhs_ty))
            {
                let pop = match op {
                    BinOp::Union => PBinOp::BitOr,
                    BinOp::Intersect => PBinOp::BitAnd,
                    BinOp::Diff => PBinOp::BitDiff,
                    BinOp::Subset => PBinOp::BitSubset,
                    _ => unreachable!(),
                };
                return Ok(Sym::Expr(
                    PExpr::Bin { op: pop, lhs: Box::new(le), rhs: Box::new(re) },
                    ty,
                ));
            }
            let (elem_ty, dom, lchunks, lposs) = self.sym_as_set_chunks(l, lhs_ty, true)?;
            let (_, rdom, rchunks, rposs) = self.sym_as_set_chunks(r, rhs_ty, true)?;
            if dom != rdom {
                return Err(Ineligible::new("set operation between incompatible domains"));
            }
            if matches!(op, BinOp::Subset) {
                // Soundness (P0-U): bind fallible chunks before short-circuiting `And`.
                let mut bound_lets = Vec::new();
                let mut lbound = Vec::with_capacity(lchunks.len());
                for lc in lchunks {
                    if !pexpr_is_total(&lc) {
                        let v = self.alloc_var();
                        bound_lets.push((v, lc));
                        lbound.push(PExpr::Var(v));
                    } else {
                        lbound.push(lc);
                    }
                }
                let mut rbound = Vec::with_capacity(rchunks.len());
                for rc in rchunks {
                    if !pexpr_is_total(&rc) {
                        let v = self.alloc_var();
                        bound_lets.push((v, rc));
                        rbound.push(PExpr::Var(v));
                    } else {
                        rbound.push(rc);
                    }
                }
                let mut acc: Option<PExpr> = None;
                for (lc, rc) in lbound.into_iter().zip(rbound) {
                    let sub =
                        PExpr::Bin { op: PBinOp::BitSubset, lhs: Box::new(lc), rhs: Box::new(rc) };
                    acc = Some(match acc {
                        None => sub,
                        Some(prev) => {
                            PExpr::Bin { op: PBinOp::And, lhs: Box::new(prev), rhs: Box::new(sub) }
                        }
                    });
                }
                let mut body = acc.unwrap_or(PExpr::Bool(true));
                for (v, val) in bound_lets.into_iter().rev() {
                    body = PExpr::Let { var: v, val: Box::new(val), body: Box::new(body) };
                }
                return Ok(Sym::Expr(body, ty));
            }
            let possible: Vec<u64> = lposs
                .into_iter()
                .zip(rposs)
                .map(|(lp, rp)| match op {
                    BinOp::Union => lp | rp,
                    BinOp::Intersect => lp & rp,
                    BinOp::Diff => lp,
                    _ => unreachable!(),
                })
                .collect();
            let chunks: Vec<PExpr> = lchunks
                .into_iter()
                .zip(rchunks)
                .map(|(lc, rc)| match op {
                    BinOp::Union => pexpr_bitor(lc, rc),
                    BinOp::Intersect => pexpr_bitand(lc, rc),
                    BinOp::Diff => {
                        PExpr::Bin { op: PBinOp::BitDiff, lhs: Box::new(lc), rhs: Box::new(rc) }
                    }
                    _ => unreachable!(),
                })
                .collect();
            return Ok(Sym::WideSet { elem_ty, domain: dom, chunks, possible, ir_ty: ty });
        }
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            let eq = self.lower_eq(l, r, lhs_ty)?;
            let res = if matches!(op, BinOp::Ne) { PExpr::Not(Box::new(eq)) } else { eq };
            return Ok(Sym::Expr(res, ty));
        }
        if matches!(op, BinOp::Concat) {
            let (elem_ty, a_len, a_elems) = self.sym_as_seq(l, lhs_ty)?;
            let (_, b_len, b_elems) = self.sym_as_seq(r, rhs_ty)?;
            return self.concat_seq_syms(elem_ty, &a_len, &a_elems, &b_len, &b_elems);
        }
        let le = self.sym_to_expr_typed(l, lhs_ty)?;
        let re = self.sym_to_expr_typed(r, rhs_ty)?;
        let pop = match op {
            BinOp::And => PBinOp::And,
            BinOp::Or => PBinOp::Or,
            BinOp::Implies => PBinOp::Implies,
            BinOp::Eq => PBinOp::Eq,
            BinOp::Ne => PBinOp::Ne,
            BinOp::Lt => PBinOp::Lt,
            BinOp::Le => PBinOp::Le,
            BinOp::Gt => PBinOp::Gt,
            BinOp::Ge => PBinOp::Ge,
            BinOp::Add => PBinOp::Add,
            BinOp::Sub => PBinOp::Sub,
            BinOp::Mul => PBinOp::Mul,
            BinOp::Div => PBinOp::Div,
            BinOp::Rem => PBinOp::Rem,
            BinOp::Concat => {
                return Err(Ineligible::new("Seq concat not supported on GPU"));
            }
            BinOp::Union | BinOp::Intersect | BinOp::Diff | BinOp::In | BinOp::Subset => {
                unreachable!()
            }
        };
        Ok(Sym::Expr(PExpr::Bin { op: pop, lhs: Box::new(le), rhs: Box::new(re) }, ty))
    }

    fn index_sym(&mut self, m: Sym, k: Sym, map_ty: Ty) -> Result<Sym, Ineligible> {
        if matches!(self.program.ty(map_ty), Type::Seq(_)) {
            let (elem_ty, len, elems) = self.sym_as_seq(&m, map_ty)?;
            return self.index_seq_sym(elem_ty, &len, &elems, &k);
        }
        match m {
            Sym::Slice {
                which,
                bit_offset,
                ty: PackedTy::TotalMap { key_ty, val_ty, keys, val, stride_bits, .. },
                ..
            } => {
                let idx_expr = self.key_index_expr(&keys, key_ty, &k)?;
                if let PExpr::Int(i) = idx_expr {
                    if i < 0 || (i as usize) >= keys.len() {
                        return Err(Ineligible::new("static out-of-domain map index"));
                    }
                    return Ok(Sym::Slice {
                        which,
                        bit_offset: bit_offset + (i as u32) * stride_bits,
                        ty: *val,
                        ir_ty: val_ty,
                    });
                }
                let kind = ScalarKind::from_packed(&val)?;
                Ok(Sym::Expr(
                    PExpr::ReadIndexed {
                        which,
                        base_offset: bit_offset,
                        stride_bits,
                        count: keys.len() as u32,
                        is_partial: false,
                        index: Box::new(idx_expr),
                        kind,
                    },
                    val_ty,
                ))
            }
            Sym::Slice {
                which,
                bit_offset,
                ty: PackedTy::PartialMap { key_ty, val_ty, keys, val, slot_bits, .. },
                ..
            } => {
                let idx_expr = self.key_index_expr(&keys, key_ty, &k)?;
                let kind = ScalarKind::from_packed(&val)?;
                Ok(Sym::Expr(
                    PExpr::ReadIndexed {
                        which,
                        base_offset: bit_offset,
                        stride_bits: slot_bits,
                        count: keys.len() as u32,
                        is_partial: true,
                        index: Box::new(idx_expr),
                        kind,
                    },
                    val_ty,
                ))
            }
            Sym::MapOf { keys, entries, .. } => {
                if let Sym::Const(kv) = k
                    && let Some(i) = keys.iter().position(|dk| dk == &kv)
                {
                    return Ok(entries[i].clone());
                }
                Err(Ineligible::new("runtime index into MapOf"))
            }
            Sym::MapUpd { base, updates, .. } => {
                let (key_ty, keys) = extract_map_keys(&base)?;
                let idx = self.key_index_expr(&keys, key_ty, &k)?;
                if let PExpr::Int(ki) = idx {
                    for (op, _) in updates.iter().rev() {
                        if let MapOp::Set(PExpr::Int(ui), vs) = op
                            && *ui == ki
                        {
                            return Ok(vs.clone());
                        }
                    }
                    if let Sym::Slice {
                        which,
                        bit_offset,
                        ty: PackedTy::TotalMap { val_ty, val, stride_bits, .. },
                        ..
                    } = *base
                    {
                        return Ok(Sym::Slice {
                            which,
                            bit_offset: bit_offset + (ki as u32) * stride_bits,
                            ty: *val,
                            ir_ty: val_ty,
                        });
                    }
                }
                // Runtime key into updated map: check pending updates in reverse, else read base.
                let Type::Map(_, val_ty) = self.program.ty(map_ty) else {
                    return Err(Ineligible::new("MapUpd without Map type"));
                };
                let kvar = self.alloc_var();
                let base_expr = match *base {
                    Sym::Slice {
                        which,
                        bit_offset,
                        ty: PackedTy::TotalMap { val, stride_bits, .. },
                        ..
                    } => PExpr::ReadIndexed {
                        which,
                        base_offset: bit_offset,
                        stride_bits,
                        count: keys.len() as u32,
                        is_partial: false,
                        index: Box::new(PExpr::Var(kvar)),
                        kind: ScalarKind::from_packed(&val)?,
                    },
                    Sym::Slice {
                        which,
                        bit_offset,
                        ty: PackedTy::PartialMap { val, slot_bits, .. },
                        ..
                    } => PExpr::ReadIndexed {
                        which,
                        base_offset: bit_offset,
                        stride_bits: slot_bits,
                        count: keys.len() as u32,
                        is_partial: true,
                        index: Box::new(PExpr::Var(kvar)),
                        kind: ScalarKind::from_packed(&val)?,
                    },
                    _ => return Err(Ineligible::new("runtime index into updated map")),
                };
                let mut chain = base_expr;
                for (op, _) in updates {
                    match op {
                        MapOp::Set(ui, vs) => {
                            let ve = self.sym_to_expr_typed(&vs, *val_ty)?;
                            chain = PExpr::If {
                                cond: Box::new(PExpr::Bin {
                                    op: PBinOp::Eq,
                                    lhs: Box::new(PExpr::Var(kvar)),
                                    rhs: Box::new(ui),
                                }),
                                then: Box::new(ve),
                                otherwise: Box::new(chain),
                            };
                        }
                        MapOp::Remove(ui) => {
                            chain = PExpr::If {
                                cond: Box::new(PExpr::Bin {
                                    op: PBinOp::Eq,
                                    lhs: Box::new(PExpr::Var(kvar)),
                                    rhs: Box::new(ui),
                                }),
                                then: Box::new(PExpr::Bin {
                                    op: PBinOp::Div,
                                    lhs: Box::new(PExpr::Int(1)),
                                    rhs: Box::new(PExpr::Int(0)),
                                }),
                                otherwise: Box::new(chain),
                            };
                        }
                        MapOp::SetDynNested { .. } => {
                            return Err(Ineligible::new(
                                "runtime index into dynamic nested updated map",
                            ));
                        }
                    }
                }
                Ok(Sym::Expr(
                    PExpr::Let { var: kvar, val: Box::new(idx), body: Box::new(chain) },
                    *val_ty,
                ))
            }
            Sym::Const(Value::Map(entries)) => {
                if let Sym::Const(kv) = &k
                    && let Some((_, v)) = entries.iter().find(|(ek, _)| ek == kv)
                {
                    return Ok(Sym::Const(v.clone()));
                }
                let Type::Map(key_ty, val_ty) = self.program.ty(map_ty) else {
                    return Err(Ineligible::new("const map index without Map type"));
                };
                let ke = self.sym_to_expr_typed(&k, *key_ty)?;
                let kvar = self.alloc_var();
                let mut chain = PExpr::Bin {
                    op: PBinOp::Div,
                    lhs: Box::new(PExpr::Int(1)),
                    rhs: Box::new(PExpr::Int(0)),
                };
                for (ek, ev) in entries.iter().rev() {
                    let ek_e = self.sym_to_expr_typed(&Sym::Const(ek.clone()), *key_ty)?;
                    let ev_e = self.sym_to_expr_typed(&Sym::Const(ev.clone()), *val_ty)?;
                    chain = PExpr::If {
                        cond: Box::new(PExpr::Bin {
                            op: PBinOp::Eq,
                            lhs: Box::new(PExpr::Var(kvar)),
                            rhs: Box::new(ek_e),
                        }),
                        then: Box::new(ev_e),
                        otherwise: Box::new(chain),
                    };
                }
                Ok(Sym::Expr(
                    PExpr::Let { var: kvar, val: Box::new(ke), body: Box::new(chain) },
                    *val_ty,
                ))
            }
            other => Err(Ineligible::new(format!("unsupported index into {other:?}"))),
        }
    }

    fn lower_in(
        &mut self,
        lhs: &Sym,
        rhs: &Sym,
        lhs_ty: Ty,
        rhs_ty: Ty,
    ) -> Result<Sym, Ineligible> {
        let Type::Set(_elem_ty) = self.program.ty(rhs_ty) else {
            return Err(Ineligible::new("`in` right-hand side is not a Set"));
        };
        if let Sym::Const(Value::Set(vals)) = rhs {
            // `x in {Working, Prepared}` -> `x == Working || x == Prepared`!
            if vals.is_empty() {
                return Ok(Sym::Const(Value::Bool(false)));
            }
            let le = self.sym_to_expr(lhs)?;
            let mut acc: Option<PExpr> = None;
            for v in vals {
                let re = self.sym_to_expr(&Sym::Const(v.clone()))?;
                let eq =
                    PExpr::Bin { op: PBinOp::Eq, lhs: Box::new(le.clone()), rhs: Box::new(re) };
                acc = Some(match acc {
                    None => eq,
                    Some(prev) => {
                        PExpr::Bin { op: PBinOp::Or, lhs: Box::new(prev), rhs: Box::new(eq) }
                    }
                });
            }
            let acc =
                acc.ok_or_else(|| Ineligible::new("nonempty membership has no comparison"))?;
            return Ok(Sym::Expr(acc, lhs_ty));
        }
        if let Sym::SetElems { elems, .. } = rhs {
            if elems.is_empty() {
                return Ok(Sym::Const(Value::Bool(false)));
            }
            let mut acc: Option<PExpr> = None;
            for r_it in elems {
                let eq = self.lower_eq(lhs, r_it, lhs_ty)?;
                acc = Some(match acc {
                    None => eq,
                    Some(prev) => {
                        PExpr::Bin { op: PBinOp::Or, lhs: Box::new(prev), rhs: Box::new(eq) }
                    }
                });
            }
            let acc =
                acc.ok_or_else(|| Ineligible::new("nonempty membership has no comparison"))?;
            return Ok(Sym::Expr(acc, lhs_ty));
        }
        let (elem_ty, dom, chunks, _) = self.sym_as_set_chunks(rhs, rhs_ty, false)?;
        let idx = self.key_index_expr(&dom, elem_ty, lhs)?;
        if chunks.len() == 1 {
            let chunk = single_chunk(chunks)?;
            return Ok(Sym::Expr(
                PExpr::BitIn {
                    idx: Box::new(idx),
                    set: Box::new(chunk),
                    domain_len: dom.len() as u32,
                },
                lhs_ty,
            ));
        }
        // Soundness (P0-U): bind every fallible chunk upfront so out-of-domain indices (both
        // constant and runtime) still evaluate chunk 0's `BitSingleton` `FLAG_SET_OOB` check!
        let mut bound_lets: Vec<(u32, PExpr)> = Vec::new();
        let mut bchunks: Vec<PExpr> = Vec::with_capacity(chunks.len());
        for c in chunks {
            if !pexpr_is_total(&c) {
                let v = self.alloc_var();
                bound_lets.push((v, c));
                bchunks.push(PExpr::Var(v));
            } else {
                bchunks.push(c);
            }
        }
        let wrap_lets = |mut body: PExpr, lets: Vec<(u32, PExpr)>| -> PExpr {
            for (v, val) in lets.into_iter().rev() {
                body = PExpr::Let { var: v, val: Box::new(val), body: Box::new(body) };
            }
            body
        };
        if let PExpr::Int(k) = idx {
            let mem = if k < 0 || (k as usize) >= dom.len() {
                PExpr::Bool(false)
            } else {
                set_chunk_mem(&bchunks, dom.len(), k as usize).unwrap_or(PExpr::Bool(false))
            };
            if bound_lets.is_empty() && matches!(mem, PExpr::Bool(_)) {
                let PExpr::Bool(b) = mem else { unreachable!() };
                return Ok(Sym::Const(Value::Bool(b)));
            }
            return Ok(Sym::Expr(wrap_lets(mem, bound_lets), lhs_ty));
        }
        let ivar = self.alloc_var();
        let mut chain = PExpr::Bool(false);
        for (ci, chunk) in bchunks.into_iter().enumerate().rev() {
            if matches!(chunk, PExpr::Bits(0)) {
                continue;
            }
            let lo = (ci * 64) as i64;
            let cbits = (dom.len() - ci * 64).min(64) as u32;
            let hi = lo + i64::from(cbits);
            let in_c = PExpr::Bin {
                op: PBinOp::And,
                lhs: Box::new(PExpr::Bin {
                    op: PBinOp::Ge,
                    lhs: Box::new(PExpr::Var(ivar)),
                    rhs: Box::new(PExpr::Int(lo)),
                }),
                rhs: Box::new(PExpr::Bin {
                    op: PBinOp::Lt,
                    lhs: Box::new(PExpr::Var(ivar)),
                    rhs: Box::new(PExpr::Int(hi)),
                }),
            };
            let local_idx = if lo == 0 {
                PExpr::Var(ivar)
            } else {
                PExpr::Bin {
                    op: PBinOp::Sub,
                    lhs: Box::new(PExpr::Var(ivar)),
                    rhs: Box::new(PExpr::Int(lo)),
                }
            };
            let hit =
                PExpr::BitIn { idx: Box::new(local_idx), set: Box::new(chunk), domain_len: cbits };
            chain =
                PExpr::If { cond: Box::new(in_c), then: Box::new(hit), otherwise: Box::new(chain) };
        }
        let body = PExpr::Let { var: ivar, val: Box::new(idx), body: Box::new(chain) };
        Ok(Sym::Expr(wrap_lets(body, bound_lets), lhs_ty))
    }

    fn lower_bitvec_builtin(
        &mut self,
        op: BvOp,
        args: &[Expr],
        env: &[Binding],
        depth: usize,
        ret_ty: Ty,
    ) -> Result<Sym, Ineligible> {
        op.check_types(self.program, args, ret_ty).map_err(Ineligible::new)?;
        let src_ty = match self.program.ty(args[0].ty) {
            Type::BitVec(bv) => Some(*bv),
            _ => None,
        };
        let op_ty = match op {
            BvOp::Cast(to) => to,
            _ => src_ty.ok_or_else(|| Ineligible::new("expected BitVec operand"))?,
        };
        let sa = self.lower_expr(&args[0], env, depth)?;
        let sb = if args.len() > 1 { Some(self.lower_expr(&args[1], env, depth)?) } else { None };
        // Constant-fold infallible and checked-ok BitVec expressions.
        if let Sym::Const(va) = &sa {
            let folded: Option<Value> = match (op, va, &sb) {
                (BvOp::Cast(to), Value::Int(n), None) => {
                    BitVec::from_int(to, i128::from(*n)).ok().map(Value::BitVec)
                }
                (BvOp::Cast(to), Value::BitVec(a), None) => {
                    BitVec::from_int(to, a.to_int()).ok().map(Value::BitVec)
                }
                (BvOp::Not, Value::BitVec(a), None) => Some(Value::BitVec(a.bit_not())),
                (BvOp::Neg, Value::BitVec(a), None) => {
                    BitVec::from_int(a.ty(), -a.to_int()).ok().map(Value::BitVec)
                }
                (BvOp::ToInt, Value::BitVec(a), None) => {
                    i64::try_from(a.to_int()).ok().map(Value::Int)
                }
                (BvOp::Arith(aop, mode), Value::BitVec(a), Some(Sym::Const(Value::BitVec(b)))) => {
                    a.arith(aop, mode, *b).ok().map(Value::BitVec)
                }
                (BvOp::DivRem(dop), Value::BitVec(a), Some(Sym::Const(Value::BitVec(b)))) => {
                    a.div_rem(dop, *b).ok().map(Value::BitVec)
                }
                (BvOp::Bits(bop), Value::BitVec(a), Some(Sym::Const(Value::BitVec(b)))) => {
                    a.bitwise(bop, *b).ok().map(Value::BitVec)
                }
                (
                    BvOp::Lt | BvOp::Le | BvOp::Gt | BvOp::Ge,
                    Value::BitVec(a),
                    Some(Sym::Const(Value::BitVec(b))),
                ) => a.compare(*b).ok().map(|ord| {
                    Value::Bool(match op {
                        BvOp::Lt => ord.is_lt(),
                        BvOp::Le => ord.is_le(),
                        BvOp::Gt => ord.is_gt(),
                        BvOp::Ge => ord.is_ge(),
                        _ => unreachable!(),
                    })
                }),
                _ => None,
            };
            if let Some(v) = folded {
                return Ok(Sym::Const(v));
            }
        }
        let ea = self.sym_to_expr(&sa)?;
        let eb = match sb {
            Some(ref s) => Some(Box::new(self.sym_to_expr(s)?)),
            None => None,
        };
        Ok(Sym::Expr(PExpr::BitVecOp { op, ty: op_ty, src_ty, a: Box::new(ea), b: eb }, ret_ty))
    }

    fn lower_float_builtin(
        &mut self,
        op: FloatOp,
        args: &[Expr],
        env: &[Binding],
        depth: usize,
        ret_ty: Ty,
    ) -> Result<Sym, Ineligible> {
        // Determine the float width from either the op itself or the first float argument.
        let ft = match op {
            FloatOp::FromInt(ft) | FloatOp::Nan(ft) | FloatOp::Inf(ft) | FloatOp::NegInf(ft) => ft,
            FloatOp::FromBits(_) | FloatOp::ToBits | FloatOp::Cast(_) | FloatOp::ToInt => {
                return Err(Ineligible::new("float bit/int cast requires CPU checking"));
            }
            _ => match self.program.ty(args[0].ty) {
                Type::Float(ft) => *ft,
                _ => return Err(Ineligible::new("expected float operand")),
            },
        };
        if !matches!(ft, FloatType::F16 | FloatType::F32) {
            return Err(Ineligible::new("f8 and f64 require CPU checking"));
        }
        match op {
            FloatOp::Nan(_) => return Ok(Sym::Const(Value::Float(FloatVal::nan(ft)))),
            FloatOp::Inf(_) => return Ok(Sym::Const(Value::Float(FloatVal::inf(ft)))),
            FloatOp::NegInf(_) => return Ok(Sym::Const(Value::Float(FloatVal::neg_inf(ft)))),
            FloatOp::Rem | FloatOp::Sqrt => {
                return Err(Ineligible::new("float rem/sqrt requires CPU checking"));
            }
            _ => {}
        }
        let a = self.lower_expr(&args[0], env, depth)?;
        let b = if args.len() > 1 { Some(self.lower_expr(&args[1], env, depth)?) } else { None };
        // Constant fold when operands are known constants.
        if let Sym::Const(va) = &a {
            match (&op, va, b.as_ref()) {
                (FloatOp::FromInt(_), Value::Int(n), None) => {
                    return Ok(Sym::Const(Value::Float(FloatVal::from_i64(ft, *n))));
                }
                (FloatOp::Neg, Value::Float(fa), None) => {
                    return Ok(Sym::Const(Value::Float(fa.negate())));
                }
                (FloatOp::Abs, Value::Float(fa), None) => {
                    return Ok(Sym::Const(Value::Float(fa.abs())));
                }
                (FloatOp::IsNan, Value::Float(fa), None) => {
                    return Ok(Sym::Const(Value::Bool(fa.is_nan())));
                }
                (FloatOp::IsInfinite, Value::Float(fa), None) => {
                    return Ok(Sym::Const(Value::Bool(fa.is_infinite())));
                }
                (FloatOp::IsFinite, Value::Float(fa), None) => {
                    return Ok(Sym::Const(Value::Bool(fa.is_finite())));
                }
                (
                    FloatOp::Add
                    | FloatOp::Sub
                    | FloatOp::Mul
                    | FloatOp::Div
                    | FloatOp::Min
                    | FloatOp::Max,
                    Value::Float(fa),
                    Some(Sym::Const(Value::Float(fb))),
                ) => {
                    return Ok(Sym::Const(Value::Float(fa.eval_binary(op, *fb))));
                }
                (
                    FloatOp::Floor | FloatOp::Ceil | FloatOp::Round | FloatOp::Trunc,
                    Value::Float(fa),
                    None,
                ) => {
                    return Ok(Sym::Const(Value::Float(fa.eval_unary(op))));
                }
                (FloatOp::Eq, Value::Float(fa), Some(Sym::Const(Value::Float(fb)))) => {
                    return Ok(Sym::Const(Value::Bool(fa.ieee_eq(*fb))));
                }
                (FloatOp::Ne, Value::Float(fa), Some(Sym::Const(Value::Float(fb)))) => {
                    return Ok(Sym::Const(Value::Bool(!fa.ieee_eq(*fb))));
                }
                (FloatOp::Lt, Value::Float(fa), Some(Sym::Const(Value::Float(fb)))) => {
                    return Ok(Sym::Const(Value::Bool(fa.ieee_lt(*fb))));
                }
                (FloatOp::Le, Value::Float(fa), Some(Sym::Const(Value::Float(fb)))) => {
                    return Ok(Sym::Const(Value::Bool(fa.ieee_le(*fb))));
                }
                (FloatOp::Gt, Value::Float(fa), Some(Sym::Const(Value::Float(fb)))) => {
                    return Ok(Sym::Const(Value::Bool(fa.ieee_gt(*fb))));
                }
                (FloatOp::Ge, Value::Float(fa), Some(Sym::Const(Value::Float(fb)))) => {
                    return Ok(Sym::Const(Value::Bool(fa.ieee_ge(*fb))));
                }
                _ => {}
            }
        }
        let ea = self.sym_to_expr(&a)?;
        let eb = match b {
            Some(ref s) => Some(Box::new(self.sym_to_expr(s)?)),
            None => None,
        };
        Ok(Sym::Expr(PExpr::FloatOp { op, ty: ft, a: Box::new(ea), b: eb }, ret_ty))
    }

    fn lower_rational_builtin(
        &mut self,
        op: RationalOp,
        args: &[Expr],
        env: &[Binding],
        depth: usize,
        ret_ty: Ty,
    ) -> Result<Sym, Ineligible> {
        let a = self.lower_expr(&args[0], env, depth)?;
        let b = if args.len() > 1 { Some(self.lower_expr(&args[1], env, depth)?) } else { None };
        // Constant fold when operands are known constants (and result fits GPU 32-bit parts).
        if let Sym::Const(va) = &a {
            let fold = match (op, va, b.as_ref()) {
                (RationalOp::New, Value::Int(n), Some(Sym::Const(Value::Int(d)))) => {
                    Rational::new(*n as i128, *d as i128).map(Value::Rational)
                }
                (RationalOp::FromInt, Value::Int(n), None) => {
                    Some(Value::Rational(Rational::from_i64(*n)))
                }
                (RationalOp::Num, Value::Rational(r), None) => Some(Value::Int(r.num())),
                (RationalOp::Den, Value::Rational(r), None) => Some(Value::Int(r.den())),
                (RationalOp::Add, Value::Rational(x), Some(Sym::Const(Value::Rational(y)))) => {
                    x.checked_add(*y).map(Value::Rational)
                }
                (RationalOp::Sub, Value::Rational(x), Some(Sym::Const(Value::Rational(y)))) => {
                    x.checked_sub(*y).map(Value::Rational)
                }
                (RationalOp::Mul, Value::Rational(x), Some(Sym::Const(Value::Rational(y)))) => {
                    x.checked_mul(*y).map(Value::Rational)
                }
                (RationalOp::Div, Value::Rational(x), Some(Sym::Const(Value::Rational(y)))) => {
                    x.checked_div(*y).map(Value::Rational)
                }
                (RationalOp::Neg, Value::Rational(x), None) => x.checked_neg().map(Value::Rational),
                (RationalOp::Abs, Value::Rational(x), None) => x.abs().map(Value::Rational),
                (RationalOp::Lt, Value::Rational(x), Some(Sym::Const(Value::Rational(y)))) => {
                    Some(Value::Bool(*x < *y))
                }
                (RationalOp::Le, Value::Rational(x), Some(Sym::Const(Value::Rational(y)))) => {
                    Some(Value::Bool(*x <= *y))
                }
                (RationalOp::Gt, Value::Rational(x), Some(Sym::Const(Value::Rational(y)))) => {
                    Some(Value::Bool(*x > *y))
                }
                (RationalOp::Ge, Value::Rational(x), Some(Sym::Const(Value::Rational(y)))) => {
                    Some(Value::Bool(*x >= *y))
                }
                (RationalOp::Floor, Value::Rational(x), None) => Some(Value::Int(x.floor())),
                (RationalOp::Ceil, Value::Rational(x), None) => x.ceil().map(Value::Int),
                (RationalOp::Trunc, Value::Rational(x), None) => Some(Value::Int(x.trunc())),
                (RationalOp::Round, Value::Rational(x), None) => x.round().map(Value::Int),
                (RationalOp::IsInt, Value::Rational(x), None) => Some(Value::Bool(x.is_int())),
                _ => None,
            };
            if let Some(v) = fold {
                return Ok(Sym::Const(v));
            }
        }
        let ea = self.sym_to_expr(&a)?;
        let eb = match b {
            Some(ref s) => Some(Box::new(self.sym_to_expr(s)?)),
            None => None,
        };
        Ok(Sym::Expr(PExpr::RationalOp { op, a: Box::new(ea), b: eb }, ret_ty))
    }

    fn lower_text_builtin(
        &mut self,
        op: TextOp,
        args: &[Expr],
        env: &[Binding],
        depth: usize,
        ret_ty: Ty,
    ) -> Result<Sym, Ineligible> {
        match op {
            TextOp::CharCode => {
                let a = self.lower_expr(&args[0], env, depth)?;
                if let Sym::Const(Value::Char(c)) = a {
                    return Ok(Sym::Const(Value::Int(i64::from(c as u32))));
                }
                Ok(Sym::Expr(self.sym_to_expr(&a)?, ret_ty))
            }
            TextOp::CharIsAscii => {
                let a = self.lower_expr(&args[0], env, depth)?;
                if let Sym::Const(Value::Char(c)) = a {
                    return Ok(Sym::Const(Value::Bool(c.is_ascii())));
                }
                let ea = self.sym_to_expr(&a)?;
                Ok(Sym::Expr(
                    PExpr::Bin {
                        op: PBinOp::Le,
                        lhs: Box::new(ea),
                        rhs: Box::new(PExpr::Int(0x7F)),
                    },
                    ret_ty,
                ))
            }
            TextOp::CharLenUtf8 => {
                let a = self.lower_expr(&args[0], env, depth)?;
                if let Sym::Const(Value::Char(c)) = a {
                    return Ok(Sym::Const(Value::Int(c.len_utf8() as i64)));
                }
                let ea = self.sym_to_expr(&a)?;
                let v = self.alloc_var();
                let var = PExpr::Var(v);
                let body = PExpr::If {
                    cond: Box::new(PExpr::Bin {
                        op: PBinOp::Le,
                        lhs: Box::new(var.clone()),
                        rhs: Box::new(PExpr::Int(0x7F)),
                    }),
                    then: Box::new(PExpr::Int(1)),
                    otherwise: Box::new(PExpr::If {
                        cond: Box::new(PExpr::Bin {
                            op: PBinOp::Le,
                            lhs: Box::new(var.clone()),
                            rhs: Box::new(PExpr::Int(0x7FF)),
                        }),
                        then: Box::new(PExpr::Int(2)),
                        otherwise: Box::new(PExpr::If {
                            cond: Box::new(PExpr::Bin {
                                op: PBinOp::Le,
                                lhs: Box::new(var),
                                rhs: Box::new(PExpr::Int(0xFFFF)),
                            }),
                            then: Box::new(PExpr::Int(3)),
                            otherwise: Box::new(PExpr::Int(4)),
                        }),
                    }),
                };
                Ok(Sym::Expr(
                    PExpr::Let { var: v, val: Box::new(ea), body: Box::new(body) },
                    ret_ty,
                ))
            }
            TextOp::Lt | TextOp::Le | TextOp::Gt | TextOp::Ge
                if matches!(self.program.ty(args[0].ty), Type::Char) =>
            {
                let a = self.lower_expr(&args[0], env, depth)?;
                let b = self.lower_expr(&args[1], env, depth)?;
                if let (Sym::Const(Value::Char(ca)), Sym::Const(Value::Char(cb))) = (&a, &b) {
                    let out = match op {
                        TextOp::Lt => ca < cb,
                        TextOp::Le => ca <= cb,
                        TextOp::Gt => ca > cb,
                        TextOp::Ge => ca >= cb,
                        _ => unreachable!(),
                    };
                    return Ok(Sym::Const(Value::Bool(out)));
                }
                let pop = match op {
                    TextOp::Lt => PBinOp::Lt,
                    TextOp::Le => PBinOp::Le,
                    TextOp::Gt => PBinOp::Gt,
                    TextOp::Ge => PBinOp::Ge,
                    _ => unreachable!(),
                };
                Ok(Sym::Expr(
                    PExpr::Bin {
                        op: pop,
                        lhs: Box::new(self.sym_to_expr(&a)?),
                        rhs: Box::new(self.sym_to_expr(&b)?),
                    },
                    ret_ty,
                ))
            }
            _ => Err(Ineligible::new("String and Char::from_code require CPU checking")),
        }
    }

    fn lower_builtin(
        &mut self,
        b: Builtin,
        args: &[Expr],
        env: &[Binding],
        depth: usize,
        ret_ty: Ty,
    ) -> Result<Sym, Ineligible> {
        match b {
            Builtin::BitVec(bvop) => self.lower_bitvec_builtin(bvop, args, env, depth, ret_ty),
            Builtin::Float(fop) => self.lower_float_builtin(fop, args, env, depth, ret_ty),
            Builtin::Rational(rop) => self.lower_rational_builtin(rop, args, env, depth, ret_ty),
            Builtin::Text(top) => self.lower_text_builtin(top, args, env, depth, ret_ty),
            Builtin::ToNat => {
                let v = self.lower_expr(&args[0], env, depth)?;
                match v {
                    Sym::Const(Value::Int(n)) if n >= 0 => Ok(Sym::Const(Value::Int(n))),
                    Sym::Const(Value::Int(n)) => {
                        Ok(Sym::Expr(PExpr::ToNat(Box::new(PExpr::Int(n))), ret_ty))
                    }
                    other => {
                        let pe = self.sym_to_expr(&other)?;
                        Ok(Sym::Expr(PExpr::ToNat(Box::new(pe)), ret_ty))
                    }
                }
            }
            Builtin::Len => {
                // Fold (lo..=hi).len() and (lo..hi).len() directly without materializing the range.
                if let ExprKind::Builtin(rb @ (Builtin::RangeSet | Builtin::RangeSetExcl), rargs) =
                    &args[0].kind
                {
                    let excl = matches!(rb, Builtin::RangeSetExcl);
                    let lo = self.lower_expr(&rargs[0], env, depth)?;
                    let hi = self.lower_expr(&rargs[1], env, depth)?;
                    // The engine builds the range to count it, and a range of more elements
                    // than it builds is an error there, so it is one here (P2-AX).
                    let most = spock_engine::MAX_ELEMENTS as i64;
                    if let (Sym::Const(Value::Int(a)), Sym::Const(Value::Int(c))) = (&lo, &hi) {
                        let len_i128 = if excl {
                            (i128::from(*c) - i128::from(*a)).max(0)
                        } else {
                            (i128::from(*c) - i128::from(*a) + 1).max(0)
                        };
                        if len_i128 > i128::from(most) {
                            return Ok(Sym::Expr(div_zero(), ret_ty));
                        }
                        return Ok(Sym::Const(Value::Int(len_i128 as i64)));
                    }
                    let lo_e = self.sym_to_expr(&lo)?;
                    let hi_e = self.sym_to_expr(&hi)?;
                    let lv = self.alloc_var();
                    let hv = self.alloc_var();
                    let empty_cond = PExpr::Bin {
                        op: if excl { PBinOp::Le } else { PBinOp::Lt },
                        lhs: Box::new(PExpr::Var(hv)),
                        rhs: Box::new(PExpr::Var(lv)),
                    };
                    let diff = PExpr::Bin {
                        op: PBinOp::Sub,
                        lhs: Box::new(PExpr::Var(hv)),
                        rhs: Box::new(PExpr::Var(lv)),
                    };
                    let count = if excl {
                        diff
                    } else {
                        PExpr::Bin {
                            op: PBinOp::Add,
                            lhs: Box::new(diff),
                            rhs: Box::new(PExpr::Int(1)),
                        }
                    };
                    let nv = self.alloc_var();
                    let non_empty = PExpr::Let {
                        var: nv,
                        val: Box::new(count),
                        body: Box::new(PExpr::If {
                            cond: Box::new(PExpr::Bin {
                                op: PBinOp::Gt,
                                lhs: Box::new(PExpr::Var(nv)),
                                rhs: Box::new(PExpr::Int(most)),
                            }),
                            then: Box::new(div_zero()),
                            otherwise: Box::new(PExpr::Var(nv)),
                        }),
                    };
                    let body = PExpr::If {
                        cond: Box::new(empty_cond),
                        then: Box::new(PExpr::Int(0)),
                        otherwise: Box::new(non_empty),
                    };
                    return Ok(Sym::Expr(
                        PExpr::Let {
                            var: lv,
                            val: Box::new(lo_e),
                            body: Box::new(PExpr::Let {
                                var: hv,
                                val: Box::new(hi_e),
                                body: Box::new(body),
                            }),
                        },
                        ret_ty,
                    ));
                }
                let a = self.lower_expr(&args[0], env, depth)?;
                match (&a, self.program.ty(args[0].ty)) {
                    (Sym::Const(Value::Set(vs)), _) => Ok(Sym::Const(Value::Int(vs.len() as i64))),
                    (Sym::Const(Value::Map(es)), _) => Ok(Sym::Const(Value::Int(es.len() as i64))),
                    (Sym::Const(Value::Seq(vs)), _) => Ok(Sym::Const(Value::Int(vs.len() as i64))),
                    (Sym::SetElems { .. }, _) => {
                        let len = self.with_int_literal(&a, true, |_, vars| {
                            let mut terms = vec![PExpr::Int(i64::from(!vars.is_empty()))];
                            terms.extend(vars.windows(2).map(|w| different(w[0], w[1])));
                            Ok(fold_balanced_bin(PBinOp::Add, terms, PExpr::Int(0)))
                        })?;
                        Ok(Sym::Expr(len, ret_ty))
                    }
                    (Sym::WideSet { chunks, .. }, _) => {
                        let mut acc: Option<PExpr> = None;
                        for c in chunks {
                            if matches!(c, PExpr::Bits(0)) {
                                continue;
                            }
                            let term = PExpr::BitLen(Box::new(c.clone()));
                            acc = Some(match acc {
                                None => term,
                                Some(prev) => PExpr::Bin {
                                    op: PBinOp::Add,
                                    lhs: Box::new(prev),
                                    rhs: Box::new(term),
                                },
                            });
                        }
                        Ok(Sym::Expr(acc.unwrap_or(PExpr::Int(0)), ret_ty))
                    }
                    (Sym::Slice { ty: PackedTy::BitSet { bits, .. }, .. }, Type::Set(_))
                        if *bits > 64 =>
                    {
                        let (_, _, chunks, _) = self.sym_as_set_chunks(&a, args[0].ty, false)?;
                        let mut acc: Option<PExpr> = None;
                        for c in chunks {
                            let term = PExpr::BitLen(Box::new(c));
                            acc = Some(match acc {
                                None => term,
                                Some(prev) => PExpr::Bin {
                                    op: PBinOp::Add,
                                    lhs: Box::new(prev),
                                    rhs: Box::new(term),
                                },
                            });
                        }
                        Ok(Sym::Expr(acc.unwrap_or(PExpr::Int(0)), ret_ty))
                    }
                    // P2-AU: the length alone still runs the elements' errors.
                    (Sym::Seq { len, .. }, _) if !is_bound(&args[0]) => {
                        let res = Sym::Expr(len.clone(), ret_ty);
                        self.keep_errors(&[&a], res, ret_ty)
                    }
                    (Sym::Seq { len, .. }, _) => Ok(Sym::Expr(len.clone(), ret_ty)),
                    (
                        Sym::Slice {
                            which,
                            bit_offset,
                            ty: PackedTy::BoundedSeq { len_bits, .. },
                            ..
                        },
                        _,
                    ) => Ok(Sym::Expr(
                        PExpr::Read {
                            which: *which,
                            bit_offset: *bit_offset,
                            kind: ScalarKind::UnsignedInt { bits: *len_bits },
                        },
                        ret_ty,
                    )),
                    (_, Type::Set(_)) => {
                        let bits = self.sym_to_expr(&a)?;
                        Ok(Sym::Expr(PExpr::BitLen(Box::new(bits)), ret_ty))
                    }
                    (Sym::Slice { ty: PackedTy::TotalMap { keys, .. }, .. }, _) => {
                        Ok(Sym::Const(Value::Int(keys.len() as i64)))
                    }
                    (
                        Sym::Slice {
                            which,
                            bit_offset,
                            ty: PackedTy::PartialMap { keys, slot_bits, .. },
                            ..
                        },
                        _,
                    ) => Ok(Sym::Expr(
                        PExpr::MapLen {
                            which: *which,
                            base_offset: *bit_offset,
                            slot_bits: *slot_bits,
                            count: keys.len() as u32,
                        },
                        ret_ty,
                    )),
                    _ => Err(Ineligible::new("unsupported Builtin::Len on GPU")),
                }
            }
            Builtin::HasKey => {
                let m = self.lower_expr(&args[0], env, depth)?;
                let k = self.lower_expr(&args[1], env, depth)?;
                match m {
                    Sym::Const(Value::Map(entries)) => {
                        if let Sym::Const(probe) = &k {
                            let present = entries.iter().any(|(key, _)| key == probe);
                            return Ok(Sym::Const(Value::Bool(present)));
                        }
                        if entries.is_empty() {
                            // Even a miss evaluates its probe, which may fail.
                            return self.keep_errors(&[&k], Sym::Const(Value::Bool(false)), ret_ty);
                        }
                        // Sparse keys need actual equality, not a dense domain index. Bind the
                        // probe once and compare only scalars with an exact word representation.
                        let scalar = match self.program.ty(args[1].ty) {
                            Type::Int
                            | Type::Nat
                            | Type::Range { .. }
                            | Type::Bool
                            | Type::Char => true,
                            Type::Def(id) => {
                                matches!(self.program.def(*id).kind, TypeDefKind::Atoms(_))
                            }
                            _ => false,
                        };
                        if !scalar || entries.len() > crate::layout::MAX_MAP_KEYS {
                            return Err(Ineligible::new(
                                "runtime contains_key on a large or composite-key constant map",
                            ));
                        }
                        let var = self.alloc_var();
                        let val = Box::new(self.sym_to_expr(&k)?);
                        let mut found = PExpr::Bool(false);
                        for (key, _) in entries {
                            let eq = PExpr::Bin {
                                op: PBinOp::Eq,
                                lhs: Box::new(PExpr::Var(var)),
                                rhs: Box::new(self.sym_to_expr(&Sym::Const(key))?),
                            };
                            found = PExpr::Bin {
                                op: PBinOp::Or,
                                lhs: Box::new(found),
                                rhs: Box::new(eq),
                            };
                        }
                        Ok(Sym::Expr(PExpr::Let { var, val, body: Box::new(found) }, ret_ty))
                    }
                    Sym::Slice { ty: PackedTy::TotalMap { key_ty, keys, .. }, .. } => {
                        let idx = self.key_index_expr(&keys, key_ty, &k)?;
                        let in_lo = PExpr::Bin {
                            op: PBinOp::Ge,
                            lhs: Box::new(idx.clone()),
                            rhs: Box::new(PExpr::Int(0)),
                        };
                        let in_hi = PExpr::Bin {
                            op: PBinOp::Lt,
                            lhs: Box::new(idx),
                            rhs: Box::new(PExpr::Int(keys.len() as i64)),
                        };
                        Ok(Sym::Expr(
                            PExpr::Bin {
                                op: PBinOp::And,
                                lhs: Box::new(in_lo),
                                rhs: Box::new(in_hi),
                            },
                            ret_ty,
                        ))
                    }
                    Sym::Slice {
                        which,
                        bit_offset,
                        ty: PackedTy::PartialMap { key_ty, keys, slot_bits, .. },
                        ..
                    } => {
                        let idx = self.key_index_expr(&keys, key_ty, &k)?;
                        Ok(Sym::Expr(
                            PExpr::HasKey {
                                which,
                                base_offset: bit_offset,
                                slot_bits,
                                count: keys.len() as u32,
                                index: Box::new(idx),
                            },
                            ret_ty,
                        ))
                    }
                    _ => Err(Ineligible::new("unsupported Builtin::HasKey on GPU")),
                }
            }
            Builtin::Keys => {
                let m = self.lower_expr(&args[0], env, depth)?;
                match m {
                    Sym::Const(Value::Map(entries)) => {
                        Ok(Sym::Const(canonical_set(entries.into_iter().map(|(k, _)| k).collect())))
                    }
                    Sym::Slice { ty: PackedTy::TotalMap { keys, .. }, .. } => {
                        Ok(Sym::Const(canonical_set(keys)))
                    }
                    // P2-AU: the keys alone still run the values' errors.
                    Sym::MapOf { keys, .. } if is_bound(&args[0]) => {
                        Ok(Sym::Const(canonical_set(keys)))
                    }
                    Sym::MapOf { keys, entries, key_ty } => {
                        let res = Sym::Const(canonical_set(keys.clone()));
                        let whole = Sym::MapOf { key_ty, keys, entries };
                        self.keep_errors(&[&whole], res, ret_ty)
                    }
                    Sym::Slice {
                        which,
                        bit_offset,
                        ty: PackedTy::PartialMap { keys, slot_bits, .. },
                        ..
                    } => {
                        let mut bits = PExpr::Bits(0);
                        for i in 0..keys.len() {
                            let has = PExpr::Read {
                                which,
                                bit_offset: bit_offset + (i as u32) * slot_bits,
                                kind: ScalarKind::Bool,
                            };
                            let bit = PExpr::If {
                                cond: Box::new(has),
                                then: Box::new(PExpr::Bits(1u64 << (i as u32))),
                                otherwise: Box::new(PExpr::Bits(0)),
                            };
                            bits = PExpr::Bin {
                                op: PBinOp::BitOr,
                                lhs: Box::new(bits),
                                rhs: Box::new(bit),
                            };
                        }
                        Ok(Sym::Expr(bits, ret_ty))
                    }
                    _ => Err(Ineligible::new("unsupported Builtin::Keys on GPU")),
                }
            }
            Builtin::Remove => {
                let m = self.lower_expr(&args[0], env, depth)?;
                let k = self.lower_expr(&args[1], env, depth)?;
                let (key_ty, keys) = match &m {
                    Sym::Slice { ty: PackedTy::PartialMap { key_ty, keys, .. }, .. } => {
                        (*key_ty, keys.clone())
                    }
                    _ => return Err(Ineligible::new("Builtin::Remove requires PartialMap slice")),
                };
                let idx = self.key_index_expr(&keys, key_ty, &k)?;
                Ok(Sym::MapUpd {
                    base: Box::new(m),
                    updates: vec![(MapOp::Remove(idx), String::new())],
                    ir_ty: ret_ty,
                })
            }
            Builtin::Min | Builtin::Max => {
                let is_max = matches!(b, Builtin::Max);
                let a = self.lower_expr(&args[0], env, depth)?;
                if let Sym::Const(Value::Set(vs)) = &a {
                    let mut best: Option<i64> = None;
                    for v in vs {
                        let Value::Int(n) = v else {
                            return Err(Ineligible::new("Min/Max on non-Int set"));
                        };
                        best = Some(match best {
                            None => *n,
                            Some(cur) => {
                                if is_max {
                                    cur.max(*n)
                                } else {
                                    cur.min(*n)
                                }
                            }
                        });
                    }
                    return best
                        .map(|n| Sym::Const(Value::Int(n)))
                        .ok_or_else(|| Ineligible::new("Min/Max on empty constant set"));
                }
                if matches!(a, Sym::SetElems { .. }) {
                    let extreme = self.with_int_literal(&a, true, |_, vars| {
                        let v = if is_max { vars.last() } else { vars.first() };
                        Ok(v.copied().map(PExpr::Var).unwrap_or_else(div_zero))
                    })?;
                    return Ok(Sym::Expr(extreme, ret_ty));
                }
                let Type::Set(elem_ty) = self.program.ty(args[0].ty) else {
                    return Err(Ineligible::new("Min/Max argument is not a Set"));
                };
                let dom = finite_domain(self.program, self.consts, *elem_ty, 64)?;
                let Some(Value::Int(domain_lo)) = dom.first() else {
                    return Err(Ineligible::new("Min/Max on non-Int finite set"));
                };
                let set_bits = self.sym_to_expr_typed(&a, args[0].ty)?;
                Ok(Sym::Expr(
                    PExpr::BitExtremum { is_max, set: Box::new(set_bits), domain_lo: *domain_lo },
                    ret_ty,
                ))
            }
            Builtin::Head => {
                let s = self.lower_expr(&args[0], env, depth)?;
                if let Sym::Const(Value::Seq(vs)) = &s {
                    return match vs.first() {
                        Some(v) => Ok(Sym::Const(v.clone())),
                        None => Ok(Sym::Expr(div_zero(), ret_ty)),
                    };
                }
                let (elem_ty, len, elems) = self.sym_as_seq(&s, args[0].ty)?;
                let non_empty =
                    PExpr::Bin { op: PBinOp::Gt, lhs: Box::new(len), rhs: Box::new(PExpr::Int(0)) };
                let res = if let Some(first) = elems.first() {
                    self.guard_sym(&non_empty, first, elem_ty)?
                } else {
                    Sym::Expr(div_zero(), ret_ty)
                };
                // P2-AU: the first element alone still runs the others' errors.
                if is_bound(&args[0]) { Ok(res) } else { self.keep_errors(&[&s], res, ret_ty) }
            }
            Builtin::Tail => {
                let s = self.lower_expr(&args[0], env, depth)?;
                if let Sym::Const(Value::Seq(vs)) = &s {
                    return if vs.is_empty() {
                        Ok(Sym::Seq {
                            elem_ty: match self.program.ty(args[0].ty) {
                                Type::Seq(et) => *et,
                                _ => return Err(Ineligible::new("Tail on non-Seq")),
                            },
                            len: div_zero(),
                            elems: Vec::new(),
                        })
                    } else {
                        Ok(Sym::Const(Value::Seq(vs[1..].to_vec())))
                    };
                }
                let (elem_ty, len, elems) = self.sym_as_seq(&s, args[0].ty)?;
                let lvar = self.alloc_var();
                let new_len = PExpr::Let {
                    var: lvar,
                    val: Box::new(len),
                    body: Box::new(PExpr::If {
                        cond: Box::new(PExpr::Bin {
                            op: PBinOp::Gt,
                            lhs: Box::new(PExpr::Var(lvar)),
                            rhs: Box::new(PExpr::Int(0)),
                        }),
                        then: Box::new(PExpr::Bin {
                            op: PBinOp::Sub,
                            lhs: Box::new(PExpr::Var(lvar)),
                            rhs: Box::new(PExpr::Int(1)),
                        }),
                        otherwise: Box::new(div_zero()),
                    }),
                };
                let tail_elems = if elems.is_empty() { Vec::new() } else { elems[1..].to_vec() };
                let res = Sym::Seq { elem_ty, len: new_len, elems: tail_elems };
                // P2-AU: dropping the first element still runs its errors.
                if sym_is_composite(&s) && !is_bound(&args[0]) {
                    self.keep_errors(&[&s], res, ret_ty)
                } else {
                    Ok(res)
                }
            }
            Builtin::Push => {
                let s = self.lower_expr(&args[0], env, depth)?;
                let v = self.lower_expr(&args[1], env, depth)?;
                if let (Sym::Const(Value::Seq(vs)), Sym::Const(vv)) = (&s, &v) {
                    let mut out = vs.clone();
                    out.push(vv.clone());
                    return Ok(Sym::Const(Value::Seq(out)));
                }
                let (elem_ty, len, elems) = self.sym_as_seq(&s, args[0].ty)?;
                let cap = self.layout.seq_cap as usize;
                let new_len = PExpr::CheckSeqCap {
                    len: Box::new(PExpr::Bin {
                        op: PBinOp::Add,
                        lhs: Box::new(len.clone()),
                        rhs: Box::new(PExpr::Int(1)),
                    }),
                    cap: self.layout.seq_cap,
                };
                let mut new_elems = Vec::with_capacity(cap.min(elems.len() + 1));
                let slots = cap.min(elems.len() + 1);
                for i in 0..slots {
                    if i < elems.len() {
                        if let PExpr::Int(sl) = len {
                            new_elems.push(if sl == i as i64 {
                                v.clone()
                            } else {
                                elems[i].clone()
                            });
                        } else {
                            let cond = PExpr::Bin {
                                op: PBinOp::Eq,
                                lhs: Box::new(len.clone()),
                                rhs: Box::new(PExpr::Int(i as i64)),
                            };
                            new_elems.push(self.lower_if_sym(&cond, &v, &elems[i], elem_ty)?);
                        }
                    } else {
                        new_elems.push(v.clone());
                    }
                }
                Ok(Sym::Seq { elem_ty, len: new_len, elems: new_elems })
            }
            Builtin::Slice => {
                let s = self.lower_expr(&args[0], env, depth)?;
                let from_s = self.lower_expr(&args[1], env, depth)?;
                let to_s = self.lower_expr(&args[2], env, depth)?;
                if let (
                    Sym::Const(Value::Seq(vs)),
                    Sym::Const(Value::Int(f)),
                    Sym::Const(Value::Int(t)),
                ) = (&s, &from_s, &to_s)
                {
                    if *f < 0 || *t < *f || (*t as u64) > (vs.len() as u64) {
                        let Type::Seq(elem_ty) = self.program.ty(args[0].ty) else {
                            return Err(Ineligible::new("Slice on non-Seq"));
                        };
                        return Ok(Sym::Seq {
                            elem_ty: *elem_ty,
                            len: div_zero(),
                            elems: Vec::new(),
                        });
                    }
                    return Ok(Sym::Const(Value::Seq(vs[*f as usize..*t as usize].to_vec())));
                }
                let (elem_ty, len, elems) = self.sym_as_seq(&s, args[0].ty)?;
                let from_e = self.sym_to_expr(&from_s)?;
                let to_e = self.sym_to_expr(&to_s)?;
                let res = self.slice_seq_sym(elem_ty, &len, &elems, &from_e, &to_e)?;
                // P2-AU: the elements outside the slice still run their errors.
                if sym_is_composite(&s) && !is_bound(&args[0]) {
                    self.keep_errors(&[&s], res, ret_ty)
                } else {
                    Ok(res)
                }
            }
            Builtin::Elements => {
                let s = self.lower_expr(&args[0], env, depth)?;
                if let Sym::Const(Value::Seq(vs)) = &s {
                    let mut uniq = Vec::new();
                    for v in vs {
                        if !uniq.iter().any(|u| u == v) {
                            uniq.push(v.clone());
                        }
                    }
                    return Ok(Sym::Const(canonical_set(uniq)));
                }
                let (elem_ty, len, elems) = self.sym_as_seq(&s, args[0].ty)?;
                let dom = finite_domain(self.program, self.consts, elem_ty, 64)?;
                let dom_len = dom.len() as u32;
                let mut acc = PExpr::Bits(0);
                for (i, esym) in elems.iter().enumerate() {
                    let idx = self.key_index_expr(&dom, elem_ty, esym)?;
                    let bit = PExpr::BitSingleton { idx: Box::new(idx), domain_len: dom_len };
                    let term = if let PExpr::Int(sl) = len {
                        if (i as i64) < sl { bit } else { PExpr::Bits(0) }
                    } else {
                        PExpr::If {
                            cond: Box::new(PExpr::Bin {
                                op: PBinOp::Lt,
                                lhs: Box::new(PExpr::Int(i as i64)),
                                rhs: Box::new(len.clone()),
                            }),
                            then: Box::new(bit),
                            otherwise: Box::new(PExpr::Bits(0)),
                        }
                    };
                    acc = PExpr::Bin { op: PBinOp::BitOr, lhs: Box::new(acc), rhs: Box::new(term) };
                }
                Ok(Sym::Expr(acc, ret_ty))
            }
            Builtin::UnionAll => {
                let Type::Set(inner_elem_ty) = self.program.ty(ret_ty) else {
                    return Err(Ineligible::new("UnionAll return type is not a Set"));
                };
                // Fast & general path: fused `{ set_expr for binders if filter }.flatten()` —
                // avoids constructing the outer power-set `Set<Set<T>>` completely!
                if let ExprKind::SetOf { binders, filter, value } = &args[0].kind {
                    let mut conds = Vec::new();
                    let mut acc = PExpr::Bits(0);
                    self.lower_union_all_set_of(
                        binders,
                        filter.as_deref(),
                        value,
                        env,
                        depth,
                        &mut conds,
                        &mut acc,
                    )?;
                    return Ok(Sym::Expr(acc, ret_ty));
                }
                let s = self.lower_expr(&args[0], env, depth)?;
                if let Sym::SetElems { elems, .. } = &s {
                    let dom =
                        finite_domain(self.program, self.consts, *inner_elem_ty, MAX_BITSET_ELEMS)?;
                    let n_chunks = dom.len().div_ceil(64).max(1);
                    let mut chunks = vec![PExpr::Bits(0); n_chunks];
                    let mut possible = vec![0u64; n_chunks];
                    for e in elems {
                        let (_, edom, echunks, eposs) = self.sym_as_set_chunks(e, ret_ty, true)?;
                        if edom != dom {
                            return Err(Ineligible::new(
                                "UnionAll element set has incompatible domain",
                            ));
                        }
                        for ci in 0..n_chunks {
                            chunks[ci] = pexpr_bitor(chunks[ci].clone(), echunks[ci].clone());
                            possible[ci] |= eposs[ci];
                        }
                    }
                    return if n_chunks == 1 {
                        Ok(Sym::Expr(single_chunk(chunks)?, ret_ty))
                    } else {
                        Ok(Sym::WideSet {
                            elem_ty: *inner_elem_ty,
                            domain: dom,
                            chunks,
                            possible,
                            ir_ty: ret_ty,
                        })
                    };
                }
                if let Sym::Const(Value::Set(sets)) = &s {
                    let mut out = Vec::new();
                    for inner in sets {
                        let Value::Set(vs) = inner else {
                            return Err(Ineligible::new("UnionAll element is not a Set"));
                        };
                        for v in vs {
                            if !out.contains(v) {
                                out.push(v.clone());
                            }
                        }
                    }
                    return Ok(Sym::Const(canonical_set(out)));
                }
                let Type::Set(outer_elem_ty) = self.program.ty(args[0].ty) else {
                    return Err(Ineligible::new("UnionAll argument is not a Set"));
                };
                let outer_dom = finite_domain(self.program, self.consts, *outer_elem_ty, 64)?;
                let inner_dom = finite_domain(self.program, self.consts, *inner_elem_ty, 64)?;
                let outer_bits = self.sym_to_expr_typed(&s, args[0].ty)?;
                let ovar = self.alloc_var();
                let mut acc = PExpr::Bits(0);
                for (i, sub_val) in outer_dom.iter().enumerate() {
                    let Value::Set(vs) = sub_val else {
                        return Err(Ineligible::new("UnionAll outer domain element is not a Set"));
                    };
                    let mut mask = 0u64;
                    for v in vs {
                        if let Some(pos) = inner_dom.iter().position(|d| d == v) {
                            mask |= 1u64 << (pos as u32);
                        }
                    }
                    if mask == 0 {
                        continue;
                    }
                    let has = PExpr::BitIn {
                        idx: Box::new(PExpr::Int(i as i64)),
                        set: Box::new(PExpr::Var(ovar)),
                        domain_len: outer_dom.len() as u32,
                    };
                    let contrib = PExpr::If {
                        cond: Box::new(has),
                        then: Box::new(PExpr::Bits(mask)),
                        otherwise: Box::new(PExpr::Bits(0)),
                    };
                    acc = PExpr::Bin {
                        op: PBinOp::BitOr,
                        lhs: Box::new(acc),
                        rhs: Box::new(contrib),
                    };
                }
                Ok(Sym::Expr(
                    PExpr::Let { var: ovar, val: Box::new(outer_bits), body: Box::new(acc) },
                    ret_ty,
                ))
            }
            Builtin::RangeSet | Builtin::RangeSetExcl => {
                let lo = self.lower_expr(&args[0], env, depth)?;
                let hi = self.lower_expr(&args[1], env, depth)?;
                if let (Sym::Const(Value::Int(a)), Sym::Const(Value::Int(c))) = (&lo, &hi) {
                    let excl = matches!(b, Builtin::RangeSetExcl);
                    let Some(hi_incl) = (if excl { c.checked_sub(1) } else { Some(*c) }) else {
                        return Ok(Sym::Const(Value::Set(Vec::new())));
                    };
                    if hi_incl < *a {
                        return Ok(Sym::Const(Value::Set(Vec::new())));
                    }
                    let Some(span) = hi_incl.checked_sub(*a).and_then(|d| d.checked_add(1)) else {
                        return Err(Ineligible::new(
                            "constant range exceeds GPU materialization limit",
                        ));
                    };
                    if span > MAX_CONST_RANGE_MATERIALIZE {
                        return Err(Ineligible::new(format!(
                            "constant range of {span} elements exceeds GPU limit {MAX_CONST_RANGE_MATERIALIZE}"
                        )));
                    }
                    let vals: Vec<Value> = (*a..=hi_incl).map(Value::Int).collect();
                    return Ok(Sym::Const(Value::Set(vals)));
                }
                if let Type::Set(elem_ty) = self.program.ty(ret_ty)
                    && let (Ok(le), Ok(he)) = (self.sym_to_expr(&lo), self.sym_to_expr(&hi))
                {
                    let he_incl = if matches!(b, Builtin::RangeSet) {
                        he
                    } else {
                        PExpr::Bin {
                            op: PBinOp::Sub,
                            lhs: Box::new(he),
                            rhs: Box::new(PExpr::Int(1)),
                        }
                    };
                    if let (Some((lo_min, _)), Some((_, hi_max))) =
                        (int_bounds(&le), int_bounds(&he_incl))
                    {
                        if hi_max < lo_min {
                            return Ok(Sym::Const(Value::Set(Vec::new())));
                        }
                        if let Some(span) =
                            hi_max.checked_sub(lo_min).and_then(|d| d.checked_add(1))
                            && span <= 64
                        {
                            let domain: Vec<Value> = (lo_min..=hi_max).map(Value::Int).collect();
                            let dlen = span as u32;
                            let poss_mask = if dlen == 64 { u64::MAX } else { (1u64 << dlen) - 1 };
                            let chunk = PExpr::BitRange {
                                lo: Box::new(le),
                                hi: Box::new(he_incl),
                                domain_lo: lo_min,
                                domain_len: dlen,
                            };
                            return Ok(Sym::WideSet {
                                elem_ty: *elem_ty,
                                domain,
                                chunks: vec![chunk],
                                possible: vec![poss_mask],
                                ir_ty: ret_ty,
                            });
                        }
                    }
                }
                Err(Ineligible::new(
                    "runtime RangeSet outside quantifier domain not supported on GPU yet",
                ))
            }
            Builtin::Subsets => {
                let base_sym = self.lower_expr(&args[0], env, depth + 1)?;
                match base_sym {
                    Sym::Const(Value::Set(vals)) => {
                        if vals.len() > 8 {
                            return Err(Ineligible::new(format!(
                                "subsets() over {} elements exceeds GPU limit (8)",
                                vals.len()
                            )));
                        }
                        let n = vals.len();
                        let mut subs = Vec::with_capacity(1usize << n);
                        for mask in 0usize..(1usize << n) {
                            let mut sub = Vec::new();
                            for (i, v) in vals.iter().enumerate() {
                                if (mask & (1usize << i)) != 0 {
                                    sub.push(v.clone());
                                }
                            }
                            subs.push(canonical_set(sub));
                        }
                        Ok(Sym::Const(canonical_set(subs)))
                    }
                    _ => Err(Ineligible::new("runtime subsets() is not supported on GPU yet")),
                }
            }
            other => Err(Ineligible::new(format!("builtin {other:?} is not supported on GPU yet"))),
        }
    }

    /// Bind a small Int literal eagerly. Its values need not fit any finite
    /// bitset domain. For ordered consumers use a fixed insertion network
    /// over the bindings, so even failing operands are evaluated exactly once.
    fn with_int_literal(
        &mut self,
        set: &Sym,
        ordered: bool,
        build: impl FnOnce(&mut Self, &[u32]) -> Result<PExpr, Ineligible>,
    ) -> Result<PExpr, Ineligible> {
        // Sorting n elements needs n^2 nested lets, including the inputs.
        // Keep at most 64 per literal; larger literals use the CPU.
        const MAX_LITERAL: usize = 8;
        let inputs = match set {
            Sym::SetElems { elem_ty, elems, .. }
                if matches!(self.program.ty(*elem_ty), Type::Int) && elems.len() <= MAX_LITERAL =>
            {
                elems.iter().map(|e| self.sym_to_expr(e)).collect::<Result<Vec<_>, _>>()?
            }
            Sym::Const(Value::Set(vals)) if vals.len() <= MAX_LITERAL => vals
                .iter()
                .map(|v| match v {
                    Value::Int(n) => Ok(PExpr::Int(*n)),
                    _ => Err(Ineligible::new("expected Int set literal")),
                })
                .collect::<Result<Vec<_>, _>>()?,
            _ => return Err(Ineligible::new("expected an Int set literal of at most 8 elements")),
        };
        let mut bound = Vec::new();
        let mut vars = Vec::new();
        for input in inputs {
            let var = self.alloc_var();
            bound.push((var, input));
            vars.push(var);
        }
        if ordered {
            for i in 1..vars.len() {
                for j in (1..=i).rev() {
                    let a = PExpr::Var(vars[j - 1]);
                    let b = PExpr::Var(vars[j]);
                    let less = PExpr::Bin {
                        op: PBinOp::Lt,
                        lhs: Box::new(a.clone()),
                        rhs: Box::new(b.clone()),
                    };
                    for (k, yes, no) in [(j - 1, a.clone(), b.clone()), (j, b, a)] {
                        vars[k] = self.alloc_var();
                        bound.push((
                            vars[k],
                            PExpr::If {
                                cond: Box::new(less.clone()),
                                then: Box::new(yes),
                                otherwise: Box::new(no),
                            },
                        ));
                    }
                }
            }
        }
        let mut body = build(self, &vars)?;
        for (var, val) in bound.into_iter().rev() {
            body = PExpr::Let { var, val: Box::new(val), body: Box::new(body) };
        }
        self.charge_unroll(&body)?;
        Ok(body)
    }

    /// Ordered set traversal: skip duplicates before testing a predicate,
    /// and stop on the first witness or counterexample, as the CPU does.
    fn int_literal_predicate(
        &mut self,
        set: &Sym,
        local: LocalId,
        env: &[Binding],
        fold: SetFold,
        lower: impl Fn(&mut Self, &[Binding]) -> Result<PExpr, Ineligible>,
    ) -> Result<PExpr, Ineligible> {
        let Sym::SetElems { elem_ty, .. } = set else { unreachable!() };
        self.with_int_literal(set, true, |this, vars| {
            let mut env = env.to_vec();
            let mut rest = match fold {
                SetFold::Choose => div_zero(),
                SetFold::All => PExpr::Bool(true),
                SetFold::Any => PExpr::Bool(false),
                _ => unreachable!(),
            };
            for (i, &v) in vars.iter().enumerate().rev() {
                env[local.index()] = Some(Rc::new(Sym::Expr(PExpr::Var(v), *elem_ty)));
                let pred = lower(this, &env)?;
                let mut stop = if fold == SetFold::All { PExpr::Not(Box::new(pred)) } else { pred };
                if i > 0 {
                    stop = PExpr::Bin {
                        op: PBinOp::And,
                        lhs: Box::new(different(vars[i - 1], v)),
                        rhs: Box::new(stop),
                    };
                }
                rest = PExpr::If {
                    cond: Box::new(stop),
                    then: Box::new(if fold == SetFold::Choose {
                        PExpr::Var(v)
                    } else {
                        PExpr::Bool(fold == SetFold::Any)
                    }),
                    otherwise: Box::new(rest),
                };
            }
            Ok(rest)
        })
    }

    fn int_literal_relation(&mut self, l: &Sym, r: &Sym, equal: bool) -> Result<PExpr, Ineligible> {
        self.with_int_literal(l, false, |this, lhs| {
            this.with_int_literal(r, false, |_, rhs| {
                let subset = |a: &[u32], b: &[u32]| {
                    let members = a
                        .iter()
                        .map(|x| {
                            let matches = b
                                .iter()
                                .map(|y| PExpr::Bin {
                                    op: PBinOp::Eq,
                                    lhs: Box::new(PExpr::Var(*x)),
                                    rhs: Box::new(PExpr::Var(*y)),
                                })
                                .collect();
                            fold_balanced_bin(PBinOp::Or, matches, PExpr::Bool(false))
                        })
                        .collect();
                    fold_balanced_bin(PBinOp::And, members, PExpr::Bool(true))
                };
                let forward = subset(lhs, rhs);
                Ok(if equal {
                    PExpr::Bin {
                        op: PBinOp::And,
                        lhs: Box::new(forward),
                        rhs: Box::new(subset(rhs, lhs)),
                    }
                } else {
                    forward
                })
            })
        })
    }

    /// A temporary bitset may have sparse keys. Check the actual values as
    /// well as the type before using `domain_lo + bit_index` for a member.
    fn linear_domain(&self, ty: Ty, domain: &[Value]) -> bool {
        let lo = domain_offset(domain);
        match self.program.ty(ty) {
            Type::Range { .. } | Type::Int => domain
                .iter()
                .enumerate()
                .all(|(i, v)| matches!(v, Value::Int(n) if Some(*n) == lo.checked_add(i as i64))),
            Type::Def(id) => match &self.program.def(*id).kind {
                TypeDefKind::Atoms(_) => domain
                    .iter()
                    .enumerate()
                    .all(|(i, v)| matches!(v, Value::Atom(_, n) if *n as usize == i)),
                TypeDefKind::Variant(ctors) => {
                    ctors.iter().all(|c| c.fields.is_empty())
                        && domain
                            .iter()
                            .enumerate()
                            .all(|(i, v)| matches!(v, Value::Ctor(_, n, _) if *n as usize == i))
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Bind a set member to a shader variable under the same nesting budget as
    /// runtime quantifiers. The body is compiled once for all words.
    fn set_loop_body<T>(
        &mut self,
        local: LocalId,
        ty: Ty,
        len: usize,
        env: &[Binding],
        lower: impl FnOnce(&mut Self, &[Binding]) -> Result<T, Ineligible>,
    ) -> Result<(u32, T), Ineligible> {
        let prev = self.quant_trip_budget;
        let trips = prev.saturating_mul(len as i64);
        if trips > MAX_QUANT_RANGE_SPAN {
            return Err(Ineligible::new(format!(
                "set loop trip product {trips} exceeds GPU loop budget {MAX_QUANT_RANGE_SPAN}"
            )));
        }
        let var = self.alloc_var();
        let mut env = env.to_vec();
        env[local.index()] = Some(Rc::new(Sym::Expr(PExpr::Var(var), ty)));
        self.quant_trip_budget = trips;
        let result = lower(self, &env);
        self.quant_trip_budget = prev;
        Ok((var, result?))
    }

    fn lower_quant(
        &mut self,
        exists: bool,
        binders: &[(LocalId, Domain)],
        body: &Expr,
        env: &[Binding],
        depth: usize,
        ret_ty: Ty,
    ) -> Result<Sym, Ineligible> {
        let Some(((local, dom), rest)) = binders.split_first() else {
            return self.lower_expr(body, env, depth);
        };
        // A body that never reads the binder has the same value for every element, so the
        // quantifier is that value over a non-empty domain and `!exists` over an empty one:
        // lower it once instead of once per element (P1-V). Errors are the body's, as on the CPU.
        let binder_unused = !expr_mentions_local(body, *local)
            && !rest.iter().any(|(_, d)| match d {
                Domain::Set(e) => expr_mentions_local(e, *local),
                Domain::Type(_) => false,
            });
        let lower_rest = |this: &mut Self, env2: &[Binding]| -> Result<PExpr, Ineligible> {
            let s = if rest.is_empty() {
                this.lower_expr(body, env2, depth)?
            } else {
                this.lower_quant(exists, rest, body, env2, depth, ret_ty)?
            };
            this.sym_to_expr(&s)
        };
        let range_loop = |this: &mut Self, int_ty, lo_e, hi_e, next_budget| {
            let var = this.alloc_var();
            let mut env2 = env.to_vec();
            env2[local.index()] = Some(Rc::new(Sym::Expr(PExpr::Var(var), int_ty)));
            let prev_budget = this.quant_trip_budget;
            this.quant_trip_budget = next_budget;
            let body_res = lower_rest(this, &env2);
            this.quant_trip_budget = prev_budget;
            let body_e = body_res?;
            Ok(Sym::Expr(
                PExpr::QuantRange {
                    exists,
                    var,
                    lo: Box::new(lo_e),
                    hi: Box::new(hi_e),
                    body: Box::new(body_e),
                },
                ret_ty,
            ))
        };
        match dom {
            Domain::Type(ty) => {
                // A typed range can have the same large domain as an explicit
                // range expression. Do not materialize its members to quantify it.
                if let Type::Range { lo, hi } = self.program.ty(*ty) {
                    let lo = const_int(self.consts, *lo)?;
                    let hi = const_int(self.consts, *hi)?;
                    let span = i128::from(hi) - i128::from(lo) + 1;
                    if span > 64 {
                        let trips = i128::from(self.quant_trip_budget) * span;
                        if trips > i128::from(MAX_QUANT_RANGE_SPAN) {
                            return Err(Ineligible::new(format!(
                                "quantifier range product {trips} exceeds GPU loop budget {MAX_QUANT_RANGE_SPAN}"
                            )));
                        }
                        if binder_unused {
                            return Ok(Sym::Expr(lower_rest(self, env)?, ret_ty));
                        }
                        return range_loop(self, *ty, PExpr::Int(lo), PExpr::Int(hi), trips as i64);
                    }
                }
                let vals = finite_domain(self.program, self.consts, *ty, 64)?;
                if binder_unused {
                    let Some(v) = vals.into_iter().next() else {
                        return Ok(Sym::Expr(PExpr::Bool(!exists), ret_ty));
                    };
                    let mut env2 = env.to_vec();
                    env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                    return Ok(Sym::Expr(lower_rest(self, &env2)?, ret_ty));
                }
                let op = if exists { PBinOp::Or } else { PBinOp::And };
                let mut items = Vec::with_capacity(vals.len());
                for v in vals {
                    let mut env2 = env.to_vec();
                    env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                    let item = lower_rest(self, &env2)?;
                    self.charge_unroll(&item)?;
                    items.push(item);
                }
                let folded = fold_balanced_bin(op, items, PExpr::Bool(!exists));
                if let PExpr::Bool(b) = folded {
                    return Ok(Sym::Const(Value::Bool(b)));
                }
                Ok(Sym::Expr(folded, ret_ty))
            }
            Domain::Set(set_expr) => {
                // Fast path: quantifiers over integer ranges. Small constant ranges (<= 64) unroll
                // into a balanced tree; larger constant ranges (<= 65_536) lower to a single MSL
                // QuantRange loop; huge constant ranges (> 65_536) fall back to CPU so a GPU thread
                // cannot trip the OS watchdog.
                if let ExprKind::Builtin(b @ (Builtin::RangeSet | Builtin::RangeSetExcl), args) =
                    &set_expr.kind
                {
                    let excl = matches!(b, Builtin::RangeSetExcl);
                    let lo_s = self.lower_expr(&args[0], env, depth)?;
                    let hi_s = self.lower_expr(&args[1], env, depth)?;
                    let (lo_e, hi_e, next_budget) = if let (
                        Sym::Const(Value::Int(a)),
                        Sym::Const(Value::Int(c)),
                    ) = (&lo_s, &hi_s)
                    {
                        let Some(hi_incl) = (if excl { c.checked_sub(1) } else { Some(*c) }) else {
                            return Ok(Sym::Expr(PExpr::Bool(!exists), ret_ty));
                        };
                        if hi_incl < *a {
                            return Ok(Sym::Expr(PExpr::Bool(!exists), ret_ty));
                        }
                        let Some(span) = hi_incl.checked_sub(*a).and_then(|d| d.checked_add(1))
                        else {
                            return Err(Ineligible::new(
                                "quantifier range exceeds GPU per-thread loop budget",
                            ));
                        };
                        let prod = self.quant_trip_budget.saturating_mul(span.max(1));
                        if prod > MAX_QUANT_RANGE_SPAN {
                            return Err(Ineligible::new(format!(
                                "quantifier range product {prod} exceeds GPU loop budget {MAX_QUANT_RANGE_SPAN}"
                            )));
                        }
                        if binder_unused {
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(Sym::Const(Value::Int(*a))));
                            return Ok(Sym::Expr(lower_rest(self, &env2)?, ret_ty));
                        }
                        if span <= 64 {
                            let op = if exists { PBinOp::Or } else { PBinOp::And };
                            let mut items = Vec::with_capacity(span as usize);
                            let prev_budget = self.quant_trip_budget;
                            self.quant_trip_budget = prod;
                            for v in *a..=hi_incl {
                                let mut env2 = env.to_vec();
                                env2[local.index()] = Some(Rc::new(Sym::Const(Value::Int(v))));
                                let item = lower_rest(self, &env2)
                                    .and_then(|e| self.charge_unroll(&e).map(|()| e));
                                match item {
                                    Ok(e) => items.push(e),
                                    Err(err) => {
                                        self.quant_trip_budget = prev_budget;
                                        return Err(err);
                                    }
                                }
                            }
                            self.quant_trip_budget = prev_budget;
                            return Ok(Sym::Expr(
                                fold_balanced_bin(op, items, PExpr::Bool(!exists)),
                                ret_ty,
                            ));
                        }
                        (PExpr::Int(*a), PExpr::Int(hi_incl), prod)
                    } else {
                        if self.quant_trip_budget > 1 {
                            return Err(Ineligible::new(
                                "nested runtime quantifier range exceeds GPU loop budget",
                            ));
                        }
                        let lo_e = self.sym_to_expr(&lo_s)?;
                        let mut hi_e = self.sym_to_expr(&hi_s)?;
                        if excl {
                            hi_e = PExpr::Bin {
                                op: PBinOp::Sub,
                                lhs: Box::new(hi_e),
                                rhs: Box::new(PExpr::Int(1)),
                            };
                        }
                        (lo_e, hi_e, MAX_QUANT_RANGE_SPAN)
                    };
                    return range_loop(self, args[0].ty, lo_e, hi_e, next_budget);
                }
                let s = self.lower_expr(set_expr, env, depth)?;
                if matches!(s, Sym::SetElems { .. }) {
                    let fold = if exists { SetFold::Any } else { SetFold::All };
                    let result = self.int_literal_predicate(&s, *local, env, fold, lower_rest)?;
                    return Ok(Sym::Expr(result, ret_ty));
                }
                if let Sym::Const(Value::Set(vals)) = s {
                    debug_assert!(
                        is_canonical_set(&vals),
                        "quantifier constant set must be canonically sorted"
                    );
                    if binder_unused {
                        let Some(v) = vals.into_iter().next() else {
                            return Ok(Sym::Expr(PExpr::Bool(!exists), ret_ty));
                        };
                        let mut env2 = env.to_vec();
                        env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                        return Ok(Sym::Expr(lower_rest(self, &env2)?, ret_ty));
                    }
                    if vals.len() > MAX_CONST_QUANT_UNROLL {
                        return Err(Ineligible::new(format!(
                            "quantifier over {} constant elements exceeds GPU unroll limit {MAX_CONST_QUANT_UNROLL}",
                            vals.len()
                        )));
                    }
                    let op = if exists { PBinOp::Or } else { PBinOp::And };
                    let mut items = Vec::with_capacity(vals.len());
                    for v in vals {
                        let mut env2 = env.to_vec();
                        env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                        let item = lower_rest(self, &env2)?;
                        self.charge_unroll(&item)?;
                        items.push(item);
                    }
                    let folded = fold_balanced_bin(op, items, PExpr::Bool(!exists));
                    if let PExpr::Bool(b) = folded {
                        return Ok(Sym::Const(Value::Bool(b)));
                    }
                    return Ok(Sym::Expr(folded, ret_ty));
                }
                let (elem_ty, dom, chunks, possible) =
                    self.sym_as_set_chunks(&s, set_expr.ty, false)?;
                let dom_len = dom.len();
                // `PExpr::QuantBits` passes `domain_lo + idx` as the binder's scalar value, which
                // only matches linear scalar domains. Unroll small sets and composite domains.
                if binder_unused {
                    return self.lower_quant_unused_binder(
                        exists, *local, &dom, chunks, &possible, env, ret_ty, lower_rest,
                    );
                }
                if dom_len <= 16 || !self.linear_domain(elem_ty, &dom) {
                    let mut cvars: Vec<(u32, PExpr)> = Vec::with_capacity(chunks.len());
                    for c in chunks {
                        if matches!(c, PExpr::Bits(_)) {
                            cvars.push((u32::MAX, c));
                        } else {
                            let v = self.alloc_var();
                            cvars.push((v, c));
                        }
                    }
                    // Collapse contiguous runs of statically-decided elements in ascending order
                    // (P2-AM): flush `pending_mask` before every runtime body and before chunk
                    // boundaries so lower elements' evaluation errors always win over later
                    // statically-decided elements, while keeping 1 bitmask test per pure chunk!
                    let mut acc: Option<PExpr> = None;
                    let combine = if exists { PBinOp::Or } else { PBinOp::And };
                    let mut pending_ci: Option<usize> = None;
                    let mut pending_mask: u64 = 0;
                    let flush_pending =
                        |acc: &mut Option<PExpr>,
                         pending_ci: &mut Option<usize>,
                         pending_mask: &mut u64,
                         cvars: &[(u32, PExpr)]| {
                            if let Some(pci) = *pending_ci
                                && *pending_mask != 0
                            {
                                let cvar = cvars[pci].0;
                                let masked = PExpr::Bin {
                                    op: PBinOp::BitAnd,
                                    lhs: Box::new(PExpr::Var(cvar)),
                                    rhs: Box::new(PExpr::Bits(*pending_mask)),
                                };
                                let test = PExpr::Bin {
                                    op: if exists { PBinOp::Ne } else { PBinOp::Eq },
                                    lhs: Box::new(masked),
                                    rhs: Box::new(PExpr::Bits(0)),
                                };
                                *acc = Some(match acc.take() {
                                    None => test,
                                    Some(prev) => PExpr::Bin {
                                        op: combine,
                                        lhs: Box::new(prev),
                                        rhs: Box::new(test),
                                    },
                                });
                            }
                            *pending_ci = None;
                            *pending_mask = 0;
                        };
                    for (i, v) in dom.into_iter().enumerate() {
                        let ci = i / 64;
                        let bi = i % 64;
                        if ((possible[ci] >> bi) & 1) == 0 {
                            continue;
                        }
                        if pending_ci.is_some_and(|p| p != ci) {
                            flush_pending(&mut acc, &mut pending_ci, &mut pending_mask, &cvars);
                        }
                        let (cvar, cexpr) = &cvars[ci];
                        let mem_opt = if *cvar == u32::MAX {
                            match cexpr {
                                PExpr::Bits(m) if ((*m >> bi) & 1) == 0 => continue,
                                PExpr::Bits(_) => None,
                                _ => unreachable!(),
                            }
                        } else {
                            let cbits = (dom_len - ci * 64).min(64) as u32;
                            Some(PExpr::BitIn {
                                idx: Box::new(PExpr::Int(bi as i64)),
                                set: Box::new(PExpr::Var(*cvar)),
                                domain_len: cbits,
                            })
                        };
                        let mut env2 = env.to_vec();
                        env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                        let body_e = lower_rest(self, &env2)?;
                        self.charge_unroll(&body_e)?;
                        if matches!(body_e, PExpr::Bool(false)) && exists {
                            continue;
                        }
                        if matches!(body_e, PExpr::Bool(true)) && !exists {
                            continue;
                        }
                        if (matches!(body_e, PExpr::Bool(true)) && exists)
                            || (matches!(body_e, PExpr::Bool(false)) && !exists)
                        {
                            if *cvar == u32::MAX {
                                // Statically present & deciding: flush earlier static mask, append
                                // the decided Bool AFTER earlier runtime terms (preserving errors
                                // at lower elements and `cvars` chunk bindings), and stop!
                                flush_pending(&mut acc, &mut pending_ci, &mut pending_mask, &cvars);
                                let decided = PExpr::Bool(exists);
                                acc = Some(match acc {
                                    None => decided,
                                    Some(prev) => PExpr::Bin {
                                        op: combine,
                                        lhs: Box::new(prev),
                                        rhs: Box::new(decided),
                                    },
                                });
                                break;
                            }
                            pending_ci = Some(ci);
                            pending_mask |= 1u64 << (bi as u32);
                            continue;
                        }
                        flush_pending(&mut acc, &mut pending_ci, &mut pending_mask, &cvars);
                        let guarded = match mem_opt {
                            None => body_e,
                            Some(mem) if exists => PExpr::Bin {
                                op: PBinOp::And,
                                lhs: Box::new(mem),
                                rhs: Box::new(body_e),
                            },
                            Some(mem) => PExpr::Bin {
                                op: PBinOp::Implies,
                                lhs: Box::new(mem),
                                rhs: Box::new(body_e),
                            },
                        };
                        acc = Some(match acc {
                            None => guarded,
                            Some(prev) => PExpr::Bin {
                                op: combine,
                                lhs: Box::new(prev),
                                rhs: Box::new(guarded),
                            },
                        });
                    }
                    flush_pending(&mut acc, &mut pending_ci, &mut pending_mask, &cvars);
                    let mut inner = acc.unwrap_or(PExpr::Bool(!exists));
                    for (cv, ce) in cvars.into_iter().rev() {
                        if cv != u32::MAX {
                            inner =
                                PExpr::Let { var: cv, val: Box::new(ce), body: Box::new(inner) };
                        }
                    }
                    return Ok(Sym::Expr(inner, ret_ty));
                }
                let domain_lo = domain_offset(&dom);
                let (var, body) = self.set_loop_body(*local, elem_ty, dom_len, env, lower_rest)?;
                Ok(Sym::Expr(
                    PExpr::QuantBits {
                        fold: if exists { SetFold::Any } else { SetFold::All },
                        var,
                        words: chunks,
                        domain_lo,
                        domain_len: dom_len as u32,
                        body: Box::new(body),
                    },
                    ret_ty,
                ))
            }
        }
    }

    /// Lowers a quantifier over a runtime set whose body ignores the binder: the body once,
    /// guarded by whether any possible member is present. As in the unrolled form, every
    /// runtime word is bound (and so evaluated) before the body.
    #[allow(clippy::too_many_arguments)]
    fn lower_quant_unused_binder(
        &mut self,
        exists: bool,
        local: LocalId,
        dom: &[Value],
        chunks: Vec<PExpr>,
        possible: &[u64],
        env: &[Binding],
        ret_ty: Ty,
        lower_rest: impl Fn(&mut Self, &[Binding]) -> Result<PExpr, Ineligible>,
    ) -> Result<Sym, Ineligible> {
        let mut static_nonempty = false;
        let mut lets = Vec::new();
        let mut tests = Vec::new();
        for (c, &mask) in chunks.into_iter().zip(possible) {
            if let PExpr::Bits(bits) = c {
                static_nonempty |= bits & mask != 0;
                continue;
            }
            let var = self.alloc_var();
            lets.push((var, c));
            if mask != 0 {
                tests.push(PExpr::Bin {
                    op: PBinOp::Ne,
                    lhs: Box::new(PExpr::Bin {
                        op: PBinOp::BitAnd,
                        lhs: Box::new(PExpr::Var(var)),
                        rhs: Box::new(PExpr::Bits(mask)),
                    }),
                    rhs: Box::new(PExpr::Bits(0)),
                });
            }
        }
        let mut inner = match dom.first() {
            Some(first) if static_nonempty || !tests.is_empty() => {
                let mut env2 = env.to_vec();
                env2[local.index()] = Some(Rc::new(Sym::Const(first.clone())));
                let body_e = lower_rest(self, &env2)?;
                if static_nonempty {
                    body_e
                } else {
                    let nonempty = fold_balanced_bin(PBinOp::Or, tests, PExpr::Bool(false));
                    PExpr::Bin {
                        op: if exists { PBinOp::And } else { PBinOp::Implies },
                        lhs: Box::new(nonempty),
                        rhs: Box::new(body_e),
                    }
                }
            }
            _ => PExpr::Bool(!exists),
        };
        for (var, val) in lets.into_iter().rev() {
            inner = PExpr::Let { var, val: Box::new(val), body: Box::new(inner) };
        }
        Ok(Sym::Expr(inner, ret_ty))
    }

    fn apply_update(
        &mut self,
        base: Sym,
        path: &[PathStep],
        val: Sym,
        env: &[Binding],
        depth: usize,
    ) -> Result<Sym, Ineligible> {
        let Some((first, rest)) = path.split_first() else {
            return Ok(val);
        };
        match first {
            PathStep::Field(fi) => {
                let mut fields = match base {
                    Sym::State(which) => self
                        .layout
                        .fields
                        .iter()
                        .map(|pf| Sym::Slice {
                            which,
                            bit_offset: pf.bit_offset,
                            ty: pf.ty.clone(),
                            ir_ty: pf.ty_id,
                        })
                        .collect(),
                    Sym::Slice {
                        which, bit_offset, ty: PackedTy::Struct { fields, .. }, ..
                    } => fields
                        .iter()
                        .map(|pf| Sym::Slice {
                            which,
                            bit_offset: bit_offset + pf.bit_offset,
                            ty: pf.ty.clone(),
                            ir_ty: pf.ty_id,
                        })
                        .collect(),
                    Sym::Struct { fields, .. } => fields,
                    Sym::Expr(_, ir_ty)
                        if matches!(
                            self.program.ty(ir_ty),
                            Type::Def(id) if matches!(self.program.def(*id).kind, TypeDefKind::Struct(_))
                        ) =>
                    {
                        let Type::Def(id) = self.program.ty(ir_ty) else { unreachable!() };
                        let TypeDefKind::Struct(sfields) = &self.program.def(*id).kind else {
                            unreachable!()
                        };
                        let mut extracted = Vec::with_capacity(sfields.len());
                        for i in 0..sfields.len() {
                            extracted.push(self.field_of_struct_sym(&base, i)?);
                        }
                        extracted
                    }
                    other => {
                        return Err(Ineligible::new(format!(
                            "field update on unsupported {other:?}"
                        )));
                    }
                };
                let old = fields[*fi as usize].clone();
                fields[*fi as usize] = self.apply_update(old, rest, val, env, depth)?;
                Ok(Sym::Struct { fields })
            }
            PathStep::Index(key_e) => {
                let k = self.lower_expr(key_e, env, depth)?;
                // Sequence index update: `s.update(i, v)`.
                if matches!(
                    &base,
                    Sym::Seq { .. }
                        | Sym::Const(Value::Seq(_))
                        | Sym::Slice { ty: PackedTy::BoundedSeq { .. }, .. }
                ) {
                    let (elem_ty, len, elems) = match &base {
                        Sym::Seq { elem_ty, len, elems } => (*elem_ty, len.clone(), elems.clone()),
                        Sym::Slice { ir_ty, .. } => self.sym_as_seq(&base, *ir_ty)?,
                        Sym::Const(Value::Seq(vs)) => {
                            let Sym::Const(Value::Int(ki)) = k else {
                                return Err(Ineligible::new("runtime index update on const Seq"));
                            };
                            if !rest.is_empty() {
                                return Err(Ineligible::new(
                                    "nested path update inside Seq element",
                                ));
                            }
                            if ki < 0 || (ki as usize) >= vs.len() {
                                return Err(Ineligible::new(
                                    "const Seq update index out of bounds",
                                ));
                            }
                            let mut out = vs.clone();
                            if let Sym::Const(vv) = val {
                                out[ki as usize] = vv;
                                return Ok(Sym::Const(Value::Seq(out)));
                            }
                            return Err(Ineligible::new("non-const update on const Seq"));
                        }
                        _ => unreachable!(),
                    };
                    if !rest.is_empty() {
                        return Err(Ineligible::new(
                            "nested path update inside Seq element not supported yet",
                        ));
                    }
                    let idx_e = self.sym_to_expr(&k)?;
                    let valid = PExpr::Bin {
                        op: PBinOp::And,
                        lhs: Box::new(PExpr::Bin {
                            op: PBinOp::Ge,
                            lhs: Box::new(idx_e.clone()),
                            rhs: Box::new(PExpr::Int(0)),
                        }),
                        rhs: Box::new(PExpr::Bin {
                            op: PBinOp::Lt,
                            lhs: Box::new(idx_e.clone()),
                            rhs: Box::new(len.clone()),
                        }),
                    };
                    let new_len = PExpr::If {
                        cond: Box::new(valid),
                        then: Box::new(len),
                        otherwise: Box::new(div_zero()),
                    };
                    let mut new_elems = Vec::with_capacity(elems.len());
                    for (i, es) in elems.iter().enumerate() {
                        if let PExpr::Int(ki) = idx_e {
                            new_elems.push(if ki == i as i64 { val.clone() } else { es.clone() });
                        } else {
                            let cond = PExpr::Bin {
                                op: PBinOp::Eq,
                                lhs: Box::new(idx_e.clone()),
                                rhs: Box::new(PExpr::Int(i as i64)),
                            };
                            new_elems.push(self.lower_if_sym(&cond, &val, es, elem_ty)?);
                        }
                    }
                    return Ok(Sym::Seq { elem_ty, len: new_len, elems: new_elems });
                }
                // A chain of constant writes stays canonical after each insertion. Dynamic
                // writes can raise errors even when overwritten and must not be folded away.
                if let Sym::Const(Value::Map(mut entries)) = base {
                    let (Sym::Const(key), Sym::Const(value), []) = (k, val, rest) else {
                        return Err(Ineligible::new("dynamic or nested update on constant map"));
                    };
                    match entries.binary_search_by(|(k, _)| crate::layout::cmp_value(k, &key)) {
                        Ok(i) => entries[i].1 = value,
                        Err(i) => entries.insert(i, (key, value)),
                    }
                    return Ok(Sym::Const(Value::Map(entries)));
                }
                // Map comprehension / literal update: `MapOf.update(k, v)`.
                if let Sym::MapOf { key_ty, keys, mut entries } = base {
                    let idx_expr = self.key_index_expr(&keys, key_ty, &k)?;
                    if let PExpr::Int(ki) = idx_expr {
                        if ki < 0 || (ki as usize) >= keys.len() {
                            return Err(Ineligible::new("MapOf update key out of domain"));
                        }
                        let old = entries[ki as usize].clone();
                        entries[ki as usize] = self.apply_update(old, rest, val, env, depth)?;
                        return Ok(Sym::MapOf { key_ty, keys, entries });
                    }
                    if !rest.is_empty() {
                        return Err(Ineligible::new(
                            "nested path update inside MapOf requires static key",
                        ));
                    }
                    let val_ty = self.program.tys.iter().position(|_| false).map(|_| key_ty); // derive val_ty from keys/entries? Look up via entry!
                    let _ = val_ty;
                    return Err(Ineligible::new("runtime key update on MapOf not supported yet"));
                }
                let (key_ty, keys, ir_ty) = match &base {
                    Sym::Slice {
                        ty:
                            PackedTy::TotalMap { key_ty, keys, .. }
                            | PackedTy::PartialMap { key_ty, keys, .. },
                        ir_ty,
                        ..
                    } => (*key_ty, keys.clone(), *ir_ty),
                    Sym::MapUpd { base: inner, ir_ty, .. } => {
                        let (kt, ks) = extract_map_keys(inner)?;
                        (kt, ks, *ir_ty)
                    }
                    other => return Err(Ineligible::new(format!("map update on {other:?}"))),
                };
                let idx_expr = self.key_index_expr(&keys, key_ty, &k)?;
                let op = if rest.is_empty() {
                    MapOp::Set(idx_expr, val)
                } else if let PExpr::Int(ki) = idx_expr {
                    if ki < 0 || (ki as usize) >= keys.len() {
                        return Err(Ineligible::new("static nested map index out of range"));
                    }
                    let old_elem = self.elem_of_map_sym(&base, ki as usize, &keys[ki as usize])?;
                    let new_val = self.apply_update(old_elem, rest, val, env, depth)?;
                    MapOp::Set(PExpr::Int(ki), new_val)
                } else {
                    let is_total = matches!(
                        &base,
                        Sym::Slice { ty: PackedTy::TotalMap { .. }, .. }
                    ) || matches!(
                        &base,
                        Sym::MapUpd { base: inner, .. }
                            if matches!(inner.as_ref(), Sym::Slice { ty: PackedTy::TotalMap { .. }, .. })
                    );
                    if !is_total || keys.len() > 16 {
                        return Err(Ineligible::new(
                            "nested path update inside map entry requires static key",
                        ));
                    }
                    let mut per_key = Vec::with_capacity(keys.len());
                    for (ki, dk) in keys.iter().enumerate() {
                        let old_elem = self.elem_of_map_sym(&base, ki, dk)?;
                        let new_elem =
                            self.apply_update(old_elem, rest, val.clone(), env, depth)?;
                        per_key.push(new_elem);
                    }
                    MapOp::SetDynNested { index: idx_expr, per_key }
                };
                match base {
                    Sym::MapUpd { base: inner, mut updates, ir_ty } => {
                        updates.push((op, String::new()));
                        Ok(Sym::MapUpd { base: inner, updates, ir_ty })
                    }
                    other => Ok(Sym::MapUpd {
                        base: Box::new(other),
                        updates: vec![(op, String::new())],
                        ir_ty,
                    }),
                }
            }
            PathStep::Component(_) => {
                Err(Ineligible::new("tuple component update not supported on GPU yet"))
            }
        }
    }

    fn key_index_expr(
        &mut self,
        keys: &[Value],
        key_ty: Ty,
        key: &Sym,
    ) -> Result<PExpr, Ineligible> {
        if let Sym::Const(kv) = key {
            return match keys.iter().position(|dk| dk == kv) {
                Some(i) => Ok(PExpr::Int(i as i64)),
                None => Ok(PExpr::Int(-1)),
            };
        }
        match self.program.ty(key_ty) {
            Type::Bool => self.sym_to_expr(key),
            Type::Def(id) => match &self.program.def(*id).kind {
                TypeDefKind::Atoms(_) => self.sym_to_expr(key),
                TypeDefKind::Variant(ctors) if ctors.iter().all(|c| c.fields.is_empty()) => {
                    self.sym_to_expr(key)
                }
                TypeDefKind::Struct(fields) => {
                    if let Ok(syms) = (0..fields.len())
                        .map(|i| self.field_of_struct_sym(key, i))
                        .collect::<Result<Vec<_>, _>>()
                    {
                        let ftys: Vec<Ty> = fields.iter().map(|f| f.ty).collect();
                        return self.composite_domain_index(&ftys, &syms);
                    }
                    self.packed_domain_lookup(keys, key_ty, key)
                }
                _ => self.packed_domain_lookup(keys, key_ty, key),
            },
            Type::Range { lo, .. } => {
                let lo_v = const_int(self.consts, *lo)?;
                let ke = self.sym_to_expr(key)?;
                if lo_v == 0 {
                    Ok(ke)
                } else {
                    Ok(PExpr::Bin {
                        op: PBinOp::Sub,
                        lhs: Box::new(ke),
                        rhs: Box::new(PExpr::Int(lo_v)),
                    })
                }
            }
            Type::Tuple(tys) => {
                let tys_owned = tys.clone();
                if let Ok(syms) = (0..tys_owned.len())
                    .map(|i| self.field_of_struct_sym(key, i))
                    .collect::<Result<Vec<_>, _>>()
                {
                    return self.composite_domain_index(&tys_owned, &syms);
                }
                self.packed_domain_lookup(keys, key_ty, key)
            }
            other => Err(Ineligible::new(format!("dynamic map index on key type {other:?}"))),
        }
    }

    /// Computes the exact canonical lexicographic Cartesian-product index of a Struct or Tuple
    /// in O(#fields) arithmetic ops (matching `finite_domain` order), returning `-1` if any field
    /// is outside its domain.
    fn composite_domain_index(&mut self, tys: &[Ty], syms: &[Sym]) -> Result<PExpr, Ineligible> {
        let mut acc = PExpr::Int(0);
        let mut any_bad: Option<PExpr> = None;
        for (t, s) in tys.iter().zip(syms) {
            let fdom = finite_domain(self.program, self.consts, *t, MAX_BITSET_ELEMS)?;
            let flen = fdom.len() as i64;
            if flen == 0 {
                return Ok(PExpr::Int(-1));
            }
            let fi = self.key_index_expr(&fdom, *t, s)?;
            if let PExpr::Int(k) = fi {
                if k < 0 || k >= flen {
                    return Ok(PExpr::Int(-1));
                }
                acc = match acc {
                    PExpr::Int(a) => PExpr::Int(a * flen + k),
                    other => PExpr::Bin {
                        op: PBinOp::Add,
                        lhs: Box::new(PExpr::Bin {
                            op: PBinOp::Mul,
                            lhs: Box::new(other),
                            rhs: Box::new(PExpr::Int(flen)),
                        }),
                        rhs: Box::new(PExpr::Int(k)),
                    },
                };
            } else {
                let bad = match int_bounds(&fi) {
                    Some((lo, hi)) if lo >= 0 && hi < flen => None,
                    _ => Some(PExpr::Bin {
                        op: PBinOp::Or,
                        lhs: Box::new(PExpr::Bin {
                            op: PBinOp::Lt,
                            lhs: Box::new(fi.clone()),
                            rhs: Box::new(PExpr::Int(0)),
                        }),
                        rhs: Box::new(PExpr::Bin {
                            op: PBinOp::Ge,
                            lhs: Box::new(fi.clone()),
                            rhs: Box::new(PExpr::Int(flen)),
                        }),
                    }),
                };
                if let Some(b) = bad {
                    any_bad = Some(match any_bad {
                        None => b,
                        Some(prev) => {
                            PExpr::Bin { op: PBinOp::Or, lhs: Box::new(prev), rhs: Box::new(b) }
                        }
                    });
                }
                acc = match acc {
                    PExpr::Int(0) => fi,
                    PExpr::Int(a) => PExpr::Bin {
                        op: PBinOp::Add,
                        lhs: Box::new(PExpr::Int(a * flen)),
                        rhs: Box::new(fi),
                    },
                    other => PExpr::Bin {
                        op: PBinOp::Add,
                        lhs: Box::new(PExpr::Bin {
                            op: PBinOp::Mul,
                            lhs: Box::new(other),
                            rhs: Box::new(PExpr::Int(flen)),
                        }),
                        rhs: Box::new(fi),
                    },
                };
            }
        }
        Ok(match any_bad {
            None => acc,
            Some(b) => PExpr::If {
                cond: Box::new(b),
                then: Box::new(PExpr::Int(-1)),
                otherwise: Box::new(acc),
            },
        })
    }

    /// Converts any `Set<T>` symbolic value (<= 512 bits) into its `ceil(dom.len() / 64)` 64-bit chunks
    /// plus a sound `possible` upper-bound bitmask per chunk.
    #[allow(clippy::type_complexity)]
    fn sym_as_set_chunks(
        &self,
        sym: &Sym,
        set_ty: Ty,
        check_oos: bool,
    ) -> Result<(Ty, Vec<Value>, Vec<PExpr>, Vec<u64>), Ineligible> {
        let Type::Set(elem_ty) = self.program.ty(set_ty) else {
            return Err(Ineligible::new("expected Set type"));
        };
        match sym {
            Sym::WideSet { elem_ty, domain, chunks, possible, .. } => {
                Ok((*elem_ty, domain.clone(), chunks.clone(), possible.clone()))
            }
            Sym::Slice {
                which,
                bit_offset,
                ty: PackedTy::BitSet { elem_ty, domain, bits },
                ..
            } => {
                let n_chunks = (*bits as usize).div_ceil(64).max(1);
                let mut chunks = Vec::with_capacity(n_chunks);
                let mut possible = Vec::with_capacity(n_chunks);
                let mut rem = *bits;
                for ci in 0..n_chunks {
                    let cb = rem.min(64);
                    chunks.push(PExpr::Read {
                        which: *which,
                        bit_offset: bit_offset + (ci as u32) * 64,
                        kind: ScalarKind::BitSet64 { bits: cb },
                    });
                    possible.push(if cb == 64 { u64::MAX } else { (1u64 << cb) - 1 });
                    rem = rem.saturating_sub(cb);
                }
                Ok((*elem_ty, domain.clone(), chunks, possible))
            }
            Sym::Expr(e, _) => {
                let dom = finite_domain(self.program, self.consts, *elem_ty, 64)?;
                let poss = chunks_possible_masks(std::slice::from_ref(e), dom.len());
                Ok((*elem_ty, dom, vec![e.clone()], poss))
            }
            Sym::Const(Value::Set(vals)) => {
                let dom = finite_domain(self.program, self.consts, *elem_ty, MAX_BITSET_ELEMS)?;
                let n_chunks = dom.len().div_ceil(64).max(1);
                let mut masks = vec![0u64; n_chunks];
                let mut has_oos = false;
                for v in vals {
                    if let Some(i) = dom.iter().position(|d| d == v) {
                        masks[i / 64] |= 1u64 << ((i % 64) as u32);
                    } else {
                        has_oos = true;
                    }
                }
                let possible = masks.clone();
                let mut chunks: Vec<PExpr> = masks.into_iter().map(PExpr::Bits).collect();
                if has_oos && check_oos {
                    chunks[0] = PExpr::BitSingleton {
                        idx: Box::new(PExpr::Int(-1)),
                        domain_len: dom.len().min(64) as u32,
                    };
                }
                Ok((*elem_ty, dom, chunks, possible))
            }
            other => Err(Ineligible::new(format!("cannot convert {other:?} to Set bitset chunks"))),
        }
    }

    /// ORs a single (static or runtime) element index `idx` (optionally guarded by `cond`) into
    /// multi-word 64-bit `chunks`, preserving `RANGE_VIOL` for out-of-domain indices.
    fn or_singleton_into_chunks(
        &mut self,
        chunks: &mut [PExpr],
        dom_len: usize,
        idx: PExpr,
        cond: Option<PExpr>,
    ) {
        if let PExpr::Int(k) = idx {
            if k < 0 || (k as usize) >= dom_len {
                let bad = PExpr::BitSingleton {
                    idx: Box::new(PExpr::Int(-1)),
                    domain_len: dom_len.min(64) as u32,
                };
                let contrib = match cond {
                    None => bad,
                    Some(c) => PExpr::If {
                        cond: Box::new(c),
                        then: Box::new(bad),
                        otherwise: Box::new(PExpr::Bits(0)),
                    },
                };
                chunks[0] = pexpr_bitor(chunks[0].clone(), contrib);
            } else {
                let ci = (k as usize) / 64;
                let bit = PExpr::Bits(1u64 << (((k as usize) % 64) as u32));
                let contrib = match cond {
                    None => bit,
                    Some(c) => PExpr::If {
                        cond: Box::new(c),
                        then: Box::new(bit),
                        otherwise: Box::new(PExpr::Bits(0)),
                    },
                };
                chunks[ci] = pexpr_bitor(chunks[ci].clone(), contrib);
            }
            return;
        }
        if chunks.len() == 1 {
            let one = PExpr::BitSingleton { idx: Box::new(idx), domain_len: dom_len as u32 };
            let contrib = match cond {
                None => one,
                Some(c) => PExpr::If {
                    cond: Box::new(c),
                    then: Box::new(one),
                    otherwise: Box::new(PExpr::Bits(0)),
                },
            };
            chunks[0] = pexpr_bitor(chunks[0].clone(), contrib);
            return;
        }
        // Multi-word runtime index: check bounds once on chunk 0, and select the matching chunk!
        let bounds_opt = int_bounds(&idx);
        let needs_range_check =
            !matches!(bounds_opt, Some((lo, hi)) if lo >= 0 && (hi as usize) < dom_len);
        for (ci, chunk) in chunks.iter_mut().enumerate() {
            let lo = (ci * 64) as i64;
            let cbits = (dom_len - ci * 64).min(64) as u32;
            let hi = lo + i64::from(cbits);
            if let Some((b_lo, b_hi)) = bounds_opt
                && (b_hi < lo || b_lo >= hi)
                && !(ci == 0 && needs_range_check)
            {
                continue;
            }
            let ivar = self.alloc_var();
            let in_c = PExpr::Bin {
                op: PBinOp::And,
                lhs: Box::new(PExpr::Bin {
                    op: PBinOp::Ge,
                    lhs: Box::new(PExpr::Var(ivar)),
                    rhs: Box::new(PExpr::Int(lo)),
                }),
                rhs: Box::new(PExpr::Bin {
                    op: PBinOp::Lt,
                    lhs: Box::new(PExpr::Var(ivar)),
                    rhs: Box::new(PExpr::Int(hi)),
                }),
            };
            let local_idx = if lo == 0 {
                PExpr::Var(ivar)
            } else {
                PExpr::Bin {
                    op: PBinOp::Sub,
                    lhs: Box::new(PExpr::Var(ivar)),
                    rhs: Box::new(PExpr::Int(lo)),
                }
            };
            let hit = PExpr::BitSingleton { idx: Box::new(local_idx), domain_len: cbits };
            let else_branch = if ci == 0 && needs_range_check {
                let oos = PExpr::Bin {
                    op: PBinOp::Or,
                    lhs: Box::new(PExpr::Bin {
                        op: PBinOp::Lt,
                        lhs: Box::new(PExpr::Var(ivar)),
                        rhs: Box::new(PExpr::Int(0)),
                    }),
                    rhs: Box::new(PExpr::Bin {
                        op: PBinOp::Ge,
                        lhs: Box::new(PExpr::Var(ivar)),
                        rhs: Box::new(PExpr::Int(dom_len as i64)),
                    }),
                };
                PExpr::If {
                    cond: Box::new(oos),
                    then: Box::new(PExpr::BitSingleton {
                        idx: Box::new(PExpr::Int(-1)),
                        domain_len: cbits,
                    }),
                    otherwise: Box::new(PExpr::Bits(0)),
                }
            } else {
                PExpr::Bits(0)
            };
            let body = PExpr::If {
                cond: Box::new(in_c),
                then: Box::new(hit),
                otherwise: Box::new(else_branch),
            };
            let let_e = PExpr::Let { var: ivar, val: Box::new(idx.clone()), body: Box::new(body) };
            let contrib = match &cond {
                None => let_e,
                Some(c) => PExpr::If {
                    cond: Box::new(c.clone()),
                    then: Box::new(let_e),
                    otherwise: Box::new(PExpr::Bits(0)),
                },
            };
            *chunk = pexpr_bitor(chunk.clone(), contrib);
        }
    }

    /// Maps a runtime `<= 32`-bit packed composite (`Variant` with payloads, `Struct`, `Tuple`)
    /// to its exact canonical index `0..keys.len()` (or `-1` if not in `keys`) (P0-Q).
    fn packed_domain_lookup(
        &mut self,
        keys: &[Value],
        key_ty: Ty,
        key: &Sym,
    ) -> Result<PExpr, Ineligible> {
        let mut has_int = false;
        let mut has_seq = false;
        let pty = plan_ty(
            self.program,
            self.consts,
            key_ty,
            self.layout.default_int_hint,
            self.layout.seq_cap,
            false,
            &mut has_int,
            &mut has_seq,
        )?;
        if pty.bits() > 32 {
            return Err(Ineligible::new(format!(
                "runtime key lookup on >32-bit packed type ({} bits)",
                pty.bits()
            )));
        }
        let ke = self.sym_to_expr_typed(key, key_ty)?;
        let kvar = self.alloc_var();
        let mut chain = PExpr::Int(-1);
        for (i, dk) in keys.iter().enumerate().rev() {
            let mut buf = [0u32; 1];
            pack_value(&mut buf, 0, &pty, dk)
                .map_err(|e| Ineligible::new(format!("pack domain key: {e:?}")))?;
            chain = PExpr::If {
                cond: Box::new(PExpr::Bin {
                    op: PBinOp::Eq,
                    lhs: Box::new(PExpr::Var(kvar)),
                    rhs: Box::new(PExpr::Int(i64::from(buf[0]))),
                }),
                then: Box::new(PExpr::Int(i as i64)),
                otherwise: Box::new(chain),
            };
        }
        Ok(PExpr::Let { var: kvar, val: Box::new(ke), body: Box::new(chain) })
    }

    fn sym_to_expr_typed(&self, sym: &Sym, ir_ty: Ty) -> Result<PExpr, Ineligible> {
        match sym {
            Sym::WideSet { domain, chunks, possible, .. } => {
                if let Type::Set(elem_ty) = self.program.ty(ir_ty) {
                    let target_dom = finite_domain(self.program, self.consts, *elem_ty, 64)?;
                    if domain == &target_dom && chunks.len() == 1 {
                        return Ok(chunks[0].clone());
                    }
                    let mut out = PExpr::Bits(0);
                    let mut used_chunk = vec![false; chunks.len()];
                    for (bi, bv) in domain.iter().enumerate() {
                        let ci = bi / 64;
                        let bit = 1u64 << ((bi % 64) as u32);
                        if (possible[ci] & bit) == 0 {
                            continue;
                        }
                        used_chunk[ci] = true;
                        let present = PExpr::Bin {
                            op: PBinOp::Ne,
                            lhs: Box::new(PExpr::Bin {
                                op: PBinOp::BitAnd,
                                lhs: Box::new(chunks[ci].clone()),
                                rhs: Box::new(PExpr::Bits(bit)),
                            }),
                            rhs: Box::new(PExpr::Bits(0)),
                        };
                        let mapped = if let Some(ti) = target_dom.iter().position(|d| d == bv) {
                            PExpr::Bits(1u64 << (ti as u32))
                        } else {
                            PExpr::BitSingleton {
                                idx: Box::new(PExpr::Int(-1)),
                                domain_len: target_dom.len() as u32,
                            }
                        };
                        out = pexpr_bitor(
                            out,
                            PExpr::If {
                                cond: Box::new(present),
                                then: Box::new(mapped),
                                otherwise: Box::new(PExpr::Bits(0)),
                            },
                        );
                    }
                    // Soundness: evaluate any fallible chunk whose bits were all pruned by
                    // `possible[ci] == 0` (e.g. `if (1/0 == 0) { {} } else { {} }`) via
                    // `(chunk & 0) | out` so runtime errors are never swallowed.
                    for (ci, chunk) in chunks.iter().enumerate().rev() {
                        if !used_chunk[ci] && !pexpr_is_total(chunk) {
                            let force = PExpr::Bin {
                                op: PBinOp::BitAnd,
                                lhs: Box::new(chunk.clone()),
                                rhs: Box::new(PExpr::Bits(0)),
                            };
                            out = PExpr::Bin {
                                op: PBinOp::BitOr,
                                lhs: Box::new(force),
                                rhs: Box::new(out),
                            };
                        }
                    }
                    return Ok(out);
                }
            }
            Sym::Const(Value::Set(vals)) => {
                if let Type::Set(elem_ty) = self.program.ty(ir_ty) {
                    let dom = finite_domain(self.program, self.consts, *elem_ty, 64)?;
                    let mut bits = 0u64;
                    for v in vals {
                        if let Some(i) = dom.iter().position(|d| d == v) {
                            bits |= 1u64 << (i as u32);
                        } else {
                            // Out-of-domain constant element (P0-S residual): trigger RANGE_VIOL
                            // instead of silently dropping the element.
                            return Ok(PExpr::BitSingleton {
                                idx: Box::new(PExpr::Int(-1)),
                                domain_len: dom.len() as u32,
                            });
                        }
                    }
                    return Ok(PExpr::Bits(bits));
                }
            }
            Sym::Const(v @ (Value::Ctor(_, _, _) | Value::Struct(_, _) | Value::Tuple(_))) => {
                let mut has_int = false;
                let mut has_seq = false;
                if let Ok(pty) = plan_ty(
                    self.program,
                    self.consts,
                    ir_ty,
                    self.layout.default_int_hint,
                    self.layout.seq_cap,
                    false,
                    &mut has_int,
                    &mut has_seq,
                ) && pty.bits() <= 32
                    && matches!(
                        pty,
                        PackedTy::Variant { .. } | PackedTy::Struct { .. } | PackedTy::Tuple { .. }
                    )
                {
                    let mut buf = [0u32; 1];
                    pack_value(&mut buf, 0, &pty, v)
                        .map_err(|e| Ineligible::new(format!("pack const composite: {e:?}")))?;
                    return Ok(PExpr::Int(i64::from(buf[0])));
                }
            }
            Sym::Ctor { ctor_idx, args, ir_ty: ctor_ty } => {
                let mut has_int = false;
                let mut has_seq = false;
                let pty = plan_ty(
                    self.program,
                    self.consts,
                    *ctor_ty,
                    self.layout.default_int_hint,
                    self.layout.seq_cap,
                    false,
                    &mut has_int,
                    &mut has_seq,
                )?;
                let PackedTy::Variant { tag_bits, ctors, dense_spans, bits, .. } = pty else {
                    return Err(Ineligible::new("Ctor type is not a payload Variant"));
                };
                if bits > 32 {
                    return Err(Ineligible::new(format!(
                        "payload variant exceeds 32-bit GPU scalar limit ({bits} bits)"
                    )));
                }
                if let Some(spans) = dense_spans {
                    let (base, _card) = spans[*ctor_idx];
                    if args.is_empty() {
                        return Ok(PExpr::Int(i64::from(base)));
                    }
                    let pf = &ctors[*ctor_idx][0];
                    let kind = ScalarKind::from_packed(&pf.ty)?;
                    let pe = self.sym_to_expr_typed(&args[0], pf.ty_id)?;
                    let raw = PExpr::PackBits { parts: vec![(0u32, kind, pe)] };
                    return Ok(if base == 0 {
                        raw
                    } else {
                        PExpr::Bin {
                            op: PBinOp::Add,
                            lhs: Box::new(PExpr::Int(i64::from(base))),
                            rhs: Box::new(raw),
                        }
                    });
                }
                let mut parts = Vec::with_capacity(1 + args.len());
                parts.push((
                    0u32,
                    ScalarKind::Enum { count: ctors.len() as u32, bits: tag_bits },
                    PExpr::Int(*ctor_idx as i64),
                ));
                for (pf, s) in ctors[*ctor_idx].iter().zip(args) {
                    let kind = ScalarKind::from_packed(&pf.ty)?;
                    let pe = self.sym_to_expr_typed(s, pf.ty_id)?;
                    parts.push((pf.bit_offset, kind, pe));
                }
                return Ok(PExpr::PackBits { parts });
            }
            Sym::Struct { fields } => {
                let mut has_int = false;
                let mut has_seq = false;
                if let Ok(pty) = plan_ty(
                    self.program,
                    self.consts,
                    ir_ty,
                    self.layout.default_int_hint,
                    self.layout.seq_cap,
                    false,
                    &mut has_int,
                    &mut has_seq,
                ) && pty.bits() <= 32
                {
                    let pfields = match &pty {
                        PackedTy::Struct { fields: pf, .. } | PackedTy::Tuple { elems: pf, .. } => {
                            pf
                        }
                        _ => &[][..],
                    };
                    if pfields.len() == fields.len() {
                        let mut parts = Vec::with_capacity(fields.len());
                        let mut ok = true;
                        for (pf, s) in pfields.iter().zip(fields) {
                            if let (Ok(kind), Ok(pe)) = (
                                ScalarKind::from_packed(&pf.ty),
                                self.sym_to_expr_typed(s, pf.ty_id),
                            ) {
                                parts.push((pf.bit_offset, kind, pe));
                            } else {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            return Ok(PExpr::PackBits { parts });
                        }
                    }
                }
            }
            _ => {}
        }
        self.sym_to_expr(sym)
    }

    fn lower_if_sym(
        &self,
        cond: &PExpr,
        then: &Sym,
        otherwise: &Sym,
        ty: Ty,
    ) -> Result<Sym, Ineligible> {
        // Identical branches: skip the If, unless the condition can fail (P2-AU).
        let cond_total = pexpr_is_total(cond);
        if let (
            Sym::Slice { which: w1, bit_offset: o1, .. },
            Sym::Slice { which: w2, bit_offset: o2, .. },
        ) = (then, otherwise)
            && cond_total
            && w1 == w2
            && o1 == o2
        {
            return Ok(then.clone());
        }
        if let (Sym::Const(v1), Sym::Const(v2)) = (then, otherwise)
            && cond_total
            && v1 == v2
        {
            return Ok(then.clone());
        }
        // Fast path: scalar (keep Struct / Tuple unpacked so subsequent field reads/updates
        // and P2-AH component-wise equality never hit packed `Sym::Expr`!).
        let is_unpacked_composite = match self.program.ty(ty) {
            Type::Tuple(_) => true,
            Type::Def(id) => matches!(self.program.def(*id).kind, TypeDefKind::Struct(_)),
            _ => false,
        };
        if !is_unpacked_composite
            && let (Ok(tp), Ok(op)) =
                (self.sym_to_expr_typed(then, ty), self.sym_to_expr_typed(otherwise, ty))
        {
            return Ok(Sym::Expr(
                PExpr::If {
                    cond: Box::new(cond.clone()),
                    then: Box::new(tp),
                    otherwise: Box::new(op),
                },
                ty,
            ));
        }
        // Composite pushdown: Map / Struct / Tuple -> pointwise If on leaves!
        match self.program.ty(ty) {
            Type::Map(k, v) => {
                let keys = finite_domain(self.program, self.consts, *k, 64)?;
                let mut entries = Vec::with_capacity(keys.len());
                for (i, kv) in keys.iter().enumerate() {
                    let t_elem = self.elem_of_map_sym(then, i, kv)?;
                    let o_elem = self.elem_of_map_sym(otherwise, i, kv)?;
                    entries.push(self.lower_if_sym(cond, &t_elem, &o_elem, *v)?);
                }
                Ok(Sym::MapOf { key_ty: *k, keys, entries })
            }
            Type::Def(id) => {
                let TypeDefKind::Struct(fields) = &self.program.def(*id).kind else {
                    return Err(Ineligible::new("cannot branch on non-scalar def type on GPU"));
                };
                let mut out_fields = Vec::with_capacity(fields.len());
                for (i, f) in fields.iter().enumerate() {
                    let tf = self.field_of_struct_sym(then, i)?;
                    let of = self.field_of_struct_sym(otherwise, i)?;
                    out_fields.push(self.lower_if_sym(cond, &tf, &of, f.ty)?);
                }
                Ok(Sym::Struct { fields: out_fields })
            }
            Type::Tuple(tys) => {
                let mut out_fields = Vec::with_capacity(tys.len());
                for (i, t) in tys.iter().enumerate() {
                    let tf = self.field_of_struct_sym(then, i)?;
                    let of = self.field_of_struct_sym(otherwise, i)?;
                    out_fields.push(self.lower_if_sym(cond, &tf, &of, *t)?);
                }
                Ok(Sym::Struct { fields: out_fields })
            }
            Type::Seq(elem_ty) => {
                let (_, t_len, t_elems) = self.sym_as_seq(then, ty)?;
                let (_, o_len, o_elems) = self.sym_as_seq(otherwise, ty)?;
                let new_len = PExpr::If {
                    cond: Box::new(cond.clone()),
                    then: Box::new(t_len),
                    otherwise: Box::new(o_len),
                };
                let max_n = t_elems.len().max(o_elems.len());
                let mut new_elems = Vec::with_capacity(max_n);
                for i in 0..max_n {
                    match (t_elems.get(i), o_elems.get(i)) {
                        (Some(te), Some(oe)) => {
                            new_elems.push(self.lower_if_sym(cond, te, oe, *elem_ty)?);
                        }
                        (Some(te), None) => new_elems.push(te.clone()),
                        (None, Some(oe)) => new_elems.push(oe.clone()),
                        (None, None) => unreachable!(),
                    }
                }
                Ok(Sym::Seq { elem_ty: *elem_ty, len: new_len, elems: new_elems })
            }
            Type::Set(elem_ty) => {
                if let (Sym::Const(Value::Set(tv)), Sym::Const(Value::Set(ov))) = (then, otherwise)
                {
                    let mut merged = tv.clone();
                    merged.extend(ov.iter().cloned());
                    let Value::Set(dom) = canonical_set(merged) else { unreachable!() };
                    if dom.len() <= MAX_BITSET_ELEMS {
                        let n_chunks = dom.len().div_ceil(64).max(1);
                        let mut t_masks = vec![0u64; n_chunks];
                        let mut o_masks = vec![0u64; n_chunks];
                        for (i, v) in dom.iter().enumerate() {
                            let ci = i / 64;
                            let bit = 1u64 << ((i % 64) as u32);
                            if tv.binary_search_by(|x| crate::layout::cmp_value(x, v)).is_ok() {
                                t_masks[ci] |= bit;
                            }
                            if ov.binary_search_by(|x| crate::layout::cmp_value(x, v)).is_ok() {
                                o_masks[ci] |= bit;
                            }
                        }
                        let chunks = t_masks
                            .iter()
                            .zip(o_masks.iter())
                            .map(|(&tm, &om)| {
                                if tm == om && cond_total {
                                    PExpr::Bits(tm)
                                } else {
                                    PExpr::If {
                                        cond: Box::new(cond.clone()),
                                        then: Box::new(PExpr::Bits(tm)),
                                        otherwise: Box::new(PExpr::Bits(om)),
                                    }
                                }
                            })
                            .collect();
                        let possible =
                            t_masks.iter().zip(o_masks.iter()).map(|(&a, &b)| a | b).collect();
                        return Ok(Sym::WideSet {
                            elem_ty: *elem_ty,
                            domain: dom,
                            chunks,
                            possible,
                            ir_ty: ty,
                        });
                    }
                }
                let (et, dom, t_chunks, t_poss) = self.sym_as_set_chunks(then, ty, true)?;
                let (_, odom, o_chunks, o_poss) = self.sym_as_set_chunks(otherwise, ty, true)?;
                if dom != odom {
                    return Err(Ineligible::new("if branches have incompatible set domains"));
                }
                let chunks = t_chunks
                    .into_iter()
                    .zip(o_chunks)
                    .map(|(tc, oc)| PExpr::If {
                        cond: Box::new(cond.clone()),
                        then: Box::new(tc),
                        otherwise: Box::new(oc),
                    })
                    .collect();
                let possible = t_poss.into_iter().zip(o_poss).map(|(a, b)| a | b).collect();
                Ok(Sym::WideSet { elem_ty: et, domain: dom, chunks, possible, ir_ty: ty })
            }
            _ => Err(Ineligible::new(format!("cannot branch on composite type {ty:?}"))),
        }
    }

    fn index_map_sym_static(&self, map: &Sym, idx: usize) -> Result<Sym, Ineligible> {
        match map {
            Sym::Slice {
                which,
                bit_offset,
                ty: PackedTy::TotalMap { val_ty, val, stride_bits, .. },
                ..
            } => Ok(Sym::Slice {
                which: *which,
                bit_offset: bit_offset + (idx as u32) * stride_bits,
                ty: (**val).clone(),
                ir_ty: *val_ty,
            }),
            Sym::MapUpd { base, updates, .. } => {
                for (op, _) in updates.iter().rev() {
                    match op {
                        MapOp::Set(PExpr::Int(ui), vs) => {
                            if *ui == idx as i64 {
                                return Ok(vs.clone());
                            }
                        }
                        _ => {
                            return Err(Ineligible::new("static index across dynamic map update"));
                        }
                    }
                }
                self.index_map_sym_static(base, idx)
            }
            Sym::MapOf { entries, .. } => Ok(entries[idx].clone()),
            other => Err(Ineligible::new(format!("cannot statically index {other:?}"))),
        }
    }

    fn lower_eq(&mut self, l: &Sym, r: &Sym, ty: Ty) -> Result<PExpr, Ineligible> {
        if matches!(l, Sym::SetElems { .. }) || matches!(r, Sym::SetElems { .. }) {
            return self.int_literal_relation(l, r, true);
        }
        // Soundness (P0-S residual): comparing a runtime `Set<T>` against a constant set that
        // contains an element outside `T`'s domain is always `false`, NOT a range violation!
        if let Type::Set(elem_ty) = self.program.ty(ty)
            && let Ok(dom) = finite_domain(self.program, self.consts, *elem_ty, MAX_BITSET_ELEMS)
        {
            if let Sym::Const(Value::Set(vals)) = l
                && vals.iter().any(|v| !dom.iter().any(|d| d == v))
            {
                return Ok(PExpr::Bool(false));
            }
            if let Sym::Const(Value::Set(vals)) = r
                && vals.iter().any(|v| !dom.iter().any(|d| d == v))
            {
                return Ok(PExpr::Bool(false));
            }
        }
        // Soundness (P2-AH): compare Tuple / Struct / Variant component-by-component BEFORE
        // packing via `sym_to_expr_typed`, so runtime/const out-of-domain components evaluate
        // `==` to `false` instead of raising a `PackBits` range-check fault!
        match self.program.ty(ty) {
            Type::Tuple(tys) if !matches!((l, r), (Sym::Expr(..), Sym::Expr(..))) => {
                let mut acc: Option<PExpr> = None;
                for (i, t) in tys.iter().enumerate() {
                    let le = self.field_of_struct_sym(l, i)?;
                    let re = self.field_of_struct_sym(r, i)?;
                    let eq_i = self.lower_eq(&le, &re, *t)?;
                    acc = Some(match acc {
                        None => eq_i,
                        Some(prev) => {
                            PExpr::Bin { op: PBinOp::And, lhs: Box::new(prev), rhs: Box::new(eq_i) }
                        }
                    });
                }
                return Ok(acc.unwrap_or(PExpr::Bool(true)));
            }
            Type::Def(id) => match &self.program.def(*id).kind {
                TypeDefKind::Struct(fields)
                    if !matches!((l, r), (Sym::Expr(..), Sym::Expr(..))) =>
                {
                    let mut acc: Option<PExpr> = None;
                    for (i, f) in fields.iter().enumerate() {
                        let le = self.field_of_struct_sym(l, i)?;
                        let re = self.field_of_struct_sym(r, i)?;
                        let eq_i = self.lower_eq(&le, &re, f.ty)?;
                        acc = Some(match acc {
                            None => eq_i,
                            Some(prev) => PExpr::Bin {
                                op: PBinOp::And,
                                lhs: Box::new(prev),
                                rhs: Box::new(eq_i),
                            },
                        });
                    }
                    return Ok(acc.unwrap_or(PExpr::Bool(true)));
                }
                TypeDefKind::Variant(ctors)
                    if ctors.iter().any(|c| !c.fields.is_empty())
                        && (matches!(l, Sym::Ctor { .. } | Sym::Const(Value::Ctor(..)))
                            || matches!(r, Sym::Ctor { .. } | Sym::Const(Value::Ctor(..)))) =>
                {
                    return self.lower_variant_eq(l, r, ty, ctors);
                }
                _ => {}
            },
            _ => {}
        }
        if let (Ok(le), Ok(re)) = (self.sym_to_expr_typed(l, ty), self.sym_to_expr_typed(r, ty)) {
            return Ok(PExpr::Bin { op: PBinOp::Eq, lhs: Box::new(le), rhs: Box::new(re) });
        }
        match self.program.ty(ty) {
            Type::Set(_) => {
                let (_, ldom, lc, _) = self.sym_as_set_chunks(l, ty, false)?;
                let (_, rdom, rc, _) = self.sym_as_set_chunks(r, ty, false)?;
                if ldom != rdom {
                    return Err(Ineligible::new("set equality between incompatible domains"));
                }
                // Soundness (P0-U): evaluate all fallible chunks before short-circuiting `And`.
                let mut bound_lets = Vec::new();
                let mut lbound = Vec::with_capacity(lc.len());
                for c in lc {
                    if !pexpr_is_total(&c) {
                        let v = self.alloc_var();
                        bound_lets.push((v, c));
                        lbound.push(PExpr::Var(v));
                    } else {
                        lbound.push(c);
                    }
                }
                let mut rbound = Vec::with_capacity(rc.len());
                for c in rc {
                    if !pexpr_is_total(&c) {
                        let v = self.alloc_var();
                        bound_lets.push((v, c));
                        rbound.push(PExpr::Var(v));
                    } else {
                        rbound.push(c);
                    }
                }
                let mut acc: Option<PExpr> = None;
                for (a, b) in lbound.into_iter().zip(rbound) {
                    let eq_i = PExpr::Bin { op: PBinOp::Eq, lhs: Box::new(a), rhs: Box::new(b) };
                    acc = Some(match acc {
                        None => eq_i,
                        Some(prev) => {
                            PExpr::Bin { op: PBinOp::And, lhs: Box::new(prev), rhs: Box::new(eq_i) }
                        }
                    });
                }
                let mut body = acc.unwrap_or(PExpr::Bool(true));
                for (v, val) in bound_lets.into_iter().rev() {
                    body = PExpr::Let { var: v, val: Box::new(val), body: Box::new(body) };
                }
                Ok(body)
            }
            Type::Map(k, v) => {
                let keys = finite_domain(self.program, self.consts, *k, 64)?;
                let mut acc: Option<PExpr> = None;
                for (i, kv) in keys.iter().enumerate() {
                    let le = self.elem_of_map_sym(l, i, kv)?;
                    let re = self.elem_of_map_sym(r, i, kv)?;
                    let eq_i = self.lower_eq(&le, &re, *v)?;
                    acc = Some(match acc {
                        None => eq_i,
                        Some(prev) => {
                            PExpr::Bin { op: PBinOp::And, lhs: Box::new(prev), rhs: Box::new(eq_i) }
                        }
                    });
                }
                Ok(acc.unwrap_or(PExpr::Bool(true)))
            }
            Type::Def(id) => {
                let TypeDefKind::Struct(fields) = &self.program.def(*id).kind else {
                    return Err(Ineligible::new("cannot compare non-scalar def type on GPU"));
                };
                let mut acc: Option<PExpr> = None;
                for (i, f) in fields.iter().enumerate() {
                    let le = self.field_of_struct_sym(l, i)?;
                    let re = self.field_of_struct_sym(r, i)?;
                    let eq_i = self.lower_eq(&le, &re, f.ty)?;
                    acc = Some(match acc {
                        None => eq_i,
                        Some(prev) => {
                            PExpr::Bin { op: PBinOp::And, lhs: Box::new(prev), rhs: Box::new(eq_i) }
                        }
                    });
                }
                Ok(acc.unwrap_or(PExpr::Bool(true)))
            }
            Type::Tuple(tys) => {
                let mut acc: Option<PExpr> = None;
                for (i, t) in tys.iter().enumerate() {
                    let le = self.field_of_struct_sym(l, i)?;
                    let re = self.field_of_struct_sym(r, i)?;
                    let eq_i = self.lower_eq(&le, &re, *t)?;
                    acc = Some(match acc {
                        None => eq_i,
                        Some(prev) => {
                            PExpr::Bin { op: PBinOp::And, lhs: Box::new(prev), rhs: Box::new(eq_i) }
                        }
                    });
                }
                Ok(acc.unwrap_or(PExpr::Bool(true)))
            }
            Type::Seq(elem_ty) => {
                let (_, l_len, l_elems) = self.sym_as_seq(l, ty)?;
                let (_, r_len, r_elems) = self.sym_as_seq(r, ty)?;
                let mut acc = PExpr::Bin {
                    op: PBinOp::Eq,
                    lhs: Box::new(l_len.clone()),
                    rhs: Box::new(r_len.clone()),
                };
                let max_n = l_elems.len().min(r_elems.len());
                for i in 0..max_n {
                    let eq_i = self.lower_eq(&l_elems[i], &r_elems[i], *elem_ty)?;
                    let guarded = PExpr::Bin {
                        op: PBinOp::Implies,
                        lhs: Box::new(PExpr::Bin {
                            op: PBinOp::Lt,
                            lhs: Box::new(PExpr::Int(i as i64)),
                            rhs: Box::new(l_len.clone()),
                        }),
                        rhs: Box::new(eq_i),
                    };
                    acc =
                        PExpr::Bin { op: PBinOp::And, lhs: Box::new(acc), rhs: Box::new(guarded) };
                }
                // If one side has fewer backing slots than the other's runtime length, length > max_n implies unequal.
                if l_elems.len() != r_elems.len() {
                    let bound = PExpr::Bin {
                        op: PBinOp::Le,
                        lhs: Box::new(l_len),
                        rhs: Box::new(PExpr::Int(max_n as i64)),
                    };
                    acc = PExpr::Bin { op: PBinOp::And, lhs: Box::new(acc), rhs: Box::new(bound) };
                }
                Ok(acc)
            }
            _ => Err(Ineligible::new(format!("cannot compare composite values of type {ty:?}"))),
        }
    }

    fn sym_as_seq(&self, sym: &Sym, seq_ty: Ty) -> Result<(Ty, PExpr, Vec<Sym>), Ineligible> {
        let elem_ty = match self.program.ty(seq_ty) {
            Type::Seq(et) => *et,
            _ => return Err(Ineligible::new(format!("expected Seq type, got {seq_ty:?}"))),
        };
        match sym {
            Sym::Seq { elem_ty, len, elems } => Ok((*elem_ty, len.clone(), elems.clone())),
            Sym::Const(Value::Seq(vs)) => Ok((
                elem_ty,
                PExpr::Int(vs.len() as i64),
                vs.iter().map(|v| Sym::Const(v.clone())).collect(),
            )),
            Sym::Slice {
                which,
                bit_offset,
                ty: PackedTy::BoundedSeq { elem_ty, elem, cap, len_bits, stride_bits, .. },
                ..
            } => {
                let len = PExpr::Read {
                    which: *which,
                    bit_offset: *bit_offset,
                    kind: ScalarKind::UnsignedInt { bits: *len_bits },
                };
                let data_base = bit_offset + len_bits;
                let mut elems = Vec::with_capacity(*cap as usize);
                for i in 0..*cap {
                    elems.push(Sym::Slice {
                        which: *which,
                        bit_offset: data_base + i * stride_bits,
                        ty: (**elem).clone(),
                        ir_ty: *elem_ty,
                    });
                }
                Ok((*elem_ty, len, elems))
            }
            other => Err(Ineligible::new(format!("expected Seq sym, got {other:?}"))),
        }
    }

    fn guard_sym(&self, cond: &PExpr, sym: &Sym, ty: Ty) -> Result<Sym, Ineligible> {
        if let Ok(pe) = self.sym_to_expr_typed(sym, ty) {
            return Ok(Sym::Expr(
                PExpr::If {
                    cond: Box::new(cond.clone()),
                    then: Box::new(pe),
                    otherwise: Box::new(div_zero()),
                },
                ty,
            ));
        }
        match self.program.ty(ty) {
            Type::Def(id) => {
                let TypeDefKind::Struct(fields) = &self.program.def(*id).kind else {
                    return Err(Ineligible::new("cannot guard non-scalar def type on GPU"));
                };
                let mut out = Vec::with_capacity(fields.len());
                for (i, f) in fields.iter().enumerate() {
                    let sf = self.field_of_struct_sym(sym, i)?;
                    out.push(self.guard_sym(cond, &sf, f.ty)?);
                }
                Ok(Sym::Struct { fields: out })
            }
            Type::Tuple(tys) => {
                let mut out = Vec::with_capacity(tys.len());
                for (i, t) in tys.iter().enumerate() {
                    let sf = self.field_of_struct_sym(sym, i)?;
                    out.push(self.guard_sym(cond, &sf, *t)?);
                }
                Ok(Sym::Struct { fields: out })
            }
            Type::Seq(_) => {
                let (et, len, elems) = self.sym_as_seq(sym, ty)?;
                Ok(Sym::Seq {
                    elem_ty: et,
                    len: PExpr::If {
                        cond: Box::new(cond.clone()),
                        then: Box::new(len),
                        otherwise: Box::new(div_zero()),
                    },
                    elems,
                })
            }
            Type::Set(_) => {
                let (et, dom, chunks, possible) = self.sym_as_set_chunks(sym, ty, true)?;
                let mut out_chunks = chunks;
                if let Some(first) = out_chunks.first_mut() {
                    *first = PExpr::If {
                        cond: Box::new(cond.clone()),
                        then: Box::new(first.clone()),
                        otherwise: Box::new(div_zero()),
                    };
                }
                Ok(Sym::WideSet {
                    elem_ty: et,
                    domain: dom,
                    chunks: out_chunks,
                    possible,
                    ir_ty: ty,
                })
            }
            _ => Err(Ineligible::new(format!("cannot guard composite value of type {ty:?}"))),
        }
    }

    fn index_seq_sym(
        &mut self,
        elem_ty: Ty,
        len: &PExpr,
        elems: &[Sym],
        idx_sym: &Sym,
    ) -> Result<Sym, Ineligible> {
        if let Sym::Const(Value::Int(k)) = idx_sym {
            if *k < 0 || (*k as usize) >= elems.len() {
                return Ok(Sym::Expr(div_zero(), elem_ty));
            }
            let in_bounds = PExpr::Bin {
                op: PBinOp::Lt,
                lhs: Box::new(PExpr::Int(*k)),
                rhs: Box::new(len.clone()),
            };
            return self.guard_sym(&in_bounds, &elems[*k as usize], elem_ty);
        }
        let idx_e = self.sym_to_expr(idx_sym)?;
        let Some((last, earlier)) = elems.split_last() else {
            return Ok(Sym::Expr(div_zero(), elem_ty));
        };
        let ivar = self.alloc_var();
        let mut chain = last.clone();
        for (i, elem) in earlier.iter().enumerate().rev() {
            let cond = PExpr::Bin {
                op: PBinOp::Eq,
                lhs: Box::new(PExpr::Var(ivar)),
                rhs: Box::new(PExpr::Int(i as i64)),
            };
            chain = self.lower_if_sym(&cond, elem, &chain, elem_ty)?;
        }
        let in_bounds = PExpr::Bin {
            op: PBinOp::And,
            lhs: Box::new(PExpr::Bin {
                op: PBinOp::Ge,
                lhs: Box::new(PExpr::Var(ivar)),
                rhs: Box::new(PExpr::Int(0)),
            }),
            rhs: Box::new(PExpr::Bin {
                op: PBinOp::Lt,
                lhs: Box::new(PExpr::Var(ivar)),
                rhs: Box::new(len.clone()),
            }),
        };
        let guarded = self.guard_sym(&in_bounds, &chain, elem_ty)?;
        Ok(wrap_let_sym(ivar, &idx_e, guarded))
    }

    fn select_seq_unchecked(
        &self,
        elem_ty: Ty,
        elems: &[Sym],
        idx_e: &PExpr,
    ) -> Result<Sym, Ineligible> {
        if let PExpr::Int(k) = idx_e
            && *k >= 0
            && (*k as usize) < elems.len()
        {
            return Ok(elems[*k as usize].clone());
        }
        let Some((last, earlier)) = elems.split_last() else {
            return Err(Ineligible::new("select from empty Seq"));
        };
        let mut chain = last.clone();
        for (i, elem) in earlier.iter().enumerate().rev() {
            let cond = PExpr::Bin {
                op: PBinOp::Eq,
                lhs: Box::new(idx_e.clone()),
                rhs: Box::new(PExpr::Int(i as i64)),
            };
            chain = self.lower_if_sym(&cond, elem, &chain, elem_ty)?;
        }
        Ok(chain)
    }

    fn slice_seq_sym(
        &mut self,
        elem_ty: Ty,
        len: &PExpr,
        elems: &[Sym],
        from_e: &PExpr,
        to_e: &PExpr,
    ) -> Result<Sym, Ineligible> {
        // Exact Spock semantics (rt.rs:657): valid iff `0 <= from && from <= to && to <= len`.
        let fvar = self.alloc_var();
        let tvar = self.alloc_var();
        let lvar = self.alloc_var();
        let c1 = PExpr::Bin {
            op: PBinOp::Ge,
            lhs: Box::new(PExpr::Var(fvar)),
            rhs: Box::new(PExpr::Int(0)),
        };
        let c2 = PExpr::Bin {
            op: PBinOp::Le,
            lhs: Box::new(PExpr::Var(fvar)),
            rhs: Box::new(PExpr::Var(tvar)),
        };
        let c3 = PExpr::Bin {
            op: PBinOp::Le,
            lhs: Box::new(PExpr::Var(tvar)),
            rhs: Box::new(PExpr::Var(lvar)),
        };
        let valid = PExpr::Bin {
            op: PBinOp::And,
            lhs: Box::new(PExpr::Bin { op: PBinOp::And, lhs: Box::new(c1), rhs: Box::new(c2) }),
            rhs: Box::new(c3),
        };
        let new_len = PExpr::Let {
            var: lvar,
            val: Box::new(len.clone()),
            body: Box::new(PExpr::Let {
                var: fvar,
                val: Box::new(from_e.clone()),
                body: Box::new(PExpr::Let {
                    var: tvar,
                    val: Box::new(to_e.clone()),
                    body: Box::new(PExpr::If {
                        cond: Box::new(valid),
                        then: Box::new(PExpr::Bin {
                            op: PBinOp::Sub,
                            lhs: Box::new(PExpr::Var(tvar)),
                            rhs: Box::new(PExpr::Var(fvar)),
                        }),
                        otherwise: Box::new(div_zero()),
                    }),
                }),
            }),
        };
        // Fast path: compile-time constant `from` (e.g. `q.slice(0, i)` and `q.slice(i + 1, q.len())`!).
        if let PExpr::Int(f) = from_e {
            if *f < 0 {
                return Ok(Sym::Seq { elem_ty, len: div_zero(), elems: Vec::new() });
            }
            let fu = *f as usize;
            let mut sliced = if fu < elems.len() { elems[fu..].to_vec() } else { Vec::new() };
            if let PExpr::Int(t) = to_e
                && *t >= *f
            {
                let max_take = (*t - *f) as usize;
                sliced.truncate(max_take);
            }
            return Ok(Sym::Seq { elem_ty, len: new_len, elems: sliced });
        }
        let cap = (self.layout.seq_cap as usize).min(elems.len());
        let mut out_elems = Vec::with_capacity(cap);
        for k in 0..cap {
            let idx = PExpr::Bin {
                op: PBinOp::Add,
                lhs: Box::new(from_e.clone()),
                rhs: Box::new(PExpr::Int(k as i64)),
            };
            out_elems.push(self.select_seq_unchecked(elem_ty, elems, &idx)?);
        }
        Ok(Sym::Seq { elem_ty, len: new_len, elems: out_elems })
    }

    fn concat_seq_syms(
        &mut self,
        elem_ty: Ty,
        a_len: &PExpr,
        a_elems: &[Sym],
        b_len: &PExpr,
        b_elems: &[Sym],
    ) -> Result<Sym, Ineligible> {
        let cap = self.layout.seq_cap as usize;
        let new_len = PExpr::CheckSeqCap {
            len: Box::new(PExpr::Bin {
                op: PBinOp::Add,
                lhs: Box::new(a_len.clone()),
                rhs: Box::new(b_len.clone()),
            }),
            cap: self.layout.seq_cap,
        };
        // Fast path: static `a_len`!
        if let PExpr::Int(la) = a_len
            && *la >= 0
        {
            let lau = (*la as usize).min(cap);
            let mut out = Vec::with_capacity(cap);
            for i in 0..lau {
                if let Some(ae) = a_elems.get(i) {
                    out.push(ae.clone());
                }
            }
            for be in b_elems {
                if out.len() >= cap {
                    break;
                }
                out.push(be.clone());
            }
            return Ok(Sym::Seq { elem_ty, len: new_len, elems: out });
        }
        // Fast path: `a_len` is `Let(..., If(valid, t - f, 1/0))` from `slice(0, const_i)` —
        // check `a_elems.len()`: if `a_elems.len() == k` and `a` was sliced to fixed width `k`
        // (e.g. `q.slice(0, i) ++ q.slice(i + 1, q.len())` where `i` is a constant `0..cap`!):
        let total_slots = cap.min(a_elems.len() + b_elems.len());
        let mut out = Vec::with_capacity(total_slots);
        let lavar = self.alloc_var();
        for k in 0..total_slots {
            let from_a = a_elems.get(k);
            let from_b = if b_elems.is_empty() {
                None
            } else {
                let b_idx = PExpr::Bin {
                    op: PBinOp::Sub,
                    lhs: Box::new(PExpr::Int(k as i64)),
                    rhs: Box::new(PExpr::Var(lavar)),
                };
                Some(self.select_seq_unchecked(elem_ty, b_elems, &b_idx)?)
            };
            let elem = match (from_a, from_b) {
                (Some(ae), Some(be)) => {
                    let cond = PExpr::Bin {
                        op: PBinOp::Lt,
                        lhs: Box::new(PExpr::Int(k as i64)),
                        rhs: Box::new(PExpr::Var(lavar)),
                    };
                    self.lower_if_sym(&cond, ae, &be, elem_ty)?
                }
                (Some(ae), None) => ae.clone(),
                (None, Some(be)) => be,
                (None, None) => continue,
            };
            out.push(wrap_let_sym(lavar, a_len, elem));
        }
        Ok(Sym::Seq { elem_ty, len: new_len, elems: out })
    }

    fn elem_of_map_sym(&self, sym: &Sym, idx: usize, key: &Value) -> Result<Sym, Ineligible> {
        match sym {
            Sym::Const(Value::Map(entries)) => entries
                .iter()
                .find(|(k, _)| k == key)
                .map(|(_, v)| Sym::Const(v.clone()))
                .ok_or_else(|| Ineligible::new("const map missing key in equality")),
            Sym::MapUpd { base, updates, ir_ty } => {
                let Type::Map(_, val_ty) = self.program.ty(*ir_ty) else {
                    return Err(Ineligible::new("MapUpd without Map type"));
                };
                let mut cur = self.elem_of_map_sym(base, idx, key)?;
                for (op, _) in updates {
                    match op {
                        MapOp::Set(PExpr::Int(ui), vs) => {
                            if *ui == idx as i64 {
                                cur = vs.clone();
                            }
                        }
                        MapOp::Set(ui, vs) => {
                            let cond = PExpr::Bin {
                                op: PBinOp::Eq,
                                lhs: Box::new(ui.clone()),
                                rhs: Box::new(PExpr::Int(idx as i64)),
                            };
                            cur = self.lower_if_sym(&cond, vs, &cur, *val_ty)?;
                        }
                        MapOp::Remove(_) => {
                            return Err(Ineligible::new("Remove inside MapUpd element access"));
                        }
                        MapOp::SetDynNested { index, per_key } => {
                            let cond = PExpr::Bin {
                                op: PBinOp::Eq,
                                lhs: Box::new(index.clone()),
                                rhs: Box::new(PExpr::Int(idx as i64)),
                            };
                            cur = self.lower_if_sym(&cond, &per_key[idx], &cur, *val_ty)?;
                        }
                    }
                }
                Ok(cur)
            }
            _ => self.index_map_sym_static(sym, idx),
        }
    }

    fn field_of_struct_sym(&self, sym: &Sym, idx: usize) -> Result<Sym, Ineligible> {
        match sym {
            Sym::State(which) => {
                let pf = &self.layout.fields[idx];
                Ok(Sym::Slice {
                    which: *which,
                    bit_offset: pf.bit_offset,
                    ty: pf.ty.clone(),
                    ir_ty: pf.ty_id,
                })
            }
            Sym::Slice {
                which,
                bit_offset,
                ty: PackedTy::Struct { fields, .. } | PackedTy::Tuple { elems: fields, .. },
                ..
            } => {
                let sub = &fields[idx];
                Ok(Sym::Slice {
                    which: *which,
                    bit_offset: bit_offset + sub.bit_offset,
                    ty: sub.ty.clone(),
                    ir_ty: sub.ty_id,
                })
            }
            Sym::Struct { fields, .. } => Ok(fields[idx].clone()),
            Sym::Const(Value::Struct(_, vs)) | Sym::Const(Value::Tuple(vs)) => {
                Ok(Sym::Const(vs[idx].clone()))
            }
            Sym::Expr(e, ir_ty) => {
                let mut has_int = false;
                let mut has_seq = false;
                let pty = plan_ty(
                    self.program,
                    self.consts,
                    *ir_ty,
                    self.layout.default_int_hint,
                    self.layout.seq_cap,
                    false,
                    &mut has_int,
                    &mut has_seq,
                )?;
                let pfields = match &pty {
                    PackedTy::Struct { fields, .. } | PackedTy::Tuple { elems: fields, .. } => {
                        fields
                    }
                    _ => {
                        return Err(Ineligible::new(format!(
                            "cannot extract field #{idx} from scalar {pty:?}"
                        )));
                    }
                };
                let sub = &pfields[idx];
                let kind = ScalarKind::from_packed(&sub.ty)?;
                Ok(Sym::Expr(
                    PExpr::ExtractBits {
                        val: Box::new(e.clone()),
                        bit_offset: sub.bit_offset,
                        kind,
                    },
                    sub.ty_id,
                ))
            }
            other => Err(Ineligible::new(format!("cannot extract field #{idx} from {other:?}"))),
        }
    }

    /// Component-by-component equality on payload variants (`Option<T>`, algebraic sums) when at
    /// least one side has a known constructor (`Sym::Ctor` or `Sym::Const(Value::Ctor)`), avoiding
    /// `PackBits` range-check faults on out-of-domain payload expressions (P2-AH).
    fn lower_variant_eq(
        &mut self,
        l: &Sym,
        r: &Sym,
        ty: Ty,
        ctors: &[spock_ir::Ctor],
    ) -> Result<PExpr, Ineligible> {
        let unpack_known = |s: &Sym| -> Option<(usize, Vec<Sym>)> {
            match s {
                Sym::Ctor { ctor_idx, args, .. } => Some((*ctor_idx, args.clone())),
                Sym::Const(Value::Ctor(_, ci, vals)) => {
                    Some((*ci as usize, vals.iter().cloned().map(Sym::Const).collect()))
                }
                _ => None,
            }
        };
        if let (Some((lci, largs)), Some((rci, rargs))) = (unpack_known(l), unpack_known(r)) {
            if lci != rci {
                return Ok(PExpr::Bool(false));
            }
            let mut acc: Option<PExpr> = None;
            for ((la, ra), f) in largs.iter().zip(&rargs).zip(&ctors[lci].fields) {
                let eq_i = self.lower_eq(la, ra, f.ty)?;
                acc = Some(match acc {
                    None => eq_i,
                    Some(prev) => {
                        PExpr::Bin { op: PBinOp::And, lhs: Box::new(prev), rhs: Box::new(eq_i) }
                    }
                });
            }
            return Ok(acc.unwrap_or(PExpr::Bool(true)));
        }
        let (known_ci, known_args, other) = if let Some((ci, args)) = unpack_known(l) {
            (ci, args, r)
        } else if let Some((ci, args)) = unpack_known(r) {
            (ci, args, l)
        } else {
            unreachable!()
        };
        let mut has_int = false;
        let mut has_seq = false;
        let pty = plan_ty(
            self.program,
            self.consts,
            ty,
            self.layout.default_int_hint,
            self.layout.seq_cap,
            false,
            &mut has_int,
            &mut has_seq,
        )?;
        let PackedTy::Variant { tag_bits, ctors: p_ctors, dense_spans, bits, .. } = pty else {
            return Err(Ineligible::new("expected packed Variant in lower_variant_eq"));
        };
        let (mut acc, other_payloads): (PExpr, Vec<Sym>) = if let Some(spans) = dense_spans {
            let raw_expr = match other {
                Sym::Slice { which, bit_offset, .. } => PExpr::Read {
                    which: *which,
                    bit_offset: *bit_offset,
                    kind: ScalarKind::RawBits { bits },
                },
                Sym::Expr(e, _) => e.clone(),
                _ => {
                    return Err(Ineligible::new(format!(
                        "cannot compare payload variant against {other:?}"
                    )));
                }
            };
            let (base, card) = spans[known_ci];
            let cond = dense_variant_tag_cond(&raw_expr, base, card, known_ci, spans.len());
            let mut ps = Vec::with_capacity(p_ctors[known_ci].len());
            if let Some(pf) = p_ctors[known_ci].first() {
                let kind = ScalarKind::from_packed(&pf.ty)?;
                let shifted = dense_variant_unbias(&raw_expr, base);
                ps.push(Sym::Expr(
                    PExpr::ExtractBits { val: Box::new(shifted), bit_offset: 0, kind },
                    pf.ty_id,
                ));
            }
            (cond, ps)
        } else {
            let tag_kind = ScalarKind::Enum { count: ctors.len() as u32, bits: tag_bits };
            let (tag_expr, ps): (PExpr, Vec<Sym>) = match other {
                Sym::Slice {
                    which,
                    bit_offset,
                    ty: PackedTy::Variant { tag_bits: tb, ctors: s_ctors, .. },
                    ..
                } => {
                    let t = PExpr::Read {
                        which: *which,
                        bit_offset: *bit_offset,
                        kind: ScalarKind::Enum { count: ctors.len() as u32, bits: *tb },
                    };
                    let ps = s_ctors[known_ci]
                        .iter()
                        .map(|pf| Sym::Slice {
                            which: *which,
                            bit_offset: bit_offset + pf.bit_offset,
                            ty: pf.ty.clone(),
                            ir_ty: pf.ty_id,
                        })
                        .collect();
                    (t, ps)
                }
                Sym::Expr(e, _) => {
                    let t = PExpr::ExtractBits {
                        val: Box::new(e.clone()),
                        bit_offset: 0,
                        kind: tag_kind,
                    };
                    let mut ps = Vec::with_capacity(p_ctors[known_ci].len());
                    for pf in &p_ctors[known_ci] {
                        let kind = ScalarKind::from_packed(&pf.ty)?;
                        ps.push(Sym::Expr(
                            PExpr::ExtractBits {
                                val: Box::new(e.clone()),
                                bit_offset: pf.bit_offset,
                                kind,
                            },
                            pf.ty_id,
                        ));
                    }
                    (t, ps)
                }
                _ => {
                    return Err(Ineligible::new(format!(
                        "cannot compare payload variant against {other:?}"
                    )));
                }
            };
            let cond = PExpr::Bin {
                op: PBinOp::Eq,
                lhs: Box::new(tag_expr),
                rhs: Box::new(PExpr::Int(known_ci as i64)),
            };
            (cond, ps)
        };
        for ((op_sym, k_sym), f) in
            other_payloads.iter().zip(&known_args).zip(&ctors[known_ci].fields)
        {
            let eq_i = self.lower_eq(op_sym, k_sym, f.ty)?;
            acc = PExpr::Bin { op: PBinOp::And, lhs: Box::new(acc), rhs: Box::new(eq_i) };
        }
        Ok(acc)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_set_of(
        &mut self,
        binders: &[(LocalId, Domain)],
        filter: Option<&Expr>,
        value: &Expr,
        out_dom: &[Value],
        elem_ty: Ty,
        env: &[Binding],
        depth: usize,
        conds: &mut Vec<PExpr>,
        acc: &mut [PExpr],
    ) -> Result<(), Ineligible> {
        let Some(((local, dom), rest)) = binders.split_first() else {
            let mut full_cond: Option<PExpr> = None;
            for c in conds.iter() {
                if matches!(c, PExpr::Bool(false)) {
                    return Ok(());
                }
                if matches!(c, PExpr::Bool(true)) {
                    continue;
                }
                full_cond = Some(match full_cond {
                    None => c.clone(),
                    Some(prev) => PExpr::Bin {
                        op: PBinOp::And,
                        lhs: Box::new(prev),
                        rhs: Box::new(c.clone()),
                    },
                });
            }
            if let Some(flt) = filter {
                let fs = self.lower_expr(flt, env, depth)?;
                match fs {
                    Sym::Const(Value::Bool(false)) => return Ok(()),
                    Sym::Const(Value::Bool(true)) => {}
                    other => {
                        let fe = self.sym_to_expr(&other)?;
                        full_cond = Some(match full_cond {
                            None => fe,
                            Some(prev) => PExpr::Bin {
                                op: PBinOp::And,
                                lhs: Box::new(prev),
                                rhs: Box::new(fe),
                            },
                        });
                    }
                }
            }
            let vs = self.lower_expr(value, env, depth)?;
            let idx = if let Sym::Const(kv) = &vs {
                let Some(pos) = out_dom.iter().position(|d| d == kv) else {
                    return Err(Ineligible::new("SetOf value outside finite domain"));
                };
                PExpr::Int(pos as i64)
            } else {
                self.key_index_expr(out_dom, elem_ty, &vs)?
            };
            // Each leaf is one unrolled copy of the comprehension body (P1-V residual).
            self.charge_unroll(&idx)?;
            if let Some(c) = &full_cond {
                self.charge_unroll(c)?;
            }
            self.or_singleton_into_chunks(acc, out_dom.len(), idx, full_cond);
            return Ok(());
        };
        match dom {
            Domain::Type(ty) => {
                let vals = finite_domain(self.program, self.consts, *ty, MAX_BITSET_ELEMS)?;
                for v in vals {
                    let mut env2 = env.to_vec();
                    env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                    self.lower_set_of(
                        rest, filter, value, out_dom, elem_ty, &env2, depth, conds, acc,
                    )?;
                }
                Ok(())
            }
            Domain::Set(se) => {
                // Bounded range binder inside SetOf: `{ expr for j in 0..i }` (e.g. `i <= seq_cap`!).
                if let ExprKind::Builtin(b @ (Builtin::RangeSet | Builtin::RangeSetExcl), rargs) =
                    &se.kind
                {
                    let lo_s = self.lower_expr(&rargs[0], env, depth)?;
                    let hi_s = self.lower_expr(&rargs[1], env, depth)?;
                    if let (Ok(lo_e), Ok(hi_e)) = (self.sym_to_expr(&lo_s), self.sym_to_expr(&hi_s))
                        && let (Some((lo_min, _)), Some((_, hi_max))) =
                            (int_bounds(&lo_e), int_bounds(&hi_e))
                    {
                        let excl = matches!(b, Builtin::RangeSetExcl);
                        let upper = if excl { hi_max.saturating_sub(1) } else { hi_max };
                        if upper < lo_min {
                            return Ok(());
                        }
                        if let Some(span) = upper.checked_sub(lo_min).and_then(|d| d.checked_add(1))
                            && span <= 64
                        {
                            let hi_op = if excl { PBinOp::Lt } else { PBinOp::Le };
                            for v in lo_min..=upper {
                                let saved = conds.len();
                                if !matches!(lo_e, PExpr::Int(lv) if lv <= v) {
                                    conds.push(PExpr::Bin {
                                        op: PBinOp::Le,
                                        lhs: Box::new(lo_e.clone()),
                                        rhs: Box::new(PExpr::Int(v)),
                                    });
                                }
                                if !matches!(hi_e, PExpr::Int(hv) if if excl { v < hv } else { v <= hv })
                                {
                                    conds.push(PExpr::Bin {
                                        op: hi_op,
                                        lhs: Box::new(PExpr::Int(v)),
                                        rhs: Box::new(hi_e.clone()),
                                    });
                                }
                                let mut env2 = env.to_vec();
                                env2[local.index()] = Some(Rc::new(Sym::Const(Value::Int(v))));
                                self.lower_set_of(
                                    rest, filter, value, out_dom, elem_ty, &env2, depth, conds, acc,
                                )?;
                                conds.truncate(saved);
                            }
                            return Ok(());
                        }
                    }
                }
                let s = self.lower_expr(se, env, depth)?;
                match s {
                    Sym::Const(Value::Set(vals)) => {
                        for v in vals {
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                            self.lower_set_of(
                                rest, filter, value, out_dom, elem_ty, &env2, depth, conds, acc,
                            )?;
                        }
                        Ok(())
                    }
                    other => {
                        let (_, d_vals, d_chunks, d_poss) =
                            self.sym_as_set_chunks(&other, se.ty, false)?;
                        // Soundness (P0-U): preserve any fallible chunk even if `d_poss` prunes it.
                        for c in &d_chunks {
                            if !pexpr_is_total(c)
                                && let Some(a0) = acc.first_mut()
                            {
                                let v = self.alloc_var();
                                let prev = std::mem::replace(a0, PExpr::Bits(0));
                                *a0 = PExpr::Let {
                                    var: v,
                                    val: Box::new(c.clone()),
                                    body: Box::new(prev),
                                };
                            }
                        }
                        let d_len = d_vals.len();
                        for (i, v) in d_vals.into_iter().enumerate() {
                            if ((d_poss[i / 64] >> (i % 64)) & 1) == 0 {
                                continue;
                            }
                            let Some(mem) = set_chunk_mem(&d_chunks, d_len, i) else {
                                continue;
                            };
                            let pushed = !matches!(mem, PExpr::Bool(true));
                            if pushed {
                                conds.push(mem);
                            }
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                            self.lower_set_of(
                                rest, filter, value, out_dom, elem_ty, &env2, depth, conds, acc,
                            )?;
                            if pushed {
                                conds.pop();
                            }
                        }
                        Ok(())
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_union_all_set_of(
        &mut self,
        binders: &[(LocalId, Domain)],
        filter: Option<&Expr>,
        value: &Expr,
        env: &[Binding],
        depth: usize,
        conds: &mut Vec<PExpr>,
        acc: &mut PExpr,
    ) -> Result<(), Ineligible> {
        let Some(((local, dom), rest)) = binders.split_first() else {
            let mut full_cond: Option<PExpr> = None;
            for c in conds.iter() {
                full_cond = Some(match full_cond {
                    None => c.clone(),
                    Some(prev) => PExpr::Bin {
                        op: PBinOp::And,
                        lhs: Box::new(prev),
                        rhs: Box::new(c.clone()),
                    },
                });
            }
            if let Some(flt) = filter {
                let fs = self.lower_expr(flt, env, depth)?;
                match fs {
                    Sym::Const(Value::Bool(false)) => return Ok(()),
                    Sym::Const(Value::Bool(true)) => {}
                    other => {
                        let fe = self.sym_to_expr(&other)?;
                        full_cond = Some(match full_cond {
                            None => fe,
                            Some(prev) => PExpr::Bin {
                                op: PBinOp::And,
                                lhs: Box::new(prev),
                                rhs: Box::new(fe),
                            },
                        });
                    }
                }
            }
            let vs = self.lower_expr(value, env, depth)?;
            let bits = self.sym_to_expr_typed(&vs, value.ty)?;
            let contrib = match full_cond {
                None => bits,
                Some(c) => PExpr::If {
                    cond: Box::new(c),
                    then: Box::new(bits),
                    otherwise: Box::new(PExpr::Bits(0)),
                },
            };
            self.charge_unroll(&contrib)?;
            *acc = PExpr::Bin {
                op: PBinOp::BitOr,
                lhs: Box::new(acc.clone()),
                rhs: Box::new(contrib),
            };
            return Ok(());
        };
        match dom {
            Domain::Type(ty) => {
                for v in finite_domain(self.program, self.consts, *ty, 64)? {
                    let mut env2 = env.to_vec();
                    env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                    self.lower_union_all_set_of(rest, filter, value, &env2, depth, conds, acc)?;
                }
                Ok(())
            }
            Domain::Set(se) => {
                if let ExprKind::Builtin(b @ (Builtin::RangeSet | Builtin::RangeSetExcl), rargs) =
                    &se.kind
                {
                    let lo_s = self.lower_expr(&rargs[0], env, depth)?;
                    let hi_s = self.lower_expr(&rargs[1], env, depth)?;
                    if let (Ok(lo_e), Ok(hi_e)) = (self.sym_to_expr(&lo_s), self.sym_to_expr(&hi_s))
                        && let (Some((lo_min, _)), Some((_, hi_max))) =
                            (int_bounds(&lo_e), int_bounds(&hi_e))
                    {
                        let excl = matches!(b, Builtin::RangeSetExcl);
                        let upper = if excl { hi_max.saturating_sub(1) } else { hi_max };
                        if upper < lo_min {
                            return Ok(());
                        }
                        if let Some(span) = upper.checked_sub(lo_min).and_then(|d| d.checked_add(1))
                            && span <= 64
                        {
                            let hi_op = if excl { PBinOp::Lt } else { PBinOp::Le };
                            for v in lo_min..=upper {
                                let saved = conds.len();
                                if !matches!(lo_e, PExpr::Int(lv) if lv <= v) {
                                    conds.push(PExpr::Bin {
                                        op: PBinOp::Le,
                                        lhs: Box::new(lo_e.clone()),
                                        rhs: Box::new(PExpr::Int(v)),
                                    });
                                }
                                if !matches!(hi_e, PExpr::Int(hv) if if excl { v < hv } else { v <= hv })
                                {
                                    conds.push(PExpr::Bin {
                                        op: hi_op,
                                        lhs: Box::new(PExpr::Int(v)),
                                        rhs: Box::new(hi_e.clone()),
                                    });
                                }
                                let mut env2 = env.to_vec();
                                env2[local.index()] = Some(Rc::new(Sym::Const(Value::Int(v))));
                                self.lower_union_all_set_of(
                                    rest, filter, value, &env2, depth, conds, acc,
                                )?;
                                conds.truncate(saved);
                            }
                            return Ok(());
                        }
                    }
                }
                match self.lower_expr(se, env, depth)? {
                    Sym::Const(Value::Set(vals)) => {
                        for v in vals {
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                            self.lower_union_all_set_of(
                                rest, filter, value, &env2, depth, conds, acc,
                            )?;
                        }
                        Ok(())
                    }
                    other => {
                        let Type::Set(d_elem) = self.program.ty(se.ty) else {
                            return Err(Ineligible::new("UnionAll SetOf domain is not a Set"));
                        };
                        let d_vals = finite_domain(self.program, self.consts, *d_elem, 64)?;
                        let d_len = d_vals.len() as u32;
                        let set_bits = self.sym_to_expr_typed(&other, se.ty)?;
                        for (i, v) in d_vals.into_iter().enumerate() {
                            conds.push(PExpr::BitIn {
                                idx: Box::new(PExpr::Int(i as i64)),
                                set: Box::new(set_bits.clone()),
                                domain_len: d_len,
                            });
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                            self.lower_union_all_set_of(
                                rest, filter, value, &env2, depth, conds, acc,
                            )?;
                            conds.pop();
                        }
                        Ok(())
                    }
                }
            }
        }
    }

    fn collect_step_yields(
        &mut self,
        step: &Step,
        env: &[Binding],
        guards: &mut Vec<PExpr>,
        out: &mut Vec<(Vec<PExpr>, Sym)>,
    ) -> Result<(), Ineligible> {
        self.nested(|this| this.collect_step_yields_kind(step, env, guards, out))
    }

    fn collect_step_yields_kind(
        &mut self,
        step: &Step,
        env: &[Binding],
        guards: &mut Vec<PExpr>,
        out: &mut Vec<(Vec<PExpr>, Sym)>,
    ) -> Result<(), Ineligible> {
        if out.len() >= MAX_FLAT_ACTIONS {
            return Err(Ineligible::new("non-tail bind exceeded MAX_FLAT_ACTIONS"));
        }
        match step {
            Step::Random { .. } => Err(Ineligible::new(RANDOM_REQUIRES_CPU)),
            Step::Stop => {
                yield_dead_end_if_fallible(guards, out);
                Ok(())
            }
            Step::Any(bs) => {
                for b in bs {
                    self.collect_step_yields(b, env, guards, out)?;
                }
                Ok(())
            }
            Step::If { cond, then, otherwise } => {
                let c = self.lower_expr(cond, env, 0)?;
                if let Sym::Const(Value::Bool(b)) = c {
                    return if b {
                        self.collect_step_yields(then, env, guards, out)
                    } else {
                        self.collect_step_yields(otherwise, env, guards, out)
                    };
                }
                let ce = self.sym_to_expr(&c)?;
                let out_before = out.len();
                if !matches!(then.as_ref(), Step::Stop) {
                    guards.push(ce.clone());
                    self.collect_step_yields(then, env, guards, out)?;
                    guards.pop();
                }
                if !matches!(otherwise.as_ref(), Step::Stop) {
                    guards.push(PExpr::Not(Box::new(ce.clone())));
                    self.collect_step_yields(otherwise, env, guards, out)?;
                    guards.pop();
                }
                if out.len() == out_before && !pexpr_is_total(&ce) {
                    guards.push(ce);
                    yield_dead_end_if_fallible(guards, out);
                    guards.pop();
                } else if out.len() == out_before {
                    yield_dead_end_if_fallible(guards, out);
                }
                Ok(())
            }
            Step::Let { local, value, then } => {
                let v = self.lower_expr(value, env, 0)?;
                // Soundness (P2-AU): the engine runs a `let` in statement order whether or not
                // anything reads it, as `lower_step`'s `PreStep::Let` does.
                let saved = guards.len();
                if !is_bound(value) {
                    let checks = self.error_checks(&v);
                    guards.extend(checks);
                }
                let mut env2 = env.to_vec();
                env2[local.index()] = Some(Rc::new(v));
                let res = self.collect_step_yields(then, &env2, guards, out);
                guards.truncate(saved);
                res
            }
            Step::OneOf { local, domain, then } => match domain {
                Domain::Type(ty) => {
                    for v in finite_domain(self.program, self.consts, *ty, 64)? {
                        let mut env2 = env.to_vec();
                        env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                        self.collect_step_yields(then, &env2, guards, out)?;
                    }
                    Ok(())
                }
                Domain::Set(se) => match self.lower_expr(se, env, 0)? {
                    Sym::Const(Value::Set(vs)) => {
                        for v in vs {
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                            self.collect_step_yields(then, &env2, guards, out)?;
                        }
                        Ok(())
                    }
                    other => {
                        let Type::Set(elem_ty) = self.program.ty(se.ty) else {
                            return Err(Ineligible::new("OneOf domain is not a Set"));
                        };
                        let dom = finite_domain(self.program, self.consts, *elem_ty, 64)?;
                        let dom_len = dom.len() as u32;
                        let bits = self.sym_to_expr_typed(&other, se.ty)?;
                        for (i, v) in dom.into_iter().enumerate() {
                            guards.push(PExpr::BitIn {
                                idx: Box::new(PExpr::Int(i as i64)),
                                set: Box::new(bits.clone()),
                                domain_len: dom_len,
                            });
                            let mut env2 = env.to_vec();
                            env2[local.index()] = Some(Rc::new(Sym::Const(v)));
                            self.collect_step_yields(then, &env2, guards, out)?;
                            guards.pop();
                        }
                        Ok(())
                    }
                },
            },
            Step::Yield(e) => {
                let sym = self.lower_expr(e, env, 0)?;
                out.push((guards.clone(), sym));
                Ok(())
            }
            Step::Bind { local, action, args, then } => {
                let callee = &self.program.actions[action.index()];
                let mut callee_env = vec![None; callee.locals.len()];
                // Soundness (P2-AU): the engine evaluates every argument, read or not.
                let saved_args = guards.len();
                for (i, arg) in args.iter().enumerate() {
                    let a = self.lower_expr(arg, env, 0)?;
                    if !is_bound(arg) {
                        let checks = self.error_checks(&a);
                        guards.extend(checks);
                    }
                    callee_env[i] = Some(Rc::new(a));
                }
                let mut inner = Vec::new();
                let mut ig = Vec::new();
                self.collect_step_yields(&callee.body, &callee_env, &mut ig, &mut inner)?;
                let out_before = out.len();
                for (yg, ys) in inner {
                    let saved = guards.len();
                    guards.extend(yg);
                    // Nested binds have the same evaluation order as lower_step.
                    guards.extend(self.error_checks(&ys));
                    let mut env2 = env.to_vec();
                    env2[local.index()] = Some(Rc::new(ys));
                    self.collect_step_yields(then, &env2, guards, out)?;
                    guards.truncate(saved);
                }
                if out.len() == out_before {
                    yield_dead_end_if_fallible(guards, out);
                }
                guards.truncate(saved_args);
                Ok(())
            }
            Step::Match { scrutinee, arms } => {
                let s = self.lower_expr(scrutinee, env, 0)?;
                if let Sym::Const(val) = s {
                    for (pat, body) in arms {
                        let mut env2 = env.to_vec();
                        if match_const_pat(pat, &val, &mut env2) {
                            return self.collect_step_yields(body, &env2, guards, out);
                        }
                    }
                    return Ok(());
                }
                let se = self.sym_to_expr_typed(&s, scrutinee.ty)?;
                let mut prev_neg: Vec<PExpr> = Vec::new();
                for (pat, body) in arms {
                    let (cond_opt, env2) =
                        self.match_runtime_pat(pat, se.clone(), scrutinee.ty, env)?;
                    let saved = guards.len();
                    guards.extend(prev_neg.iter().cloned());
                    if let Some(ref c) = cond_opt {
                        guards.push(c.clone());
                    }
                    self.collect_step_yields(body, &env2, guards, out)?;
                    guards.truncate(saved);
                    if let Some(c) = cond_opt {
                        prev_neg.push(PExpr::Not(Box::new(c)));
                    } else {
                        break;
                    }
                }
                Ok(())
            }
        }
    }

    fn match_runtime_pat(
        &self,
        pat: &Pattern,
        scrut: PExpr,
        ty: Ty,
        env: &[Binding],
    ) -> Result<(Option<PExpr>, Vec<Binding>), Ineligible> {
        let mut env2 = env.to_vec();
        match pat {
            Pattern::Wild => Ok((None, env2)),
            Pattern::Bind(id) => {
                env2[id.index()] = Some(Rc::new(Sym::Expr(scrut, ty)));
                Ok((None, env2))
            }
            Pattern::Bool(b) => Ok((
                Some(PExpr::Bin {
                    op: PBinOp::Eq,
                    lhs: Box::new(scrut),
                    rhs: Box::new(PExpr::Bool(*b)),
                }),
                env2,
            )),
            Pattern::BitVec(bv) => Ok((
                Some(PExpr::Bin {
                    op: PBinOp::Eq,
                    lhs: Box::new(scrut),
                    rhs: Box::new(PExpr::Bits(bv.bits())),
                }),
                env2,
            )),
            Pattern::Float(fv) if matches!(fv.ty, FloatType::F16 | FloatType::F32) => Ok((
                Some(PExpr::FloatOp {
                    op: FloatOp::TotalEq,
                    ty: fv.ty,
                    a: Box::new(scrut),
                    b: Some(Box::new(PExpr::Int(fv.bits as i64))),
                }),
                env2,
            )),
            Pattern::Float(_) => Err(Ineligible::new("f8 and f64 require CPU checking")),
            Pattern::Rational(r) => {
                let bits = pack_rational_u64(*r)
                    .ok_or_else(|| Ineligible::new("rational pattern exceeds 32-bit GPU range"))?;
                Ok((
                    Some(PExpr::Bin {
                        op: PBinOp::Eq,
                        lhs: Box::new(scrut),
                        rhs: Box::new(PExpr::Bits(bits)),
                    }),
                    env2,
                ))
            }
            Pattern::Char(c) => Ok((
                Some(PExpr::Bin {
                    op: PBinOp::Eq,
                    lhs: Box::new(scrut),
                    rhs: Box::new(PExpr::Int(i64::from(*c as u32))),
                }),
                env2,
            )),
            Pattern::Str(_) => Err(Ineligible::new("String requires CPU checking")),
            Pattern::Int(n) => Ok((
                Some(PExpr::Bin {
                    op: PBinOp::Eq,
                    lhs: Box::new(scrut),
                    rhs: Box::new(PExpr::Int(*n)),
                }),
                env2,
            )),
            Pattern::Atom(_, idx) => Ok((
                Some(PExpr::Bin {
                    op: PBinOp::Eq,
                    lhs: Box::new(scrut),
                    rhs: Box::new(PExpr::Int(i64::from(*idx))),
                }),
                env2,
            )),
            Pattern::Ctor(_, ci, ps) => {
                let mut has_int = false;
                let mut has_seq = false;
                let pty = plan_ty(
                    self.program,
                    self.consts,
                    ty,
                    self.layout.default_int_hint,
                    self.layout.seq_cap,
                    false,
                    &mut has_int,
                    &mut has_seq,
                )?;
                match pty {
                    PackedTy::Enum { .. } if ps.is_empty() => Ok((
                        Some(PExpr::Bin {
                            op: PBinOp::Eq,
                            lhs: Box::new(scrut),
                            rhs: Box::new(PExpr::Int(i64::from(*ci))),
                        }),
                        env2,
                    )),
                    PackedTy::Variant { tag_bits, ctors, dense_spans, bits, .. } if bits <= 32 => {
                        if let Some(spans) = dense_spans {
                            let (base, card) = spans[*ci as usize];
                            let mut cond = dense_variant_tag_cond(
                                &scrut,
                                base,
                                card,
                                *ci as usize,
                                spans.len(),
                            );
                            if let (Some(sub_pat), Some(pf)) =
                                (ps.first(), ctors[*ci as usize].first())
                            {
                                let kind = ScalarKind::from_packed(&pf.ty)?;
                                let shifted = dense_variant_unbias(&scrut, base);
                                let field_expr = PExpr::ExtractBits {
                                    val: Box::new(shifted),
                                    bit_offset: 0,
                                    kind,
                                };
                                let (sub_c, next_env) =
                                    self.match_runtime_pat(sub_pat, field_expr, pf.ty_id, &env2)?;
                                env2 = next_env;
                                if let Some(sc) = sub_c {
                                    cond = PExpr::Bin {
                                        op: PBinOp::And,
                                        lhs: Box::new(cond),
                                        rhs: Box::new(sc),
                                    };
                                }
                            }
                            return Ok((Some(cond), env2));
                        }
                        let tag_expr = PExpr::ExtractBits {
                            val: Box::new(scrut.clone()),
                            bit_offset: 0,
                            kind: ScalarKind::Enum { count: ctors.len() as u32, bits: tag_bits },
                        };
                        let mut cond = PExpr::Bin {
                            op: PBinOp::Eq,
                            lhs: Box::new(tag_expr),
                            rhs: Box::new(PExpr::Int(i64::from(*ci))),
                        };
                        for (sub_pat, pf) in ps.iter().zip(&ctors[*ci as usize]) {
                            let kind = ScalarKind::from_packed(&pf.ty)?;
                            let field_expr = PExpr::ExtractBits {
                                val: Box::new(scrut.clone()),
                                bit_offset: pf.bit_offset,
                                kind,
                            };
                            let (sub_c, next_env) =
                                self.match_runtime_pat(sub_pat, field_expr, pf.ty_id, &env2)?;
                            env2 = next_env;
                            if let Some(sc) = sub_c {
                                cond = PExpr::Bin {
                                    op: PBinOp::And,
                                    lhs: Box::new(cond),
                                    rhs: Box::new(sc),
                                };
                            }
                        }
                        Ok((Some(cond), env2))
                    }
                    _ => Err(Ineligible::new("complex variant pattern not supported on GPU yet")),
                }
            }
            Pattern::Struct(_, _) => {
                Err(Ineligible::new("struct destructuring pattern requires CPU checking"))
            }
            Pattern::Tuple(ps) => {
                let mut has_int = false;
                let mut has_seq = false;
                let pty = plan_ty(
                    self.program,
                    self.consts,
                    ty,
                    self.layout.default_int_hint,
                    self.layout.seq_cap,
                    false,
                    &mut has_int,
                    &mut has_seq,
                )?;
                let PackedTy::Tuple { elems, bits } = pty else {
                    return Err(Ineligible::new("tuple pattern on non-tuple type"));
                };
                if bits > 32 {
                    return Err(Ineligible::new("tuple pattern on >32-bit packed tuple"));
                }
                let mut cond: Option<PExpr> = None;
                for (sub_pat, pf) in ps.iter().zip(&elems) {
                    let kind = ScalarKind::from_packed(&pf.ty)?;
                    let field_expr = PExpr::ExtractBits {
                        val: Box::new(scrut.clone()),
                        bit_offset: pf.bit_offset,
                        kind,
                    };
                    let (sub_c, next_env) =
                        self.match_runtime_pat(sub_pat, field_expr, pf.ty_id, &env2)?;
                    env2 = next_env;
                    if let Some(sc) = sub_c {
                        cond = Some(match cond {
                            None => sc,
                            Some(prev) => PExpr::Bin {
                                op: PBinOp::And,
                                lhs: Box::new(prev),
                                rhs: Box::new(sc),
                            },
                        });
                    }
                }
                Ok((cond, env2))
            }
            Pattern::Or(alts) => {
                let mut acc: Option<PExpr> = None;
                for a in alts {
                    let (c, _) = self.match_runtime_pat(a, scrut.clone(), ty, env)?;
                    let Some(c) = c else {
                        return Ok((None, env2));
                    };
                    acc = Some(match acc {
                        None => c,
                        Some(prev) => {
                            PExpr::Bin { op: PBinOp::Or, lhs: Box::new(prev), rhs: Box::new(c) }
                        }
                    });
                }
                Ok((acc, env2))
            }
        }
    }

    fn sym_to_expr(&self, sym: &Sym) -> Result<PExpr, Ineligible> {
        match sym {
            Sym::Const(Value::Bool(b)) => Ok(PExpr::Bool(*b)),
            Sym::Const(Value::Int(n)) => Ok(PExpr::Int(*n)),
            Sym::Const(Value::Char(c)) => Ok(PExpr::Int(i64::from(*c as u32))),
            Sym::Const(Value::BitVec(bv)) => Ok(PExpr::Bits(bv.bits())),
            Sym::Const(Value::Float(fv)) if matches!(fv.ty, FloatType::F16 | FloatType::F32) => {
                Ok(PExpr::Int(fv.bits as i64))
            }
            Sym::Const(Value::Rational(r)) => pack_rational_u64(*r)
                .map(PExpr::Bits)
                .ok_or_else(|| Ineligible::new("rational constant exceeds 32-bit GPU range")),
            Sym::Const(Value::Atom(_, idx)) => Ok(PExpr::Int(i64::from(*idx))),
            Sym::Const(Value::Ctor(_, idx, fs)) if fs.is_empty() => Ok(PExpr::Int(i64::from(*idx))),
            Sym::Ctor { ir_ty, .. } => self.sym_to_expr_typed(sym, *ir_ty),
            Sym::Expr(e, _) => Ok(e.clone()),
            Sym::Slice { which, bit_offset, ty, .. } => {
                let kind = ScalarKind::from_packed(ty)?;
                Ok(PExpr::Read { which: *which, bit_offset: *bit_offset, kind })
            }
            Sym::Const(Value::Set(vals)) => {
                // Only valid when empty or inside a known bitset context.
                if vals.is_empty() {
                    return Ok(PExpr::Bits(0));
                }
                Err(Ineligible::new(
                    "constant non-empty set used as raw bitset without type domain",
                ))
            }
            other => Err(Ineligible::new(format!("cannot convert {other:?} to scalar PExpr"))),
        }
    }
}

fn infer_field_int_bits(
    program: &Program,
    consts: &[Value],
    default_hint: IntHint,
) -> Vec<IntHint> {
    let TypeDefKind::Struct(state_fields) = &program.def(program.state).kind else {
        return Vec::new();
    };
    let n = state_fields.len();
    let default_bits = match default_hint {
        IntHint::Signed(b) | IntHint::Unsigned(b) | IntHint::Interval { bits: b, .. } => b,
    };
    if matches!(default_hint, IntHint::Signed(b) if b >= 8) {
        return vec![default_hint; n];
    }
    // Sound, runtime-checked per-field interval hints from `state_constraint` and `invariants`
    // (mechanized in `TypedTLA.fieldInterval_*`). Any write outside `[lo, hi]` sets
    // `FLAG_OVERFLOW` and widens cleanly to `Signed(12..31)`.
    let mut lower: Vec<Option<i64>> = vec![None; n];
    let mut upper: Vec<Option<i64>> = vec![None; n];

    fn field_of(e: &Expr) -> Option<usize> {
        match &e.kind {
            ExprKind::Field(base, fi) if matches!(base.kind, ExprKind::Local(LocalId(0))) => {
                Some(*fi as usize)
            }
            ExprKind::Index(m, _) => field_of(m),
            _ => None,
        }
    }
    fn const_val(e: &Expr, consts: &[Value]) -> Option<i64> {
        match &e.kind {
            ExprKind::Int(v) => Some(*v),
            ExprKind::Unary(UnOp::Neg, inner) => const_val(inner, consts)?.checked_neg(),
            ExprKind::Const(c) => match consts.get(c.index()) {
                Some(Value::Int(v)) => Some(*v),
                _ => None,
            },
            _ => None,
        }
    }
    fn set_lo(lower: &mut [Option<i64>], fi: usize, k: i64) {
        lower[fi] = Some(lower[fi].map_or(k, |cur| cur.max(k)));
    }
    fn set_hi(upper: &mut [Option<i64>], fi: usize, k: i64) {
        upper[fi] = Some(upper[fi].map_or(k, |cur| cur.min(k)));
    }
    fn scan(e: &Expr, consts: &[Value], lower: &mut [Option<i64>], upper: &mut [Option<i64>]) {
        match &e.kind {
            ExprKind::Binary(BinOp::And, a, b) => {
                scan(a, consts, lower, upper);
                scan(b, consts, lower, upper);
            }
            ExprKind::Quant { exists: false, body, .. } => scan(body, consts, lower, upper),
            ExprKind::Binary(BinOp::Le, a, b) => {
                if let (Some(fi), Some(k)) = (field_of(a), const_val(b, consts)) {
                    set_hi(upper, fi, k);
                } else if let (Some(k), Some(fi)) = (const_val(a, consts), field_of(b)) {
                    set_lo(lower, fi, k);
                }
            }
            ExprKind::Binary(BinOp::Lt, a, b) => {
                if let (Some(fi), Some(k)) = (field_of(a), const_val(b, consts))
                    && let Some(k1) = k.checked_sub(1)
                {
                    set_hi(upper, fi, k1);
                } else if let (Some(k), Some(fi)) = (const_val(a, consts), field_of(b))
                    && let Some(k1) = k.checked_add(1)
                {
                    set_lo(lower, fi, k1);
                }
            }
            ExprKind::Binary(BinOp::Ge, a, b) => {
                if let (Some(fi), Some(k)) = (field_of(a), const_val(b, consts)) {
                    set_lo(lower, fi, k);
                } else if let (Some(k), Some(fi)) = (const_val(a, consts), field_of(b)) {
                    set_hi(upper, fi, k);
                }
            }
            ExprKind::Binary(BinOp::Gt, a, b) => {
                if let (Some(fi), Some(k)) = (field_of(a), const_val(b, consts))
                    && let Some(k1) = k.checked_add(1)
                {
                    set_lo(lower, fi, k1);
                } else if let (Some(k), Some(fi)) = (const_val(a, consts), field_of(b))
                    && let Some(k1) = k.checked_sub(1)
                {
                    set_hi(upper, fi, k1);
                }
            }
            ExprKind::Binary(BinOp::Eq, a, b) => {
                if let (Some(fi), Some(k)) = (field_of(a), const_val(b, consts)) {
                    set_lo(lower, fi, k);
                    set_hi(upper, fi, k);
                } else if let (Some(k), Some(fi)) = (const_val(a, consts), field_of(b)) {
                    set_lo(lower, fi, k);
                    set_hi(upper, fi, k);
                }
            }
            ExprKind::Binary(BinOp::In, elem, set_expr) => {
                if let Some(fi) = field_of(elem) {
                    match &set_expr.kind {
                        ExprKind::Builtin(Builtin::RangeSet, rargs) if rargs.len() == 2 => {
                            if let (Some(a), Some(b)) =
                                (const_val(&rargs[0], consts), const_val(&rargs[1], consts))
                            {
                                set_lo(lower, fi, a);
                                set_hi(upper, fi, b);
                            }
                        }
                        ExprKind::Builtin(Builtin::RangeSetExcl, rargs) if rargs.len() == 2 => {
                            if let (Some(a), Some(b)) =
                                (const_val(&rargs[0], consts), const_val(&rargs[1], consts))
                                && let Some(b1) = b.checked_sub(1)
                            {
                                set_lo(lower, fi, a);
                                set_hi(upper, fi, b1);
                            }
                        }
                        ExprKind::Set(elems) if !elems.is_empty() => {
                            let mut lo = i64::MAX;
                            let mut hi = i64::MIN;
                            let mut all_const = true;
                            for el in elems {
                                if let Some(v) = const_val(el, consts) {
                                    lo = lo.min(v);
                                    hi = hi.max(v);
                                } else {
                                    all_const = false;
                                    break;
                                }
                            }
                            if all_const {
                                set_lo(lower, fi, lo);
                                set_hi(upper, fi, hi);
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    for &fid in program.model.constraints.iter().chain(&program.model.invariants) {
        scan(&program.fns[fid.index()].body, consts, &mut lower, &mut upper);
    }

    let has_constraints = !program.model.constraints.is_empty();
    (0..n)
        .map(|i| match (lower[i], upper[i]) {
            (Some(lo), Some(hi)) if lo <= hi => {
                // When state_constraint filters out-of-range successors after writing `next`,
                // allow +2 headroom so e.g. `x <= 5` with `x' = x + 1` doesn't spuriously widen.
                let eff_hi = if has_constraints { hi.saturating_add(2) } else { hi };
                let Some(span) = eff_hi.checked_sub(lo).and_then(|d| d.checked_add(1)) else {
                    return default_hint;
                };
                if span <= 0 {
                    return default_hint;
                }
                let bits = crate::layout::bits_for_count(span as u64);
                if bits <= 30 && bits < default_bits {
                    if lo == 0 && (1i64 << bits) - 1 == eff_hi {
                        IntHint::Unsigned(bits)
                    } else {
                        IntHint::Interval { lo, hi: eff_hi, bits }
                    }
                } else {
                    default_hint
                }
            }
            (None, Some(k)) if (0..=12).contains(&k) && 5 < default_bits => IntHint::Signed(5),
            _ => default_hint,
        })
        .collect()
}

/// Conservative check: returns `true` when `program` has no `UnOp::Neg`, no `BinOp::Sub`, no
/// negative integer literals, and all initial integers are in `0..=7`. Safe to try tight 3-bit
/// unsigned `Int` packing (`0..=7`) first — any out-of-range write triggers `FLAG_OVERFLOW` and
/// widens cleanly to `Signed(6)..Signed(32)`.
pub fn program_prefers_unsigned3(program: &Program, init_states: &[Vec<Value>]) -> bool {
    fn val_fits_u3(v: &Value) -> bool {
        match v {
            Value::Int(n) => (0..=7).contains(n),
            Value::BitVec(_)
            | Value::Float(_)
            | Value::Rational(_)
            | Value::Char(_)
            | Value::String(_) => false,
            Value::Struct(_, fs)
            | Value::Tuple(fs)
            | Value::Ctor(_, _, fs)
            | Value::Seq(fs)
            | Value::Set(fs) => fs.iter().all(val_fits_u3),
            Value::Map(es) => es.iter().all(|(k, v)| val_fits_u3(k) && val_fits_u3(v)),
            Value::Bool(_) | Value::Atom(..) => true,
        }
    }
    fn expr_has_neg_or_sub(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Int(n) => *n < 0,
            ExprKind::BitVec(_)
            | ExprKind::Float(_)
            | ExprKind::Rational(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_) => true,
            ExprKind::Unary(UnOp::Neg, _) | ExprKind::Binary(BinOp::Sub, _, _) => true,
            ExprKind::Field(a, _) | ExprKind::Component(a, _) | ExprKind::Unary(_, a) => {
                expr_has_neg_or_sub(a)
            }
            ExprKind::Index(a, b) | ExprKind::Binary(_, a, b) => {
                expr_has_neg_or_sub(a) || expr_has_neg_or_sub(b)
            }
            ExprKind::Builtin(_, args)
            | ExprKind::Call(_, args)
            | ExprKind::Struct(_, args)
            | ExprKind::Ctor(_, _, args)
            | ExprKind::Tuple(args)
            | ExprKind::Set(args)
            | ExprKind::Seq(args)
            | ExprKind::Enabled(_, args) => args.iter().any(expr_has_neg_or_sub),
            ExprKind::Map(ps) => {
                ps.iter().any(|(k, v)| expr_has_neg_or_sub(k) || expr_has_neg_or_sub(v))
            }
            ExprKind::If { cond, then, otherwise } => {
                expr_has_neg_or_sub(cond)
                    || expr_has_neg_or_sub(then)
                    || expr_has_neg_or_sub(otherwise)
            }
            ExprKind::Match { scrutinee, arms } => {
                expr_has_neg_or_sub(scrutinee) || arms.iter().any(|(_, b)| expr_has_neg_or_sub(b))
            }
            ExprKind::Let { value, body, .. } => {
                expr_has_neg_or_sub(value) || expr_has_neg_or_sub(body)
            }
            ExprKind::Update { base, updates } => {
                expr_has_neg_or_sub(base)
                    || updates.iter().any(|(p, v)| {
                        expr_has_neg_or_sub(v)
                            || p.iter().any(
                                |ps| matches!(ps, PathStep::Index(ix) if expr_has_neg_or_sub(ix)),
                            )
                    })
            }
            ExprKind::Quant { binders, body, .. } => {
                binders.iter().any(|(_, d)| matches!(d, Domain::Set(e) if expr_has_neg_or_sub(e)))
                    || expr_has_neg_or_sub(body)
            }
            ExprKind::Choose { domain, body, .. } | ExprKind::MapOf { domain, value: body, .. } => {
                matches!(domain.as_ref(), Domain::Set(e) if expr_has_neg_or_sub(e))
                    || expr_has_neg_or_sub(body)
            }
            ExprKind::SetOf { binders, filter, value } => {
                binders.iter().any(|(_, d)| matches!(d, Domain::Set(e) if expr_has_neg_or_sub(e)))
                    || filter.as_ref().is_some_and(|f| expr_has_neg_or_sub(f))
                    || expr_has_neg_or_sub(value)
            }
            ExprKind::Bool(_) | ExprKind::Atom(..) | ExprKind::Const(_) | ExprKind::Local(_) => {
                false
            }
        }
    }
    fn step_has_neg_or_sub(s: &Step) -> bool {
        match s {
            Step::Stop => false,
            Step::Yield(e) => expr_has_neg_or_sub(e),
            Step::Random { domain, outcome, .. } => {
                matches!(domain, Domain::Set(e) if expr_has_neg_or_sub(e))
                    || expr_has_neg_or_sub(outcome)
            }
            Step::Any(bs) => bs.iter().any(step_has_neg_or_sub),
            Step::If { cond, then, otherwise } => {
                expr_has_neg_or_sub(cond)
                    || step_has_neg_or_sub(then)
                    || step_has_neg_or_sub(otherwise)
            }
            Step::Let { value, then, .. } => {
                expr_has_neg_or_sub(value) || step_has_neg_or_sub(then)
            }
            Step::OneOf { domain, then, .. } => {
                matches!(domain, Domain::Set(e) if expr_has_neg_or_sub(e))
                    || step_has_neg_or_sub(then)
            }
            Step::Match { scrutinee, arms } => {
                expr_has_neg_or_sub(scrutinee) || arms.iter().any(|(_, b)| step_has_neg_or_sub(b))
            }
            Step::Bind { args, then, .. } => {
                args.iter().any(expr_has_neg_or_sub) || step_has_neg_or_sub(then)
            }
        }
    }
    !init_states.is_empty()
        && init_states.iter().all(|s| s.iter().all(val_fits_u3))
        && !program.fns.iter().any(|f| expr_has_neg_or_sub(&f.body))
        && !program.actions.iter().any(|a| step_has_neg_or_sub(&a.body))
}

/// Like [`program_prefers_unsigned3`], scanning [`spock_engine::RawSeed`] words directly
/// without decoding every initial state into `Vec<Value>`.
pub fn program_prefers_unsigned3_raw(program: &Program, raw: &spock_engine::RawSeed<'_>) -> bool {
    // Reject incompatible syntax before walking a potentially large initial frontier.
    // The empty dummy state always satisfies the value check.
    !raw.is_empty()
        && program_prefers_unsigned3(program, &[Vec::new()])
        && raw.all_ints_in_range(0, 7)
}

/// A self-multiplying Int (for example a backoff delay) can exhaust the
/// optimistic 0..=7 slot in just a few levels. Look at actual scalar writes,
/// after flattening, so guards, bounded fields and modulo arithmetic don't
/// trigger a wider layout. This is a cost hint, never a proof of fit.
pub(crate) fn has_scaling_write(program: &PackedProgram) -> bool {
    fn scales(expr: &PExpr, offset: u32) -> bool {
        match expr {
            PExpr::If { then, otherwise, .. } => scales(then, offset) || scales(otherwise, offset),
            PExpr::Bin { op: PBinOp::Mul, lhs, rhs } => match (&**lhs, &**rhs) {
                (PExpr::Int(2..), x) | (x, PExpr::Int(2..)) => {
                    matches!(x, PExpr::Read { which: StateRef::Cur, bit_offset, .. } if *bit_offset == offset)
                }
                _ => false,
            },
            _ => false,
        }
    }
    fn growing(write: &FieldWrite) -> bool {
        match write {
            FieldWrite::Scalar {
                kind: ScalarKind::UnsignedInt { bits: 3 },
                bit_offset,
                value,
                ..
            } => scales(value, *bit_offset),
            FieldWrite::Cond { then, otherwise, .. } => then.iter().chain(otherwise).any(growing),
            _ => false,
        }
    }
    program.actions.iter().any(|a| a.writes.iter().any(growing))
}

#[test]
fn scaling_hint_is_for_growth_of_the_written_int() {
    let hint = |ty: &str, update: &str| {
        let source = format!(
            "struct State {{ x: {ty}, y: Int }}
             impl State {{
                 action init() -> State {{ State {{ x: 1, y: 2 }} }}
                 action next(self) -> State {{
                     require 2 * self.x < 20;
                     Self {{ ..self, x: {update} }}
                 }}
             }}
             model m {{ init = State::init; next = State::next; deadlock = false; }}"
        );
        let program = spock_types::load("scale.spock", &source, Some("m"))
            .unwrap_or_else(|d| panic!("{}", d.render("scale.spock", &source)));
        let spock_engine::Seed::Ready { consts, init_states, .. } =
            spock_engine::seed(&program, &spock_engine::Options::default())
        else {
            panic!("expected a seed")
        };
        let packed = lower(&program, &consts, &init_states, 3, 3, false).unwrap();
        has_scaling_write(&packed)
    };
    assert!(hint("Int", "if self.x == 0 { 1 } else { 2 * self.x }"));
    assert!(hint("Int", "self.x * 3"));
    assert!(!hint("Int", "self.x + 1"));
    assert!(!hint("Int", "2 * self.y"));
    assert!(!hint("Int", "(2 * self.x) % 7"));
    assert!(!hint("0..=7", "2 * self.x"));
}

fn dense_variant_tag_cond(
    raw: &PExpr,
    base: u32,
    card: u32,
    ctor_idx: usize,
    ctor_count: usize,
) -> PExpr {
    if card == 1 {
        return PExpr::Bin {
            op: PBinOp::Eq,
            lhs: Box::new(raw.clone()),
            rhs: Box::new(PExpr::Int(i64::from(base))),
        };
    }
    let lo = PExpr::Bin {
        op: PBinOp::Ge,
        lhs: Box::new(raw.clone()),
        rhs: Box::new(PExpr::Int(i64::from(base))),
    };
    let hi = PExpr::Bin {
        op: PBinOp::Lt,
        lhs: Box::new(raw.clone()),
        rhs: Box::new(PExpr::Int(i64::from(base + card))),
    };
    if ctor_idx == 0 {
        hi
    } else if ctor_idx + 1 == ctor_count {
        lo
    } else {
        PExpr::Bin { op: PBinOp::And, lhs: Box::new(lo), rhs: Box::new(hi) }
    }
}

fn dense_variant_unbias(raw: &PExpr, base: u32) -> PExpr {
    if base == 0 {
        raw.clone()
    } else {
        PExpr::Bin {
            op: PBinOp::Sub,
            lhs: Box::new(raw.clone()),
            rhs: Box::new(PExpr::Int(i64::from(base))),
        }
    }
}

fn extract_map_keys(sym: &Sym) -> Result<(Ty, Vec<Value>), Ineligible> {
    match sym {
        Sym::Slice {
            ty: PackedTy::TotalMap { key_ty, keys, .. } | PackedTy::PartialMap { key_ty, keys, .. },
            ..
        } => Ok((*key_ty, keys.clone())),
        Sym::MapOf { key_ty, keys, .. } => Ok((*key_ty, keys.clone())),
        Sym::MapUpd { base, .. } => extract_map_keys(base),
        other => Err(Ineligible::new(format!("expected map base, got {other:?}"))),
    }
}

fn match_const_pat(pat: &Pattern, val: &Value, env: &mut [Binding]) -> bool {
    match (pat, val) {
        (Pattern::Wild, _) => true,
        (Pattern::Bind(id), v) => {
            env[id.index()] = Some(Rc::new(Sym::Const(v.clone())));
            true
        }
        (Pattern::Bool(a), Value::Bool(b)) => a == b,
        (Pattern::Int(a), Value::Int(b)) => a == b,
        (Pattern::Atom(t1, i1), Value::Atom(t2, i2)) => t1 == t2 && i1 == i2,
        (Pattern::Ctor(t1, c1, ps), Value::Ctor(t2, c2, vs)) if t1 == t2 && c1 == c2 => {
            ps.iter().zip(vs).all(|(p, v)| match_const_pat(p, v, env))
        }
        (Pattern::Struct(t1, ps), Value::Struct(t2, vs)) if t1 == t2 => {
            ps.iter().zip(vs).all(|(p, v)| match_const_pat(p, v, env))
        }
        (Pattern::Tuple(ps), Value::Tuple(vs)) => {
            ps.iter().zip(vs).all(|(p, v)| match_const_pat(p, v, env))
        }
        (Pattern::Or(alts), v) => alts.iter().any(|p| match_const_pat(p, v, env)),
        _ => false,
    }
}

fn wrap_let_sym(var: u32, val: &PExpr, sym: Sym) -> Sym {
    match sym {
        Sym::Expr(e, ty) => {
            Sym::Expr(PExpr::Let { var, val: Box::new(val.clone()), body: Box::new(e) }, ty)
        }
        Sym::Struct { fields } => {
            Sym::Struct { fields: fields.into_iter().map(|f| wrap_let_sym(var, val, f)).collect() }
        }
        Sym::Ctor { ctor_idx, args, ir_ty } => Sym::Ctor {
            ctor_idx,
            args: args.into_iter().map(|a| wrap_let_sym(var, val, a)).collect(),
            ir_ty,
        },
        Sym::MapOf { key_ty, keys, entries } => Sym::MapOf {
            key_ty,
            keys,
            entries: entries.into_iter().map(|e| wrap_let_sym(var, val, e)).collect(),
        },
        Sym::MapUpd { base, updates, ir_ty } => Sym::MapUpd {
            base: Box::new(wrap_let_sym(var, val, *base)),
            updates: updates
                .into_iter()
                .map(|(op, name)| {
                    let op2 = match op {
                        MapOp::Set(idx, s) => MapOp::Set(
                            PExpr::Let { var, val: Box::new(val.clone()), body: Box::new(idx) },
                            wrap_let_sym(var, val, s),
                        ),
                        MapOp::Remove(idx) => MapOp::Remove(PExpr::Let {
                            var,
                            val: Box::new(val.clone()),
                            body: Box::new(idx),
                        }),
                        MapOp::SetDynNested { index, per_key } => MapOp::SetDynNested {
                            index: PExpr::Let {
                                var,
                                val: Box::new(val.clone()),
                                body: Box::new(index),
                            },
                            per_key: per_key
                                .into_iter()
                                .map(|s| wrap_let_sym(var, val, s))
                                .collect(),
                        },
                    };
                    (op2, name)
                })
                .collect(),
            ir_ty,
        },
        Sym::Seq { elem_ty, len, elems } => Sym::Seq {
            elem_ty,
            len: PExpr::Let { var, val: Box::new(val.clone()), body: Box::new(len) },
            elems: elems.into_iter().map(|e| wrap_let_sym(var, val, e)).collect(),
        },
        Sym::WideSet { elem_ty, domain, chunks, possible, ir_ty } => Sym::WideSet {
            elem_ty,
            domain,
            chunks: chunks
                .into_iter()
                .map(|c| {
                    if matches!(c, PExpr::Bits(_)) {
                        c
                    } else {
                        PExpr::Let { var, val: Box::new(val.clone()), body: Box::new(c) }
                    }
                })
                .collect(),
            possible,
            ir_ty,
        },
        Sym::SetElems { elem_ty, elems, ir_ty } => Sym::SetElems {
            elem_ty,
            elems: elems.into_iter().map(|e| wrap_let_sym(var, val, e)).collect(),
            ir_ty,
        },
        other => other,
    }
}

/// Counts `PExpr` nodes, stopping early once `limit` is exceeded so huge trees cannot hang
/// budget checks.
fn count_pexpr_nodes_capped(e: &PExpr, limit: usize) -> usize {
    fn walk(e: &PExpr, rem: &mut usize) {
        if *rem == 0 {
            return;
        }
        *rem -= 1;
        match e {
            PExpr::Bool(_)
            | PExpr::Int(_)
            | PExpr::Bits(_)
            | PExpr::Var(_)
            | PExpr::Read { .. }
            | PExpr::MapLen { .. } => {}
            PExpr::ReadIndexed { index, .. }
            | PExpr::HasKey { index, .. }
            | PExpr::BitSingleton { idx: index, .. }
            | PExpr::Not(index)
            | PExpr::Neg(index)
            | PExpr::ToNat(index)
            | PExpr::BitLen(index)
            | PExpr::BitExtremum { set: index, .. }
            | PExpr::CheckSeqCap { len: index, .. }
            | PExpr::ExtractBits { val: index, .. } => walk(index, rem),
            PExpr::Bin { lhs, rhs, .. }
            | PExpr::BitIn { idx: lhs, set: rhs, .. }
            | PExpr::BitRange { lo: lhs, hi: rhs, .. } => {
                walk(lhs, rem);
                walk(rhs, rem);
            }
            PExpr::BitVecOp { a, b, .. }
            | PExpr::FloatOp { a, b, .. }
            | PExpr::RationalOp { a, b, .. } => {
                walk(a, rem);
                if let Some(b) = b {
                    walk(b, rem);
                }
            }
            PExpr::If { cond, then, otherwise } => {
                walk(cond, rem);
                walk(then, rem);
                walk(otherwise, rem);
            }
            PExpr::Let { val, body, .. } => {
                walk(val, rem);
                walk(body, rem);
            }
            PExpr::QuantRange { lo, hi, body, .. } => {
                walk(lo, rem);
                walk(hi, rem);
                walk(body, rem);
            }
            PExpr::QuantBits { words, body, .. } => {
                for w in words {
                    walk(w, rem);
                }
                walk(body, rem);
            }
            PExpr::PackBits { parts } => {
                for (_, _, p) in parts {
                    walk(p, rem);
                }
            }
        }
    }
    let mut rem = limit.saturating_add(1);
    walk(e, &mut rem);
    limit.saturating_add(1) - rem
}

fn is_cheap_pexpr(e: &PExpr) -> bool {
    matches!(
        e,
        PExpr::Bool(_) | PExpr::Int(_) | PExpr::Bits(_) | PExpr::Var(_) | PExpr::Read { .. }
    )
}

fn different(left: u32, right: u32) -> PExpr {
    PExpr::Bin { op: PBinOp::Ne, lhs: Box::new(PExpr::Var(left)), rhs: Box::new(PExpr::Var(right)) }
}

fn domain_offset(dom: &[Value]) -> i64 {
    match dom.first() {
        Some(Value::Int(lo)) => *lo,
        _ => 0,
    }
}

fn chunk_possible_mask(e: &PExpr, cbits: u32) -> u64 {
    let full = if cbits >= 64 { u64::MAX } else { (1u64 << cbits) - 1 };
    match e {
        PExpr::Bits(m) => *m & full,
        PExpr::Bin { op: PBinOp::BitAnd, lhs, rhs } => {
            chunk_possible_mask(lhs, cbits) & chunk_possible_mask(rhs, cbits)
        }
        PExpr::Bin { op: PBinOp::BitOr, lhs, rhs } => {
            chunk_possible_mask(lhs, cbits) | chunk_possible_mask(rhs, cbits)
        }
        PExpr::Bin { op: PBinOp::BitDiff, lhs, rhs } => {
            let lm = chunk_possible_mask(lhs, cbits);
            if let PExpr::Bits(rm) = rhs.as_ref() { lm & !rm } else { lm }
        }
        PExpr::If { then, otherwise, .. } => {
            chunk_possible_mask(then, cbits) | chunk_possible_mask(otherwise, cbits)
        }
        PExpr::Let { body, .. } => chunk_possible_mask(body, cbits),
        _ => full,
    }
}

fn chunks_possible_masks(chunks: &[PExpr], dom_len: usize) -> Vec<u64> {
    chunks
        .iter()
        .enumerate()
        .map(|(ci, c)| {
            let cbits = dom_len.saturating_sub(ci * 64).min(64) as u32;
            chunk_possible_mask(c, cbits)
        })
        .collect()
}

fn pexpr_bitor(a: PExpr, b: PExpr) -> PExpr {
    match (a, b) {
        (PExpr::Bits(0), x) | (x, PExpr::Bits(0)) => x,
        (PExpr::Bits(x), PExpr::Bits(y)) => PExpr::Bits(x | y),
        (x, y) => PExpr::Bin { op: PBinOp::BitOr, lhs: Box::new(x), rhs: Box::new(y) },
    }
}

fn pexpr_bitand(a: PExpr, b: PExpr) -> PExpr {
    match (a, b) {
        (PExpr::Bits(0), x) if pexpr_is_total(&x) => PExpr::Bits(0),
        (x, PExpr::Bits(0)) if pexpr_is_total(&x) => PExpr::Bits(0),
        (PExpr::Bits(x), PExpr::Bits(y)) => PExpr::Bits(x & y),
        (x, y) => PExpr::Bin { op: PBinOp::BitAnd, lhs: Box::new(x), rhs: Box::new(y) },
    }
}

/// Returns `None` if bit `idx` is statically guaranteed 0 (dead-bit pruning!), `Some(Bool(true))`
/// if statically guaranteed 1, or a `BitIn` test on the owning 64-bit chunk.
fn set_chunk_mem(chunks: &[PExpr], dom_len: usize, idx: usize) -> Option<PExpr> {
    let ci = idx / 64;
    let bi = idx % 64;
    match &chunks[ci] {
        PExpr::Bits(m) => {
            if ((*m >> bi) & 1) == 0 {
                None
            } else {
                Some(PExpr::Bool(true))
            }
        }
        chunk => {
            let cbits = (dom_len - ci * 64).min(64) as u32;
            Some(PExpr::BitIn {
                idx: Box::new(PExpr::Int(bi as i64)),
                set: Box::new(chunk.clone()),
                domain_len: cbits,
            })
        }
    }
}

fn div_zero() -> PExpr {
    PExpr::Bin { op: PBinOp::Div, lhs: Box::new(PExpr::Int(1)), rhs: Box::new(PExpr::Int(0)) }
}

/// Whether evaluating `e` can raise an error: bounded integer arithmetic cannot.
fn can_fail(e: &PExpr) -> bool {
    !pexpr_is_total(e) && int_bounds(e).is_none()
}

/// Whether `e` names a bound variable. Soundness (P2-AU): every binder (`let`, a parameter, an
/// action's `let`) already runs its value's errors, so a use of the variable doesn't repeat them.
fn is_bound(e: &Expr) -> bool {
    matches!(e.kind, ExprKind::Local(_))
}

/// Whether `wrap_let_sym` puts a binding around `sym` somewhere, so it runs with `sym`.
fn sym_carries_expr(sym: &Sym) -> bool {
    match sym {
        Sym::Expr(..) | Sym::Seq { .. } => true,
        Sym::MapUpd { base, updates, .. } => !updates.is_empty() || sym_carries_expr(base),
        Sym::WideSet { chunks, .. } => chunks.iter().any(|c| !matches!(c, PExpr::Bits(_))),
        Sym::Struct { fields: parts }
        | Sym::Ctor { args: parts, .. }
        | Sym::MapOf { entries: parts, .. }
        | Sym::SetElems { elems: parts, .. } => parts.iter().any(sym_carries_expr),
        Sym::State(_) | Sym::Const(_) | Sym::Slice { .. } => false,
    }
}

/// Collects the parts of `sym` that can fail and that the engine would evaluate, each with the
/// condition under which it is live: every part of a literal, but only the live slots of a
/// sequence (slot `i` is live iff `i < len`; a dead slot may hold a placeholder that always
/// fails) and only the updated key's value of a nested map update.
fn collect_live_parts(sym: &Sym, live: &PExpr, out: &mut Vec<(PExpr, PExpr)>) {
    let push = |e: &PExpr, out: &mut Vec<(PExpr, PExpr)>| {
        if can_fail(e) {
            out.push((live.clone(), e.clone()));
        }
    };
    match sym {
        Sym::Expr(pe, _) => push(pe, out),
        Sym::Struct { fields: parts }
        | Sym::Ctor { args: parts, .. }
        | Sym::MapOf { entries: parts, .. }
        | Sym::SetElems { elems: parts, .. } => {
            for p in parts {
                collect_live_parts(p, live, out);
            }
        }
        Sym::MapUpd { base, updates, .. } => {
            collect_live_parts(base, live, out);
            for (op, _) in updates {
                match op {
                    MapOp::Set(idx, v) => {
                        push(idx, out);
                        collect_live_parts(v, live, out);
                    }
                    MapOp::Remove(idx) => push(idx, out),
                    MapOp::SetDynNested { index, per_key } => {
                        push(index, out);
                        for (i, v) in per_key.iter().enumerate() {
                            let at = PExpr::Bin {
                                op: PBinOp::Eq,
                                lhs: Box::new(index.clone()),
                                rhs: Box::new(PExpr::Int(i as i64)),
                            };
                            collect_live_parts(v, &and_live(live, at), out);
                        }
                    }
                }
            }
        }
        Sym::Seq { len, elems, .. } => {
            push(len, out);
            for (i, e) in elems.iter().enumerate() {
                if let PExpr::Int(n) = len {
                    if (i as i64) < *n {
                        collect_live_parts(e, live, out);
                    }
                    continue;
                }
                let at = PExpr::Bin {
                    op: PBinOp::Lt,
                    lhs: Box::new(PExpr::Int(i as i64)),
                    rhs: Box::new(len.clone()),
                };
                collect_live_parts(e, &and_live(live, at), out);
            }
        }
        Sym::WideSet { chunks, .. } => {
            for c in chunks {
                push(c, out);
            }
        }
        Sym::State(_) | Sym::Const(_) | Sym::Slice { .. } => {}
    }
}

fn and_live(live: &PExpr, cond: PExpr) -> PExpr {
    match live {
        PExpr::Bool(true) => cond,
        l => PExpr::Bin { op: PBinOp::And, lhs: Box::new(l.clone()), rhs: Box::new(cond) },
    }
}

/// Whether `sym` is built from parts that lowering may evaluate only in part (P2-AU).
fn sym_is_composite(sym: &Sym) -> bool {
    !matches!(sym, Sym::State(_) | Sym::Const(_) | Sym::Slice { .. } | Sym::Expr(..))
}

fn collect_fallible_sym_exprs(sym: &Sym, out: &mut Vec<PExpr>) {
    match sym {
        Sym::Expr(pe, _) => {
            if !pexpr_is_total(pe) {
                out.push(pe.clone());
            }
        }
        Sym::Struct { fields } => {
            for f in fields {
                collect_fallible_sym_exprs(f, out);
            }
        }
        Sym::Ctor { args, .. } => {
            for a in args {
                collect_fallible_sym_exprs(a, out);
            }
        }
        Sym::MapOf { entries, .. } => {
            for e in entries {
                collect_fallible_sym_exprs(e, out);
            }
        }
        Sym::MapUpd { base, updates, .. } => {
            collect_fallible_sym_exprs(base, out);
            for (op, _) in updates {
                match op {
                    MapOp::Set(idx, v) => {
                        if !pexpr_is_total(idx) {
                            out.push(idx.clone());
                        }
                        collect_fallible_sym_exprs(v, out);
                    }
                    MapOp::Remove(idx) => {
                        if !pexpr_is_total(idx) {
                            out.push(idx.clone());
                        }
                    }
                    MapOp::SetDynNested { index, per_key } => {
                        if !pexpr_is_total(index) {
                            out.push(index.clone());
                        }
                        for v in per_key {
                            collect_fallible_sym_exprs(v, out);
                        }
                    }
                }
            }
        }
        Sym::Seq { len, elems, .. } => {
            if !pexpr_is_total(len) {
                out.push(len.clone());
            }
            for e in elems {
                collect_fallible_sym_exprs(e, out);
            }
        }
        Sym::WideSet { chunks, .. } => {
            for c in chunks {
                if !pexpr_is_total(c) {
                    out.push(c.clone());
                }
            }
        }
        Sym::SetElems { elems, .. } => {
            for e in elems {
                collect_fallible_sym_exprs(e, out);
            }
        }
        Sym::State(_) | Sym::Const(_) | Sym::Slice { .. } => {}
    }
}

fn pre_step_is_total(step: &PreStep) -> bool {
    match step {
        PreStep::Guard(e) | PreStep::Let { val: e, .. } => pexpr_is_total(e),
    }
}

fn has_fallible_pre(guards: &[PreStep]) -> bool {
    guards.iter().any(|s| !pre_step_is_total(s))
}

/// Whether `step` is a deterministic-total `If`/`Let`/`Yield` tree that can be folded directly
/// into `FieldWrite::Cond` / `FieldWrite::Let` on a single `FlatAction`.
fn step_is_gpu_det_total_if(step: &Step) -> bool {
    match step {
        Step::Yield(_) => true,
        Step::Let { then, .. } => step_is_gpu_det_total_if(then),
        Step::If { then, otherwise, .. } => {
            step_is_gpu_det_total_if(then) && step_is_gpu_det_total_if(otherwise)
        }
        Step::Any(bs) if bs.len() == 1 => step_is_gpu_det_total_if(&bs[0]),
        _ => false,
    }
}

/// Soundness (P2-AK): if a dead-end (`Step::Stop`, folded-false `require`, empty `OneOf`) is
/// reached after any fallible guard/let, emit a never-enabled `FlatAction` ending in `false` so
/// earlier runtime evaluation errors (`s[1]`, `6 / 0`, `m[k]`) are still raised faithfully.
fn emit_dead_end_if_fallible(guards: &[PreStep], action_name: &str, out: &mut Vec<FlatAction>) {
    if has_fallible_pre(guards) {
        let mut pre = guards.to_vec();
        pre.push(PreStep::Guard(PExpr::Bool(false)));
        out.push(FlatAction { name: action_name.to_owned(), pre, writes: Vec::new() });
    }
}

/// The same for `collect_step_yields` (P2-AU): a yield of the current state that ends in
/// `false`, so `enabled()` and a non-tail bind still raise the errors of the guards and `let`s
/// before a dead end, in order.
fn yield_dead_end_if_fallible(guards: &[PExpr], out: &mut Vec<(Vec<PExpr>, Sym)>) {
    if guards.iter().any(|g| !pexpr_is_total(g)) {
        let mut pre = guards.to_vec();
        pre.push(PExpr::Bool(false));
        out.push((pre, Sym::State(StateRef::Cur)));
    }
}

fn pexpr_is_total(e: &PExpr) -> bool {
    match e {
        PExpr::Bool(_)
        | PExpr::Int(_)
        | PExpr::Bits(_)
        | PExpr::Var(_)
        | PExpr::Read { .. }
        | PExpr::MapLen { .. } => true,
        PExpr::ReadIndexed { .. }
        | PExpr::BitExtremum { .. }
        | PExpr::BitSingleton { .. }
        | PExpr::CheckSeqCap { .. }
        | PExpr::Neg(_)
        | PExpr::ToNat(_)
        | PExpr::BitVecOp { .. }
        | PExpr::FloatOp { .. }
        | PExpr::RationalOp { .. }
        | PExpr::PackBits { .. } => false,
        PExpr::HasKey { index, .. }
        | PExpr::Not(index)
        | PExpr::BitLen(index)
        | PExpr::ExtractBits { val: index, .. } => pexpr_is_total(index),
        PExpr::BitIn { idx, set, .. } => pexpr_is_total(idx) && pexpr_is_total(set),
        PExpr::BitRange { lo, hi, .. } => pexpr_is_total(lo) && pexpr_is_total(hi),
        PExpr::Bin { op, lhs, rhs } => {
            !matches!(op, PBinOp::Add | PBinOp::Sub | PBinOp::Mul | PBinOp::Div | PBinOp::Rem)
                && pexpr_is_total(lhs)
                && pexpr_is_total(rhs)
        }
        PExpr::If { cond, then, otherwise } => {
            pexpr_is_total(cond) && pexpr_is_total(then) && pexpr_is_total(otherwise)
        }
        PExpr::Let { val, body, .. } => pexpr_is_total(val) && pexpr_is_total(body),
        // A loop with runtime bounds can fault on its span check (P1-W).
        PExpr::QuantRange { lo, hi, body, .. } => {
            !quant_range_is_dynamic(lo, hi)
                && pexpr_is_total(lo)
                && pexpr_is_total(hi)
                && pexpr_is_total(body)
        }
        PExpr::QuantBits { fold: SetFold::Choose, .. } => false,
        PExpr::QuantBits { words, body, .. } => {
            words.iter().all(pexpr_is_total) && pexpr_is_total(body)
        }
    }
}

fn int_bounds(e: &PExpr) -> Option<(i64, i64)> {
    match e {
        PExpr::Int(n) => Some((*n, *n)),
        PExpr::Read {
            kind: ScalarKind::Range { lo, hi, .. } | ScalarKind::IntervalInt { lo, hi, .. },
            ..
        } => Some((*lo, *hi)),
        PExpr::Read { kind: ScalarKind::MixedRadix { lo, radix, .. }, .. } if *radix > 0 => {
            Some((*lo, lo.saturating_add(i64::from(*radix) - 1)))
        }
        PExpr::Read {
            kind: ScalarKind::UnsignedInt { bits } | ScalarKind::Nat { bits }, ..
        } if *bits <= 30 => Some((0, (1i64 << *bits) - 1)),
        PExpr::Read { kind: ScalarKind::Enum { count, .. }, .. } if *count > 0 => {
            Some((0, i64::from(*count) - 1))
        }
        PExpr::Bin { op: PBinOp::Add, lhs, rhs } => {
            let (a0, a1) = int_bounds(lhs)?;
            let (b0, b1) = int_bounds(rhs)?;
            Some((a0.checked_add(b0)?, a1.checked_add(b1)?))
        }
        PExpr::Bin { op: PBinOp::Sub, lhs, rhs } => {
            let (a0, a1) = int_bounds(lhs)?;
            let (b0, b1) = int_bounds(rhs)?;
            Some((a0.checked_sub(b1)?, a1.checked_sub(b0)?))
        }
        _ => None,
    }
}

fn fold_const_bin(op: BinOp, l: &Sym, r: &Sym) -> Result<Option<Value>, Ineligible> {
    let (Sym::Const(lv), Sym::Const(rv)) = (l, r) else {
        return Ok(None);
    };
    let out = match (op, lv, rv) {
        (BinOp::And, Value::Bool(a), Value::Bool(b)) => Value::Bool(*a && *b),
        (BinOp::Or, Value::Bool(a), Value::Bool(b)) => Value::Bool(*a || *b),
        (BinOp::Implies, Value::Bool(a), Value::Bool(b)) => Value::Bool(!*a || *b),
        (BinOp::Eq, Value::Set(a), Value::Set(b)) => {
            Value::Bool(a.len() == b.len() && a.iter().all(|x| b.contains(x)))
        }
        (BinOp::Ne, Value::Set(a), Value::Set(b)) => {
            Value::Bool(!(a.len() == b.len() && a.iter().all(|x| b.contains(x))))
        }
        (BinOp::Eq, a, b) => Value::Bool(a == b),
        (BinOp::Ne, a, b) => Value::Bool(a != b),
        (BinOp::Lt, Value::Int(a), Value::Int(b)) => Value::Bool(a < b),
        (BinOp::Le, Value::Int(a), Value::Int(b)) => Value::Bool(a <= b),
        (BinOp::Gt, Value::Int(a), Value::Int(b)) => Value::Bool(a > b),
        (BinOp::Ge, Value::Int(a), Value::Int(b)) => Value::Bool(a >= b),
        (BinOp::Add, Value::Int(a), Value::Int(b)) => {
            Value::Int(a.checked_add(*b).ok_or_else(|| Ineligible::new("const add overflow"))?)
        }
        (BinOp::Sub, Value::Int(a), Value::Int(b)) => {
            Value::Int(a.checked_sub(*b).ok_or_else(|| Ineligible::new("const sub overflow"))?)
        }
        (BinOp::Mul, Value::Int(a), Value::Int(b)) => {
            Value::Int(a.checked_mul(*b).ok_or_else(|| Ineligible::new("const mul overflow"))?)
        }
        (BinOp::Div, Value::Int(a), Value::Int(b)) if *b != 0 => {
            Value::Int(a.checked_div(*b).ok_or_else(|| Ineligible::new("const div overflow"))?)
        }
        (BinOp::Rem, Value::Int(a), Value::Int(b)) if *b != 0 => {
            Value::Int(a.checked_rem(*b).ok_or_else(|| Ineligible::new("const rem overflow"))?)
        }
        (BinOp::In, a, Value::Set(s)) => Value::Bool(s.contains(a)),
        (BinOp::Subset, Value::Set(a), Value::Set(b)) => {
            Value::Bool(a.iter().all(|x| b.contains(x)))
        }
        (BinOp::Union, Value::Set(a), Value::Set(b)) => {
            let mut out = a.clone();
            out.extend(b.iter().cloned());
            canonical_set(out)
        }
        (BinOp::Intersect, Value::Set(a), Value::Set(b)) => {
            canonical_set(a.iter().filter(|x| b.contains(x)).cloned().collect())
        }
        (BinOp::Diff, Value::Set(a), Value::Set(b)) => {
            canonical_set(a.iter().filter(|x| !b.contains(x)).cloned().collect())
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}
