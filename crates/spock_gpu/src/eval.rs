//! Bit-packed CPU reference evaluator and exact-state BFS runner for `PackedProgram` (RFD0010).
//!
//! Serves two roles:
//! 1. A 1:1 semantic oracle verifying `PackedProgram` against `spock_engine` (Cranelift) before
//!    comparing GPU output.
//! 2. A portable fallback when no GPU is present.

use rustc_hash::FxHashSet;
use spock_ir::{
    Rational, RationalOp,
    float::{FloatOp, FloatType, FloatVal},
};

use crate::{
    layout::{pack_rational_u64, read_bits, unpack_rational_u64, write_bits},
    lower::{FieldWrite, PBinOp, PExpr, PackedProgram, PreStep, ScalarKind, StateRef},
};

/// Result of running a packed BFS (either on CPU or on GPU).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PackedOutcome {
    Ok {
        distinct: u64,
        generated: u64,
        depth: u32,
    },
    InvariantViolated {
        name: String,
        depth: u32,
    },
    StepPropertyViolated {
        name: String,
        depth: u32,
    },
    Deadlock {
        depth: u32,
    },
    /// An unbounded `Int` field exceeded the current packed bit width `int_bits`; caller should
    /// retry with a wider `int_bits` (or fall back to Cranelift CPU).
    IntOverflow,
    /// A `BoundedSeq` exceeded the current capacity `seq_cap`; caller should retry with a wider
    /// `seq_cap` (or fall back to Cranelift CPU).
    SeqOverflow,
    /// A runtime set expression produced an element outside the finite GPU bitset domain
    /// (P0-U / P2-AN); caller should fall back to Cranelift CPU for exact set semantics.
    SetDomainExceeded,
    /// A loop with runtime bounds was wider than the per-thread GPU loop budget (P1-W); caller
    /// should fall back to Cranelift CPU.
    LoopBudgetExceeded,
    /// A runtime evaluation error (division by zero, out-of-domain map read, etc.) occurred;
    /// caller should fall back to `spock_engine` to report the exact error trace.
    EvalError,
    /// `Options::max_distinct` limit was exceeded.
    MaxDistinctExceeded {
        distinct: u64,
        generated: u64,
        depth: u32,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EvalFault {
    IntOverflow,
    SeqOverflow,
    SetDomainExceeded,
    LoopBudget,
    RangeViolation(usize),
    EvalError,
}

#[inline]
fn read_scalar(state: &[u32], bit_offset: u32, kind: ScalarKind) -> i64 {
    match kind {
        ScalarKind::Bool => i64::from(read_bits(state, bit_offset, 1)),
        ScalarKind::Range { lo, bits, .. } => lo + i64::from(read_bits(state, bit_offset, bits)),
        ScalarKind::SignedInt { bits } => {
            let bias = 1i64 << (bits - 1);
            i64::from(read_bits(state, bit_offset, bits)) - bias
        }
        ScalarKind::UnsignedInt { bits } => i64::from(read_bits(state, bit_offset, bits)),
        ScalarKind::Enum { bits, .. } | ScalarKind::RawBits { bits } => {
            i64::from(read_bits(state, bit_offset, bits))
        }
        ScalarKind::BitSet64 { bits } => {
            let lo = u64::from(read_bits(state, bit_offset, bits.min(32)));
            let hi = if bits > 32 {
                u64::from(read_bits(state, bit_offset + 32, bits - 32)) << 32
            } else {
                0
            };
            (lo | hi) as i64
        }
        ScalarKind::RawBits64 => {
            let lo = u64::from(read_bits(state, bit_offset, 32));
            let hi = u64::from(read_bits(state, bit_offset + 32, 32)) << 32;
            (lo | hi) as i64
        }
    }
}

#[inline]
fn write_scalar(
    state: &mut [u32],
    bit_offset: u32,
    kind: ScalarKind,
    val: i64,
    write_idx: usize,
) -> Result<(), EvalFault> {
    match kind {
        ScalarKind::Bool => {
            write_bits(state, bit_offset, 1, u32::from(val != 0));
            Ok(())
        }
        ScalarKind::Range { lo, hi, bits } => {
            if val < lo || val > hi {
                return Err(EvalFault::RangeViolation(write_idx));
            }
            write_bits(state, bit_offset, bits, (val - lo) as u32);
            Ok(())
        }
        ScalarKind::SignedInt { bits } => {
            let bias = 1i64 << (bits - 1);
            if val < -bias || val >= bias {
                return Err(EvalFault::IntOverflow);
            }
            write_bits(state, bit_offset, bits, (val + bias) as u32);
            Ok(())
        }
        ScalarKind::UnsignedInt { bits } => {
            let limit = 1i64 << bits;
            if val < 0 || val >= limit {
                return Err(EvalFault::IntOverflow);
            }
            write_bits(state, bit_offset, bits, val as u32);
            Ok(())
        }
        ScalarKind::Enum { count, bits } => {
            if val < 0 || val >= i64::from(count) {
                return Err(EvalFault::RangeViolation(write_idx));
            }
            write_bits(state, bit_offset, bits, val as u32);
            Ok(())
        }
        ScalarKind::RawBits { bits } => {
            write_bits(state, bit_offset, bits, val as u32);
            Ok(())
        }
        ScalarKind::BitSet64 { bits } => {
            let raw = val as u64;
            write_bits(state, bit_offset, bits.min(32), raw as u32);
            if bits > 32 {
                write_bits(state, bit_offset + 32, bits - 32, (raw >> 32) as u32);
            }
            Ok(())
        }
        ScalarKind::RawBits64 => {
            let raw = val as u64;
            write_bits(state, bit_offset, 32, raw as u32);
            write_bits(state, bit_offset + 32, 32, (raw >> 32) as u32);
            Ok(())
        }
    }
}

fn eval_expr(
    expr: &PExpr,
    cur: &[u32],
    next: Option<&[u32]>,
    vars: &mut Vec<(u32, i64)>,
) -> Result<i64, EvalFault> {
    match expr {
        PExpr::Bool(b) => Ok(i64::from(*b)),
        PExpr::Int(n) => Ok(*n),
        PExpr::Bits(b) => Ok(*b as i64),
        PExpr::Var(id) => {
            vars.iter().rev().find(|(k, _)| *k == *id).map(|(_, v)| *v).ok_or(EvalFault::EvalError)
        }
        PExpr::Read { which, bit_offset, kind } => {
            let s = match which {
                StateRef::Cur => cur,
                StateRef::Next => next.ok_or(EvalFault::EvalError)?,
            };
            Ok(read_scalar(s, *bit_offset, *kind))
        }
        PExpr::ReadIndexed { which, base_offset, stride_bits, count, is_partial, index, kind } => {
            let idx = eval_expr(index, cur, next, vars)?;
            if idx < 0 || idx >= i64::from(*count) {
                return Err(EvalFault::EvalError);
            }
            let s = match which {
                StateRef::Cur => cur,
                StateRef::Next => next.ok_or(EvalFault::EvalError)?,
            };
            let off = base_offset + (idx as u32) * *stride_bits;
            if *is_partial {
                if read_bits(s, off, 1) == 0 {
                    return Err(EvalFault::EvalError);
                }
                Ok(read_scalar(s, off + 1, *kind))
            } else {
                Ok(read_scalar(s, off, *kind))
            }
        }
        PExpr::HasKey { which, base_offset, slot_bits, count, index } => {
            let idx = eval_expr(index, cur, next, vars)?;
            if idx < 0 || idx >= i64::from(*count) {
                return Ok(0);
            }
            let s = match which {
                StateRef::Cur => cur,
                StateRef::Next => next.ok_or(EvalFault::EvalError)?,
            };
            let off = base_offset + (idx as u32) * *slot_bits;
            Ok(i64::from(read_bits(s, off, 1) != 0))
        }
        PExpr::MapLen { which, base_offset, slot_bits, count } => {
            let s = match which {
                StateRef::Cur => cur,
                StateRef::Next => next.ok_or(EvalFault::EvalError)?,
            };
            let mut n = 0i64;
            for i in 0..*count {
                if read_bits(s, base_offset + i * *slot_bits, 1) != 0 {
                    n += 1;
                }
            }
            Ok(n)
        }
        PExpr::Not(e) => Ok(i64::from(eval_expr(e, cur, next, vars)? == 0)),
        PExpr::Neg(e) => eval_expr(e, cur, next, vars)?.checked_neg().ok_or(EvalFault::EvalError),
        PExpr::Bin { op, lhs, rhs } => match op {
            PBinOp::And => {
                if eval_expr(lhs, cur, next, vars)? == 0 {
                    Ok(0)
                } else {
                    Ok(i64::from(eval_expr(rhs, cur, next, vars)? != 0))
                }
            }
            PBinOp::Or => {
                if eval_expr(lhs, cur, next, vars)? != 0 {
                    Ok(1)
                } else {
                    Ok(i64::from(eval_expr(rhs, cur, next, vars)? != 0))
                }
            }
            PBinOp::Implies => {
                if eval_expr(lhs, cur, next, vars)? == 0 {
                    Ok(1)
                } else {
                    Ok(i64::from(eval_expr(rhs, cur, next, vars)? != 0))
                }
            }
            _ => {
                let l = eval_expr(lhs, cur, next, vars)?;
                let r = eval_expr(rhs, cur, next, vars)?;
                match op {
                    PBinOp::Eq => Ok(i64::from(l == r)),
                    PBinOp::Ne => Ok(i64::from(l != r)),
                    PBinOp::Lt => Ok(i64::from(l < r)),
                    PBinOp::Le => Ok(i64::from(l <= r)),
                    PBinOp::Gt => Ok(i64::from(l > r)),
                    PBinOp::Ge => Ok(i64::from(l >= r)),
                    PBinOp::Add => l.checked_add(r).ok_or(EvalFault::EvalError),
                    PBinOp::Sub => l.checked_sub(r).ok_or(EvalFault::EvalError),
                    PBinOp::Mul => l.checked_mul(r).ok_or(EvalFault::EvalError),
                    PBinOp::Div => {
                        if r == 0 {
                            Err(EvalFault::EvalError)
                        } else {
                            l.checked_div(r).ok_or(EvalFault::EvalError)
                        }
                    }
                    PBinOp::Rem => {
                        if r == 0 {
                            Err(EvalFault::EvalError)
                        } else {
                            l.checked_rem(r).ok_or(EvalFault::EvalError)
                        }
                    }
                    PBinOp::BitOr => Ok(((l as u64) | (r as u64)) as i64),
                    PBinOp::BitAnd => Ok(((l as u64) & (r as u64)) as i64),
                    PBinOp::BitDiff => Ok(((l as u64) & !(r as u64)) as i64),
                    PBinOp::BitSubset => Ok(i64::from(((l as u64) & !(r as u64)) == 0)),
                    PBinOp::And | PBinOp::Or | PBinOp::Implies => unreachable!(),
                }
            }
        },
        PExpr::BitLen(e) => Ok(i64::from((eval_expr(e, cur, next, vars)? as u64).count_ones())),
        PExpr::BitIn { idx, set, domain_len } => {
            let i = eval_expr(idx, cur, next, vars)?;
            let s = eval_expr(set, cur, next, vars)? as u64;
            if i < 0 || i >= i64::from(*domain_len) {
                Ok(0)
            } else {
                Ok(i64::from(((s >> (i as u32)) & 1) != 0))
            }
        }
        PExpr::BitSingleton { idx, domain_len } => {
            let i = eval_expr(idx, cur, next, vars)?;
            if i < 0 || i >= i64::from(*domain_len) {
                return Err(EvalFault::SetDomainExceeded);
            }
            Ok((1u64 << (i as u32)) as i64)
        }
        PExpr::BitRange { lo, hi, domain_lo, domain_len } => {
            let a = eval_expr(lo, cur, next, vars)?;
            let b = eval_expr(hi, cur, next, vars)?;
            let mut bits = 0u64;
            for v in a..=b {
                let idx = v - *domain_lo;
                if idx >= 0 && idx < i64::from(*domain_len) {
                    bits |= 1u64 << (idx as u32);
                }
            }
            Ok(bits as i64)
        }
        PExpr::If { cond, then, otherwise } => {
            if eval_expr(cond, cur, next, vars)? != 0 {
                eval_expr(then, cur, next, vars)
            } else {
                eval_expr(otherwise, cur, next, vars)
            }
        }
        PExpr::Let { var, val, body } => {
            let v = eval_expr(val, cur, next, vars)?;
            vars.push((*var, v));
            let res = eval_expr(body, cur, next, vars);
            vars.pop();
            res
        }
        PExpr::QuantRange { exists, var, lo, hi, body } => {
            let a = eval_expr(lo, cur, next, vars)?;
            let b = eval_expr(hi, cur, next, vars)?;
            // The same span check as the emitted loop (P1-W).
            if a <= b
                && crate::lower::quant_range_is_dynamic(lo, hi)
                && (b as u64).wrapping_sub(a as u64) >= crate::lower::MAX_QUANT_RANGE_SPAN as u64
            {
                return Err(EvalFault::LoopBudget);
            }
            for v in a..=b {
                vars.push((*var, v));
                let res = eval_expr(body, cur, next, vars);
                vars.pop();
                let truth = res? != 0;
                if *exists && truth {
                    return Ok(1);
                }
                if !*exists && !truth {
                    return Ok(0);
                }
            }
            Ok(i64::from(!*exists))
        }
        PExpr::PackBits { parts } => {
            let mut acc = 0u32;
            for (off, kind, pe) in parts {
                let v = eval_expr(pe, cur, next, vars)?;
                let mut tmp = [0u32; 1];
                write_scalar(&mut tmp, 0, *kind, v, 0)?;
                acc |= tmp[0] << *off;
            }
            Ok(i64::from(acc))
        }
        PExpr::ExtractBits { val, bit_offset, kind } => {
            let raw = eval_expr(val, cur, next, vars)? as u32;
            let buf = [raw];
            Ok(read_scalar(&buf, *bit_offset, *kind))
        }
        PExpr::BitExtremum { is_max, set, domain_lo } => {
            let bits = eval_expr(set, cur, next, vars)? as u64;
            if bits == 0 {
                return Err(EvalFault::EvalError);
            }
            let idx = if *is_max { 63 - bits.leading_zeros() } else { bits.trailing_zeros() };
            Ok(*domain_lo + i64::from(idx))
        }
        PExpr::QuantBits { exists, var, words, domain_lo, domain_len, body } => {
            // Every word is evaluated before the first body, as the generated code does.
            let mut sets = Vec::with_capacity(words.len());
            for w in words {
                sets.push(eval_expr(w, cur, next, vars)? as u64);
            }
            for (w, mut bits) in (0u32..).zip(sets) {
                while bits != 0 {
                    let idx = 64 * w + bits.trailing_zeros();
                    bits &= bits - 1;
                    if idx >= *domain_len {
                        break;
                    }
                    vars.push((*var, *domain_lo + i64::from(idx)));
                    let res = eval_expr(body, cur, next, vars);
                    vars.pop();
                    let truth = res? != 0;
                    if *exists && truth {
                        return Ok(1);
                    }
                    if !*exists && !truth {
                        return Ok(0);
                    }
                }
            }
            Ok(i64::from(!*exists))
        }
        PExpr::CheckSeqCap { len, cap } => {
            let n = eval_expr(len, cur, next, vars)?;
            if n < 0 {
                return Err(EvalFault::EvalError);
            }
            if n > i64::from(*cap) {
                return Err(EvalFault::SeqOverflow);
            }
            Ok(n)
        }
        PExpr::FloatOp { op, ty, a, b } => {
            let va = eval_expr(a, cur, next, vars)?;
            let vb = match b {
                Some(rhs) => Some(eval_expr(rhs, cur, next, vars)?),
                None => None,
            };
            eval_float_op(*op, *ty, va, vb)
        }
        PExpr::RationalOp { op, a, b } => {
            let va = eval_expr(a, cur, next, vars)?;
            let vb = match b {
                Some(rhs) => Some(eval_expr(rhs, cur, next, vars)?),
                None => None,
            };
            eval_rational_op(*op, va, vb)
        }
    }
}

fn eval_float_op(op: FloatOp, ty: FloatType, va: i64, vb: Option<i64>) -> Result<i64, EvalFault> {
    let fa = || FloatVal::from_bits(ty, (va as u64) & ((1u64 << ty.bits()) - 1));
    let fb = || {
        let raw = vb.expect("binary float op rhs") as u64;
        FloatVal::from_bits(ty, raw & ((1u64 << ty.bits()) - 1))
    };
    let res = match op {
        FloatOp::FromInt(ft) => FloatVal::from_f64(ft, va as f64).bits as i64,
        FloatOp::Add
        | FloatOp::Sub
        | FloatOp::Mul
        | FloatOp::Div
        | FloatOp::Min
        | FloatOp::Max => fa().eval_binary(op, fb()).bits as i64,
        FloatOp::Neg
        | FloatOp::Abs
        | FloatOp::Floor
        | FloatOp::Ceil
        | FloatOp::Round
        | FloatOp::Trunc => fa().eval_unary(op).bits as i64,
        FloatOp::Eq => i64::from(fa().ieee_eq(fb())),
        FloatOp::Ne => i64::from(!fa().ieee_eq(fb())),
        FloatOp::Lt => i64::from(fa().ieee_lt(fb())),
        FloatOp::Le => i64::from(fa().ieee_le(fb())),
        FloatOp::Gt => i64::from(fa().ieee_gt(fb())),
        FloatOp::Ge => i64::from(fa().ieee_ge(fb())),
        FloatOp::TotalEq => i64::from(fa().bits == fb().bits),
        FloatOp::IsNan => i64::from(fa().is_nan()),
        FloatOp::IsInfinite => i64::from(fa().is_infinite()),
        FloatOp::IsFinite => i64::from(fa().is_finite()),
        _ => return Err(EvalFault::EvalError),
    };
    Ok(res)
}

fn eval_rational_op(op: RationalOp, va: i64, vb: Option<i64>) -> Result<i64, EvalFault> {
    let pack = |r: Rational| -> Result<i64, EvalFault> {
        pack_rational_u64(r).map(|b| b as i64).ok_or(EvalFault::SetDomainExceeded)
    };
    let ra = || unpack_rational_u64(va as u64);
    let rb = || unpack_rational_u64(vb.expect("binary rational op rhs") as u64);
    match op {
        RationalOp::New => {
            let d = vb.expect("den");
            if d == 0 {
                return Err(EvalFault::EvalError);
            }
            let r = Rational::new(va as i128, d as i128).ok_or(EvalFault::SetDomainExceeded)?;
            pack(r)
        }
        RationalOp::FromInt => pack(Rational::from_i64(va)),
        RationalOp::Num => Ok(ra().num()),
        RationalOp::Den => Ok(ra().den()),
        RationalOp::Add => pack(ra().checked_add(rb()).ok_or(EvalFault::SetDomainExceeded)?),
        RationalOp::Sub => pack(ra().checked_sub(rb()).ok_or(EvalFault::SetDomainExceeded)?),
        RationalOp::Mul => pack(ra().checked_mul(rb()).ok_or(EvalFault::SetDomainExceeded)?),
        RationalOp::Div => {
            let rhs = rb();
            if rhs.num() == 0 {
                return Err(EvalFault::EvalError);
            }
            pack(ra().checked_div(rhs).ok_or(EvalFault::SetDomainExceeded)?)
        }
        RationalOp::Neg => pack(ra().checked_neg().ok_or(EvalFault::SetDomainExceeded)?),
        RationalOp::Abs => pack(ra().abs().ok_or(EvalFault::SetDomainExceeded)?),
        RationalOp::Lt => Ok(i64::from(ra() < rb())),
        RationalOp::Le => Ok(i64::from(ra() <= rb())),
        RationalOp::Gt => Ok(i64::from(ra() > rb())),
        RationalOp::Ge => Ok(i64::from(ra() >= rb())),
        RationalOp::Floor => Ok(ra().floor()),
        RationalOp::Ceil => ra().ceil().ok_or(EvalFault::SetDomainExceeded),
        RationalOp::Trunc => Ok(ra().trunc()),
        RationalOp::Round => ra().round().ok_or(EvalFault::SetDomainExceeded),
        RationalOp::IsInt => Ok(i64::from(ra().is_int())),
    }
}

fn apply_writes(
    writes: &[FieldWrite],
    cur: &[u32],
    next_state: &mut [u32],
    vars: &mut Vec<(u32, i64)>,
) -> Result<(), (EvalFault, String)> {
    for (wi, w) in writes.iter().enumerate() {
        match w {
            FieldWrite::Scalar { bit_offset, kind, value, field_name } => {
                let v = eval_expr(value, cur, None, vars).map_err(|f| (f, field_name.clone()))?;
                write_scalar(next_state, *bit_offset, *kind, v, wi)
                    .map_err(|f| (f, field_name.clone()))?;
            }
            FieldWrite::Indexed {
                base_offset,
                stride_bits,
                count,
                is_partial,
                index,
                kind,
                value,
                field_name,
            } => {
                let idx = eval_expr(index, cur, None, vars).map_err(|f| (f, field_name.clone()))?;
                if idx < 0 || idx >= i64::from(*count) {
                    return Err((EvalFault::RangeViolation(wi), field_name.clone()));
                }
                let v = eval_expr(value, cur, None, vars).map_err(|f| (f, field_name.clone()))?;
                let off = base_offset + (idx as u32) * *stride_bits;
                if *is_partial {
                    write_bits(next_state, off, 1, 1);
                    write_scalar(next_state, off + 1, *kind, v, wi)
                        .map_err(|f| (f, field_name.clone()))?;
                } else {
                    write_scalar(next_state, off, *kind, v, wi)
                        .map_err(|f| (f, field_name.clone()))?;
                }
            }
            FieldWrite::RemoveKey { base_offset, slot_bits, count, index } => {
                let idx = eval_expr(index, cur, None, vars).map_err(|f| (f, "State".to_owned()))?;
                if idx < 0 || idx >= i64::from(*count) {
                    continue;
                }
                let off = base_offset + (idx as u32) * *slot_bits;
                for b in 0..*slot_bits {
                    write_bits(next_state, off + b, 1, 0);
                }
            }
            FieldWrite::ZeroBits { bit_offset, width } => {
                let mut off = *bit_offset;
                let mut rem = *width;
                while rem > 0 {
                    let chunk = rem.min(32);
                    write_bits(next_state, off, chunk, 0);
                    off += chunk;
                    rem -= chunk;
                }
            }
            FieldWrite::Cond { cond, then, otherwise } => {
                let c = eval_expr(cond, cur, None, vars).map_err(|f| (f, "State".to_owned()))?;
                if c != 0 {
                    apply_writes(then, cur, next_state, vars)?;
                } else {
                    apply_writes(otherwise, cur, next_state, vars)?;
                }
            }
            FieldWrite::Let { var, val, field_name } => {
                let v = eval_expr(val, cur, None, vars).map_err(|f| (f, field_name.clone()))?;
                vars.push((*var, v));
            }
        }
    }
    Ok(())
}

/// Runs exact-state level-synchronous BFS on CPU over `prog` starting from `init_packed`.
pub fn run_packed_cpu(
    prog: &PackedProgram,
    init_packed: &[Vec<u32>],
    init_generated: u64,
    max_distinct: Option<u64>,
) -> PackedOutcome {
    let mut seen: FxHashSet<Vec<u32>> = FxHashSet::default();
    let mut frontier: Vec<Vec<u32>> = Vec::with_capacity(init_packed.len());
    for s in init_packed {
        if seen.insert(s.clone()) {
            frontier.push(s.clone());
        }
    }
    let mut generated = init_generated;
    let mut depth = u32::from(!frontier.is_empty());
    if let Some(max) = max_distinct
        && seen.len() as u64 > max
    {
        return PackedOutcome::MaxDistinctExceeded {
            distinct: seen.len() as u64,
            generated,
            depth,
        };
    }
    let mut vars = Vec::with_capacity(16);
    let mut next_state = vec![0u32; prog.layout.words];

    while !frontier.is_empty() {
        let mut next_frontier = Vec::new();
        for cur in &frontier {
            let mut cur_succs = 0u64;
            for act in &prog.actions {
                vars.clear();
                let mut enabled = true;
                for step in &act.pre {
                    match step {
                        PreStep::Guard(g) => match eval_expr(g, cur, None, &mut vars) {
                            Ok(v) if v != 0 => {}
                            Ok(_) => {
                                enabled = false;
                                break;
                            }
                            Err(EvalFault::IntOverflow) => return PackedOutcome::IntOverflow,
                            Err(EvalFault::SeqOverflow) => return PackedOutcome::SeqOverflow,
                            Err(EvalFault::SetDomainExceeded) => {
                                return PackedOutcome::SetDomainExceeded;
                            }
                            Err(EvalFault::LoopBudget) => return PackedOutcome::LoopBudgetExceeded,
                            Err(EvalFault::EvalError | EvalFault::RangeViolation(_)) => {
                                return PackedOutcome::EvalError;
                            }
                        },
                        PreStep::Let { var, val } => match eval_expr(val, cur, None, &mut vars) {
                            Ok(v) => vars.push((*var, v)),
                            Err(EvalFault::IntOverflow) => return PackedOutcome::IntOverflow,
                            Err(EvalFault::SeqOverflow) => return PackedOutcome::SeqOverflow,
                            Err(EvalFault::SetDomainExceeded) => {
                                return PackedOutcome::SetDomainExceeded;
                            }
                            Err(EvalFault::LoopBudget) => return PackedOutcome::LoopBudgetExceeded,
                            Err(EvalFault::EvalError | EvalFault::RangeViolation(_)) => {
                                return PackedOutcome::EvalError;
                            }
                        },
                    }
                }
                if !enabled {
                    continue;
                }
                cur_succs += 1;
                generated += 1;

                next_state.copy_from_slice(cur);
                if let Err((fault, fname)) =
                    apply_writes(&act.writes, cur, &mut next_state, &mut vars)
                {
                    return match fault {
                        EvalFault::IntOverflow => PackedOutcome::IntOverflow,
                        EvalFault::SeqOverflow => PackedOutcome::SeqOverflow,
                        EvalFault::SetDomainExceeded => PackedOutcome::SetDomainExceeded,
                        EvalFault::LoopBudget => PackedOutcome::LoopBudgetExceeded,
                        EvalFault::RangeViolation(_) => {
                            PackedOutcome::InvariantViolated { name: fname, depth: depth + 1 }
                        }
                        EvalFault::EvalError => PackedOutcome::EvalError,
                    };
                }

                // Check step properties on non-stuttering `(cur, next_state)` (RFD0001:
                // stuttering steps satisfy every step property `[][P]_vars`, P2-AG).
                if next_state.as_slice() != cur.as_slice() {
                    for (name, prop) in &prog.step_properties {
                        match eval_expr(prop, cur, Some(&next_state), &mut vars) {
                            Ok(v) if v != 0 => {}
                            Ok(_) => {
                                return PackedOutcome::StepPropertyViolated {
                                    name: name.clone(),
                                    depth: depth + 1,
                                };
                            }
                            Err(EvalFault::IntOverflow) => return PackedOutcome::IntOverflow,
                            Err(EvalFault::SeqOverflow) => return PackedOutcome::SeqOverflow,
                            Err(EvalFault::SetDomainExceeded) => {
                                return PackedOutcome::SetDomainExceeded;
                            }
                            Err(EvalFault::LoopBudget) => return PackedOutcome::LoopBudgetExceeded,
                            Err(_) => return PackedOutcome::EvalError,
                        }
                    }
                }

                // Check state invariants on `next_state` (RFD0001: checked even if constraints fail).
                for (name, inv) in &prog.invariants {
                    match eval_expr(inv, &next_state, None, &mut vars) {
                        Ok(v) if v != 0 => {}
                        Ok(_) => {
                            return PackedOutcome::InvariantViolated {
                                name: name.clone(),
                                depth: depth + 1,
                            };
                        }
                        Err(EvalFault::IntOverflow) => return PackedOutcome::IntOverflow,
                        Err(EvalFault::SeqOverflow) => return PackedOutcome::SeqOverflow,
                        Err(EvalFault::SetDomainExceeded) => {
                            return PackedOutcome::SetDomainExceeded;
                        }
                        Err(EvalFault::LoopBudget) => return PackedOutcome::LoopBudgetExceeded,
                        Err(_) => return PackedOutcome::EvalError,
                    }
                }

                // Check state_constraints and step_constraints before counting/exploring `next_state`.
                let mut allowed = true;
                for c in &prog.constraints {
                    match eval_expr(c, &next_state, None, &mut vars) {
                        Ok(v) if v != 0 => {}
                        Ok(_) => {
                            allowed = false;
                            break;
                        }
                        Err(EvalFault::IntOverflow) => return PackedOutcome::IntOverflow,
                        Err(EvalFault::SeqOverflow) => return PackedOutcome::SeqOverflow,
                        Err(EvalFault::SetDomainExceeded) => {
                            return PackedOutcome::SetDomainExceeded;
                        }
                        Err(EvalFault::LoopBudget) => return PackedOutcome::LoopBudgetExceeded,
                        Err(_) => return PackedOutcome::EvalError,
                    }
                }
                if allowed {
                    for sc in &prog.step_constraints {
                        match eval_expr(sc, cur, Some(&next_state), &mut vars) {
                            Ok(v) if v != 0 => {}
                            Ok(_) => {
                                allowed = false;
                                break;
                            }
                            Err(EvalFault::IntOverflow) => return PackedOutcome::IntOverflow,
                            Err(EvalFault::SeqOverflow) => return PackedOutcome::SeqOverflow,
                            Err(EvalFault::SetDomainExceeded) => {
                                return PackedOutcome::SetDomainExceeded;
                            }
                            Err(EvalFault::LoopBudget) => return PackedOutcome::LoopBudgetExceeded,
                            Err(_) => return PackedOutcome::EvalError,
                        }
                    }
                }
                if allowed && seen.insert(next_state.clone()) {
                    next_frontier.push(next_state.clone());
                }
            }

            // Deadlock check (before constraints, matching TLC / RFD0001).
            if cur_succs == 0 && prog.deadlock {
                let is_terminal = match &prog.terminal {
                    None => false,
                    Some(t) => match eval_expr(t, cur, None, &mut vars) {
                        Ok(v) => v != 0,
                        Err(EvalFault::IntOverflow) => return PackedOutcome::IntOverflow,
                        Err(EvalFault::SeqOverflow) => return PackedOutcome::SeqOverflow,
                        Err(EvalFault::SetDomainExceeded) => {
                            return PackedOutcome::SetDomainExceeded;
                        }
                        Err(EvalFault::LoopBudget) => return PackedOutcome::LoopBudgetExceeded,
                        Err(_) => return PackedOutcome::EvalError,
                    },
                };
                if !is_terminal {
                    return PackedOutcome::Deadlock { depth };
                }
            }
        }
        if !next_frontier.is_empty() {
            depth += 1;
        }
        if let Some(max) = max_distinct
            && seen.len() as u64 > max
        {
            return PackedOutcome::MaxDistinctExceeded {
                distinct: seen.len() as u64,
                generated,
                depth,
            };
        }
        frontier = next_frontier;
    }

    PackedOutcome::Ok { distinct: seen.len() as u64, generated, depth }
}
