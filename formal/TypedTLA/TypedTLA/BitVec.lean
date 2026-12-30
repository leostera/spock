import TypedTLA.Inductive

/-!
# Typed TLA: Fixed-Width Machine Integers (`u8..u64`, `i8..i64`)

Proves the meta-theory of fixed-width bitvector integers alongside mathematical `Int`
and bounded intervals `Range`:

1. **Exact representable range & round-trip (`bvToIntVal_inBounds`, `bvToIntVal_ofInt_eq`)**:
   `bvToIntVal s a ∈ [bvMin s w, bvMax s w]` for all `a : BitVec w.bits`, and
   `BitVec.ofInt w.bits z` round-trips any in-bounds mathematical integer `z` identically.
2. **Signedness-aware canonical total order (`bv_valLt_iff`, `i8_signed_order_witness`)**:
   `Val.lt` on `.bv s w` agrees with mathematical `<` on `bvToIntVal s` (`-1i8 ≺ 1i8` while
   `1u8 ≺ 255u8`).
3. **Totality of wrapping, saturating, and bitwise operations
   (`wrapping_arith_total`, `saturating_arith_total`, `bitwise_total`)**.
4. **Exact in-bounds equivalence (`checked_wrapping_saturating_agree`) & overflow
   characterization (`checked_overflow_iff_err`)**: whenever the mathematical result of
   `+`, `-`, or `*` lies in `[bvMin s w, bvMax s w]`, checked, hardware two's-complement
   wrapping, and saturating modes all return the **exact same `BitVec w.bits`** whose
   denotation equals the mathematical `Int` result.
5. **Unified shift-bound theorem (`shift_guard_iff_nonneg_lt_width`) & edge-case litmus
   witnesses**: `b.toNat < w.bits` simultaneously enforces `0 ≤ b < w` for both signed
   and unsigned types; concrete verified witnesses for `(-128i8) / (-1i8) = err`,
   `1u8 << 8u8 = err` vs `wrapping_shl = 1u8`, arithmetic vs logical `>>`, and
   checked/wrapping/saturating `200u8 + 100u8`.
6. **Parametric overflow-free refinement (`math_int_refines_bv`)** across all 8 fixed-width
   integer types `(sign, width)`.
-/

namespace TypedTLA

/-! ## Exact Representable Range and Round-Trip Laws -/

/-- Every `a : BitVec w.bits` denotes a mathematical integer inside `[bvMin s w, bvMax s w]`. -/
theorem bvToIntVal_inBounds (s : Signedness) (w : IntWidth) (a : BitVec w.bits) :
    inBvBounds s w (bvToIntVal s a) = true := by
  simp only [inBvBounds, decide_eq_true_eq]
  cases s with
  | unsigned =>
    have hlt := a.isLt
    cases w <;> simp only [bvToIntVal, bvMin, bvMax, IntWidth.bits] at hlt ⊢ <;> omega
  | signed =>
    have hlo := BitVec.le_toInt a
    have hhi := @BitVec.toInt_lt w.bits a
    cases w <;> simp only [bvToIntVal, bvMin, bvMax, IntWidth.bits] at hlo hhi ⊢ <;> omega

/-- Every mathematical integer `z` in `[bvMin s w, bvMax s w]` round-trips through `BitVec.ofInt`. -/
theorem bvToIntVal_ofInt_eq (s : Signedness) (w : IntWidth) (z : Int)
    (h : inBvBounds s w z = true) :
    bvToIntVal s (BitVec.ofInt w.bits z) = z := by
  simp only [inBvBounds, decide_eq_true_eq] at h
  rcases h with ⟨hlo, hhi⟩
  cases s with
  | unsigned =>
    simp only [bvToIntVal, BitVec.toNat_ofInt]
    cases w <;> simp only [bvMin, bvMax, IntWidth.bits] at hlo hhi ⊢ <;> omega
  | signed =>
    simp only [bvToIntVal, BitVec.toInt_ofInt]
    cases w <;> simp only [bvMin, bvMax, IntWidth.bits] at hlo hhi ⊢ <;>
      exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ## Signedness-Aware Canonical Order (`≺_τ`) -/

/-- On any fixed-width type `(s, w)`, the canonical value order `Val.lt` coincides with
signedness-aware mathematical `<` and `evalBvCmpVal true`. -/
theorem bv_valLt_iff (s : Signedness) (w : IntWidth) (a b : BitVec w.bits) :
    (Val.lt (.bv s w a) (.bv s w b) ↔ bvToIntVal s a < bvToIntVal s b) ∧
    (evalBvCmpVal true s a b = true ↔ bvToIntVal s a < bvToIntVal s b) := by
  refine ⟨?_, by simp [evalBvCmpVal]⟩
  simp only [Val.lt, Val.cmp, and_self, ↓reduceIte, compare, compareOfLessAndEq]
  by_cases h1 : bvToIntVal s a < bvToIntVal s b
  · simp [h1]
  · by_cases h2 : bvToIntVal s a = bvToIntVal s b <;> simp [h1, h2]

/-- Signedness-aware order separates `-1i8 ≺ 1i8` from `1u8 ≺ 255u8` on identical bit pattern `0xFF`. -/
theorem i8_signed_order_witness :
    Val.lt (.bv .signed .w8 (BitVec.ofNat 8 0xFF)) (.bv .signed .w8 (BitVec.ofNat 8 1)) ∧
    Val.lt (.bv .unsigned .w8 (BitVec.ofNat 8 1)) (.bv .unsigned .w8 (BitVec.ofNat 8 0xFF)) := by
  decide

/-! ## Totality of Wrapping, Saturating, and Bitwise Operations -/

theorem wrapping_arith_total (op : BvArithOp) (s : Signedness) (w : IntWidth)
    (a b : BitVec w.bits) :
    ∃ r, evalBvArithVal .wrapping op s w a b = some r :=
  ⟨_, rfl⟩

theorem saturating_arith_total (op : BvArithOp) (s : Signedness) (w : IntWidth)
    (a b : BitVec w.bits) :
    ∃ r, evalBvArithVal .saturating op s w a b = some r ∧
      bvMin s w ≤ bvToIntVal s r ∧ bvToIntVal s r ≤ bvMax s w := by
  refine ⟨BitVec.ofInt w.bits (clampBv s w (mathArith op (bvToIntVal s a) (bvToIntVal s b))),
    rfl, ?_⟩
  have hb := bvToIntVal_inBounds s w
    (BitVec.ofInt w.bits (clampBv s w (mathArith op (bvToIntVal s a) (bvToIntVal s b))))
  simp only [inBvBounds, decide_eq_true_eq] at hb
  exact hb

theorem bitwise_total (op : BvBitOp) (s : Signedness) (w : IntWidth)
    (a b : BitVec w.bits)
    (hNonTrap : op = .band ∨ op = .bor ∨ op = .bxor ∨ op = .wrappingShl ∨ op = .wrappingShr) :
    ∃ r, evalBvBitwiseVal op s w a b = some r := by
  rcases hNonTrap with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-! ## Exact In-Bounds Agreement of Checked, Hardware Wrapping, Saturating, and Math `Int` -/

private def rawWrapOp {n : Nat} : BvArithOp → BitVec n → BitVec n → BitVec n
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

private theorem hardware_wrap_eq_ofInt_of_inBounds (op : BvArithOp) (s : Signedness)
    (w : IntWidth) (a b : BitVec w.bits)
    (hBounds : inBvBounds s w (mathArith op (bvToIntVal s a) (bvToIntVal s b)) = true) :
    rawWrapOp op a b =
      BitVec.ofInt w.bits (mathArith op (bvToIntVal s a) (bvToIntVal s b)) := by
  have hRound := bvToIntVal_ofInt_eq s w (mathArith op (bvToIntVal s a) (bvToIntVal s b)) hBounds
  simp only [inBvBounds, decide_eq_true_eq] at hBounds
  rcases hBounds with ⟨hlo, hhi⟩
  cases s with
  | unsigned =>
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    have hb := b.isLt
    simp only [bvToIntVal] at hRound hlo hhi ⊢
    cases op with
    | add =>
      simp only [rawWrapOp]
      rw [BitVec.toNat_add, BitVec.toNat_ofInt]
      cases w <;> simp only [mathArith, bvMin, bvMax, IntWidth.bits] at ha hb hlo hhi ⊢ <;>
        omega
    | sub =>
      simp only [rawWrapOp]
      rw [BitVec.toNat_sub, BitVec.toNat_ofInt]
      cases w <;> simp only [mathArith, bvMin, bvMax, IntWidth.bits] at ha hb hlo hhi ⊢ <;>
        omega
    | mul =>
      simp only [rawWrapOp]
      rw [BitVec.toNat_mul, BitVec.toNat_ofInt]
      have hprod : ((a.toNat : Int) * (b.toNat : Int)) = ((a.toNat * b.toNat : Nat) : Int) :=
        (Int.natCast_mul a.toNat b.toNat).symm
      simp only [mathArith, hprod] at hlo hhi ⊢
      have hlt : a.toNat * b.toNat < 2 ^ w.bits := by
        cases w <;> simp only [bvMax, IntWidth.bits] at hhi ⊢ <;> omega
      rw [Nat.mod_eq_of_lt hlt]
      cases w <;> simp only [bvMax, IntWidth.bits] at hhi ⊢ <;> omega
  | signed =>
    apply BitVec.eq_of_toInt_eq
    simp only [bvToIntVal] at hRound hlo hhi ⊢
    rw [hRound]
    cases op with
    | add =>
      simp only [rawWrapOp]
      rw [BitVec.toInt_add]
      cases w <;> simp only [mathArith, bvMin, bvMax, IntWidth.bits] at hlo hhi ⊢ <;>
        exact Int.bmod_eq_of_le (by omega) (by omega)
    | sub =>
      simp only [rawWrapOp]
      rw [BitVec.toInt_sub]
      cases w <;> simp only [mathArith, bvMin, bvMax, IntWidth.bits] at hlo hhi ⊢ <;>
        exact Int.bmod_eq_of_le (by omega) (by omega)
    | mul =>
      simp only [rawWrapOp]
      rw [BitVec.toInt_mul]
      cases w <;> simp only [mathArith, bvMin, bvMax, IntWidth.bits] at hlo hhi ⊢ <;>
        exact Int.bmod_eq_of_le (by omega) (by omega)

/-- **Exact In-Bounds Equivalence (`checked_wrapping_saturating_agree`):**
Whenever the mathematical result `z = mathArith op (bvToIntVal s a) (bvToIntVal s b)` lies
in `[bvMin s w, bvMax s w]`, checked, wrapping, and saturating arithmetic all return the
exact same `BitVec w.bits` denoting `z`. -/
theorem checked_wrapping_saturating_agree (op : BvArithOp) (s : Signedness) (w : IntWidth)
    (a b : BitVec w.bits)
    (hBounds : inBvBounds s w (mathArith op (bvToIntVal s a) (bvToIntVal s b)) = true) :
    let z := mathArith op (bvToIntVal s a) (bvToIntVal s b)
    let r := BitVec.ofInt w.bits z
    evalBvArithVal .checked op s w a b = some r ∧
    evalBvArithVal .wrapping op s w a b = some r ∧
    evalBvArithVal .saturating op s w a b = some r ∧
    bvToIntVal s r = z := by
  dsimp only
  have hRound := bvToIntVal_ofInt_eq s w _ hBounds
  have hWrap := hardware_wrap_eq_ofInt_of_inBounds op s w a b hBounds
  have hClamp : clampBv s w (mathArith op (bvToIntVal s a) (bvToIntVal s b)) =
      mathArith op (bvToIntVal s a) (bvToIntVal s b) := by
    simp only [inBvBounds, decide_eq_true_eq] at hBounds
    simp only [clampBv]
    split
    · omega
    · split <;> omega
  refine ⟨?_, ?_, ?_, hRound⟩
  · simp [evalBvArithVal, hBounds]
  · cases op <;> simp only [rawWrapOp] at hWrap <;> simp [evalBvArithVal, hWrap]
  · simp [evalBvArithVal, hClamp]

/-- **Checked Overflow Characterization (`checked_overflow_iff_err`):**
Checked `+`, `-`, `*` returns `none` (`EvalRes.err`) iff the mathematical result falls
outside `[bvMin s w, bvMax s w]`. -/
theorem checked_overflow_iff_err (op : BvArithOp) (s : Signedness) (w : IntWidth)
    (a b : BitVec w.bits) :
    evalBvArithVal .checked op s w a b = none ↔
      inBvBounds s w (mathArith op (bvToIntVal s a) (bvToIntVal s b)) = false := by
  simp only [evalBvArithVal]
  cases hb : inBvBounds s w (mathArith op (bvToIntVal s a) (bvToIntVal s b)) <;> simp

/-! ## Unified Shift Bound Law and Verified Edge-Case Litmus Witnesses -/

/-- **Unified Shift-Width Guard (`shift_guard_iff_nonneg_lt_width`):**
For every signed and unsigned width `8, 16, 32, 64`, the single unsigned check
`b.toNat < w.bits` holds iff `0 ≤ bvToIntVal s b ∧ bvToIntVal s b < w.bits`
(simultaneously rejecting negative signed shift counts and `≥ w` shift counts). -/
theorem shift_guard_iff_nonneg_lt_width (s : Signedness) (w : IntWidth) (b : BitVec w.bits) :
    b.toNat < w.bits ↔ (0 ≤ bvToIntVal s b ∧ bvToIntVal s b < w.bits) := by
  have hlt := b.isLt
  cases s with
  | unsigned =>
    cases w <;> simp only [bvToIntVal, IntWidth.bits] at hlt ⊢ <;> omega
  | signed =>
    rw [bvToIntVal, BitVec.toInt_eq_toNat_cond]
    by_cases hcond : 2 * b.toNat < 2 ^ w.bits
    · simp only [hcond, ↓reduceIte]
      cases w <;> simp only [IntWidth.bits] at hlt hcond ⊢ <;> omega
    · simp only [hcond, ↓reduceIte]
      cases w <;> simp only [IntWidth.bits] at hlt hcond ⊢ <;> omega

/-- Signed two's-complement asymmetry: `(-128i8) / (-1i8)` traps with `EvalRes.err`. -/
theorem i8_min_div_neg_one_err :
    eval (fun _ => none)
      (.bvDivRem false (.bvLit .signed .w8 (BitVec.ofInt 8 (-128)))
                       (.bvLit .signed .w8 (BitVec.ofInt 8 (-1)))) = .err := by
  decide

/-- Checked shift `1u8 << 8u8` traps, whereas `wrapping_shl(1u8, 8u8) = 1u8`. -/
theorem u8_checked_shl_vs_wrapping_shl :
    eval (fun _ => none)
      (.bvBitwise .shl (.bvLit .unsigned .w8 1) (.bvLit .unsigned .w8 8)) = .err ∧
    eval (fun _ => none)
      (.bvBitwise .wrappingShl (.bvLit .unsigned .w8 1) (.bvLit .unsigned .w8 8)) =
        .ok (.bv .unsigned .w8 1) := by
  decide

/-- Arithmetic right shift on `i8` sign-extends (`-4i8 >> 1 = -2i8`), whereas logical right
shift on `u8` zero-extends (`252u8 >> 1 = 126u8`). -/
theorem i8_ashr_vs_u8_lshr :
    eval (fun _ => none)
      (.bvBitwise .shr (.bvLit .signed .w8 (BitVec.ofInt 8 (-4)))
                       (.bvLit .signed .w8 (BitVec.ofInt 8 1))) =
        .ok (.bv .signed .w8 (BitVec.ofInt 8 (-2))) ∧
    eval (fun _ => none)
      (.bvBitwise .shr (.bvLit .unsigned .w8 252) (.bvLit .unsigned .w8 1)) =
        .ok (.bv .unsigned .w8 126) := by
  decide

/-- `200u8 + 100u8` across all three arithmetic modes: `.err` (checked), `44u8` (wrapping),
and `255u8` (saturating). -/
theorem u8_three_modes_witness :
    eval (fun _ => none)
      (.bvArith .checked .add (.bvLit .unsigned .w8 200) (.bvLit .unsigned .w8 100)) = .err ∧
    eval (fun _ => none)
      (.bvArith .wrapping .add (.bvLit .unsigned .w8 200) (.bvLit .unsigned .w8 100)) =
        .ok (.bv .unsigned .w8 44) ∧
    eval (fun _ => none)
      (.bvArith .saturating .add (.bvLit .unsigned .w8 200) (.bvLit .unsigned .w8 100)) =
        .ok (.bv .unsigned .w8 255) := by
  decide

/-! ## Parametric Overflow-Free Refinement Across All Fixed-Width Types -/

/-- State predicate asserting all fixed-width values extracted from state `st` lie strictly
within `[bvMin s w, bvMax s w]` (or experience no checked overflow on transitions). -/
def inFixedRange (s : Signedness) (w : IntWidth) (n : Int) : Prop :=
  bvMin s w ≤ n ∧ n ≤ bvMax s w

/-- **Parametric Fixed-Width Refinement (`math_int_refines_bv`):**
For every `(sign, width)` (`u8..u64`, `i8..i64`), whenever a fixed-width transition system
`(I_bv, R_bv)` agrees with its mathematical-integer abstraction `(I_Z, R_Z)` on all
overflow-free states (`NoOverflow`), every safety invariant proved on `(I_Z, R_Z)` holds
on all overflow-free executions of `(I_bv, R_bv)`. Generic, as `math_int_refines_i64`: the
agreement of the fixed-width and `Int` systems is a hypothesis, not discharged here. -/
theorem math_int_refines_bv {S : Type} (sign : Signedness) (width : IntWidth)
    {I_Z I_bv Inv : S → Prop} {R_Z R_bv : S → S → Prop}
    (proj : S → Int)
    (NoOverflow : S → Prop)
    (hRange : ∀ st, NoOverflow st → inFixedRange sign width (proj st))
    (hInitAgree : ∀ st, I_bv st → inFixedRange sign width (proj st) → I_Z st)
    (hStepAgree : ∀ st st', R_bv st st' →
      inFixedRange sign width (proj st) → inFixedRange sign width (proj st') → R_Z st st')
    (hSafeZ : ∀ st, Reachable I_Z R_Z st → Inv st) :
    ∀ (trace : List S) (hne : trace ≠ []),
      I_bv (trace.head hne) →
      (∀ st ∈ trace, NoOverflow st) →
      (∀ i (h : i + 1 < trace.length),
        R_bv (trace[i]) (trace[i + 1]) ∨ trace[i + 1] = trace[i]) →
      ∀ st ∈ trace, Inv st := by
  exact math_int_refines_i64
    (NoOverflow := NoOverflow)
    (fun st hi hno => hInitAgree st hi (hRange st hno))
    (fun st st' hr hno1 hno2 => hStepAgree st st' hr (hRange st hno1) (hRange st' hno2))
    hSafeZ

end TypedTLA
