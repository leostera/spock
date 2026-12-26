/-!
# Typed TLA: Mechanized Soundness of Type-Directed Engine & GPU Optimizations

Proves the mathematical soundness (and adversarial sharpness counterexamples) of
Spock's static type-driven optimizations across `spock_engine` and `spock_gpu`:

1. **Next-Fairness `taken` Reduction** (`nextFairness_taken_edge_iff`,
   `nextFairness_taken_stutter_iff`, `nextFairness_taken_subaction_counterexample`)
2. **Dense Sum-Type Packing** (`denseVariant_decode_encode`,
   `denseVariant_encode_lt_total`, `denseVariant_encode_inj`)
3. **Masked BitSet Compaction** (`scatter_gather_eq_and`,
   `gather_scatter_eq_self`, `maskedBitSet_inj`)
4. **Constant Coordinate Elimination** (`constCoord_reach_bijection`)
5. **Mixed-Radix Product Packing** (`mixedRadix_decode_encode`,
   `mixedRadix_encode_lt_prod`, `mixedRadix_encode_inj`, `mixedRadix_set_eq`)
6. **Per-Field Tight Integer Intervals** (`fieldInterval_roundtrip`,
   `fieldInterval_inj`, `fieldInterval_oob_faults`, `fieldInterval_wrap_counterexample`)
7. **Immediate Finite-Domain Bitset `Set<T>` Homomorphism** (`bitset_mem_empty`,
   `bitset_mem_singleton`, `bitset_mem_union`, `bitset_mem_inter`,
   `bitset_mem_diff`, `bitset_subset_iff`, `bitset_eq_iff`, `bitset_card_eq`)
8. **Inline-62 Recording BFS Deferred Slot Resolution** (`deferred_resolve_exact`)
9. **GPU `Nat` Underflow/Overflow Trapping & `BitVec` Exactness**
   (`natGpu_add_sound`, `natGpu_sub_sound`, `natGpu_underflow_counterexample`,
    `bvGpu_add_exact`, `bvGpu_sub_exact`)
-/

namespace TypedTLA

/-! ### Part 1: Next-Fairness `taken` Reduction (`crates/spock_engine/src/properties.rs`) -/

/-- Exact TLA+ `taken(A, v)(s, t)` predicate: `∃ step ∈ A s, step = t ∧ v step ≠ v s`. -/
def fairTaken {S V : Type} (A : S → S → Prop) (v : S → V) (s t : S) : Prop :=
  ∃ step, A s step ∧ step = t ∧ v step ≠ v s

/-- When the fair action IS the model's `next` relation, `fairTaken next v s t`
    reduces identically to `v t ≠ v s` on every graph edge `next s t`. -/
theorem nextFairness_taken_edge_iff {S V : Type} (next : S → S → Prop) (v : S → V)
    {s t : S} (hedge : next s t) :
    fairTaken next v s t ↔ v t ≠ v s := by
  constructor
  · rintro ⟨step, _, rfl, hne⟩
    exact hne
  · intro hne
    exact ⟨t, hedge, rfl, hne⟩

/-- On any stuttering pair `(s, s)`, both `fairTaken A v s s` and `v s ≠ v s`
    are identically `False`. -/
theorem nextFairness_taken_stutter_iff {S V : Type} (A : S → S → Prop) (v : S → V) (s : S) :
    fairTaken A v s s ↔ v s ≠ v s := by
  constructor
  · rintro ⟨step, _, rfl, hne⟩
    exact hne
  · intro hne
    exact absurd rfl hne

/-- Sharpness counterexample: if the fair action `A` is a strict sub-action of `next`,
    replacing `fairTaken A id s t` by `t ≠ s` is unsound on a `next`-edge not in `A`. -/
theorem nextFairness_taken_subaction_counterexample :
    ∃ (next A : Bool → Bool → Prop) (s t : Bool),
      next s t ∧ (t ≠ s) ∧ ¬ fairTaken A id s t := by
  refine ⟨fun a b => a ≠ b, fun _ _ => False, false, true, by decide, by decide, ?_⟩
  rintro ⟨_, hA, _, _⟩
  exact hA

/-! ### Part 2: Dense Sum-Type Packing (`crates/spock_gpu/src/layout.rs`) -/

/-- Sum of payload cardinalities across constructors. -/
def sumCards : List Nat → Nat
  | [] => 0
  | c :: cs => c + sumCards cs

/-- Prefix offset of constructor `tag` inside `[0, sumCards cards)`. -/
def variantBase : List Nat → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | c :: cs, tag + 1 => c + variantBase cs tag

/-- Dense encoding of `(tag, payload)` given variant cardinalities `cards`. -/
def denseVariantEncode (cards : List Nat) (tag payload : Nat) : Nat :=
  variantBase cards tag + payload

/-- Dense decoding of `code` back to `(tag, payload)`. -/
def denseVariantDecode : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | c :: cs, code =>
      if code < c then
        some (0, code)
      else
        match denseVariantDecode cs (code - c) with
        | some (t, p) => some (t + 1, p)
        | none => none

/-- Well-formedness of `(tag, payload)` against `cards`. -/
def VariantValid : List Nat → Nat → Nat → Prop
  | [], _, _ => False
  | c :: _, 0, p => p < c
  | _ :: cs, tag + 1, p => VariantValid cs tag p

theorem denseVariant_encode_lt_total :
    ∀ (cards : List Nat) (tag payload : Nat),
      VariantValid cards tag payload →
      denseVariantEncode cards tag payload < sumCards cards
  | [], _, _, h => False.elim h
  | c :: cs, 0, p, h => by
      simp only [denseVariantEncode, variantBase, sumCards, Nat.zero_add]
      exact Nat.lt_of_lt_of_le h (Nat.le_add_right c (sumCards cs))
  | c :: cs, tag + 1, p, h => by
      have ih := denseVariant_encode_lt_total cs tag p h
      simp only [denseVariantEncode, variantBase, sumCards] at ih ⊢
      omega

theorem denseVariant_decode_encode :
    ∀ (cards : List Nat) (tag payload : Nat),
      VariantValid cards tag payload →
      denseVariantDecode cards (denseVariantEncode cards tag payload) = some (tag, payload)
  | [], _, _, h => False.elim h
  | c :: cs, 0, p, h => by
      have hpc : p < c := h
      simp only [denseVariantEncode, variantBase, Nat.zero_add, denseVariantDecode, hpc, ite_true]
  | c :: cs, tag + 1, p, h => by
      have ih := denseVariant_decode_encode cs tag p h
      simp only [denseVariantEncode, variantBase, denseVariantDecode] at ih ⊢
      have hnot : ¬ (c + variantBase cs tag + p < c) := by omega
      have hsub : c + variantBase cs tag + p - c = variantBase cs tag + p := by omega
      simp [hnot, hsub, ih]

theorem denseVariant_encode_inj (cards : List Nat) {t1 p1 t2 p2 : Nat}
    (h1 : VariantValid cards t1 p1) (h2 : VariantValid cards t2 p2)
    (heq : denseVariantEncode cards t1 p1 = denseVariantEncode cards t2 p2) :
    t1 = t2 ∧ p1 = p2 := by
  have hd1 := denseVariant_decode_encode cards t1 p1 h1
  have hd2 := denseVariant_decode_encode cards t2 p2 h2
  rw [heq] at hd1
  rw [hd1] at hd2
  injection hd2 with hp
  exact Prod.mk.inj hp

/-! ### Part 3: Masked BitSet Compaction (`crates/spock_gpu/src/compact.rs`) -/

/-- Recursive bit-by-bit specification of `gather_bits` on `n` low bits. -/
def gatherBitsN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, mask =>
      if mask % 2 = 1 then
        (x % 2) + 2 * gatherBitsN n (x / 2) (mask / 2)
      else
        gatherBitsN n (x / 2) (mask / 2)

/-- Recursive bit-by-bit specification of `scatter_bits` on `n` low bits. -/
def scatterBitsN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, packed, mask =>
      if mask % 2 = 1 then
        (packed % 2) + 2 * scatterBitsN n (packed / 2) (mask / 2)
      else
        2 * scatterBitsN n packed (mask / 2)

/-- Bitwise AND on the low `n` bits (matches `x &&& mask` when `mask < 2^n`). -/
def andN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, x, mask =>
      (if mask % 2 = 1 then x % 2 else 0) + 2 * andN n (x / 2) (mask / 2)

/-- Popcount of the low `n` bits of `mask`. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, mask => (mask % 2) + popcountN n (mask / 2)

theorem gatherBitsN_lt :
    ∀ (n x mask : Nat), gatherBitsN n x mask < 2 ^ popcountN n mask
  | 0, _, _ => by simp [gatherBitsN, popcountN]
  | n + 1, x, mask => by
      have ih := gatherBitsN_lt n (x / 2) (mask / 2)
      simp only [gatherBitsN, popcountN]
      by_cases hm : mask % 2 = 1
      · simp only [hm, ite_true]
        have hx : x % 2 < 2 := Nat.mod_lt x (by decide)
        rw [Nat.pow_add, Nat.pow_one]
        omega
      · have hm0 : mask % 2 = 0 := by omega
        simp only [hm, ite_false]
        rw [hm0, Nat.zero_add]
        exact ih

theorem scatter_gather_eq_and :
    ∀ (n x mask : Nat), scatterBitsN n (gatherBitsN n x mask) mask = andN n x mask
  | 0, _, _ => rfl
  | n + 1, x, mask => by
      simp only [gatherBitsN, scatterBitsN, andN]
      by_cases hm : mask % 2 = 1
      · simp only [hm, ite_true]
        have hx : x % 2 < 2 := Nat.mod_lt x (by decide)
        have hmod : (x % 2 + 2 * gatherBitsN n (x / 2) (mask / 2)) % 2 = x % 2 := by omega
        have hdiv : (x % 2 + 2 * gatherBitsN n (x / 2) (mask / 2)) / 2 =
            gatherBitsN n (x / 2) (mask / 2) := by omega
        rw [hmod, hdiv, scatter_gather_eq_and n (x / 2) (mask / 2)]
      · simp only [hm, ite_false, Nat.zero_add]
        rw [scatter_gather_eq_and n (x / 2) (mask / 2)]

theorem gather_scatter_eq_self :
    ∀ (n packed mask : Nat),
      packed < 2 ^ popcountN n mask →
      gatherBitsN n (scatterBitsN n packed mask) mask = packed
  | 0, packed, _, hp => by
      simp only [popcountN, Nat.pow_zero] at hp
      simp only [gatherBitsN]
      omega
  | n + 1, packed, mask, hp => by
      simp only [gatherBitsN, scatterBitsN]
      by_cases hm : mask % 2 = 1
      · simp only [hm, ite_true]
        simp only [popcountN, hm] at hp
        rw [Nat.pow_add, Nat.pow_one] at hp
        have hp2 : packed / 2 < 2 ^ popcountN n (mask / 2) := by omega
        have hmod : (packed % 2 + 2 * scatterBitsN n (packed / 2) (mask / 2)) % 2 =
            packed % 2 := by omega
        have hdiv : (packed % 2 + 2 * scatterBitsN n (packed / 2) (mask / 2)) / 2 =
            scatterBitsN n (packed / 2) (mask / 2) := by omega
        rw [hmod, hdiv, gather_scatter_eq_self n (packed / 2) (mask / 2) hp2]
        omega
      · have hm0 : mask % 2 = 0 := by omega
        simp only [popcountN, hm0, Nat.zero_add] at hp
        simp only [hm, ite_false]
        have hdiv : (2 * scatterBitsN n packed (mask / 2)) / 2 =
            scatterBitsN n packed (mask / 2) := by omega
        rw [hdiv, gather_scatter_eq_self n packed (mask / 2) hp]

/-- Injectivity of `gatherBitsN` on all bitsets confined to `mask` (`andN n x mask = x`). -/
theorem maskedBitSet_inj (n mask x y : Nat)
    (hx : andN n x mask = x) (hy : andN n y mask = y)
    (heq : gatherBitsN n x mask = gatherBitsN n y mask) : x = y := by
  have h1 := scatter_gather_eq_and n x mask
  have h2 := scatter_gather_eq_and n y mask
  rw [heq, h2, hy] at h1
  rw [hx] at h1
  exact h1.symm

/-! ### Part 4: Constant Coordinate Elimination (`crates/spock_gpu/src/compact.rs`) -/

/-- Reachability in `k` steps of a transition system. -/
inductive ReachK {S : Type} (init : S → Prop) (step : S → S → Prop) : Nat → S → Prop
  | zero {s : S} : init s → ReachK init step 0 s
  | succ {k : Nat} {s t : S} : ReachK init step k s → step s t → ReachK init step (k + 1) t

/-- If every initial state has `s.2 = c0` and every transition preserves `.2`,
    then projecting `S = D × C` onto `D` yields an exact 1-to-1 bijection of
    `k`-step reachable states with inverse `d ↦ (d, c0)`. -/
theorem constCoord_reach_bijection {D C : Type} (c0 : C)
    (init : D × C → Prop) (step : D × C → D × C → Prop)
    (hinit : ∀ s, init s → s.2 = c0)
    (hstep : ∀ s t, step s t → t.2 = s.2) :
    ∀ k (d : D) (c : C),
      ReachK init step k (d, c) ↔
        (c = c0 ∧ ReachK (fun x => init (x, c0)) (fun x y => step (x, c0) (y, c0)) k d) := by
  intro k
  induction k with
  | zero =>
      intro d c
      constructor
      · intro hr
        cases hr with
        | zero hi =>
            have hc := hinit (d, c) hi
            dsimp at hc
            subst hc
            exact ⟨rfl, .zero hi⟩
      · rintro ⟨rfl, hr⟩
        cases hr with
        | zero hi => exact .zero hi
  | succ k ih =>
      intro d c
      constructor
      · intro hr
        cases hr with
        | succ hr' hs =>
            rename_i s
            rcases s with ⟨ds, cs⟩
            have ⟨hcs, hrd⟩ := (ih ds cs).mp hr'
            cases hcs
            have hct := hstep (ds, c0) (d, c) hs
            dsimp at hct
            cases hct
            exact ⟨rfl, .succ hrd hs⟩
      · rintro ⟨hc, hr⟩
        cases hc
        cases hr with
        | succ hr' hs =>
            rename_i ds
            have hrs := (ih ds c0).mpr ⟨rfl, hr'⟩
            exact .succ hrs hs

/-! ### Part 5: Mixed-Radix Product Packing (`spock_gpu` & `spock_engine`) -/

/-- Product of a list of radices. -/
def radixProd : List Nat → Nat
  | [] => 1
  | r :: rs => r * radixProd rs

/-- Mixed-radix encoding of `xs` with radices `rs` (head is least-significant digit). -/
def mixedRadixEncode : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | r :: rs, x :: xs => x + r * mixedRadixEncode rs xs

/-- Mixed-radix decoding of `code` with radices `rs`. -/
def mixedRadixDecode : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, code => (code % r) :: mixedRadixDecode rs (code / r)

/-- Every digit is strictly within its radix. -/
def MixedRadixValid : List Nat → List Nat → Prop
  | [], [] => True
  | r :: rs, x :: xs => x < r ∧ MixedRadixValid rs xs
  | _, _ => False

theorem mixedRadix_encode_lt_prod :
    ∀ (rs xs : List Nat), MixedRadixValid rs xs →
      mixedRadixEncode rs xs < radixProd rs
  | [], [], _ => by simp [mixedRadixEncode, radixProd]
  | r :: rs, x :: xs, ⟨hxr, hrest⟩ => by
      have ih := mixedRadix_encode_lt_prod rs xs hrest
      simp only [mixedRadixEncode, radixProd]
      have hmul : r * mixedRadixEncode rs xs + r ≤ r * radixProd rs := by
        have h1 : mixedRadixEncode rs xs + 1 ≤ radixProd rs := ih
        calc
          r * mixedRadixEncode rs xs + r = r * (mixedRadixEncode rs xs + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          _ ≤ r * radixProd rs := Nat.mul_le_mul_left r h1
      omega
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem mixedRadix_decode_encode :
    ∀ (rs xs : List Nat), MixedRadixValid rs xs →
      mixedRadixDecode rs (mixedRadixEncode rs xs) = xs
  | [], [], _ => rfl
  | r :: rs, x :: xs, ⟨hxr, hrest⟩ => by
      have hrpos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le x) hxr
      simp only [mixedRadixEncode, mixedRadixDecode]
      have hmod : (x + r * mixedRadixEncode rs xs) % r = x := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxr]
      have hdiv : (x + r * mixedRadixEncode rs xs) / r = mixedRadixEncode rs xs := by
        rw [Nat.add_mul_div_left _ _ hrpos, Nat.div_eq_of_lt hxr, Nat.zero_add]
      rw [hmod, hdiv, mixedRadix_decode_encode rs xs hrest]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem mixedRadix_encode_inj (rs xs ys : List Nat)
    (hx : MixedRadixValid rs xs) (hy : MixedRadixValid rs ys)
    (heq : mixedRadixEncode rs xs = mixedRadixEncode rs ys) : xs = ys := by
  have h1 := mixedRadix_decode_encode rs xs hx
  have h2 := mixedRadix_decode_encode rs ys hy
  rw [heq] at h1
  rw [← h1, h2]

/-- Stride of coordinate `i` inside a mixed-radix word. -/
def radixStride : List Nat → Nat → Nat
  | _, 0 => 1
  | [], _ + 1 => 1
  | r :: rs, i + 1 => r * radixStride rs i

/-- O(1) algebraic single-coordinate update in a mixed-radix word:
    updating digit `i` from `old` to `v` shifts the packed integer by
    `(v - old) * stride(i)` (stated without subtraction as `encode(xs[i := v]) + old * stride = encode(xs) + v * stride`). -/
theorem mixedRadix_set_eq :
    ∀ (rs xs : List Nat) (i v : Nat) (hi : i < xs.length),
      rs.length = xs.length →
      mixedRadixEncode rs (xs.set i v) + (xs[i]'hi) * radixStride rs i =
        mixedRadixEncode rs xs + v * radixStride rs i
  | [], [], i, _, hi, _ => by simp at hi
  | r :: rs, x :: xs, 0, v, _, _ => by
      simp only [List.set, mixedRadixEncode, radixStride, List.getElem_cons_zero, Nat.mul_one]
      omega
  | r :: rs, x :: xs, i + 1, v, hi, hlen => by
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hlen' : rs.length = xs.length := Nat.succ.inj hlen
      have ih := mixedRadix_set_eq rs xs i v hi' hlen'
      simp only [List.set, mixedRadixEncode, radixStride, List.getElem_cons_succ]
      have hmul := congrArg (r * ·) ih
      simp only [Nat.mul_add] at hmul
      rw [Nat.mul_left_comm r (xs[i]'hi') (radixStride rs i),
          Nat.mul_left_comm r v (radixStride rs i)] at hmul
      omega
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen

/-! ### Part 6: Per-Field Tight Integer Interval Packing (`spock_gpu`) -/

/-- Encode an integer `x` into biased unsigned `bits`-wide storage for `[lo, hi]`
    with `hi - lo < 2^bits`, returning `none` (overflow fault) iff `x ∉ [lo, hi]`. -/
def encodeFieldInt (lo hi : Int) (x : Int) : Option Nat :=
  if lo ≤ x ∧ x ≤ hi then some (x - lo).toNat else none

/-- Decode biased unsigned storage back to mathematical `Int`. -/
def decodeFieldInt (lo : Int) (u : Nat) : Int :=
  lo + (u : Int)

theorem fieldInterval_roundtrip (lo hi x : Int) (h : lo ≤ x ∧ x ≤ hi) :
    ∃ u, encodeFieldInt lo hi x = some u ∧
      u ≤ (hi - lo).toNat ∧
      decodeFieldInt lo u = x := by
  refine ⟨(x - lo).toNat, ?_, ?_, ?_⟩
  · simp [encodeFieldInt, h]
  · omega
  · simp only [decodeFieldInt]
    omega

theorem fieldInterval_oob_faults (lo hi x : Int) :
    encodeFieldInt lo hi x = none ↔ ¬ (lo ≤ x ∧ x ≤ hi) := by
  simp [encodeFieldInt]

theorem fieldInterval_inj (lo hi x y : Int) {u : Nat}
    (hx : encodeFieldInt lo hi x = some u)
    (hy : encodeFieldInt lo hi y = some u) : x = y := by
  simp only [encodeFieldInt] at hx hy
  split at hx <;> try contradiction
  split at hy <;> try contradiction
  injection hx with hux
  injection hy with huy
  omega

/-- Sharpness counterexample: wrapping into `2^bits` without a bounds trap collides
    distinct integers `0` and `2^3 = 8` in 3-bit storage. -/
theorem fieldInterval_wrap_counterexample :
    ∃ (x y : Nat), x ≠ y ∧ x % (2 ^ 3) = y % (2 ^ 3) :=
  ⟨0, 8, by decide, by decide⟩

/-! ### Part 7: Immediate Finite-Domain Bitset `Set<T>` Homomorphism (CPU `Word`) -/

/-- Membership of element index `i` in a finite-domain bitset `m : Nat`. -/
def bitsetMem (m i : Nat) : Bool :=
  (m / 2 ^ i) % 2 = 1

/-- Canonical finite-domain set represented as a bitmask `< 2^n`. -/
structure FinBitSet (n : Nat) where
  mask : Nat
  bound : mask < 2 ^ n

def FinBitSet.empty (n : Nat) : FinBitSet n :=
  ⟨0, Nat.two_pow_pos n⟩

def FinBitSet.singleton {n : Nat} (i : Nat) (hi : i < n) : FinBitSet n :=
  ⟨2 ^ i, Nat.pow_lt_pow_right (by decide) hi⟩

def FinBitSet.union {n : Nat} (a b : FinBitSet n) : FinBitSet n :=
  ⟨a.mask ||| b.mask, Nat.or_lt_two_pow a.bound b.bound⟩

def FinBitSet.inter {n : Nat} (a b : FinBitSet n) : FinBitSet n :=
  ⟨a.mask &&& b.mask, Nat.and_lt_two_pow a.mask b.bound⟩

/-- Bitwise difference `a \ b` restricted to `n` bits. -/
def bitDiffN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b =>
      (if a % 2 = 1 ∧ b % 2 = 0 then 1 else 0) + 2 * bitDiffN n (a / 2) (b / 2)

theorem bitDiffN_lt : ∀ (n a b : Nat), bitDiffN n a b < 2 ^ n
  | 0, _, _ => by simp [bitDiffN]
  | n + 1, a, b => by
      have ih := bitDiffN_lt n (a / 2) (b / 2)
      simp only [bitDiffN]
      rw [Nat.pow_succ']
      split <;> omega

def FinBitSet.diff {n : Nat} (a b : FinBitSet n) : FinBitSet n :=
  ⟨bitDiffN n a.mask b.mask, bitDiffN_lt n a.mask b.mask⟩

theorem bitsetMem_eq_testBit (m i : Nat) : bitsetMem m i = m.testBit i := by
  simp only [bitsetMem, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (m / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
      have hk : k = 0 := by omega
      subst hk
      rfl

private theorem testBit_eq_false_of_lt_pow {x i : Nat} (h : x < 2 ^ i) : x.testBit i = false := by
  rw [← bitsetMem_eq_testBit, bitsetMem, Nat.div_eq_of_lt h]
  rfl

theorem bitset_mem_empty (n i : Nat) :
    bitsetMem (FinBitSet.empty n).mask i = false := by
  rw [bitsetMem_eq_testBit]
  simp [FinBitSet.empty]

theorem bitset_mem_singleton {n : Nat} (j : Nat) (hj : j < n) (i : Nat) :
    bitsetMem (FinBitSet.singleton j hj).mask i = (i == j) := by
  rw [bitsetMem_eq_testBit]
  simp only [FinBitSet.singleton, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h; simp
  · have hne : j ≠ i := Ne.symm h
    simp [h, hne]

theorem bitset_mem_union {n : Nat} (a b : FinBitSet n) (i : Nat) :
    bitsetMem (a.union b).mask i = (bitsetMem a.mask i || bitsetMem b.mask i) := by
  simp only [bitsetMem_eq_testBit, FinBitSet.union, Nat.testBit_or]

theorem bitset_mem_inter {n : Nat} (a b : FinBitSet n) (i : Nat) :
    bitsetMem (a.inter b).mask i = (bitsetMem a.mask i && bitsetMem b.mask i) := by
  simp only [bitsetMem_eq_testBit, FinBitSet.inter, Nat.testBit_and]

private theorem testBit_bitDiffN :
    ∀ (n a b i : Nat), i < n →
      (bitDiffN n a b).testBit i = (a.testBit i && !b.testBit i)
  | 0, _, _, _, hi => by omega
  | n + 1, a, b, 0, _ => by
      simp only [bitDiffN, Nat.testBit_zero]
      have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
      have hb : b % 2 < 2 := Nat.mod_lt b (by decide)
      by_cases h1 : a % 2 = 1 <;> by_cases h2 : b % 2 = 0 <;> simp [h1, h2] <;> omega
  | n + 1, a, b, i + 1, hi => by
      have ih := testBit_bitDiffN n (a / 2) (b / 2) i (Nat.lt_of_succ_lt_succ hi)
      simp only [bitDiffN, Nat.testBit_succ]
      have hdiv : ∀ (c : Nat), c ≤ 1 → (c + 2 * bitDiffN n (a / 2) (b / 2)) / 2 =
          bitDiffN n (a / 2) (b / 2) := by
        intro c hc; omega
      split
      · rw [hdiv 1 (by decide), ih]
      · rw [hdiv 0 (by decide), ih]

theorem bitset_mem_diff {n : Nat} (a b : FinBitSet n) (i : Nat) (hi : i < n) :
    bitsetMem (a.diff b).mask i = (bitsetMem a.mask i && !bitsetMem b.mask i) := by
  simp only [bitsetMem_eq_testBit, FinBitSet.diff]
  exact testBit_bitDiffN n a.mask b.mask i hi

theorem bitset_eq_iff {n : Nat} (a b : FinBitSet n) :
    a.mask = b.mask ↔ ∀ i < n, bitsetMem a.mask i = bitsetMem b.mask i := by
  constructor
  · intro h i _; rw [h]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · have := h i hi
      simpa [bitsetMem_eq_testBit] using this
    · have hge : n ≤ i := Nat.le_of_not_lt hi
      have ha : a.mask < 2 ^ i :=
        Nat.lt_of_lt_of_le a.bound (Nat.pow_le_pow_right (by decide) hge)
      have hb : b.mask < 2 ^ i :=
        Nat.lt_of_lt_of_le b.bound (Nat.pow_le_pow_right (by decide) hge)
      rw [testBit_eq_false_of_lt_pow ha, testBit_eq_false_of_lt_pow hb]

theorem bitset_subset_iff {n : Nat} (a b : FinBitSet n) :
    (a.mask &&& b.mask) = a.mask ↔
      ∀ i < n, bitsetMem a.mask i = true → bitsetMem b.mask i = true := by
  constructor
  · intro h i _ ha
    rw [bitsetMem_eq_testBit] at ha ⊢
    have := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_and, ha] at this
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < n
    · cases ha : a.mask.testBit i with
      | false => simp
      | true =>
          have hb := h i hi (by simpa [bitsetMem_eq_testBit] using ha)
          rw [bitsetMem_eq_testBit] at hb
          simp [hb]
    · have hge : n ≤ i := Nat.le_of_not_lt hi
      have ha : a.mask < 2 ^ i :=
        Nat.lt_of_lt_of_le a.bound (Nat.pow_le_pow_right (by decide) hge)
      rw [testBit_eq_false_of_lt_pow ha]
      simp

/-- List of indices `< n` whose bit is set in `m`. -/
def bitsetElems : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, m =>
      let rest := bitsetElems n (m / 2) |>.map (· + 1)
      if m % 2 = 1 then 0 :: rest else rest

theorem bitset_card_eq : ∀ (n m : Nat), (bitsetElems n m).length = popcountN n m
  | 0, _ => rfl
  | n + 1, m => by
      have ih := bitset_card_eq n (m / 2)
      simp only [bitsetElems, popcountN]
      by_cases hm : m % 2 = 1
      · simp [hm, ih]; omega
      · have hm0 : m % 2 = 0 := by omega
        simp [hm0, ih]

/-- Strict lexicographic order on ascending `List Nat`. -/
def listLexLt : List Nat → List Nat → Prop
  | [], _ :: _ => True
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ listLexLt xs ys)
  | _, [] => False

/-- Bitwise order predicate mirroring `(ma ^ mb)` lowest differing bit:
    returns `true` iff at the least bit position `i < n` where `a` and `b` differ,
    `a` has bit `1` and `b` has bit `0`. -/
def bitsetFirstDiffInA : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
      if a % 2 ≠ b % 2 then
        a % 2 = 1
      else
        bitsetFirstDiffInA n (a / 2) (b / 2)

private theorem listLexLt_map_succ (xs ys : List Nat) :
    listLexLt (xs.map (· + 1)) (ys.map (· + 1)) ↔ listLexLt xs ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp [listLexLt]
  | cons x xs ih =>
      cases ys with
      | nil => simp [listLexLt]
      | cons y ys =>
          simp only [List.map_cons, listLexLt]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · left; omega
            · right; exact ⟨by omega, (ih ys).mp h2⟩
          · rintro (h | ⟨h1, h2⟩)
            · left; omega
            · right; exact ⟨by omega, (ih ys).mpr h2⟩

private theorem bitsetElems_map_succ_pos (n m : Nat) :
    ∀ x ∈ (bitsetElems n m).map (· + 1), 0 < x := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
  omega

/-- Soundness of the O(1) `(ma ^ mb)` lowest-differing-bit lexicographic comparator
    for equal-cardinality bitsets: for any two `n`-bit masks with equal popcount,
    canonical element-by-element `<` holds iff the least differing bit is set in `a`. -/
theorem bitset_lex_order_iff :
    ∀ (n a b : Nat),
      popcountN n a = popcountN n b →
      (listLexLt (bitsetElems n a) (bitsetElems n b) ↔ bitsetFirstDiffInA n a b = true)
  | 0, _, _, _ => by simp [bitsetElems, listLexLt, bitsetFirstDiffInA]
  | n + 1, a, b, hcard => by
      simp only [popcountN] at hcard
      simp only [bitsetElems, bitsetFirstDiffInA]
      have ha : a % 2 < 2 := Nat.mod_lt a (by decide)
      have hb : b % 2 < 2 := Nat.mod_lt b (by decide)
      by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1
      · -- Both contain 0: drop 0 and recurse on shifted tails.
        have htail : popcountN n (a / 2) = popcountN n (b / 2) := by omega
        rw [ha1, hb1]
        simp only [ite_true, ne_eq, not_true_eq_false, ite_false, listLexLt, Nat.lt_irrefl,
          false_or, true_and]
        rw [listLexLt_map_succ]
        exact bitset_lex_order_iff n (a / 2) (b / 2) htail
      · -- `a` contains 0, `b` does not; equal cardinality forces `b`'s tail non-empty with head > 0.
        have hb0 : b % 2 = 0 := by omega
        have hblen : 0 < ((bitsetElems n (b / 2)).map (· + 1)).length := by
          rw [List.length_map, bitset_card_eq]
          omega
        rw [ha1, hb0]
        simp only [ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, decide_true,
          Nat.zero_ne_one, ite_false]
        cases hcons : (bitsetElems n (b / 2)).map (· + 1) with
        | nil => simp [hcons] at hblen
        | cons y ys =>
            have hy : 0 < y := bitsetElems_map_succ_pos n (b / 2) y (by rw [hcons]; simp)
            simp [listLexLt, hy]
      · -- `b` contains 0, `a` does not; equal cardinality forces `a`'s tail non-empty with head > 0.
        have ha0 : a % 2 = 0 := by omega
        have halen : 0 < ((bitsetElems n (a / 2)).map (· + 1)).length := by
          rw [List.length_map, bitset_card_eq]
          omega
        rw [ha0, hb1]
        simp only [ite_true, ne_eq, Nat.zero_ne_one, not_false_eq_true, decide_false,
          ite_false, Bool.false_eq_true, iff_false]
        cases hcons : (bitsetElems n (a / 2)).map (· + 1) with
        | nil => simp [hcons] at halen
        | cons x xs =>
            have hx : 0 < x := bitsetElems_map_succ_pos n (a / 2) x (by rw [hcons]; simp)
            simp only [listLexLt]
            rintro (h | ⟨h, _⟩) <;> omega
      · -- Neither contains 0: recurse on shifted tails.
        have ha0 : a % 2 = 0 := by omega
        have hb0 : b % 2 = 0 := by omega
        have htail : popcountN n (a / 2) = popcountN n (b / 2) := by omega
        rw [ha0, hb0]
        simp only [Nat.zero_ne_one, ite_false, ne_eq, not_true_eq_false]
        rw [listLexLt_map_succ]
        exact bitset_lex_order_iff n (a / 2) (b / 2) htail

/-- Universal empty set word `Word::EMPTY_SET = Tag::SmallIntSet <<< 56`. -/
def EMPTY_SET_WORD : Nat := 17 * 2 ^ 56

/-- Canonical encoding of a named small bitset (`SmallAtomSet` / `SmallCtorSet`):
    mask 0 maps to `EMPTY_SET_WORD`; non-zero mask maps to `hdr + mask` where
    `hdr` occupies bits 32..63. -/
def encodeNamedSmallSet (hdr mask : Nat) : Nat :=
  if mask = 0 then EMPTY_SET_WORD else hdr + mask

/-- Low 32 bits of `encodeNamedSmallSet (hdr_hi * 2^32) mask` equal `mask` uniformly
    for both `EMPTY_SET_WORD` and non-empty sets without branching on emptiness. -/
theorem encodeNamedSmallSet_low32 (hdr_hi mask : Nat) (hm : mask < 2 ^ 32) :
    encodeNamedSmallSet (hdr_hi * 2 ^ 32) mask % 2 ^ 32 = mask := by
  unfold encodeNamedSmallSet EMPTY_SET_WORD
  split
  · next h0 =>
    subst h0
    have : 17 * 2 ^ 56 = (17 * 2 ^ 24) * 2 ^ 32 := by decide
    rw [this, Nat.mul_mod_left]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

/-- Branchless membership test on `encodeNamedSmallSet`: testing bit `d < 32` of the
    encoded word agrees with `mask.testBit d` even when `mask = 0` (`EMPTY_SET_WORD`). -/
theorem encodeNamedSmallSet_testBit (hdr_hi mask d : Nat) (hm : mask < 2 ^ 32) (hd : d < 32) :
    (encodeNamedSmallSet (hdr_hi * 2 ^ 32) mask).testBit d = mask.testBit d := by
  have h1 : (encodeNamedSmallSet (hdr_hi * 2 ^ 32) mask % 2 ^ 32).testBit d =
      (encodeNamedSmallSet (hdr_hi * 2 ^ 32) mask).testBit d := by
    rw [Nat.testBit_mod_two_pow]
    simp [hd]
  rw [← h1, encodeNamedSmallSet_low32 hdr_hi mask hm]

/-- Contiguous word-step iteration: for aligned `base = base_hi * 2^32` and
    `first + i < 2^32`, `(base + first) + i = base + (first + i)` with zero carry into `base`. -/
theorem contiguous_word_step_exact (base_hi first i : Nat) (h : first + i < 2 ^ 32) :
    (base_hi * 2 ^ 32 + first) + i = base_hi * 2 ^ 32 + (first + i) ∧
    ((base_hi * 2 ^ 32 + first) + i) % 2 ^ 32 = first + i := by
  constructor
  · omega
  · rw [Nat.add_assoc, Nat.add_comm (base_hi * 2 ^ 32), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h]

/-! ### Part 8: Inline-62 Recording BFS Deferred Slot Resolution (`spock_gpu`) -/

/-- Edge destination written during lock-free inline-62 recording:
    either already resolved to `id`, or deferred to hash table slot `slot`. -/
inductive RecordedDst (Slot Id : Type) where
  | direct (id : Id)
  | deferred (slot : Slot)

/-- Post-barrier resolution pass converting deferred slots via the completed `tableId`. -/
def resolveDst {Slot Id : Type} (tableId : Slot → Option Id) : RecordedDst Slot Id → Option Id
  | .direct id => some id
  | .deferred slot => tableId slot

/-- Soundness of deferred slot resolution: if `tableId` only transitions monotonically
    from `none` to `some (trueId slot)` during the expand kernel and every occupied slot
    has `tableId_final slot = some (trueId slot)` at the command-buffer barrier, then
    every recorded edge resolves to the exact true state ID. -/
theorem deferred_resolve_exact {Slot Id : Type}
    (trueId : Slot → Id)
    (tableIdMid tableIdFinal : Slot → Option Id)
    (hmono : ∀ s id, tableIdMid s = some id → id = trueId s)
    (hfinal : ∀ s, tableIdFinal s = some (trueId s))
    (slot : Slot) :
    let recorded : RecordedDst Slot Id :=
      match tableIdMid slot with
      | some id => .direct id
      | none => .deferred slot
    resolveDst tableIdFinal recorded = some (trueId slot) := by
  dsimp only
  cases h : tableIdMid slot with
  | none =>
      simp only [resolveDst, hfinal]
  | some id =>
      simp only [resolveDst, hmono slot id h]

/-! ### Part 9: GPU `Nat` Underflow/Overflow Trapping & `BitVec` Exactness -/

/-- GPU `w`-bit unsigned `Nat` addition with overflow trap (`none` = widen / CPU fallback). -/
def natGpuAdd (w a b : Nat) : Option Nat :=
  if a + b < 2 ^ w then some (a + b) else none

/-- GPU `w`-bit unsigned `Nat` subtraction with underflow trap (`none` = CPU error at source). -/
def natGpuSub (a b : Nat) : Option Nat :=
  if b ≤ a then some (a - b) else none

theorem natGpu_add_sound (w a b r : Nat) (h : natGpuAdd w a b = some r) :
    r = a + b ∧ r < 2 ^ w := by
  simp only [natGpuAdd] at h
  split at h <;> try contradiction
  injection h with hr
  exact ⟨hr.symm, by omega⟩

theorem natGpu_sub_sound (a b r : Nat) (h : natGpuSub a b = some r) :
    b ≤ a ∧ r + b = a := by
  simp only [natGpuSub] at h
  split at h <;> try contradiction
  injection h with hr
  exact ⟨by assumption, by omega⟩

theorem natGpu_sub_underflow_traps (a b : Nat) :
    natGpuSub a b = none ↔ a < b := by
  simp only [natGpuSub]
  split <;> simp <;> omega

/-- Sharpness counterexample: wrapping subtraction on `Nat` silently turns `0 - 1` into `255`
    instead of trapping the negative `Nat` boundary error. -/
theorem natGpu_underflow_counterexample :
    natGpuSub 0 1 = none ∧ (0 + 256 - 1) % 256 = 255 := by
  decide

/-- Fixed-width unsigned `BitVec w` wrapping addition/subtraction agrees identically
    with hardware `w`-bit modular arithmetic (zero widening needed). -/
theorem bvGpu_add_exact (w : Nat) (x y : BitVec w) :
    (x + y).toNat = (x.toNat + y.toNat) % 2 ^ w :=
  BitVec.toNat_add x y

theorem bvGpu_sub_exact (w : Nat) (x y : BitVec w) :
    (x - y).toNat = (2 ^ w - y.toNat + x.toNat) % 2 ^ w :=
  BitVec.toNat_sub x y

/-! ### Part 10: Immediate Unboxed 1-Payload Constructors (`SmallCtor1`) -/

/-- Bit-packed 64-bit immediate encoding for 1-payload constructors (`Option<T>`, `Result<T, E>`,
    1-field variants) with tag `16` in bits `56..63`:
    `[tag=16: 8b][ty: 14b][ctor: 6b][pkind: 2b][payload: 34b]`. -/
def encodeSmallCtor1 (ty ctor pkind payload : Nat) : Nat :=
  16 * 2 ^ 56 + ty * 2 ^ 42 + ctor * 2 ^ 36 + pkind * 2 ^ 34 + payload

def decodeSmallCtor1 (w : Nat) : Nat × Nat × Nat × Nat :=
  let ty := (w / 2 ^ 42) % 2 ^ 14
  let ctor := (w / 2 ^ 36) % 2 ^ 6
  let pkind := (w / 2 ^ 34) % 4
  let payload := w % 2 ^ 34
  (ty, ctor, pkind, payload)

theorem smallCtor1_roundtrip (ty ctor pkind payload : Nat)
    (hty : ty < 2 ^ 14) (hctor : ctor < 2 ^ 6)
    (hpk : pkind < 4) (hpay : payload < 2 ^ 34) :
    decodeSmallCtor1 (encodeSmallCtor1 ty ctor pkind payload) = (ty, ctor, pkind, payload) := by
  simp only [decodeSmallCtor1, encodeSmallCtor1, Prod.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem smallCtor1_injective
    (ty₁ ctor₁ pk₁ pay₁ ty₂ ctor₂ pk₂ pay₂ : Nat)
    (hty₁ : ty₁ < 2 ^ 14) (hctor₁ : ctor₁ < 2 ^ 6) (hpk₁ : pk₁ < 4) (hpay₁ : pay₁ < 2 ^ 34)
    (hty₂ : ty₂ < 2 ^ 14) (hctor₂ : ctor₂ < 2 ^ 6) (hpk₂ : pk₂ < 4) (hpay₂ : pay₂ < 2 ^ 34)
    (heq : encodeSmallCtor1 ty₁ ctor₁ pk₁ pay₁ = encodeSmallCtor1 ty₂ ctor₂ pk₂ pay₂) :
    ty₁ = ty₂ ∧ ctor₁ = ctor₂ ∧ pk₁ = pk₂ ∧ pay₁ = pay₂ := by
  have h := congrArg decodeSmallCtor1 heq
  rw [smallCtor1_roundtrip ty₁ ctor₁ pk₁ pay₁ hty₁ hctor₁ hpk₁ hpay₁,
      smallCtor1_roundtrip ty₂ ctor₂ pk₂ pay₂ hty₂ hctor₂ hpk₂ hpay₂] at h
  simp only [Prod.mk.injEq] at h
  exact h

theorem smallCtor1_tag_exact (ty ctor pkind payload : Nat)
    (hty : ty < 2 ^ 14) (hctor : ctor < 2 ^ 6)
    (hpk : pkind < 4) (hpay : payload < 2 ^ 34) :
    encodeSmallCtor1 ty ctor pkind payload / 2 ^ 56 = 16 := by
  simp only [encodeSmallCtor1]
  omega

/-- Even a zero payload and zero type and constructor indices cannot encode the empty set. -/
theorem smallCtor1_ne_emptySet (ty ctor pkind payload : Nat)
    (hty : ty < 2 ^ 14) (hctor : ctor < 2 ^ 6)
    (hpk : pkind < 4) (hpay : payload < 2 ^ 34) :
    encodeSmallCtor1 ty ctor pkind payload ≠ EMPTY_SET_WORD := by
  intro h
  have htag := smallCtor1_tag_exact ty ctor pkind payload hty hctor hpk hpay
  rw [h] at htag
  exact (by decide : EMPTY_SET_WORD / 2 ^ 56 ≠ 16) htag

/-! ### Part 11: Type-Directed Hybrid Bit-Packing for CPU `SeenSet` -/

/-- Packs a list of `(bitWidth, code)` fields tightly into a single natural number (bit stream)
    starting from bit 0. -/
def packBitFields : List (Nat × Nat) → Nat
  | [] => 0
  | (w, v) :: rest => v + 2 ^ w * packBitFields rest

/-- Unpacks a bit stream according to a list of field widths. -/
def unpackBitFields : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, acc => (acc % 2 ^ w) :: unpackBitFields ws (acc / 2 ^ w)

theorem packBitFields_roundtrip :
    ∀ (fs : List (Nat × Nat)),
      (∀ p ∈ fs, p.2 < 2 ^ p.1) →
      unpackBitFields (fs.map Prod.fst) (packBitFields fs) = fs.map Prod.snd
  | [], _ => rfl
  | (w, v) :: rest, h => by
      have hv : v < 2 ^ w := h (w, v) (List.mem_cons_self ..)
      have hrest : ∀ p ∈ rest, p.2 < 2 ^ p.1 :=
        fun p hp => h p (List.mem_cons_of_mem _ hp)
      have hpos : 0 < 2 ^ w := Nat.pow_pos (by decide)
      simp only [List.map_cons, packBitFields, unpackBitFields]
      have hmod : (v + 2 ^ w * packBitFields rest) % 2 ^ w = v := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
      have hdiv : (v + 2 ^ w * packBitFields rest) / 2 ^ w = packBitFields rest := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hv, Nat.zero_add]
      rw [hmod, hdiv, packBitFields_roundtrip rest hrest]

/-- Exact bijectivity of hybrid `(packed_scalars, raw_words)` CPU `SeenSet` keys:
    two states with the same field widths have identical packed keys iff every scalar slot
    and every raw word is equal. -/
theorem hybridSeenPack_injective
    (ws : List Nat) (vs₁ vs₂ : List Nat) (raw₁ raw₂ : List Nat)
    (hlen₁ : vs₁.length = ws.length) (hlen₂ : vs₂.length = ws.length)
    (hb₁ : ∀ p ∈ ws.zip vs₁, p.2 < 2 ^ p.1)
    (hb₂ : ∀ p ∈ ws.zip vs₂, p.2 < 2 ^ p.1)
    (heq : (packBitFields (ws.zip vs₁), raw₁) = (packBitFields (ws.zip vs₂), raw₂)) :
    vs₁ = vs₂ ∧ raw₁ = raw₂ := by
  have hpack : packBitFields (ws.zip vs₁) = packBitFields (ws.zip vs₂) := congrArg Prod.fst heq
  have hraw : raw₁ = raw₂ := congrArg Prod.snd heq
  have hm₁ : (ws.zip vs₁).map Prod.fst = ws := by
    rw [List.map_fst_zip (by omega)]
  have hm₂ : (ws.zip vs₂).map Prod.fst = ws := by
    rw [List.map_fst_zip (by omega)]
  have hs₁ : (ws.zip vs₁).map Prod.snd = vs₁ := by
    rw [List.map_snd_zip (by omega)]
  have hs₂ : (ws.zip vs₂).map Prod.snd = vs₂ := by
    rw [List.map_snd_zip (by omega)]
  have hu₁ := packBitFields_roundtrip (ws.zip vs₁) hb₁
  have hu₂ := packBitFields_roundtrip (ws.zip vs₂) hb₂
  rw [hm₁, hs₁] at hu₁
  rw [hm₂, hs₂] at hu₂
  rw [hpack] at hu₁
  exact ⟨hu₁.symm.trans hu₂, hraw⟩

/-! ### Part 12: Type-Driven Static Symmetry Quotient Soundness -/

section SymmetryQuotient

variable {S G : Type}

/-- Reachability in an arbitrary transition system `(init, step)`. -/
inductive Reach (init : S → Prop) (step : S → S → Prop) : S → Prop where
  | init {s} : init s → Reach init step s
  | step {s t} : Reach init step s → step s t → Reach init step t

/-- Quotient reachability under canonical representative map `canon : S → S`:
    canonicalizes initial states and every transition target. -/
inductive QReach (init : S → Prop) (step : S → S → Prop) (canon : S → S) : S → Prop where
  | init {s} : init s → QReach init step canon (canon s)
  | step {q t} : QReach init step canon q → step q t → QReach init step canon (canon t)

/-- If `act : G → S → S` preserves `init` and `step`, then reachability is equivariant. -/
theorem symmetry_reach_equivariant
    (init : S → Prop) (step : S → S → Prop) (act : G → S → S)
    (hinit : ∀ g s, init s → init (act g s))
    (hstep : ∀ g s t, step s t → step (act g s) (act g t)) :
    ∀ g {s}, Reach init step s → Reach init step (act g s) := by
  intro g s h
  induction h with
  | init hi => exact Reach.init (hinit g _ hi)
  | step _ hst ih => exact Reach.step ih (hstep g _ _ hst)

/-- Soundness & completeness of canonical-representative symmetry quotient for safety:
    assuming `canon s` is always in the orbit of `s` (i.e., `∃ g, canon s = act g s` with
    invertible group action) and `safe` is symmetry-invariant, an invariant holds on all
    concrete reachable states iff it holds on all canonical quotient-reachable states. -/
theorem symmetry_quotient_safety_iff
    (init : S → Prop) (step : S → S → Prop)
    (act : G → S → S) (canon : S → S) (safe : S → Prop)
    (hinit : ∀ g s, init s → init (act g s))
    (hstep : ∀ g s t, step s t → step (act g s) (act g t))
    (hcanon_orbit : ∀ s, ∃ g, canon s = act g s)
    (hcanon_invar : ∀ g s, canon (act g s) = canon s)
    (hsafe : ∀ g s, safe (act g s) ↔ safe s) :
    (∀ s, Reach init step s → safe s) ↔ (∀ q, QReach init step canon q → safe q) := by
  have hq_to_r : ∀ {q}, QReach init step canon q → Reach init step q := by
    intro q hq
    induction hq with
    | init hi =>
        obtain ⟨g, hg⟩ := hcanon_orbit _
        rw [hg]
        exact Reach.init (hinit g _ hi)
    | step _ hst ih =>
        obtain ⟨g, hg⟩ := hcanon_orbit _
        rw [hg]
        exact symmetry_reach_equivariant init step act hinit hstep g (Reach.step ih hst)
  have hr_to_q : ∀ {s}, Reach init step s → QReach init step canon (canon s) := by
    intro s hs
    induction hs with
    | init hi => exact QReach.init hi
    | step hr hst ih =>
        rename_i s' t'
        obtain ⟨g, hg⟩ := hcanon_orbit s'
        have hstep_g : step (canon s') (act g t') := by
          rw [hg]
          exact hstep g s' t' hst
        have hq := QReach.step ih hstep_g
        rw [hcanon_invar g t'] at hq
        exact hq
  constructor
  · intro hall q hq
    exact hall q (hq_to_r hq)
  · intro hqall s hs
    have hq := hr_to_q hs
    have hsafe_c : safe (canon s) := hqall (canon s) hq
    obtain ⟨g, hg⟩ := hcanon_orbit s
    rw [hg] at hsafe_c
    exact (hsafe g s).mp hsafe_c

/-- Sharpness counterexample: if an invariant distinguishes a specific atom (`s == 0`, breaking
    symmetry under the swap permutation `0 ↔ 1`), quotient checking on canonical representative
    `0` misses the violation at `1`. This justifies why static symmetry analysis MUST reject
    any atom type referenced by concrete atom literals, ordering ops, or non-symmetric constants. -/
theorem symmetry_breaking_counterexample :
    let init : Bool → Prop := fun _ => True
    let step : Bool → Bool → Prop := fun s t => s = t
    let canon : Bool → Bool := fun _ => false
    let unsafe_asym : Bool → Prop := fun s => s = false
    (∀ q, QReach init step canon q → unsafe_asym q) ∧
    ¬ (∀ s, Reach init step s → unsafe_asym s) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    cases hq <;> rfl
  · intro hall
    have htrue : Reach (fun _ => True) (fun s t => s = t) true := Reach.init trivial
    have := hall true htrue
    contradiction

end SymmetryQuotient

end TypedTLA
