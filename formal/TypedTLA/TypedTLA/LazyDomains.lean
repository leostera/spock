/-!
# Typed TLA: Mechanized Soundness of Lazy Domains, Pascal k-Subsets, and Guarded Maps

Proves the mathematical soundness (and adversarial sharpness counterexamples) of
Spock's zero-opcode `compile.rs` lazy-domain and narrowing lowerings:

1. **Pascal Rank-Interval Theorem** (`binomPrefixSum_all`, `binom_step_exact`,
   `kSubsets_length`, `mem_kSubsets_iff`, `unrankKSubset_eq_getElem`,
   `unrankSubset_eq_getElem`, `pascalRankInterval_bounds`,
   `pascalRankInterval_slice_eq_filter`, `pascalRankInterval_mem_iff`,
   `pascalRankInterval_empty_of_gt`, `pascalRankInterval_empty_of_gt_n`,
   `pascalRankInterval_full_of_ge_n`, `pascalRankInterval_nonempty`)
2. **Subset Bound / Membership Narrowing & Error Order** (`subset_bounds_decomp_iff`,
   `subset_bounds_decomp_unique`, `subset_member_notmember_iff`,
   `subset_card_decomp_iff`, `subset_union_disjoint_order_iso`,
   `subset_seq_guard_exact`, `subset_fallible_bound_counterexample`)
3. **Guarded `maps(K, V)` Narrowing & Mixed-Radix Canonical Order**
   (`guarded_maps_per_key_iff`, `guarded_maps_uniform_iff`,
   `guarded_maps_empty_domain_vacuous`, `pinned_maps_lex_iso`,
   `mixedRadixProduct_length`, `mixedRadixUnrank_eq_getElem`,
   `mixedRadix_stream_eq_product`, `maps_missing_key_counterexample`)
4. **`Domain::Type` Streaming Equivalence & Soundness Fences**
   (`range_stream_eq_eager`, `set_type_stream_eq_eager`,
   `product_type_stream_eq_eager`, `partial_map_odometer_not_canonical`,
   `slot_update_stale_next_counterexample`)
-/

namespace TypedTLA

/-! ### Part 1: Pascal's Triangle, Canonical Subset Unranking, and Rank-Interval Slicing -/

/-- Pascal's triangle `C(n, k)` matching `rt.rs::BINOM`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_of_gt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
      simp [binom, binom_zero_of_gt h1, binom_zero_of_gt h2]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp [binom, binom_self n, binom_zero_of_gt (Nat.lt_succ_self n)]

/-- Exact multiplicative recurrence `(i + 1) * C(n, i + 1) = (n - i) * C(n, i)`,
    justifying the runtime Pascal loop `term = term * (m - i) / (i + 1)`. -/
theorem binom_step_exact :
    ∀ (n i : Nat), (i + 1) * binom n (i + 1) = (n - i) * binom n i
  | 0, i => by simp [binom]
  | n + 1, 0 => by
      have ih := binom_step_exact n 0
      simp only [binom, binom_zero_right, Nat.sub_zero, Nat.mul_one] at ih ⊢
      omega
  | n + 1, i + 1 => by
      have ih1 := binom_step_exact n i
      have ih2 := binom_step_exact n (i + 1)
      simp only [binom]
      by_cases h : i < n
      · have hsub1 : n + 1 - (i + 1) = n - i := by omega
        have hsub2 : n - i = (n - (i + 1)) + 1 := by omega
        rw [hsub1, Nat.mul_add, Nat.mul_add]
        have hsplit1 : (i + 1 + 1) * binom n (i + 1) =
            (i + 1) * binom n (i + 1) + binom n (i + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hsplit2 : (n - i) * binom n (i + 1) =
            (n - (i + 1)) * binom n (i + 1) + binom n (i + 1) := by
          rw [hsub2, Nat.add_mul, Nat.one_mul]
        omega
      · have hz1 : binom n (i + 1) = 0 := binom_zero_of_gt (by omega)
        have hz2 : binom n (i + 2) = 0 := binom_zero_of_gt (by omega)
        have hsub : n + 1 - (i + 1) = 0 := by omega
        rw [hz1, hz2, hsub]
        simp

/-- Prefix sum `∑_{i < t} C(n, i)`: the starting rank of cardinality-`t` subsets. -/
def binomPrefixSum (n : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => binomPrefixSum n t + binom n t

theorem binomPrefixSum_mono {n t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    binomPrefixSum n t₁ ≤ binomPrefixSum n t₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem binomPrefixSum_eq_of_gt :
    ∀ {n t : Nat}, n + 1 ≤ t → binomPrefixSum n t = binomPrefixSum n (n + 1)
  | n, t, h => by
      induction h with
      | refl => rfl
      | @step m hm ih =>
          have hgt : n < m := Nat.lt_of_succ_le hm
          simp only [binomPrefixSum, binom_zero_of_gt hgt, Nat.add_zero, ih]

private theorem binomPrefixSum_step (n : Nat) :
    ∀ t : Nat, binomPrefixSum (n + 1) (t + 1) =
      binomPrefixSum n t + binomPrefixSum n (t + 1)
  | 0 => by simp [binomPrefixSum, binom]
  | t + 1 => by
      have ih := binomPrefixSum_step n t
      simp only [binomPrefixSum, binom] at ih ⊢
      omega

theorem binomPrefixSum_all : ∀ n : Nat, binomPrefixSum n (n + 1) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      rw [binomPrefixSum_step n (n + 1)]
      have h1 : binomPrefixSum n (n + 1) = 2 ^ n := binomPrefixSum_all n
      have h2 : binomPrefixSum n (n + 2) = 2 ^ n := by
        rw [binomPrefixSum_eq_of_gt (Nat.le_succ (n + 1)), h1]
      rw [h1, h2, Nat.pow_succ]
      omega

/-- Exact lexicographically ordered `k`-subsets of `xs` (matching `rt.rs::subset_mask`:
    first `C(n-1, k-1)` include the head element, then `C(n-1, k)` exclude it). -/
def kSubsets {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (kSubsets xs k).map (x :: ·) ++ kSubsets xs (k + 1)

theorem kSubsets_length {α : Type} :
    ∀ (xs : List α) (k : Nat), (kSubsets xs k).length = binom xs.length k
  | [], 0 => rfl
  | _ :: _, 0 => rfl
  | [], _ + 1 => rfl
  | x :: xs, k + 1 => by
      simp [kSubsets, binom, kSubsets_length xs k, kSubsets_length xs (k + 1)]

theorem kSubsets_mem_length {α : Type} :
    ∀ {xs : List α} {k : Nat} {s : List α}, s ∈ kSubsets xs k → s.length = k
  | _, 0, s, h => by
      simp [kSubsets] at h
      subst h
      rfl
  | [], _ + 1, _, h => by simp [kSubsets] at h
  | x :: xs, k + 1, s, h => by
      simp only [kSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · simp [kSubsets_mem_length ht]
      · exact kSubsets_mem_length h

theorem kSubsets_mem_sublist {α : Type} :
    ∀ {xs : List α} {k : Nat} {s : List α}, s ∈ kSubsets xs k → s.Sublist xs
  | xs, 0, s, h => by
      simp [kSubsets] at h
      subst h
      exact List.nil_sublist xs
  | [], _ + 1, _, h => by simp [kSubsets] at h
  | x :: xs, k + 1, s, h => by
      simp only [kSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · exact List.Sublist.cons_cons x (kSubsets_mem_sublist ht)
      · exact List.Sublist.cons x (kSubsets_mem_sublist h)

theorem mem_kSubsets_of_sublist {α : Type} :
    ∀ {xs s : List α}, s.Sublist xs → s ∈ kSubsets xs s.length
  | _, _, List.Sublist.slnil => by simp [kSubsets]
  | x :: xs, s, List.Sublist.cons _ h => by
      cases hs : s with
      | nil => simp [kSubsets]
      | cons y ys =>
          have h' : (y :: ys).Sublist xs := hs ▸ h
          have ih := mem_kSubsets_of_sublist h'
          simp only [List.length_cons, kSubsets, List.mem_append]
          exact Or.inr ih
  | x :: xs, _, List.Sublist.cons_cons _ h => by
      have ih := mem_kSubsets_of_sublist h
      simp only [List.length_cons, kSubsets, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, ih, rfl⟩

theorem mem_kSubsets_iff {α : Type} {xs s : List α} {k : Nat} :
    s ∈ kSubsets xs k ↔ s.Sublist xs ∧ s.length = k := by
  constructor
  · intro h
    exact ⟨kSubsets_mem_sublist h, kSubsets_mem_length h⟩
  · rintro ⟨hsub, rfl⟩
    exact mem_kSubsets_of_sublist hsub

/-- Exact model of `rt.rs::subset_mask`'s inner loop: unrank the `r`-th `k`-subset of `xs`. -/
def unrankKSubset {α : Type} : List α → Nat → Nat → List α
  | _, 0, _ => []
  | [], _ + 1, _ => []
  | x :: xs, k + 1, r =>
      let withLeast := binom xs.length k
      if r < withLeast then
        x :: unrankKSubset xs k r
      else
        unrankKSubset xs (k + 1) (r - withLeast)

theorem unrankKSubset_eq_getElem {α : Type} :
    ∀ (xs : List α) (k r : Nat) (hr : r < binom xs.length k),
      unrankKSubset xs k r =
        (kSubsets xs k)[r]'(by rw [kSubsets_length]; exact hr)
  | [], 0, 0, _ => rfl
  | [], 0, _ + 1, hr => by simp [binom] at hr
  | _ :: _, 0, 0, _ => rfl
  | _ :: _, 0, _ + 1, hr => by simp [binom] at hr
  | [], _ + 1, _, hr => by simp [binom] at hr
  | x :: xs, k + 1, r, hr => by
      simp only [unrankKSubset]
      have hlen1 : ((kSubsets xs k).map (x :: ·)).length = binom xs.length k := by
        rw [List.length_map, kSubsets_length]
      by_cases hlt : r < binom xs.length k
      · simp only [hlt, ite_true]
        have ih := unrankKSubset_eq_getElem xs k r hlt
        simp only [kSubsets]
        rw [List.getElem_append_left (by rw [hlen1]; exact hlt), List.getElem_map, ih]
      · simp only [hlt, ite_false]
        have hge : binom xs.length k ≤ r := Nat.le_of_not_lt hlt
        have hr2 : r - binom xs.length k < binom xs.length (k + 1) := by
          simp only [List.length_cons, binom] at hr
          omega
        have ih := unrankKSubset_eq_getElem xs (k + 1) (r - binom xs.length k) hr2
        simp only [kSubsets]
        rw [List.getElem_append_right (by rw [hlen1]; exact hge)]
        have hidx : r - ((kSubsets xs k).map (x :: ·)).length = r - binom xs.length k := by
          rw [hlen1]
        simp only [hidx, ih]

/-- Concatenation of `kSubsets xs 0 ++ ... ++ kSubsets xs (t - 1)`. -/
def subsetsUpTo {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => []
  | t + 1 => subsetsUpTo xs t ++ kSubsets xs t

theorem subsetsUpTo_length {α : Type} (xs : List α) :
    ∀ t : Nat, (subsetsUpTo xs t).length = binomPrefixSum xs.length t
  | 0 => rfl
  | t + 1 => by
      simp [subsetsUpTo, binomPrefixSum, subsetsUpTo_length xs t, kSubsets_length]

/-- All subsets of `xs` in Spock's canonical order: shorter first, then lexicographical. -/
def canonicalSubsets {α : Type} (xs : List α) : List (List α) :=
  subsetsUpTo xs (xs.length + 1)

theorem canonicalSubsets_length {α : Type} (xs : List α) :
    (canonicalSubsets xs).length = 2 ^ xs.length := by
  rw [canonicalSubsets, subsetsUpTo_length, binomPrefixSum_all]

/-- Find cardinality bucket `(k, offset)` for rank `r` (matching the first loop of `subset_mask`). -/
def findCardBucket (n : Nat) : Nat → Nat → Nat × Nat
  | k, r =>
      if k ≥ n then (n, r)
      else if r < binom n k then (k, r)
      else findCardBucket n (k + 1) (r - binom n k)
termination_by k => n - k

private theorem findCardBucket_spec (n : Nat) :
    ∀ (k r : Nat), k ≤ n → r < 2 ^ n - binomPrefixSum n k →
      let (k', off) := findCardBucket n k r
      k ≤ k' ∧ k' ≤ n ∧ off < binom n k' ∧
        binomPrefixSum n k + r = binomPrefixSum n k' + off := by
  intro k
  suffices ∀ d k r, d = n - k → k ≤ n → r < 2 ^ n - binomPrefixSum n k →
      let (k', off) := findCardBucket n k r
      k ≤ k' ∧ k' ≤ n ∧ off < binom n k' ∧
        binomPrefixSum n k + r = binomPrefixSum n k' + off by
    exact fun r hle hr => this (n - k) k r rfl hle hr
  intro d
  induction d with
  | zero =>
      intro k r hd hle hr
      have hkn : k = n := by omega
      subst hkn
      unfold findCardBucket
      have hge : k ≥ k := Nat.le_refl k
      rw [ite_eq_left_iff.mpr (fun h => absurd hge h)]
      dsimp only
      have hall := binomPrefixSum_all k
      simp only [binomPrefixSum] at hall
      refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, rfl⟩
      omega
  | succ d ih =>
      intro k r hd hle hr
      have hlt : k < n := by omega
      unfold findCardBucket
      have hnge : ¬ (k ≥ n) := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnge)]
      by_cases hrb : r < binom n k
      · rw [ite_eq_left_iff.mpr (fun h => absurd hrb h)]
        dsimp only
        exact ⟨Nat.le_refl _, hle, hrb, rfl⟩
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hrb)]
        have hge : binom n k ≤ r := Nat.le_of_not_lt hrb
        have hsum : binomPrefixSum n (k + 1) = binomPrefixSum n k + binom n k := rfl
        have hr' : r - binom n k < 2 ^ n - binomPrefixSum n (k + 1) := by omega
        have hih := ih (k + 1) (r - binom n k) (by omega) (by omega) hr'
        rcases hih with ⟨hk1, hk2, hoff, heq⟩
        refine ⟨by omega, hk2, hoff, ?_⟩
        omega

/-- Exact model of `rt.rs::subset_at`: unrank the `rank`-th subset of `xs` in canonical order. -/
def unrankSubset {α : Type} (xs : List α) (rank : Nat) : List α :=
  let (k, off) := findCardBucket xs.length 0 rank
  unrankKSubset xs k off

private theorem subsetsUpTo_getElem_of_bucket {α : Type} (xs : List α) :
    ∀ {t k off : Nat} (hk : k < t) (hoff : off < binom xs.length k),
      (subsetsUpTo xs t)[binomPrefixSum xs.length k + off]'(by
        rw [subsetsUpTo_length]
        have hmono : binomPrefixSum xs.length (k + 1) ≤ binomPrefixSum xs.length t :=
          binomPrefixSum_mono (Nat.succ_le_of_lt hk)
        simp only [binomPrefixSum] at hmono
        omega) =
        (kSubsets xs k)[off]'(by rw [kSubsets_length]; exact hoff)
  | 0, _, _, hk, _ => by omega
  | t + 1, k, off, hk, hoff => by
      simp only [subsetsUpTo]
      by_cases heq : k = t
      · subst heq
        have hge : (subsetsUpTo xs k).length ≤ binomPrefixSum xs.length k + off := by
          rw [subsetsUpTo_length]
          exact Nat.le_add_right _ _
        rw [List.getElem_append_right hge]
        have hidx : binomPrefixSum xs.length k + off - (subsetsUpTo xs k).length = off := by
          rw [subsetsUpTo_length]
          omega
        simp only [hidx]
      · have hlt : k < t := by omega
        have hlt_len : binomPrefixSum xs.length k + off < (subsetsUpTo xs t).length := by
          rw [subsetsUpTo_length]
          have hmono := binomPrefixSum_mono (n := xs.length) (Nat.succ_le_of_lt hlt)
          simp only [binomPrefixSum] at hmono
          omega
        rw [List.getElem_append_left hlt_len]
        exact subsetsUpTo_getElem_of_bucket xs hlt hoff

theorem unrankSubset_eq_getElem {α : Type} (xs : List α) (rank : Nat) (hr : rank < 2 ^ xs.length) :
    unrankSubset xs rank =
      (canonicalSubsets xs)[rank]'(by rw [canonicalSubsets_length]; exact hr) := by
  have hspec :=
    findCardBucket_spec xs.length 0 rank (Nat.zero_le _) (by simpa [binomPrefixSum] using hr)
  unfold unrankSubset
  cases hfb : findCardBucket xs.length 0 rank with
  | mk k off =>
      rw [hfb] at hspec
      rcases hspec with ⟨_, hkn, hoff, heq⟩
      simp only [binomPrefixSum, Nat.zero_add] at heq
      dsimp only
      rw [unrankKSubset_eq_getElem xs k off hoff]
      have hget := subsetsUpTo_getElem_of_bucket xs (t := xs.length + 1) (Nat.lt_succ_of_le hkn) hoff
      simp only [canonicalSubsets]
      have hidx : rank = binomPrefixSum xs.length k + off := heq
      subst hidx
      exact hget.symm

/-- Exact model of `compile.rs::pascal_rank_interval`: half-open rank interval `[lo, hi)`
    covering subsets of an `n`-element set with cardinalities in `[a, b]`. -/
def pascalRankInterval (n a b : Nat) : Nat × Nat :=
  let b' := min b n
  if a > b' then (0, 0)
  else (binomPrefixSum n a, binomPrefixSum n (b' + 1))

theorem pascalRankInterval_empty_of_gt {n a b : Nat} (h : a > b) :
    pascalRankInterval n a b = (0, 0) := by
  unfold pascalRankInterval
  have : a > min b n := by omega
  simp [this]

theorem pascalRankInterval_empty_of_gt_n {n a b : Nat} (h : a > n) :
    pascalRankInterval n a b = (0, 0) := by
  unfold pascalRankInterval
  have : a > min b n := by omega
  simp [this]

theorem pascalRankInterval_full_of_ge_n {n b : Nat} (h : n ≤ b) :
    pascalRankInterval n 0 b = (0, 2 ^ n) := by
  unfold pascalRankInterval
  have hmin : min b n = n := Nat.min_eq_right h
  dsimp only
  rw [hmin]
  split
  · omega
  · rw [binomPrefixSum_all]; rfl

theorem pascalRankInterval_nonempty {n b : Nat} (hn : 1 ≤ n) (hb : n ≤ b) :
    pascalRankInterval n 1 b = (1, 2 ^ n) := by
  unfold pascalRankInterval
  have hmin : min b n = n := Nat.min_eq_right hb
  dsimp only
  rw [hmin]
  split
  · omega
  · rw [binomPrefixSum_all]
    simp [binomPrefixSum, binom_zero_right]

theorem pascalRankInterval_bounds (n a b : Nat) :
    let (lo, hi) := pascalRankInterval n a b
    lo ≤ hi ∧ hi ≤ 2 ^ n := by
  unfold pascalRankInterval
  by_cases h : a > min b n
  · simp [h]
  · simp only [h, ite_false]
    have hle : a ≤ min b n + 1 := by omega
    have hle2 : min b n + 1 ≤ n + 1 := by omega
    refine ⟨binomPrefixSum_mono hle, ?_⟩
    rw [← binomPrefixSum_all n]
    exact binomPrefixSum_mono hle2

private theorem range_map_shift_append {β : Type} (f : Nat → β) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (List.range (mid - lo)).map (fun j => f (lo + j)) ++
      (List.range (hi - mid)).map (fun j => f (mid + j)) =
      (List.range (hi - lo)).map (fun j => f (lo + j)) := by
  have hsplit : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hsplit, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  have hidx : lo + (mid - lo + j) = mid + j := by omega
  simp [Function.comp, hidx]

private theorem kSubsets_eq_unrank_slice {α : Type} (xs : List α) {k : Nat} (hk : k ≤ xs.length) :
    kSubsets xs k =
      (List.range (binom xs.length k)).map
        (fun j => unrankSubset xs (binomPrefixSum xs.length k + j)) := by
  apply List.ext_getElem
  · simp [kSubsets_length]
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi2
    have hlt2n : binomPrefixSum xs.length k + i < 2 ^ xs.length := by
      have hmono := binomPrefixSum_mono (n := xs.length) (Nat.succ_le_of_lt (Nat.lt_succ_of_le hk))
      rw [binomPrefixSum_all] at hmono
      simp only [binomPrefixSum] at hmono
      omega
    simp only [List.getElem_map, List.getElem_range]
    rw [unrankSubset_eq_getElem xs _ hlt2n]
    exact (subsetsUpTo_getElem_of_bucket xs (t := xs.length + 1) (Nat.lt_succ_of_le hk) hi2).symm

private theorem kSubsets_filter_card {α : Type} (xs : List α) (a b k : Nat) :
    (kSubsets xs k).filter (fun s => decide (a ≤ s.length ∧ s.length ≤ b)) =
      if a ≤ k ∧ k ≤ b then kSubsets xs k else [] := by
  split
  · rename_i h
    apply List.filter_eq_self.mpr
    intro s hs
    rw [kSubsets_mem_length hs]
    exact decide_eq_true h
  · rename_i h
    apply List.filter_eq_nil_iff.mpr
    intro s hs
    rw [kSubsets_mem_length hs]
    simp [h]

private theorem subsetsUpTo_filter_card {α : Type} (xs : List α) (a b : Nat) (hab : a ≤ b) :
    ∀ t : Nat, t ≤ xs.length + 1 →
      (subsetsUpTo xs t).filter (fun s => decide (a ≤ s.length ∧ s.length ≤ b)) =
        (List.range (binomPrefixSum xs.length (min t (b + 1)) -
          binomPrefixSum xs.length (min t a))).map
          (fun j => unrankSubset xs (binomPrefixSum xs.length (min t a) + j)) := by
  intro t
  induction t with
  | zero =>
      intro _
      simp [subsetsUpTo, binomPrefixSum]
  | succ t ih =>
      intro ht
      have ht' : t ≤ xs.length := by omega
      simp only [subsetsUpTo, List.filter_append, ih (by omega), kSubsets_filter_card]
      split
      · rename_i h
        have hm1 : min t a = a := Nat.min_eq_right h.1
        have hm2 : min (t + 1) a = a := Nat.min_eq_right (by omega)
        have hm3 : min t (b + 1) = t := Nat.min_eq_left (by omega)
        have hm4 : min (t + 1) (b + 1) = t + 1 := Nat.min_eq_left (by omega)
        rw [hm1, hm2, hm3, hm4, kSubsets_eq_unrank_slice xs ht']
        have hlen : binom xs.length t =
            binomPrefixSum xs.length (t + 1) - binomPrefixSum xs.length t := by
          simp only [binomPrefixSum]
          omega
        rw [hlen]
        exact range_map_shift_append (unrankSubset xs)
          (binomPrefixSum_mono h.1) (binomPrefixSum_mono (Nat.le_succ t))
      · rename_i h
        rw [List.append_nil]
        by_cases hlt : t < a
        · have hm1 : min t a = t := Nat.min_eq_left (by omega)
          have hm2 : min t (b + 1) = t := Nat.min_eq_left (by omega)
          have hm3 : min (t + 1) a = t + 1 := Nat.min_eq_left (by omega)
          have hm4 : min (t + 1) (b + 1) = t + 1 := Nat.min_eq_left (by omega)
          simp [hm1, hm2, hm3, hm4]
        · have hgt : b < t := by omega
          have hm1 : min t a = a := Nat.min_eq_right (by omega)
          have hm2 : min (t + 1) a = a := Nat.min_eq_right (by omega)
          have hm3 : min t (b + 1) = b + 1 := Nat.min_eq_right (by omega)
          have hm4 : min (t + 1) (b + 1) = b + 1 := Nat.min_eq_right (by omega)
          simp [hm1, hm2, hm3, hm4]

/-- **Pascal Rank-Interval Theorem**: slicing `IterRange [lo, hi)` with `unrankSubset`
    visits the EXACT same subsets in the EXACT same canonical order as filtering
    `canonicalSubsets xs` by `a ≤ s.length ∧ s.length ≤ b`, for ALL `xs`, `a`, `b`
    (including boundary cases `a > b`, `a > n`, `b ≥ n`). -/
theorem pascalRankInterval_slice_eq_filter {α : Type} (xs : List α) (a b : Nat) :
    let (lo, hi) := pascalRankInterval xs.length a b
    (List.range (hi - lo)).map (fun j => unrankSubset xs (lo + j)) =
      (canonicalSubsets xs).filter (fun s => decide (a ≤ s.length ∧ s.length ≤ b)) := by
  unfold pascalRankInterval canonicalSubsets
  by_cases h : a > min b xs.length
  · simp only [h, ite_true, Nat.sub_self, List.range_zero, List.map_nil]
    symm
    apply List.filter_eq_nil_iff.mpr
    intro s hs
    -- Every element of `subsetsUpTo xs (xs.length + 1)` is a sublist of `xs`, so `s.length ≤ xs.length`.
    have hle : s.length ≤ xs.length := by
      have : ∀ t, s ∈ subsetsUpTo xs t → s.length ≤ xs.length := by
        intro t ht
        induction t with
        | zero => simp [subsetsUpTo] at ht
        | succ t ih =>
            simp only [subsetsUpTo, List.mem_append] at ht
            rcases ht with ht | ht
            · exact ih ht
            · exact (kSubsets_mem_sublist ht).length_le
      exact this (xs.length + 1) hs
    have hfalse : ¬ (a ≤ s.length ∧ s.length ≤ b) := by omega
    simp [hfalse]
  · simp only [h, ite_false]
    have hab : a ≤ min b xs.length := Nat.le_of_not_lt h
    have hmain := subsetsUpTo_filter_card xs a b (by omega) (xs.length + 1) (Nat.le_refl _)
    have hm1 : min (xs.length + 1) a = a := Nat.min_eq_right (by omega)
    have hm2 : min (xs.length + 1) (b + 1) = min b xs.length + 1 := by omega
    rw [hm1, hm2] at hmain
    exact hmain.symm

/-- Corollary: `s` appears in the Pascal rank-interval slice iff `s.Sublist xs ∧ a ≤ s.length ≤ b`. -/
theorem pascalRankInterval_mem_iff {α : Type} (xs s : List α) (a b : Nat) :
    let (lo, hi) := pascalRankInterval xs.length a b
    s ∈ (List.range (hi - lo)).map (fun j => unrankSubset xs (lo + j)) ↔
      s.Sublist xs ∧ a ≤ s.length ∧ s.length ≤ b := by
  have hslice := pascalRankInterval_slice_eq_filter xs a b
  dsimp only at hslice ⊢
  rw [hslice, List.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨hmem, hcard⟩
    have hsub : s.Sublist xs := by
      have : ∀ t, s ∈ subsetsUpTo xs t → s.Sublist xs := by
        intro t ht
        induction t with
        | zero => simp [subsetsUpTo] at ht
        | succ t ih =>
            simp only [subsetsUpTo, List.mem_append] at ht
            rcases ht with ht | ht
            · exact ih ht
            · exact kSubsets_mem_sublist ht
      exact this (xs.length + 1) hmem
    exact ⟨hsub, hcard⟩
  · rintro ⟨hsub, hcard⟩
    refine ⟨?_, hcard⟩
    have hlen : s.length < xs.length + 1 := Nat.lt_succ_of_le hsub.length_le
    have hmem : ∀ {t k : Nat}, k < t → s ∈ kSubsets xs k → s ∈ subsetsUpTo xs t := by
      intro t k hk hsk
      induction t with
      | zero => omega
      | succ t ih =>
          simp only [subsetsUpTo, List.mem_append]
          by_cases heq : k = t
          · subst heq; exact Or.inr hsk
          · exact Or.inl (ih (by omega))
    exact hmem hlen (mem_kSubsets_of_sublist hsub)

/-! ### Part 2: Subset Bound / Membership Narrowing, Order Isomorphism, and Error Order -/

/-- Exact algebraic decomposition for `lo ⊆ r ⊆ (D ∩ hi)`: `r = lo ∪ s` with `s ⊆ (D ∩ hi) \ lo`. -/
theorem subset_bounds_decomp_iff {α : Type} (D lo hi r : α → Prop) :
    ((∀ x, r x → D x) ∧ (∀ x, r x → hi x) ∧ (∀ x, lo x → r x)) ↔
      ((∀ x, lo x → D x ∧ hi x) ∧
        ∃ s : α → Prop,
          (∀ x, s x → (D x ∧ hi x) ∧ ¬ lo x) ∧
          (∀ x, r x ↔ lo x ∨ s x)) := by
  constructor
  · rintro ⟨hD, hhi, hlo⟩
    refine ⟨fun x hx => ⟨hD x (hlo x hx), hhi x (hlo x hx)⟩,
      fun x => r x ∧ ¬ lo x, ?_, ?_⟩
    · intro x ⟨hr, hnlo⟩
      exact ⟨⟨hD x hr, hhi x hr⟩, hnlo⟩
    · intro x
      constructor
      · intro hr
        by_cases hl : lo x
        · exact Or.inl hl
        · exact Or.inr ⟨hr, hl⟩
      · rintro (hl | ⟨hr, _⟩)
        · exact hlo x hl
        · exact hr
  · rintro ⟨hlohi, s, hs, heq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hr
      rcases (heq x).mp hr with hl | hxs
      · exact (hlohi x hl).1
      · exact (hs x hxs).1.1
    · intro x hr
      rcases (heq x).mp hr with hl | hxs
      · exact (hlohi x hl).2
      · exact (hs x hxs).1.2
    · intro x hl
      exact (heq x).mpr (Or.inl hl)

/-- The delta subset `s` in `r = lo ∪ s` with `s ∩ lo = ∅` is uniquely determined (`s = r \ lo`). -/
theorem subset_bounds_decomp_unique {α : Type} {lo s₁ s₂ : α → Prop}
    (hdisj₁ : ∀ x, s₁ x → ¬ lo x) (hdisj₂ : ∀ x, s₂ x → ¬ lo x)
    (heq : ∀ x, (lo x ∨ s₁ x) ↔ (lo x ∨ s₂ x)) :
    ∀ x, s₁ x ↔ s₂ x := by
  intro x
  constructor
  · intro h1
    rcases (heq x).mp (Or.inr h1) with hl | h2
    · exact absurd hl (hdisj₁ x h1)
    · exact h2
  · intro h2
    rcases (heq x).mpr (Or.inr h2) with hl | h1
    · exact absurd hl (hdisj₂ x h2)
    · exact h1

/-- Membership and non-membership guards reduce exactly to lower/upper singleton bounds. -/
theorem subset_member_notmember_iff {α : Type} (D r : α → Prop) (x : α) :
    (r x ↔ (∀ y, y = x → r y)) ∧
    (((∀ y, r y → D y) ∧ ¬ r x) ↔ (∀ y, r y → D y ∧ y ≠ x)) := by
  refine ⟨⟨fun hx y hy => hy ▸ hx, fun h => h x rfl⟩, ?_⟩
  constructor
  · rintro ⟨hD, hnx⟩ y hy
    exact ⟨hD y hy, fun heq => hnx (heq ▸ hy)⟩
  · intro h
    exact ⟨fun y hy => (h y hy).1, fun hx => (h x hx).2 rfl⟩

/-- Cardinality shifting for disjoint `lo ∪ s`: `a ≤ |lo| + |s| ≤ b` reduces to
    `|lo| ≤ b ∧ a - |lo| ≤ |s| ≤ b - |lo|`. -/
theorem subset_card_decomp_iff (loLen sLen a b : Nat) :
    (a ≤ loLen + sLen ∧ loLen + sLen ≤ b) ↔
      (loLen ≤ b ∧ a - loLen ≤ sLen ∧ sLen ≤ b - loLen) := by
  omega

/-- Bitmask cardinality on `Fin n → Bool`. -/
def maskCard : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, m => (if m 0 then 1 else 0) + maskCard (fun i => m i.succ)

/-- Bitmask union on `Fin n → Bool`. -/
def maskUnion {n : Nat} (a b : Fin n → Bool) : Fin n → Bool :=
  fun i => a i || b i

theorem maskCard_union_disjoint :
    ∀ {n : Nat} (lo s : Fin n → Bool),
      (∀ i, lo i = true → s i = false) →
      maskCard (maskUnion lo s) = maskCard lo + maskCard s
  | 0, _, _, _ => rfl
  | _ + 1, lo, s, hdisj => by
      have ih := maskCard_union_disjoint (fun i => lo i.succ) (fun i => s i.succ)
        (fun i h => hdisj i.succ h)
      have h0 : lo 0 = true → s 0 = false := hdisj 0
      show (if (lo 0 || s 0) then 1 else 0) + maskCard (maskUnion (fun i => lo i.succ) (fun i => s i.succ)) =
        ((if lo 0 then 1 else 0) + maskCard (fun i => lo i.succ)) +
        ((if s 0 then 1 else 0) + maskCard (fun i => s i.succ))
      rw [ih]
      cases hlo : lo 0 <;> cases hs : s 0
      · simp
      · simp; omega
      · simp; omega
      · exact absurd (h0 hlo) (by simp [hs])

/-- Spock's canonical set order on finite subsets of `Fin n`: shorter first, then at the
    least differing element `i`, the set containing `i` precedes the set excluding `i`. -/
def canonMaskLt {n : Nat} (a b : Fin n → Bool) : Prop :=
  maskCard a < maskCard b ∨
    (maskCard a = maskCard b ∧
      ∃ i : Fin n, (∀ j : Fin n, j.val < i.val → a j = b j) ∧
        a i = true ∧ b i = false)

/-- **Order Isomorphism of Disjoint Union**: adding a fixed disjoint lower bound `lo`
    strictly preserves Spock's canonical set order (`s₁ < s₂ ↔ lo ∪ s₁ < lo ∪ s₂`). -/
theorem subset_union_disjoint_order_iso {n : Nat} (lo s₁ s₂ : Fin n → Bool)
    (h1 : ∀ i, lo i = true → s₁ i = false)
    (h2 : ∀ i, lo i = true → s₂ i = false) :
    canonMaskLt s₁ s₂ ↔ canonMaskLt (maskUnion lo s₁) (maskUnion lo s₂) := by
  have hc1 := maskCard_union_disjoint lo s₁ h1
  have hc2 := maskCard_union_disjoint lo s₂ h2
  have heqAt : ∀ i : Fin n, maskUnion lo s₁ i = maskUnion lo s₂ i ↔ s₁ i = s₂ i := by
    intro i
    simp only [maskUnion]
    cases hlo : lo i
    · simp
    · simp [h1 i hlo, h2 i hlo]
  have hdiffAt : ∀ i : Fin n,
      (maskUnion lo s₁ i = true ∧ maskUnion lo s₂ i = false) ↔
        (s₁ i = true ∧ s₂ i = false) := by
    intro i
    simp only [maskUnion]
    cases hlo : lo i
    · simp
    · simp [h1 i hlo, h2 i hlo]
  unfold canonMaskLt
  rw [hc1, hc2]
  constructor
  · rintro (hlt | ⟨heq, i, hpre, hi1, hi2⟩)
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, i, fun j hj => (heqAt j).mpr (hpre j hj), ?_⟩
      exact (hdiffAt i).mpr ⟨hi1, hi2⟩
  · rintro (hlt | ⟨heq, i, hpre, hi1, hi2⟩)
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, i, fun j hj => (heqAt j).mp (hpre j hj), ?_⟩
      exact (hdiffAt i).mp ⟨hi1, hi2⟩

/-- Sequential two-guard evaluation over a candidate list `D`: evaluates `g2` only on
    elements passing `g1`. -/
def evalTwoGuards {α ε : Type} (D : List α) (g1 : α → Bool) (g2 : Except ε (α → Bool)) :
    Except ε (List α) :=
  match D with
  | [] => Except.ok []
  | x :: xs =>
      if g1 x then
        match g2 with
        | Except.error e => Except.error e
        | Except.ok p2 =>
            match evalTwoGuards xs g1 (Except.ok p2) with
            | Except.error e => Except.error e
            | Except.ok rest => Except.ok (if p2 x then x :: rest else rest)
      else
        evalTwoGuards xs g1 g2

/-- Narrowed evaluation that checks non-emptiness of `D.filter g1` BEFORE evaluating `g2`. -/
def evalNarrowedGuarded {α ε : Type} (D : List α) (g1 : α → Bool) (g2 : Except ε (α → Bool)) :
    Except ε (List α) :=
  let c1 := D.filter g1
  if c1.isEmpty then Except.ok []
  else
    match g2 with
    | Except.error e => Except.error e
    | Except.ok p2 => Except.ok (c1.filter p2)

private theorem evalTwoGuards_ok {α ε : Type} (D : List α) (g1 : α → Bool) (p2 : α → Bool) :
    evalTwoGuards D g1 (Except.ok (ε := ε) p2) = Except.ok ((D.filter g1).filter p2) := by
  induction D with
  | nil => rfl
  | cons x xs ih =>
      simp only [evalTwoGuards, List.filter_cons]
      cases h1 : g1 x
      · simp [ih]
      · simp only [ih, ite_true, List.filter_cons]

/-- **Exact Sequential Error Order Theorem**: checking non-emptiness of `C₁ = D.filter g1`
    before evaluating a fallible `g2` matches sequential loop semantics identically. -/
theorem subset_seq_guard_exact {α ε : Type} (D : List α) (g1 : α → Bool)
    (g2 : Except ε (α → Bool)) :
    evalNarrowedGuarded D g1 g2 = evalTwoGuards D g1 g2 := by
  cases g2 with
  | ok p2 =>
      rw [evalTwoGuards_ok]
      unfold evalNarrowedGuarded
      cases hc : (D.filter g1) with
      | nil => rfl
      | cons _ _ => rfl
  | error e =>
      unfold evalNarrowedGuarded
      induction D with
      | nil => rfl
      | cons x xs ih =>
          simp only [List.filter_cons, evalTwoGuards]
          cases h1 : g1 x
          · exact ih
          · rfl

/-- **Error-Order Counterexample**: eagerly evaluating a fallible bound `g2` without checking
    that `g1` left a non-empty subset space turns `Except.ok []` into `Except.error "div0"`. -/
theorem subset_fallible_bound_counterexample :
    let D : List (List Nat) := [[], [1]]
    let g1 : List Nat → Bool := fun s => s.length == 2
    let g2 : Except String (List Nat → Bool) := Except.error "div0"
    let eager : Except String (List (List Nat)) :=
      match g2 with
      | Except.error e => Except.error e
      | Except.ok p2 => Except.ok ((D.filter g1).filter p2)
    evalTwoGuards D g1 g2 = Except.ok [] ∧ eager = Except.error "div0" := by
  exact ⟨rfl, rfl⟩

/-! ### Part 3: Guarded `maps(K, V)` Narrowing, Pinned Order Isomorphism, and Mixed-Radix Unranking -/

/-- **Per-Key Guarded Maps Theorem**: restricting each key `k` to its per-key codomain
    `V_k = { v ∈ V | P k v }` characterizes the exact subset of total maps `K → V`
    satisfying `∀ k, P k (f k)`. -/
theorem guarded_maps_per_key_iff {K V : Type} (Vset : V → Prop) (P : K → V → Prop) (f : K → V) :
    ((∀ k, Vset (f k)) ∧ (∀ k, P k (f k))) ↔ (∀ k, Vset (f k) ∧ P k (f k)) := by
  constructor
  · rintro ⟨hV, hP⟩ k; exact ⟨hV k, hP k⟩
  · intro h; exact ⟨fun k => (h k).1, fun k => (h k).2⟩

/-- **Uniform Guarded Maps Theorem**: when `P` is key-independent, `{ f : K → V | ∀ k, P (f k) }`
    equals total maps into the narrowed codomain `{ v ∈ V | P v }`. -/
theorem guarded_maps_uniform_iff {K V : Type} (Vset : V → Prop) (P : V → Prop) (f : K → V) :
    ((∀ k, Vset (f k)) ∧ (∀ k, P (f k))) ↔ (∀ k, Vset (f k) ∧ P (f k)) :=
  guarded_maps_per_key_iff Vset (fun _ v => P v) f

/-- **Empty-Domain Vacuity (`0^0 = 1`)**: when `K` is empty (`Fin 0`), there is still
    exactly one total map into an empty narrowed codomain `Empty`. -/
theorem guarded_maps_empty_domain_vacuous :
    (∃ _ : Fin 0 → Empty, True) ∧ ∀ f g : Fin 0 → Empty, f = g := by
  refine ⟨⟨fun k => Fin.elim0 k, trivial⟩, ?_⟩
  intro f g
  funext k
  exact Fin.elim0 k

/-- Lexicographic order on total maps `Fin n → Nat` (matching Spock's canonical map order
    for maps sharing the same sorted key set). -/
def mapLexLt {n : Nat} (f g : Fin n → Nat) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j.val < i.val → f j = g j) ∧ f i < g i

/-- **Pinned-Key Order Isomorphism**: when `f` and `g` agree on all pinned keys `P`,
    comparing `f` and `g` lexicographically over all keys is equivalent to comparing them
    only at unpinned keys `{ i | P i = false }`. -/
theorem pinned_maps_lex_iso {n : Nat} (P : Fin n → Bool) (f g : Fin n → Nat)
    (hpinned : ∀ i : Fin n, P i = true → f i = g i) :
    mapLexLt f g ↔
      ∃ i : Fin n, P i = false ∧
        (∀ j : Fin n, P j = false → j.val < i.val → f j = g j) ∧ f i < g i := by
  constructor
  · rintro ⟨i, hpre, hlt⟩
    have hfalse : P i = false := by
      cases hpi : P i
      · rfl
      · have heq := hpinned i hpi
        omega
    exact ⟨i, hfalse, fun j _ hj => hpre j hj, hlt⟩
  · rintro ⟨i, _, hpre, hlt⟩
    refine ⟨i, ?_, hlt⟩
    intro j hj
    cases hpj : P j
    · exact hpre j hpj hj
    · exact hpinned j hpj

/-- Product of a list of natural numbers (total size of a mixed-radix map space). -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_pos : ∀ {ns : List Nat}, (∀ x ∈ ns, 0 < x) → 0 < listProd ns
  | [], _ => Nat.zero_lt_one
  | x :: xs, h => by
      have hx : 0 < x := h x (List.mem_cons_self ..)
      have hxs : 0 < listProd xs := listProd_pos (fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact Nat.mul_pos hx hxs

/-- Canonical lexicographic Cartesian product of per-key codomain lists (last key turns
    fastest, matching Spock's `rt.rs::maps` odometer order). -/
def mixedRadixProduct {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | vs :: rest =>
      let tail := mixedRadixProduct rest
      vs.flatMap (fun v => tail.map (v :: ·))

private theorem flatMap_map_length {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap (fun x => ys.map (f x))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp [List.flatMap_cons, List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

theorem mixedRadixProduct_length {α : Type} :
    ∀ codoms : List (List α),
      (mixedRadixProduct codoms).length = listProd (codoms.map List.length)
  | [] => rfl
  | vs :: rest => by
      simp only [mixedRadixProduct, List.map_cons, listProd]
      rw [flatMap_map_length, mixedRadixProduct_length rest]

private theorem getD_eq_getElem {α : Type} :
    ∀ (xs : List α) (i : Nat) (h : i < xs.length) (d : α), xs.getD i d = xs[i]
  | [], _, h, _ => by simp at h
  | x :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, h, d => by
      have hi : i < xs.length := Nat.lt_of_succ_lt_succ h
      simpa [List.getD] using getD_eq_getElem xs i hi d

/-- Exact model of `compile.rs` Path 3 mixed-radix unranking (`stride = prod(rest)`,
    `digit = idx / stride`, `rem = idx % stride`). -/
def mixedRadixUnrank {α : Type} [Inhabited α] : List (List α) → Nat → List α
  | [], _ => []
  | vs :: rest, idx =>
      let stride := listProd (rest.map List.length)
      let digit := idx / stride
      let rem := idx % stride
      vs.getD digit default :: mixedRadixUnrank rest rem

private theorem flatMap_map_getElem {α β γ : Type}
    (xs : List α) (ys : List β) (f : α → β → γ)
    (hy : 0 < ys.length) (idx : Nat) (hidx : idx < xs.length * ys.length) :
    (xs.flatMap (fun x => ys.map (f x)))[idx]'(by
      rw [flatMap_map_length]; exact hidx) =
      f (xs[idx / ys.length]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)))
        (ys[idx % ys.length]'(Nat.mod_lt idx hy)) := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      have hhead : (ys.map (f x)).length = ys.length := List.length_map ..
      by_cases hlt : idx < ys.length
      · rw [List.getElem_append_left (by rw [hhead]; exact hlt), List.getElem_map]
        have hdiv : idx / ys.length = 0 := Nat.div_eq_of_lt hlt
        have hmod : idx % ys.length = idx := Nat.mod_eq_of_lt hlt
        simp [hdiv, hmod]
      · have hge : ys.length ≤ idx := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right (by rw [hhead]; exact hge)]
        have hsub_lt : idx - ys.length < xs.length * ys.length := by
          simp only [List.length_cons, Nat.succ_mul] at hidx
          omega
        have hrec := ih (idx - ys.length) hsub_lt
        have hdiv : idx / ys.length = (idx - ys.length) / ys.length + 1 := by
          rw [Nat.div_eq_sub_div hy hge]
        have hmod : idx % ys.length = (idx - ys.length) % ys.length := by
          rw [Nat.mod_eq_sub_mod hge]
        have hlen_eq : idx - (ys.map (f x)).length = idx - ys.length := by rw [hhead]
        simp only [hlen_eq, hrec, hdiv, hmod, List.getElem_cons_succ]

/-- **Mixed-Radix Unranking Exactness**: unranking `idx < ∏ |V_k|` produces the exact
    `idx`-th map in canonical lexicographic order. -/
theorem mixedRadixUnrank_eq_getElem {α : Type} [Inhabited α] :
    ∀ (codoms : List (List α)) (idx : Nat),
      (∀ vs ∈ codoms, 0 < vs.length) →
      (hidx : idx < listProd (codoms.map List.length)) →
      mixedRadixUnrank codoms idx =
        (mixedRadixProduct codoms)[idx]'(by rw [mixedRadixProduct_length]; exact hidx)
  | [], 0, _, _ => rfl
  | [], _ + 1, _, hidx => by simp [listProd] at hidx
  | vs :: rest, idx, hpos, hidx => by
      have hrest_pos : ∀ ws ∈ rest, 0 < ws.length :=
        fun ws hws => hpos ws (List.mem_cons_of_mem _ hws)
      have hstride_pos : 0 < listProd (rest.map List.length) :=
        listProd_pos (by
          intro n hn
          rw [List.mem_map] at hn
          rcases hn with ⟨ws, hws, rfl⟩
          exact hrest_pos ws hws)
      have htail_len : (mixedRadixProduct rest).length = listProd (rest.map List.length) :=
        mixedRadixProduct_length rest
      have hidx' : idx < vs.length * (mixedRadixProduct rest).length := by
        rw [htail_len]
        simpa [listProd] using hidx
      have hget := flatMap_map_getElem vs (mixedRadixProduct rest) (fun v t => v :: t)
        (by rw [htail_len]; exact hstride_pos) idx hidx'
      simp only [mixedRadixProduct]
      rw [hget]
      simp only [mixedRadixUnrank, htail_len]
      have hdigit_lt : idx / listProd (rest.map List.length) < vs.length :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; simpa [listProd] using hidx)
      have hrem_lt : idx % listProd (rest.map List.length) < listProd (rest.map List.length) :=
        Nat.mod_lt idx hstride_pos
      have ih := mixedRadixUnrank_eq_getElem rest (idx % listProd (rest.map List.length))
        hrest_pos hrem_lt
      rw [getD_eq_getElem vs _ hdigit_lt default, ih]

/-- **Mixed-Radix Streaming Equivalence**: mapping `mixedRadixUnrank` over `0..∏ |V_k|`
    produces `mixedRadixProduct codoms` in exact canonical order. -/
theorem mixedRadix_stream_eq_product {α : Type} [Inhabited α] (codoms : List (List α))
    (hpos : ∀ vs ∈ codoms, 0 < vs.length) :
    (List.range (listProd (codoms.map List.length))).map (mixedRadixUnrank codoms) =
      mixedRadixProduct codoms := by
  apply List.ext_getElem
  · simp [mixedRadixProduct_length]
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    exact mixedRadixUnrank_eq_getElem codoms i hpos hi1

/-- **Missing-Key Error Fence**: for `f[k] == v` with `k ∉ K`, a non-empty `maps(K, V)`
    must raise `"missing_key"`, whereas an empty `maps(K, V)` (`|K| > 0, |V| = 0`) must
    succeed with `[]` without evaluating `f[k]`. -/
theorem maps_missing_key_counterexample :
    let evalPoint (K V : List Nat) (k : Nat) : Except String (List (List (Nat × Nat))) :=
      if !K.isEmpty && V.isEmpty then Except.ok []
      else if !(K.contains k) then Except.error "missing_key"
      else Except.ok []
    evalPoint [0] [10] 99 = Except.error "missing_key" ∧
    evalPoint [0] [] 99 = Except.ok [] := by
  exact ⟨rfl, rfl⟩

/-! ### Part 4: `Domain::Type` Streaming Equivalence & Soundness Fences -/

/-- Eager inclusive integer range `[lo, lo+1, ..., hi]` modeled over `Int`. -/
def eagerIntRange (lo hi : Int) : List Int :=
  if hi < lo then []
  else (List.range (Int.toNat (hi - lo + 1))).map (fun i => lo + Int.ofNat i)

/-- Streamed `IterRange { lo, hi, inclusive: true }` yields the exact same sorted list. -/
theorem range_stream_eq_eager (lo hi : Int) :
    let n : Nat := if hi < lo then 0 else Int.toNat (hi - lo + 1)
    (List.range n).map (fun i => lo + Int.ofNat i) = eagerIntRange lo hi := by
  unfold eagerIntRange
  by_cases h : hi < lo
  · simp [h]
  · simp [h]

/-- **Set-Type Streaming Equivalence**: streaming `Domain::Type(Set<T>)` via `IterSubsets`
    + `unrankSubset` over `0..2^|T|` produces the exact same canonical list as eager
    `canonicalSubsets` enumeration. -/
theorem set_type_stream_eq_eager {α : Type} (xs : List α) :
    (List.range (2 ^ xs.length)).map (unrankSubset xs) = canonicalSubsets xs := by
  apply List.ext_getElem
  · simp [canonicalSubsets_length]
  · intro i hi1 _
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    exact unrankSubset_eq_getElem xs i hi1

/-- **Product-Type Streaming Equivalence**: nested field streaming over `[T₀, ..., T_{k-1}]`
    produces the exact same canonical lexicographic list as eager `mixedRadixProduct`. -/
theorem product_type_stream_eq_eager {α : Type} (fieldDomains : List (List α)) :
    fieldDomains.foldr
      (fun dom acc => dom.flatMap (fun x => acc.map (x :: ·)))
      [[]] =
      mixedRadixProduct fieldDomains := by
  induction fieldDomains with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.foldr_cons, mixedRadixProduct, ih]

/-- **Partial-Map Canonical Order Fence**: for partial `Map<K, V>` (`Domain::Type(Map<K,V>)`)
    with `K = [0, 1]` and `V = [0]`, the odometer order places `{(1, 0)}` BEFORE `{(0, 0)}`,
    violating Spock's canonical order `{(0, 0)} < {(1, 0)}`. Hence `Domain::Type(Map<K, V>)`
    must remain eagerly sorted in `type_values`. -/
theorem partial_map_odometer_not_canonical :
    let odometer : List (List (Nat × Nat)) :=
      [[], [(1, 0)], [(0, 0)], [(0, 0), (1, 0)]]
    let canonical : List (List (Nat × Nat)) :=
      [[], [(0, 0)], [(1, 0)], [(0, 0), (1, 0)]]
    odometer ≠ canonical ∧ odometer.length = canonical.length := by
  decide

/-- **Multi-`EXCEPT` `Src::Next` Linearity Fence**: if `m1 = m.update(1, 10)` aliases
    mutable `Src::Next`, then `m1.update(1, 20).update(2, m1[1])` reads the overwritten
    slot `20` instead of immutable `10`. Enforcing strict `Src::Next` linearity avoids
    this unsoundness while keeping linear multi-`EXCEPT` chains slotted. -/
theorem slot_update_stale_next_counterexample :
    let put (m : Nat → Nat) (k v : Nat) : Nat → Nat := fun x => if x == k then v else m x
    let m0 : Nat → Nat := fun _ => 0
    let m1 := put m0 1 10
    let immutableResult := put (put m1 1 20) 2 (m1 1)
    let aliasedNext := put m1 1 20
    let staleReadResult := put aliasedNext 2 (aliasedNext 1)
    immutableResult 2 = 10 ∧ staleReadResult 2 = 20 ∧ immutableResult 2 ≠ staleReadResult 2 := by
  decide

end TypedTLA
