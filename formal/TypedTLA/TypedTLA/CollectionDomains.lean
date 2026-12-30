import TypedTLA.Eval
import TypedTLA.GpuLowering

/-!
# Finite collection domains

The union, subset and map enumerators come from Josh Vera's Vrai, commit
da09445151e6ad21d1bcf332657987f37ad24f5a (MIT, see VRAI-LICENSE).
All three operate on lists of TypedTLA values. A list denotes a set or
map in the language only when the caller supplies a canonical domain.
-/

namespace TypedTLA

/-- The elements of the sets in `xs`, in order; `none` when an element is not a set. -/
def flattenSets : List Val → Option (List Val)
  | [] => some []
  | .set ys :: rest =>
      match flattenSets rest with
      | some zs => some (ys ++ zs)
      | none => none
  | _ :: _ => none

/-- **`bigUnion` denotes the union**: the elements of `flattenSets xs` are the elements of
the sets in `xs`. -/
theorem mem_flattenSets {z : Val} : ∀ {xs zs : List Val}, flattenSets xs = some zs →
    (z ∈ zs ↔ ∃ ys, Val.set ys ∈ xs ∧ z ∈ ys)
  | [], zs, h => by simp only [flattenSets, Option.some.injEq] at h; subst h; simp
  | x :: rest, zs, h => by
    cases x with
    | set ys =>
      simp only [flattenSets] at h
      cases hr : flattenSets rest with
      | none => rw [hr] at h; cases h
      | some zs' =>
        rw [hr] at h
        cases h
        simp only [List.mem_append, List.mem_cons, Val.set.injEq, mem_flattenSets hr]
        constructor
        · rintro (h | ⟨ys', h1, h2⟩)
          · exact ⟨ys, Or.inl rfl, h⟩
          · exact ⟨ys', Or.inr h1, h2⟩
        · rintro ⟨ys', (rfl | h1), h2⟩
          · exact Or.inl h2
          · exact Or.inr ⟨ys', h1, h2⟩
    | _ => simp [flattenSets] at h

/-- A list of sets has a union. -/
theorem flattenSets_isSome : ∀ {xs : List Val}, (∀ x ∈ xs, ∃ ys, x = Val.set ys) →
    ∃ zs, flattenSets xs = some zs
  | [], _ => ⟨[], rfl⟩
  | x :: rest, h => by
    obtain ⟨ys, rfl⟩ := h x List.mem_cons_self
    obtain ⟨zs, hz⟩ := flattenSets_isSome (xs := rest) fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨ys ++ zs, by simp [flattenSets, hz]⟩

/-- The `k`-element sublists of `xs`, in the lexicographic order of `xs`'s positions. -/
def sublistsLen : Nat → List Val → List (List Val)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (sublistsLen k xs).map (x :: ·) ++ sublistsLen (k + 1) xs

theorem mem_sublistsLen {ys : List Val} : ∀ {k : Nat} {xs : List Val},
    ys ∈ sublistsLen k xs ↔ ys.Sublist xs ∧ ys.length = k
  | 0, xs => by
    simp only [sublistsLen, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨List.nil_sublist _, rfl⟩
    · rintro ⟨_, h⟩; exact List.length_eq_zero_iff.1 h
  | k + 1, [] => by
    simp only [sublistsLen, List.not_mem_nil, List.sublist_nil, false_iff]
    rintro ⟨rfl, h⟩; cases h
  | k + 1, x :: xs => by
    simp only [sublistsLen, List.mem_append, List.mem_map, mem_sublistsLen (k := k) (xs := xs),
      mem_sublistsLen (k := k + 1) (xs := xs)]
    constructor
    · rintro (⟨a, ⟨ha, hl⟩, rfl⟩ | ⟨h, hl⟩)
      · exact ⟨ha.cons_cons x, by simp [hl]⟩
      · exact ⟨h.cons x, hl⟩
    · rintro ⟨h, hl⟩
      cases h with
      | cons _ h => exact Or.inr ⟨h, hl⟩
      | cons_cons _ h => exact Or.inl ⟨_, ⟨h, by simpa using hl⟩, rfl⟩

/-- The sublists of `xs`, shorter first. -/
def sublistsBySize (xs : List Val) : List (List Val) :=
  (List.range (xs.length + 1)).flatMap (sublistsLen · xs)

theorem mem_sublistsBySize {ys xs : List Val} : ys ∈ sublistsBySize xs ↔ ys.Sublist xs := by
  simp only [sublistsBySize, List.mem_flatMap, List.mem_range, mem_sublistsLen]
  exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨ys.length, Nat.lt_succ_of_le h.length_le, h, rfl⟩⟩

/-- The subsets of the set `xs`, as a canonical set. -/
def powersetVals (xs : List Val) : List Val := canonSet ((sublistsBySize xs).map Val.set)

/-- **`powerset` denotes the powerset**: its elements are the sets of the sublists. -/
theorem mem_powersetVals {s : Val} {xs : List Val} :
    s ∈ powersetVals xs ↔ ∃ ys, s = Val.set ys ∧ ys.Sublist xs := by
  simp only [powersetVals, mem_canonSet, List.mem_map, mem_sublistsBySize]
  exact ⟨fun ⟨ys, h, e⟩ => ⟨ys, e.symm, h⟩, fun ⟨ys, e, h⟩ => ⟨ys, h, e.symm⟩⟩

/-- The entries of every map with the keys `ks`, in order, and values in `vs`. -/
def mapRows : List Val → List Val → List (List (Val × Val))
  | [], _ => [[]]
  | k :: ks, vs => vs.flatMap fun v => (mapRows ks vs).map ((k, v) :: ·)

theorem mem_mapRows {vs : List Val} : ∀ {ks : List Val} {es : List (Val × Val)},
    es ∈ mapRows ks vs ↔ es.map Prod.fst = ks ∧ ∀ p ∈ es, p.2 ∈ vs
  | [], es => by
    simp only [mapRows, List.mem_singleton, List.map_eq_nil_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | k :: ks, es => by
    simp only [mapRows, List.mem_flatMap, List.mem_map, mem_mapRows (ks := ks)]
    constructor
    · rintro ⟨v, hv, a, ⟨ha, hr⟩, rfl⟩
      exact ⟨by simp [ha], fun p hp => by
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hv
        · exact hr p hp⟩
    · rintro ⟨hk, hr⟩
      cases es with
      | nil => simp at hk
      | cons p rest =>
        simp only [List.map_cons, List.cons.injEq] at hk
        obtain ⟨k', v⟩ := p
        obtain ⟨rfl, hk⟩ := hk
        exact ⟨v, hr _ List.mem_cons_self, rest,
          ⟨hk, fun q hq => hr q (List.mem_cons_of_mem _ hq)⟩, rfl⟩

/-- The maps with the keys `ks` and values in `vs`, as a canonical set. -/
def mapsVals (ks vs : List Val) : List Val := canonSet ((mapRows ks vs).map Val.map)

/-- **`setMaps` denotes the set of maps**: its elements are the maps whose keys are `ks`, in
order, and whose values are in `vs`. -/
theorem mem_mapsVals {m : Val} {ks vs : List Val} :
    m ∈ mapsVals ks vs ↔ ∃ es, m = Val.map es ∧ mapDomain es = ks ∧ ∀ p ∈ es, p.2 ∈ vs := by
  simp only [mapsVals, mem_canonSet, List.mem_map, mem_mapRows, mapDomain]
  exact ⟨fun ⟨es, h, e⟩ => ⟨es, e.symm, h⟩, fun ⟨es, e, h⟩ => ⟨es, h, e.symm⟩⟩

/-- Unpacking drops the low bit when advancing past the first entry. -/
private theorem unpackMask_cons {α : Type} (x : α) (xs : List α) (m : Nat) :
    unpackMask (x :: xs) m =
      if m.testBit 0 then x :: unpackMask xs (m / 2) else unpackMask xs (m / 2) := by
  simp only [unpackMask, List.zipIdx_cons, List.zipIdx_succ, List.filterMap_cons,
    List.filterMap_map, Function.comp_def, Nat.testBit_add_one]
  cases m.testBit 0 <;> rfl

/-- A mask enumerates precisely an order-preserving selection of positions. -/
theorem mem_powersetMasks {α : Type} {xs ys : List α} :
    ys ∈ powersetMasks xs ↔ ys.Sublist xs := by
  simp only [powersetMasks, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    clear hm
    induction xs generalizing m with
    | nil => simp [unpackMask]
    | cons x xs ih =>
      rw [unpackMask_cons]
      split
      · exact (ih (m / 2)).cons_cons x
      · exact (ih (m / 2)).cons x
  · intro h
    induction h with
    | slnil => exact ⟨0, by simp, rfl⟩
    | cons x _ ih =>
      obtain ⟨m, hm, rfl⟩ := ih
      refine ⟨2 * m, by rw [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      rw [unpackMask_cons]
      simp [Nat.testBit_zero]
    | cons_cons x _ ih =>
      obtain ⟨m, hm, rfl⟩ := ih
      refine ⟨2 * m + 1, by rw [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      rw [unpackMask_cons]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      have hbit : (2 * m + 1).testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega)
      rw [hbit, hdiv]
      rfl

/-- The size-first and mask enumerators agree on the actual list in each subset.
The outer enumeration orders may differ. -/
theorem powersetVals_gpu_iff {xs ys : List Val} :
    Val.set ys ∈ powersetVals xs ↔ ys ∈ powersetMasks xs := by
  simp [mem_powersetVals, mem_powersetMasks]

/-- A function over an empty domain is the empty map, even with no values.
No total function maps a nonempty domain to an empty set. -/
theorem maps_empty_witness :
    Val.map [] ∈ mapsVals [] [] ∧ mapsVals [.bool false] [] = [] := by
  exact ⟨mem_mapsVals.2 ⟨[], rfl, rfl, by simp⟩, rfl⟩

end TypedTLA
