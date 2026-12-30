/-!
# Typed TLA: Verified Graph Isomorphism, Active-Cell Color Refinement, Twin Reduction, and Orbit Pruning

Mechanizes the mathematical soundness and completeness core of `spock_diff::isomorphism`:

1. **Bijection Verifier (`verifyBijection_sound`, `verifyBijection_iff`):**
   Checking bijectivity plus preservation of vertex labels, initial flags, and directed
   edges is both sound and complete for `IsGraphIso G H f`.
2. **Initial Structural Invariants & Active-Cell Directed Refinement
   (`iso_preserves_initialSig`, `iso_preserves_activeCellRefineSeq`,
   `refinement_histogram_mismatch_not_iso`):**
   Every graph isomorphism preserves vertex labels, initial flags, self-loops, out-degrees,
   in-degrees, shortest-path reachability from initial states, SCC membership and SCC sizes,
   and inductively preserves directed active-cell splitting over any worklist schedule.
   Hence any color-class cardinality mismatch proves `¬ ∃ f, IsGraphIso G H f`.
3. **Interchangeable Twins (`twin_swap_is_automorphism`, `twin_class_reindexing_preserves_iso`):**
   Swapping any two false twins or true twins is a graph automorphism, and replacing the
   bijection inside matching twin classes by any arbitrary bijection between those classes
   always yields a valid graph isomorphism.
4. **Verified Automorphism Orbit Pruning (`verified_orbit_pruning_iff`,
   `verified_orbit_pruning_sound`):**
   If `τ` passes `verifyBijection H H τ = true`, fixes the current partial assignment range
   pointwise, and maps `τ w₁ = w₂`, then `π ∪ {u ↦ w₁}` extends to an isomorphism `G ≅ H`
   if and only if `π ∪ {u ↦ w₂}` does.
5. **Non-Vacuity Counterexamples (`non_fixing_automorphism_pruning_unsound_counterexample`,
   `unverified_perm_pruning_unsound_counterexample`):**
   Dropping either the prefix-fixing requirement or the automorphism verification makes
   orbit pruning unsound.
-/

namespace TypedTLA

/-- A finite vertex-labeled rooted directed graph on vertices `Fin n`. -/
structure FinDigraph (n : Nat) where
  label : Fin n → Nat
  init : Fin n → Bool
  edge : Fin n → Fin n → Bool

/-- Exact isomorphism between two labeled rooted directed graphs on `Fin n`. -/
structure IsGraphIso {n : Nat} (G H : FinDigraph n) (f : Fin n → Fin n) : Prop where
  inj : ∀ u v, f u = f v → u = v
  surj : ∀ w, ∃ u, f u = w
  label_eq : ∀ u, H.label (f u) = G.label u
  init_eq : ∀ u, H.init (f u) = G.init u
  edge_iff : ∀ u v, H.edge (f u) (f v) = G.edge u v

/-- Graph automorphism `τ ∈ Aut(H)`. -/
def IsGraphAut {n : Nat} (H : FinDigraph n) (τ : Fin n → Fin n) : Prop :=
  IsGraphIso H H τ

/-- Identity is an isomorphism. -/
theorem IsGraphIso.refl {n : Nat} (G : FinDigraph n) : IsGraphIso G G id where
  inj := fun _ _ h => h
  surj := fun w => ⟨w, rfl⟩
  label_eq := fun _ => rfl
  init_eq := fun _ => rfl
  edge_iff := fun _ _ => rfl

/-- Composition of graph isomorphisms. -/
theorem IsGraphIso.comp {n : Nat} {G H K : FinDigraph n} {f g : Fin n → Fin n}
    (hf : IsGraphIso G H f) (hg : IsGraphIso H K g) : IsGraphIso G K (g ∘ f) where
  inj := fun u v h => hf.inj u v (hg.inj (f u) (f v) h)
  surj := fun z => by
    rcases hg.surj z with ⟨y, rfl⟩
    rcases hf.surj y with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  label_eq := fun u => by simp [Function.comp, hg.label_eq, hf.label_eq]
  init_eq := fun u => by simp [Function.comp, hg.init_eq, hf.init_eq]
  edge_iff := fun u v => by simp [Function.comp, hg.edge_iff, hf.edge_iff]

/-- Computable inverse search on `Fin n` (returns `w` as fallback if no preimage exists). -/
def finInv {n : Nat} (f : Fin n → Fin n) (w : Fin n) : Fin n :=
  match (List.finRange n).find? (fun u => f u == w) with
  | some u => u
  | none => w

private theorem finInv_right {n : Nat} {f : Fin n → Fin n}
    (hSurj : ∀ w, ∃ u, f u = w) (w : Fin n) : f (finInv f w) = w := by
  unfold finInv
  cases hFind : (List.finRange n).find? (fun u => f u == w) with
  | some u =>
    have hPred := List.find?_some hFind
    exact eq_of_beq hPred
  | none =>
    rcases hSurj w with ⟨u, hu⟩
    have hNone := List.find?_eq_none.mp hFind u (List.mem_finRange u)
    have hBeq : (f u == w) = true := beq_iff_eq.mpr hu
    exact False.elim (hNone hBeq)

private theorem finInv_left {n : Nat} {f : Fin n → Fin n}
    (hInj : ∀ u v, f u = f v → u = v) (hSurj : ∀ w, ∃ u, f u = w) (u : Fin n) :
    finInv f (f u) = u :=
  hInj (finInv f (f u)) u (finInv_right hSurj (f u))

/-- Inverse of a graph isomorphism. -/
theorem IsGraphIso.symm {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) : IsGraphIso H G (finInv f) where
  inj := fun w₁ w₂ h => by
    have h1 := finInv_right hf.surj w₁
    have h2 := finInv_right hf.surj w₂
    rw [← h1, ← h2, h]
  surj := fun u => ⟨f u, finInv_left hf.inj hf.surj u⟩
  label_eq := fun w => by
    have hr := finInv_right hf.surj w
    have hl := hf.label_eq (finInv f w)
    rw [hr] at hl
    exact hl.symm
  init_eq := fun w => by
    have hr := finInv_right hf.surj w
    have hi := hf.init_eq (finInv f w)
    rw [hr] at hi
    exact hi.symm
  edge_iff := fun w₁ w₂ => by
    have hr1 := finInv_right hf.surj w₁
    have hr2 := finInv_right hf.surj w₂
    have he := hf.edge_iff (finInv f w₁) (finInv f w₂)
    rw [hr1, hr2] at he
    exact he.symm

/-! ### 1. Independent Bijection Verifier Soundness and Completeness -/

/-- Executable bijection and graph-isomorphism verifier over `Fin n`. -/
def verifyBijection {n : Nat} (G H : FinDigraph n) (f : Fin n → Fin n) : Bool :=
  let verts := List.finRange n
  let isInj := verts.all (fun u => verts.all (fun v => !(f u == f v) || (u == v)))
  let isSurj := verts.all (fun w => verts.any (fun u => f u == w))
  let attrsOk := verts.all (fun u => (H.label (f u) == G.label u) && (H.init (f u) == G.init u))
  let edgesOk := verts.all (fun u => verts.all (fun v => H.edge (f u) (f v) == G.edge u v))
  isInj && isSurj && attrsOk && edgesOk

/-- **Bijection Verifier Soundness:** passing `verifyBijection` proves `IsGraphIso G H f`. -/
theorem verifyBijection_sound {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (h : verifyBijection G H f = true) : IsGraphIso G H f := by
  unfold verifyBijection at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at h
  rcases h with ⟨⟨⟨hInj, hSurj⟩, hAttrs⟩, hEdges⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v hEq
    rcases hInj u (List.mem_finRange u) v (List.mem_finRange v) with hNe | hUv
    · exact False.elim (hNe hEq)
    · exact hUv
  · intro w
    rcases hSurj w (List.mem_finRange w) with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  · intro u
    exact (hAttrs u (List.mem_finRange u)).1
  · intro u
    exact (hAttrs u (List.mem_finRange u)).2
  · intro u v
    exact hEdges u (List.mem_finRange u) v (List.mem_finRange v)

/-- **Bijection Verifier Completeness:** every graph isomorphism passes `verifyBijection`. -/
theorem verifyBijection_complete {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) : verifyBijection G H f = true := by
  unfold verifyBijection
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro u _ v _
    by_cases hEq : f u = f v
    · exact Or.inr (hf.inj u v hEq)
    · exact Or.inl hEq
  · intro w _
    rcases hf.surj w with ⟨u, hu⟩
    exact ⟨u, List.mem_finRange u, hu⟩
  · intro u _
    exact ⟨hf.label_eq u, hf.init_eq u⟩
  · intro u _ v _
    exact hf.edge_iff u v

theorem verifyBijection_iff {n : Nat} (G H : FinDigraph n) (f : Fin n → Fin n) :
    verifyBijection G H f = true ↔ IsGraphIso G H f :=
  ⟨verifyBijection_sound, verifyBijection_complete⟩

/-! ### 2. Cardinality Invariance Under Bijection on `Fin n` -/

/-- Number of vertices in `Fin n` satisfying Boolean predicate `P`. -/
def countFin {n : Nat} (P : Fin n → Bool) : Nat :=
  (List.finRange n).countP P

private theorem countP_erase_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hnd : xs.Nodup) {a : α} (ha : a ∈ xs) (P : α → Bool) :
    xs.countP P = (if P a then 1 else 0) + (xs.erase a).countP P := by
  induction xs with
  | nil => cases ha
  | cons x tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxNotMem, hndTl⟩
    by_cases hxa : x = a
    · subst hxa
      simp only [List.erase_cons_head, List.countP_cons]
      cases P x <;> omega
    · have haTl : a ∈ tl := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact False.elim (hxa rfl)
        · exact h
      have hBeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      have hRec := ih hndTl haTl
      cases hPx : P x <;> cases hPa : P a <;> simp [hPa, hRec] <;> omega

private theorem nodup_erase {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hnd : xs.Nodup) (a : α) : (xs.erase a).Nodup :=
  hnd.sublist (List.erase_sublist)

private theorem mem_erase_iff_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hnd : xs.Nodup) {a y : α} :
    y ∈ xs.erase a ↔ y ∈ xs ∧ y ≠ a := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hxNotMem, hndTl⟩
    by_cases hxa : x = a
    · subst hxa
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hytl
        exact ⟨Or.inr hytl, fun hyx => hxNotMem (hyx ▸ hytl)⟩
      · rintro ⟨rfl | hytl, hne⟩
        · exact False.elim (hne rfl)
        · exact hytl
    · have hBeq : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hBeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih hndTl]
      constructor
      · rintro (rfl | ⟨hytl, hne⟩)
        · exact ⟨Or.inl rfl, hxa⟩
        · exact ⟨Or.inr hytl, hne⟩
      · rintro ⟨rfl | hytl, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hytl, hne⟩

private theorem countP_eq_of_nodup_bij {α β : Type} [BEq β] [LawfulBEq β]
    {xs : List α} {ys : List β} (hndX : xs.Nodup) (hndY : ys.Nodup)
    (f : α → β) (P : α → Bool) (Q : β → Bool)
    (hMap : ∀ x ∈ xs, f x ∈ ys)
    (hInj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂)
    (hSurj : ∀ y ∈ ys, ∃ x ∈ xs, f x = y)
    (hPred : ∀ x ∈ xs, Q (f x) = P x) :
    xs.countP P = ys.countP Q := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ =>
      rcases hSurj y (List.mem_cons_self ..) with ⟨x, hx, _⟩
      cases hx
  | cons a tl ih =>
    rw [List.nodup_cons] at hndX
    rcases hndX with ⟨haNotMem, hndTl⟩
    have hfaMem : f a ∈ ys := hMap a (List.mem_cons_self ..)
    have hEraseCount := countP_erase_of_nodup hndY hfaMem Q
    have hRec : tl.countP P = (ys.erase (f a)).countP Q := by
      apply ih hndTl (nodup_erase hndY (f a))
      · intro x hx
        rw [mem_erase_iff_of_nodup hndY]
        refine ⟨hMap x (List.mem_cons_of_mem a hx), fun hEq => haNotMem ?_⟩
        have hxa := hInj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hEq
        exact hxa ▸ hx
      · intro x₁ hx₁ x₂ hx₂ hEq
        exact hInj x₁ (List.mem_cons_of_mem a hx₁) x₂ (List.mem_cons_of_mem a hx₂) hEq
      · intro y hy
        rw [mem_erase_iff_of_nodup hndY] at hy
        rcases hSurj y hy.1 with ⟨x, hx, hfx⟩
        rcases List.mem_cons.mp hx with rfl | hxTl
        · exact False.elim (hy.2 hfx.symm)
        · exact ⟨x, hxTl, hfx⟩
      · intro x hx
        exact hPred x (List.mem_cons_of_mem a hx)
    rw [List.countP_cons, hEraseCount, ← hRec, hPred a (List.mem_cons_self ..)]
    cases P a <;> omega

/-- Any bijection on `Fin n` preserves `countFin` of equivariant Boolean predicates. -/
theorem countFin_eq_of_bijection {n : Nat} {f : Fin n → Fin n}
    (hInj : ∀ u v, f u = f v → u = v) (hSurj : ∀ w, ∃ u, f u = w)
    {P Q : Fin n → Bool} (hPQ : ∀ u, Q (f u) = P u) :
    countFin P = countFin Q :=
  countP_eq_of_nodup_bij (List.nodup_finRange n) (List.nodup_finRange n) f P Q
    (fun x _ => List.mem_finRange (f x))
    (fun x₁ _ x₂ _ h => hInj x₁ x₂ h)
    (fun y _ => by rcases hSurj y with ⟨x, hx⟩; exact ⟨x, List.mem_finRange x, hx⟩)
    (fun x _ => hPQ x)

/-! ### 3. Initial Structural Invariants & Active-Cell Directed Refinement Preservation -/

/-- Whether vertex `u` has a directed self-loop `(u, u)`. -/
def hasSelfLoop {n : Nat} (G : FinDigraph n) (u : Fin n) : Bool :=
  G.edge u u

/-- Out-degree of vertex `u` in `G`. -/
def outDegree {n : Nat} (G : FinDigraph n) (u : Fin n) : Nat :=
  countFin (fun v => G.edge u v)

/-- In-degree of vertex `u` in `G`. -/
def inDegree {n : Nat} (G : FinDigraph n) (u : Fin n) : Nat :=
  countFin (fun v => G.edge v u)

/-- Reflexive-transitive directed reachability in `G`. -/
inductive DigraphReach {n : Nat} (G : FinDigraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : DigraphReach G u u
  | step {u v w : Fin n} : G.edge u v = true → DigraphReach G v w → DigraphReach G u w

/-- Mutual reachability (same Tarjan strongly connected component). -/
def InSameScc {n : Nat} (G : FinDigraph n) (u v : Fin n) : Prop :=
  DigraphReach G u v ∧ DigraphReach G v u

/-- Cardinality of vertex `u`'s strongly connected component. -/
noncomputable def sccSize {n : Nat} (G : FinDigraph n) (u : Fin n) : Nat :=
  letI := Classical.propDecidable
  countFin (fun v => decide (InSameScc G u v))

/-- Exact `k`-step reachability from some initial state. -/
inductive InitReachIn {n : Nat} (G : FinDigraph n) : Nat → Fin n → Prop where
  | base {u : Fin n} : G.init u = true → InitReachIn G 0 u
  | step {k : Nat} {u v : Fin n} : InitReachIn G k u → G.edge u v = true → InitReachIn G (k + 1) v

/-- Combined initial structural invariant signature matching `spock_diff::isomorphism`. -/
structure InitialSignature where
  label : Nat
  init : Bool
  hasSelfLoop : Bool
  outDegree : Nat
  inDegree : Nat
  sccSize : Nat
  deriving DecidableEq

noncomputable def initialSignature {n : Nat} (G : FinDigraph n) (u : Fin n) : InitialSignature :=
  { label := G.label u
    init := G.init u
    hasSelfLoop := hasSelfLoop G u
    outDegree := outDegree G u
    inDegree := inDegree G u
    sccSize := sccSize G u }

theorem iso_preserves_selfLoop {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) (u : Fin n) :
    hasSelfLoop H (f u) = hasSelfLoop G u :=
  hf.edge_iff u u

theorem iso_preserves_outDegree {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) (u : Fin n) :
    outDegree H (f u) = outDegree G u :=
  (countFin_eq_of_bijection hf.inj hf.surj (fun v => hf.edge_iff u v)).symm

theorem iso_preserves_inDegree {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) (u : Fin n) :
    inDegree H (f u) = inDegree G u :=
  (countFin_eq_of_bijection hf.inj hf.surj (fun v => hf.edge_iff v u)).symm

private theorem iso_preserves_reach_fwd {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) {u v : Fin n} (hr : DigraphReach G u v) :
    DigraphReach H (f u) (f v) := by
  induction hr with
  | refl x => exact .refl (f x)
  | @step a b _ hEdge _ ih =>
    have hEdgeH : H.edge (f a) (f b) = true := by rw [hf.edge_iff a b]; exact hEdge
    exact .step hEdgeH ih

theorem iso_preserves_reach {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) (u v : Fin n) :
    DigraphReach H (f u) (f v) ↔ DigraphReach G u v := by
  constructor
  · intro hr
    have hrBack := iso_preserves_reach_fwd hf.symm hr
    rwa [finInv_left hf.inj hf.surj u, finInv_left hf.inj hf.surj v] at hrBack
  · exact iso_preserves_reach_fwd hf

theorem iso_preserves_sameScc {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) (u v : Fin n) :
    InSameScc H (f u) (f v) ↔ InSameScc G u v :=
  ⟨fun ⟨h1, h2⟩ => ⟨(iso_preserves_reach hf u v).mp h1, (iso_preserves_reach hf v u).mp h2⟩,
   fun ⟨h1, h2⟩ => ⟨(iso_preserves_reach hf u v).mpr h1, (iso_preserves_reach hf v u).mpr h2⟩⟩

theorem iso_preserves_sccSize {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) (u : Fin n) :
    sccSize H (f u) = sccSize G u := by
  classical
  unfold sccSize
  refine (countFin_eq_of_bijection hf.inj hf.surj (fun v => ?_)).symm
  exact decide_eq_decide.mpr (iso_preserves_sameScc hf u v)

private theorem iso_preserves_initReachIn_fwd {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) {k : Nat} {u : Fin n} (hr : InitReachIn G k u) :
    InitReachIn H k (f u) := by
  induction hr with
  | @base a hInit =>
    have hInitH : H.init (f a) = true := by rw [hf.init_eq a]; exact hInit
    exact .base hInitH
  | @step _ a b _ hEdge ih =>
    have hEdgeH : H.edge (f a) (f b) = true := by rw [hf.edge_iff a b]; exact hEdge
    exact .step ih hEdgeH

theorem iso_preserves_initReachIn {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) (k : Nat) (u : Fin n) :
    InitReachIn H k (f u) ↔ InitReachIn G k u := by
  constructor
  · intro hr
    have hrBack := iso_preserves_initReachIn_fwd hf.symm hr
    rwa [finInv_left hf.inj hf.surj u] at hrBack
  · exact iso_preserves_initReachIn_fwd hf

/-- Every graph isomorphism preserves the complete initial structural signature. -/
theorem iso_preserves_initialSig {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    (hf : IsGraphIso G H f) (u : Fin n) :
    initialSignature H (f u) = initialSignature G u := by
  unfold initialSignature
  rw [hf.label_eq, hf.init_eq, iso_preserves_selfLoop hf, iso_preserves_outDegree hf,
      iso_preserves_inDegree hf, iso_preserves_sccSize hf]

/-- Colorings `colG` and `colH` are respected by `f`. -/
def ColorRespects {n : Nat} {Color : Type}
    (colG colH : Fin n → Color) (f : Fin n → Fin n) : Prop :=
  ∀ u, colH (f u) = colG u

/-- Number of outgoing neighbors of `u` currently in active cell `c`. -/
def outDegIntoCell {n : Nat} (G : FinDigraph n) (col : Fin n → Nat) (c : Nat) (u : Fin n) : Nat :=
  countFin (fun w => G.edge u w && (col w == c))

/-- Number of incoming neighbors of `u` currently in active cell `c`. -/
def inDegFromCell {n : Nat} (G : FinDigraph n) (col : Fin n → Nat) (c : Nat) (u : Fin n) : Nat :=
  countFin (fun w => G.edge w u && (col w == c))

/-- One directed active-cell refinement step with respect to active cell `c` and a canonical
color encoder `enc : Nat → Nat → Nat → Nat` applied identically to both graphs. -/
def activeCellSplitStep {n : Nat} (G : FinDigraph n) (col : Fin n → Nat)
    (enc : Nat → Nat → Nat → Nat) (c : Nat) (u : Fin n) : Nat :=
  enc (col u) (outDegIntoCell G col c u) (inDegFromCell G col c u)

/-- Iterated directed active-cell refinement along an arbitrary worklist schedule `schedule`. -/
def activeCellRefineSeq {n : Nat} (G : FinDigraph n) (col : Fin n → Nat)
    (enc : Nat → Nat → Nat → Nat) : List Nat → (Fin n → Nat)
  | [] => col
  | c :: cs => activeCellRefineSeq G (activeCellSplitStep G col enc c) enc cs

theorem iso_preserves_outDegIntoCell {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    {colG colH : Fin n → Nat} (hf : IsGraphIso G H f) (hCol : ColorRespects colG colH f)
    (c : Nat) (u : Fin n) :
    outDegIntoCell H colH c (f u) = outDegIntoCell G colG c u := by
  unfold outDegIntoCell
  refine (countFin_eq_of_bijection hf.inj hf.surj (fun w => ?_)).symm
  rw [hf.edge_iff u w, hCol w]

theorem iso_preserves_inDegFromCell {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    {colG colH : Fin n → Nat} (hf : IsGraphIso G H f) (hCol : ColorRespects colG colH f)
    (c : Nat) (u : Fin n) :
    inDegFromCell H colH c (f u) = inDegFromCell G colG c u := by
  unfold inDegFromCell
  refine (countFin_eq_of_bijection hf.inj hf.surj (fun w => ?_)).symm
  rw [hf.edge_iff w u, hCol w]

theorem iso_preserves_activeCellSplit {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    {colG colH : Fin n → Nat} (hf : IsGraphIso G H f) (hCol : ColorRespects colG colH f)
    (enc : Nat → Nat → Nat → Nat) (c : Nat) :
    ColorRespects (activeCellSplitStep G colG enc c) (activeCellSplitStep H colH enc c) f := by
  intro u
  unfold activeCellSplitStep
  rw [hCol u, iso_preserves_outDegIntoCell hf hCol c u, iso_preserves_inDegFromCell hf hCol c u]

/-- **Inductive Active-Cell Directed Refinement Invariance:**
Any isomorphism `f : G ≅ H` respecting the initial coloring continues to respect the coloring
after any finite sequence of active-cell directed splits (including Hopcroft worklists). -/
theorem iso_preserves_activeCellRefineSeq {n : Nat} {G H : FinDigraph n} {f : Fin n → Fin n}
    {colG colH : Fin n → Nat} (hf : IsGraphIso G H f) (hCol : ColorRespects colG colH f)
    (enc : Nat → Nat → Nat → Nat) (schedule : List Nat) :
    ColorRespects (activeCellRefineSeq G colG enc schedule)
      (activeCellRefineSeq H colH enc schedule) f := by
  induction schedule generalizing colG colH with
  | nil => exact hCol
  | cons c cs ih =>
    exact ih (iso_preserves_activeCellSplit hf hCol enc c)

/-- Cardinality of color class `c`. -/
def colorCellSize {n : Nat} (col : Fin n → Nat) (c : Nat) : Nat :=
  countFin (fun u => col u == c)

/-- **Color Histogram Mismatch Refutation:**
Whenever every graph isomorphism must respect `(colG, colH)`, a mismatch in any color cell's
cardinality proves `G` and `H` are non-isomorphic. -/
theorem color_histogram_mismatch_not_iso {n : Nat} {G H : FinDigraph n}
    {colG colH : Fin n → Nat}
    (hInv : ∀ f, IsGraphIso G H f → ColorRespects colG colH f)
    {c : Nat} (hMismatch : colorCellSize colG c ≠ colorCellSize colH c) :
    ¬ ∃ f, IsGraphIso G H f := by
  rintro ⟨f, hf⟩
  have hCol := hInv f hf
  have hEq : colorCellSize colG c = colorCellSize colH c := by
    unfold colorCellSize
    exact countFin_eq_of_bijection hf.inj hf.surj (fun u => by rw [hCol u])
  exact hMismatch hEq

/-- **End-to-End Refinement Refutation:**
Starting from any canonical encoding `initEnc` of `initialSignature`, any cell-size mismatch
after any active-cell refinement schedule proves `¬ ∃ f, IsGraphIso G H f`. -/
theorem refinement_histogram_mismatch_not_iso {n : Nat} {G H : FinDigraph n}
    (initEnc : InitialSignature → Nat) (stepEnc : Nat → Nat → Nat → Nat)
    (schedule : List Nat) {c : Nat}
    (hMismatch :
      colorCellSize (activeCellRefineSeq G (fun u => initEnc (initialSignature G u)) stepEnc schedule) c ≠
      colorCellSize (activeCellRefineSeq H (fun u => initEnc (initialSignature H u)) stepEnc schedule) c) :
    ¬ ∃ f, IsGraphIso G H f := by
  apply color_histogram_mismatch_not_iso _ hMismatch
  intro f hf
  apply iso_preserves_activeCellRefineSeq hf _ stepEnc schedule
  intro u
  dsimp only
  rw [iso_preserves_initialSig hf u]

/-! ### 4. Interchangeable Twins Automorphism & Twin-Class Reindexing -/

/-- Two vertices `u, v` are false (non-adjacent) twins in `G`. -/
def AreFalseTwins {n : Nat} (G : FinDigraph n) (u v : Fin n) : Prop :=
  G.label u = G.label v ∧
  G.init u = G.init v ∧
  G.edge u u = G.edge v v ∧
  (u ≠ v → G.edge u v = false ∧ G.edge v u = false) ∧
  (∀ w, w ≠ u → w ≠ v → G.edge u w = G.edge v w) ∧
  (∀ w, w ≠ u → w ≠ v → G.edge w u = G.edge w v)

/-- Two vertices `u, v` are true (mutually adjacent) twins in `G`. -/
def AreTrueTwins {n : Nat} (G : FinDigraph n) (u v : Fin n) : Prop :=
  G.label u = G.label v ∧
  G.init u = G.init v ∧
  G.edge u u = G.edge v v ∧
  (u ≠ v → G.edge u v = true ∧ G.edge v u = true) ∧
  (∀ w, w ≠ u → w ≠ v → G.edge u w = G.edge v w) ∧
  (∀ w, w ≠ u → w ≠ v → G.edge w u = G.edge w v)

/-- Interchangeable twins (either false twins or true twins). -/
def AreTwins {n : Nat} (G : FinDigraph n) (u v : Fin n) : Prop :=
  AreFalseTwins G u v ∨ AreTrueTwins G u v

/-- Transposition swapping `u ↔ v` and fixing all other vertices. -/
def swapFin {n : Nat} (u v x : Fin n) : Fin n :=
  if x = u then v else if x = v then u else x

private theorem swapFin_involutive {n : Nat} (u v x : Fin n) :
    swapFin u v (swapFin u v x) = x := by
  unfold swapFin
  by_cases hxu : x = u
  · subst hxu; simp
  · by_cases hxv : x = v
    · subst hxv; simp [hxu]
    · simp [hxu, hxv]

/-- **Interchangeable Twin Automorphism Theorem:**
Swapping any pair of false or true twins in `G` is a graph automorphism `swapFin u v ∈ Aut(G)`. -/
theorem twin_swap_is_automorphism {n : Nat} {G : FinDigraph n} {u v : Fin n}
    (hTwin : AreTwins G u v) : IsGraphAut G (swapFin u v) := by
  have hLabel : G.label u = G.label v := by rcases hTwin with h | h <;> exact h.1
  have hInit : G.init u = G.init v := by rcases hTwin with h | h <;> exact h.2.1
  have hLoop : G.edge u u = G.edge v v := by rcases hTwin with h | h <;> exact h.2.2.1
  have hCross : G.edge u v = G.edge v u := by
    by_cases huv : u = v
    · subst huv; rfl
    · rcases hTwin with h | h
      · rcases h.2.2.2.1 huv with ⟨h1, h2⟩; rw [h1, h2]
      · rcases h.2.2.2.1 huv with ⟨h1, h2⟩; rw [h1, h2]
  have hOut : ∀ w, w ≠ u → w ≠ v → G.edge u w = G.edge v w := by
    rcases hTwin with h | h <;> exact h.2.2.2.2.1
  have hIn : ∀ w, w ≠ u → w ≠ v → G.edge w u = G.edge w v := by
    rcases hTwin with h | h <;> exact h.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y hEq
    have hInv := congrArg (swapFin u v) hEq
    rwa [swapFin_involutive, swapFin_involutive] at hInv
  · intro w
    exact ⟨swapFin u v w, swapFin_involutive u v w⟩
  · intro x
    unfold swapFin
    split
    · next hxu => subst hxu; exact hLabel.symm
    · split
      · next hxv => subst hxv; exact hLabel
      · rfl
  · intro x
    unfold swapFin
    split
    · next hxu => subst hxu; exact hInit.symm
    · split
      · next hxv => subst hxv; exact hInit
      · rfl
  · intro x y
    by_cases hxu : x = u
    · rw [hxu]
      by_cases hyu : y = u
      · rw [hyu]; simp only [swapFin, ↓reduceIte]; exact hLoop.symm
      · by_cases hyv : y = v
        · rw [hyv]; simp only [swapFin, ↓reduceIte, hyv ▸ hyu]; exact hCross.symm
        · simp only [swapFin, ↓reduceIte, hyu, hyv]; exact (hOut y hyu hyv).symm
    · by_cases hxv : x = v
      · rw [hxv]
        have hvu : v ≠ u := hxv ▸ hxu
        by_cases hyu : y = u
        · rw [hyu]; simp only [swapFin, ↓reduceIte, hvu]; exact hCross
        · by_cases hyv : y = v
          · rw [hyv]; simp only [swapFin, ↓reduceIte, hvu]; exact hLoop
          · simp only [swapFin, ↓reduceIte, hvu, hyu, hyv]; exact hOut y hyu hyv
      · by_cases hyu : y = u
        · rw [hyu]; simp only [swapFin, ↓reduceIte, hxu, hxv]; exact (hIn x hxu hxv).symm
        · by_cases hyv : y = v
          · rw [hyv]
            have hvu : v ≠ u := hyv ▸ hyu
            simp only [swapFin, ↓reduceIte, hxu, hxv, hvu]
            exact hIn x hxu hxv
          · simp only [swapFin, ↓reduceIte, hxu, hxv, hyu, hyv]

/-- A valid twin-class partition of `G`: vertices in the same class are interchangeable twins
of uniform kind (false twins or true twins). -/
structure ValidTwinPartition {n k : Nat} (G : FinDigraph n) (cls : Fin n → Fin k) : Prop where
  same_class_twins : ∀ u v, cls u = cls v → AreTwins G u v
  uniform_kind : ∀ u v, cls u = cls v →
    (∀ x y, cls x = cls u → cls y = cls u → x ≠ y → G.edge x y = G.edge u v)

/-- **Twin-Class Arbitrary Bijection Lifting Theorem:**
If `clsG` and `clsH` are valid twin partitions of `G` and `H`, and some isomorphism `f : G ≅ H`
respects classes via a quotient map `q` (`clsH (f u) = q (clsG u)`), then ANY bijection
`g : Fin n → Fin n` sending each `clsG`-class onto the corresponding `q`-mapped `clsH`-class
is ALSO an exact graph isomorphism `IsGraphIso G H g`. -/
theorem twin_class_reindexing_preserves_iso {n k : Nat} {G H : FinDigraph n}
    {clsG : Fin n → Fin k} {clsH : Fin n → Fin k} {q : Fin k → Fin k}
    (hPartH : ValidTwinPartition H clsH)
    {f g : Fin n → Fin n} (hf : IsGraphIso G H f)
    (hfClass : ∀ u, clsH (f u) = q (clsG u))
    (hgInj : ∀ u v, g u = g v → u = v)
    (hgSurj : ∀ w, ∃ u, g u = w)
    (hgClass : ∀ u, clsH (g u) = q (clsG u)) :
    IsGraphIso G H g := by
  have hSameClass : ∀ u, clsH (g u) = clsH (f u) := fun u => by
    rw [hgClass u, hfClass u]
  have hTwinsAt : ∀ u, AreTwins H (g u) (f u) := fun u =>
    hPartH.same_class_twins (g u) (f u) (hSameClass u)
  refine ⟨hgInj, hgSurj, ?_, ?_, ?_⟩
  · intro u
    have hL : H.label (g u) = H.label (f u) := by
      rcases hTwinsAt u with h | h <;> exact h.1
    rw [hL, hf.label_eq u]
  · intro u
    have hI : H.init (g u) = H.init (f u) := by
      rcases hTwinsAt u with h | h <;> exact h.2.1
    rw [hI, hf.init_eq u]
  · intro u v
    by_cases huv : u = v
    · subst huv
      have hLoop : H.edge (g u) (g u) = H.edge (f u) (f u) := by
        rcases hTwinsAt u with h | h <;> exact h.2.2.1
      rw [hLoop, hf.edge_iff u u]
    · have hguv : g u ≠ g v := fun h => huv (hgInj u v h)
      have hfuv : f u ≠ f v := fun h => huv (hf.inj u v h)
      by_cases hClsEq : clsH (f u) = clsH (f v)
      · -- Same twin class in `H`: both `(g u, g v)` and `(f u, f v)` are distinct pairs in the
        -- same uniform twin class!
        have hEq : H.edge (g u) (g v) = H.edge (f u) (f v) := by
          have hUni := hPartH.uniform_kind (f u) (f v) hClsEq (g u) (g v)
            (hSameClass u) ((hSameClass v).trans hClsEq.symm) hguv
          exact hUni
        rw [hEq, hf.edge_iff u v]
      · -- Distinct twin classes in `H`: neither `g u` nor `f u` can equal `g v` or `f v`!
        have hNe1 : g v ≠ g u := hguv.symm
        have hNe2 : g v ≠ f u := fun h => hClsEq (by rw [← h, hSameClass v])
        have hNe3 : f u ≠ g v := hNe2.symm
        have hNe4 : f u ≠ f v := hfuv
        have hStep1 : H.edge (g u) (g v) = H.edge (f u) (g v) := by
          rcases hTwinsAt u with h | h
          · exact h.2.2.2.2.1 (g v) hNe1 hNe2
          · exact h.2.2.2.2.1 (g v) hNe1 hNe2
        have hStep2 : H.edge (f u) (g v) = H.edge (f u) (f v) := by
          rcases hTwinsAt v with h | h
          · exact h.2.2.2.2.2 (f u) hNe3 hNe4
          · exact h.2.2.2.2.2 (f u) hNe3 hNe4
        rw [hStep1, hStep2, hf.edge_iff u v]

/-! ### 5. Verified Automorphism Orbit Pruning Soundness & Non-Vacuity Counterexamples -/

/-- Partial assignment `π` of pairs `(u, w)` extended by bijection `f`. -/
def ExtendsPartial {n : Nat} (π : List (Fin n × Fin n)) (f : Fin n → Fin n) : Prop :=
  ∀ p ∈ π, f p.1 = p.2

/-- Permutation `τ` fixes every target vertex in `π`'s range pointwise. -/
def FixesRange {n : Nat} (π : List (Fin n × Fin n)) (τ : Fin n → Fin n) : Prop :=
  ∀ p ∈ π, τ p.2 = p.2

/-- **Verified Orbit Pruning Soundness & Completeness:**
If `τ` is verified by `verifyBijection H H τ = true` (so `τ ∈ Aut(H)`), fixes the current
partial-assignment range `π` pointwise, and satisfies `τ w₁ = w₂`, then extending `π` with
`u ↦ w₁` has a completion to an isomorphism `G ≅ H` **if and only if** extending `π` with
`u ↦ w₂` does. -/
theorem verified_orbit_pruning_iff {n : Nat} {G H : FinDigraph n}
    {π : List (Fin n × Fin n)} {u w₁ w₂ : Fin n} {τ : Fin n → Fin n}
    (hVer : verifyBijection H H τ = true)
    (hFix : FixesRange π τ)
    (hMap : τ w₁ = w₂) :
    (∃ f, IsGraphIso G H f ∧ ExtendsPartial ((u, w₁) :: π) f) ↔
    (∃ f, IsGraphIso G H f ∧ ExtendsPartial ((u, w₂) :: π) f) := by
  have hAut : IsGraphAut H τ := verifyBijection_sound hVer
  constructor
  · rintro ⟨f, hf, hExt⟩
    refine ⟨τ ∘ f, hf.comp hAut, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpTail
    · simp only [Function.comp]
      have hfu : f u = w₁ := hExt (u, w₁) (List.mem_cons_self ..)
      rw [hfu, hMap]
    · simp only [Function.comp]
      have hfp : f p.1 = p.2 := hExt p (List.mem_cons_of_mem (u, w₁) hpTail)
      rw [hfp, hFix p hpTail]
  · rintro ⟨f, hf, hExt⟩
    refine ⟨finInv τ ∘ f, hf.comp hAut.symm, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpTail
    · simp only [Function.comp]
      have hfu : f u = w₂ := hExt (u, w₂) (List.mem_cons_self ..)
      rw [hfu, ← hMap, finInv_left hAut.inj hAut.surj w₁]
    · simp only [Function.comp]
      have hfp : f p.1 = p.2 := hExt p (List.mem_cons_of_mem (u, w₂) hpTail)
      calc
        finInv τ (f p.1) = finInv τ p.2 := by rw [hfp]
        _ = finInv τ (τ p.2) := by rw [hFix p hpTail]
        _ = p.2 := finInv_left hAut.inj hAut.surj p.2

/-- **Verified Orbit Pruning Elimination Rule:**
Once `π ∪ {u ↦ w₁}` is exhaustively shown to admit no isomorphism extension, pruning `w₂`
is 100% sound and complete whenever a verified prefix-fixing automorphism maps `w₁ ↦ w₂`. -/
theorem verified_orbit_pruning_sound {n : Nat} {G H : FinDigraph n}
    {π : List (Fin n × Fin n)} {u w₁ w₂ : Fin n} {τ : Fin n → Fin n}
    (hVer : verifyBijection H H τ = true)
    (hFix : FixesRange π τ)
    (hMap : τ w₁ = w₂)
    (hFail : ¬ ∃ f, IsGraphIso G H f ∧ ExtendsPartial ((u, w₁) :: π) f) :
    ¬ ∃ f, IsGraphIso G H f ∧ ExtendsPartial ((u, w₂) :: π) f :=
  fun h2 => hFail ((verified_orbit_pruning_iff hVer hFix hMap).mpr h2)

/-- Concrete 4-vertex graph with two disjoint directed edges `0 → 1` and `2 → 3`. -/
private def twoEdgesGraph : FinDigraph 4 where
  label := fun _ => 0
  init := fun _ => false
  edge := fun a b => (a == 0 && b == 1) || (a == 2 && b == 3)

/-- Automorphism swapping the two edges `(0 ↔ 2, 1 ↔ 3)`. -/
private def swapTwoEdges : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨3, _⟩ => ⟨1, by omega⟩

/-- **Non-Vacuity Counterexample 1 (Prefix-Fixing Is Necessary):**
On `twoEdgesGraph` (`0 → 1`, `2 → 3`), `swapTwoEdges` is a verified automorphism mapping
`3 ↦ 1`, yet it does NOT fix the prefix `π = [(0, 0)]` pointwise. Under `π = [(0, 0)]`,
branching `1 ↦ 3` fails, while `1 ↦ 1` succeeds via `id` — proving pruning without checking
`FixesRange π τ` is unsound. -/
theorem non_fixing_automorphism_pruning_unsound_counterexample :
    verifyBijection twoEdgesGraph twoEdgesGraph swapTwoEdges = true ∧
    ¬ FixesRange [((0 : Fin 4), (0 : Fin 4))] swapTwoEdges ∧
    swapTwoEdges (3 : Fin 4) = (1 : Fin 4) ∧
    (¬ ∃ f, IsGraphIso twoEdgesGraph twoEdgesGraph f ∧
      ExtendsPartial [((1 : Fin 4), (3 : Fin 4)), ((0 : Fin 4), (0 : Fin 4))] f) ∧
    (∃ f, IsGraphIso twoEdgesGraph twoEdgesGraph f ∧
      ExtendsPartial [((1 : Fin 4), (1 : Fin 4)), ((0 : Fin 4), (0 : Fin 4))] f) := by
  refine ⟨by decide, ?_, rfl, ?_, ?_⟩
  · intro hFix
    have h0 := hFix ((0 : Fin 4), (0 : Fin 4)) (List.mem_cons_self ..)
    exact absurd h0 (by decide)
  · rintro ⟨f, hf, hExt⟩
    have hf0 : f (0 : Fin 4) = (0 : Fin 4) :=
      hExt ((0 : Fin 4), (0 : Fin 4)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hf1 : f (1 : Fin 4) = (3 : Fin 4) :=
      hExt ((1 : Fin 4), (3 : Fin 4)) (List.mem_cons_self ..)
    have hEdge := hf.edge_iff (0 : Fin 4) (1 : Fin 4)
    rw [hf0, hf1] at hEdge
    have hNe : twoEdgesGraph.edge (0 : Fin 4) (3 : Fin 4) ≠
        twoEdgesGraph.edge (0 : Fin 4) (1 : Fin 4) := by decide
    exact hNe hEdge
  · refine ⟨id, IsGraphIso.refl twoEdgesGraph, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · rfl
      · cases hp''

/-- Concrete 3-vertex graph with a single directed edge `0 → 1` (vertex `2` isolated). -/
private def oneEdgeGraph : FinDigraph 3 where
  label := fun _ => 0
  init := fun _ => false
  edge := fun a b => a == 0 && b == 1

/-- Non-automorphism bijection on `Fin 3` fixing `0` and swapping `1 ↔ 2`. -/
private def badSwap12 : Fin 3 → Fin 3 :=
  swapFin (1 : Fin 3) (2 : Fin 3)

/-- **Non-Vacuity Counterexample 2 (Automorphism Verification Is Necessary):**
On `oneEdgeGraph` (`0 → 1`, `2` isolated), `badSwap12` fixes `π = [(0, 0)]` pointwise and maps
`2 ↦ 1`, yet fails `verifyBijection`. Branching `1 ↦ 2` fails while `1 ↦ 1` succeeds via `id` —
proving pruning with an unverified permutation is unsound. -/
theorem unverified_perm_pruning_unsound_counterexample :
    verifyBijection oneEdgeGraph oneEdgeGraph badSwap12 = false ∧
    FixesRange [((0 : Fin 3), (0 : Fin 3))] badSwap12 ∧
    badSwap12 (2 : Fin 3) = (1 : Fin 3) ∧
    (¬ ∃ f, IsGraphIso oneEdgeGraph oneEdgeGraph f ∧
      ExtendsPartial [((1 : Fin 3), (2 : Fin 3)), ((0 : Fin 3), (0 : Fin 3))] f) ∧
    (∃ f, IsGraphIso oneEdgeGraph oneEdgeGraph f ∧
      ExtendsPartial [((1 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (0 : Fin 3))] f) := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · decide
    · cases hp'
  · rintro ⟨f, hf, hExt⟩
    have hf0 : f (0 : Fin 3) = (0 : Fin 3) :=
      hExt ((0 : Fin 3), (0 : Fin 3)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hf1 : f (1 : Fin 3) = (2 : Fin 3) :=
      hExt ((1 : Fin 3), (2 : Fin 3)) (List.mem_cons_self ..)
    have hEdge := hf.edge_iff (0 : Fin 3) (1 : Fin 3)
    rw [hf0, hf1] at hEdge
    have hNe : oneEdgeGraph.edge (0 : Fin 3) (2 : Fin 3) ≠
        oneEdgeGraph.edge (0 : Fin 3) (1 : Fin 3) := by decide
    exact hNe hEdge
  · refine ⟨id, IsGraphIso.refl oneEdgeGraph, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · rfl
    · rcases List.mem_cons.mp hp' with rfl | hp''
      · rfl
      · cases hp''

end TypedTLA
