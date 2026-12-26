import TypedTLA.Temporal
import TypedTLA.Inductive
import TypedTLA.COI

/-!
# Typed TLA: Safety & Deadlock BFS Ample-Set Partial-Order Reduction (C0 / Disabled-Dependent C1 / C2 / C3-BFS)

Mechanizes the exact Partial-Order Reduction implemented in `crates/spock_engine/src/por.rs`
and `crates/spock_engine/src/search.rs`:

1. **`disjoint_rw_implies_indep`**: Static `(reads, writes)` field-mask disjointness over
   field-indexed states `F → V` implies Mazurkiewicz/Peled independence (`Indep`: enabledness
   preservation + commutation), including for nondeterministic actions.
2. **`disjoint_writes_obs_implies_invisible`**: Static disjointness of `writes a` from
   observable reads `obs` implies invisibility (`Invisible`).
3. **`disabled_dependent_implies_peled_C1`**: Soundness of `por.rs`'s disabled-dependent C1
   check (`EnableClosure` `B ⊆ Arms \ amp`): if every `b ∈ B` is disabled at `s`, then NO path
   outside `amp` starting at `s` can execute any action dependent on `amp` (Peled C1).
4. **`por_reach_subset_full`**: Every POR-explored state is genuinely reachable in the full
   transition system (no false positives).
5. **`por_safety_sound_and_complete`**: Soundness and completeness of finite-depth BFS
   Ample-Set POR (C0 + C1 + C2 + C3-BFS) for safety invariants, even with nondeterministic arms.
6. **`por_deadlock_sound_and_complete`**: Soundness and completeness of finite-depth BFS
   Ample-Set POR (C0 + C1 + C2 + C3-BFS) for non-terminal deadlocks.
7. **`por_without_c3_unsound_counterexample`**: Concrete sharpness counterexample proving
   why the C3-BFS cycle proviso is necessary: an invisible independent cycle `a: 0 ↔ 1`
   satisfies C0 + C1 + C2 everywhere yet ignores a reachable violation `b = true` without C3.
-/

namespace TypedTLA

/-- An action `a` is enabled at state `s` iff it has at least one successor from `s`. -/
def ArmEnabled {S : Type} (step : S → S → Prop) (s : S) : Prop :=
  ∃ s', step s s'

/-- Full transition relation of a multi-arm system: disjunction over all arms `a : A`. -/
def fullNext {S A : Type} (step : A → S → S → Prop) (s s' : S) : Prop :=
  ∃ a, step a s s'

/-- Finite labeled execution path `s --(w : List A)--> s'` in the full system. -/
inductive LabeledPath {S A : Type} (step : A → S → S → Prop) : S → List A → S → Prop where
  | nil (s : S) : LabeledPath step s [] s
  | cons {s u s' : S} {a : A} {w : List A} :
      step a s u → LabeledPath step u w s' → LabeledPath step s (a :: w) s'

theorem LabeledPath.append {S A : Type} {step : A → S → S → Prop} {s u s' : S}
    {w₁ w₂ : List A} (h1 : LabeledPath step s w₁ u) (h2 : LabeledPath step u w₂ s') :
    LabeledPath step s (w₁ ++ w₂) s' := by
  induction h1 with
  | nil _ => exact h2
  | cons hst _ ih => exact .cons hst (ih h2)

theorem reachable_iff_labeledPath {S A : Type} {Init : S → Prop} {step : A → S → S → Prop}
    {s : S} :
    Reachable Init (fullNext step) s ↔ ∃ s₀ w, Init s₀ ∧ LabeledPath step s₀ w s := by
  constructor
  · intro hr
    induction hr with
    | init hi => exact ⟨_, [], hi, .nil _⟩
    | step _ hst ih =>
      rcases ih with ⟨s₀, w, hi, hp⟩
      rcases hst with ⟨a, ha⟩ | rfl
      · exact ⟨s₀, w ++ [a], hi, hp.append (.cons ha (.nil _))⟩
      · exact ⟨s₀, w, hi, hp⟩
  · rintro ⟨s₀, w, hi, hp⟩
    have aux : ∀ {u v : S} {xs : List A},
        Reachable Init (fullNext step) u → LabeledPath step u xs v →
        Reachable Init (fullNext step) v := by
      intro u v xs hru hpx
      induction hpx with
      | nil _ => exact hru
      | cons ha _ ih => exact ih (.step hru (Or.inl ⟨_, ha⟩))
    exact aux (.init hi) hp

/-- Mazurkiewicz / Peled independence of two arms `a, b : A`:
executing either preserves enabledness of the other, and consecutive steps commute. -/
structure Indep {S A : Type} (step : A → S → S → Prop) (a b : A) : Prop where
  en_ab : ∀ s s₁, step a s s₁ → (ArmEnabled (step b) s ↔ ArmEnabled (step b) s₁)
  en_ba : ∀ s s₁, step b s s₁ → (ArmEnabled (step a) s ↔ ArmEnabled (step a) s₁)
  comm_ab : ∀ s s₁ s₂, step a s s₁ → step b s₁ s₂ → ∃ s₃, step b s s₃ ∧ step a s₃ s₂
  comm_ba : ∀ s s₁ s₂, step b s s₁ → step a s₁ s₂ → ∃ s₃, step a s s₃ ∧ step b s₃ s₂

theorem Indep.symm {S A : Type} {step : A → S → S → Prop} {a b : A}
    (h : Indep step a b) : Indep step b a :=
  ⟨h.en_ba, h.en_ab, h.comm_ba, h.comm_ab⟩

/-- Invisibility of arm `a` with respect to state predicate `P`. -/
def Invisible {S A : Type} (step : A → S → S → Prop) (P : S → Prop) (a : A) : Prop :=
  ∀ s s', step a s s' → (P s ↔ P s')

/-! ### Part 1: Static `(reads, writes)` Field-Mask Independence -/

/-- A field-indexed action system (`S = F → V`) where each arm `a` only reads fields in
`reads a` and only modifies fields in `writes a` (matching `por.rs`'s `u64` field masks). -/
structure FieldMaskSystem (F V A : Type) where
  reads : A → F → Prop
  writes : A → F → Prop
  step : A → (F → V) → (F → V) → Prop
  frame : ∀ a s s' f, step a s s' → ¬ writes a f → s' f = s f
  read_det : ∀ a s₁ s₁' s₂,
    step a s₁ s₁' →
    (∀ f, reads a f → s₂ f = s₁ f) →
    ∃ s₂', step a s₂ s₂' ∧
      (∀ f, writes a f → s₂' f = s₁' f) ∧
      (∀ f, ¬ writes a f → s₂' f = s₂ f)

/-- Static disjointness of `(reads, writes)` masks as checked by `por.rs`. -/
def DisjointRW {F V A : Type} (sys : FieldMaskSystem F V A) (a b : A) : Prop :=
  (∀ f, ¬ (sys.writes a f ∧ sys.reads b f)) ∧
  (∀ f, ¬ (sys.reads a f ∧ sys.writes b f)) ∧
  (∀ f, ¬ (sys.writes a f ∧ sys.writes b f))

/-- **Static `(reads, writes)` Disjointness Implies Independence (`disjoint_rw_implies_indep`):**
If arms `a` and `b` have disjoint write/read, read/write, and write/write field masks,
then `a` and `b` are independent (even when nondeterministic). -/
theorem disjoint_rw_implies_indep {F V A : Type} (sys : FieldMaskSystem F V A) {a b : A}
    (hd : DisjointRW sys a b) : Indep sys.step a b := by
  rcases hd with ⟨hWaRb, hRaWb, hWaWb⟩
  have en_dir : ∀ x y,
      (∀ f, ¬ (sys.writes x f ∧ sys.reads y f)) →
      ∀ s s₁, sys.step x s s₁ → (ArmEnabled (sys.step y) s ↔ ArmEnabled (sys.step y) s₁) := by
    intro x y hWxRy s s₁ hx
    constructor
    · rintro ⟨t, hy⟩
      have hagree : ∀ f, sys.reads y f → s₁ f = s f := fun f hr =>
        sys.frame x s s₁ f hx (fun hw => hWxRy f ⟨hw, hr⟩)
      rcases sys.read_det y s t s₁ hy hagree with ⟨t', hyt', _⟩
      exact ⟨t', hyt'⟩
    · rintro ⟨t, hy⟩
      have hagree : ∀ f, sys.reads y f → s f = s₁ f := fun f hr =>
        (sys.frame x s s₁ f hx (fun hw => hWxRy f ⟨hw, hr⟩)).symm
      rcases sys.read_det y s₁ t s hy hagree with ⟨t', hyt', _⟩
      exact ⟨t', hyt'⟩
  have comm_dir : ∀ x y,
      (∀ f, ¬ (sys.writes x f ∧ sys.reads y f)) →
      (∀ f, ¬ (sys.reads x f ∧ sys.writes y f)) →
      (∀ f, ¬ (sys.writes x f ∧ sys.writes y f)) →
      ∀ s s₁ s₂, sys.step x s s₁ → sys.step y s₁ s₂ →
        ∃ s₃, sys.step y s s₃ ∧ sys.step x s₃ s₂ := by
    intro x y hWxRy hRxWy hWxWy s s₁ s₂ hx hy
    have hagreeY : ∀ f, sys.reads y f → s f = s₁ f := fun f hr =>
      (sys.frame x s s₁ f hx (fun hw => hWxRy f ⟨hw, hr⟩)).symm
    rcases sys.read_det y s₁ s₂ s hy hagreeY with ⟨s₃, hys₃, hWy, hNWy⟩
    have hagreeX : ∀ f, sys.reads x f → s₃ f = s f := fun f hr =>
      hNWy f (fun hw => hRxWy f ⟨hr, hw⟩)
    rcases sys.read_det x s s₁ s₃ hx hagreeX with ⟨s₄, hxs₄, hWx, hNWx⟩
    have heq : s₄ = s₂ := by
      funext f
      by_cases hwx : sys.writes x f
      · have h1 := hWx f hwx
        have h2 := sys.frame y s₁ s₂ f hy (fun hwy => hWxWy f ⟨hwx, hwy⟩)
        rw [h1, h2]
      · have h1 := hNWx f hwx
        by_cases hwy : sys.writes y f
        · rw [h1, hWy f hwy]
        · rw [h1, hNWy f hwy]
          have h2 := sys.frame y s₁ s₂ f hy hwy
          have h3 := sys.frame x s s₁ f hx hwx
          rw [h2, h3]
    subst heq
    exact ⟨s₃, hys₃, hxs₄⟩
  refine ⟨en_dir a b hWaRb,
          en_dir b a (fun f ⟨h1, h2⟩ => hRaWb f ⟨h2, h1⟩),
          comm_dir a b hWaRb hRaWb hWaWb,
          comm_dir b a (fun f ⟨h1, h2⟩ => hRaWb f ⟨h2, h1⟩)
                       (fun f ⟨h1, h2⟩ => hWaRb f ⟨h2, h1⟩)
                       (fun f ⟨h1, h2⟩ => hWaWb f ⟨h2, h1⟩)⟩

/-- **Static Write/Obs Disjointness Implies Invisibility (`disjoint_writes_obs_implies_invisible`):** -/
theorem disjoint_writes_obs_implies_invisible {F V A : Type} (sys : FieldMaskSystem F V A)
    {obs : F → Prop} {P : (F → V) → Prop}
    (hObs : ∀ s₁ s₂, (∀ f, obs f → s₁ f = s₂ f) → (P s₁ ↔ P s₂))
    {a : A} (hDisj : ∀ f, ¬ (sys.writes a f ∧ obs f)) :
    Invisible sys.step P a := by
  intro s s' hst
  exact hObs s s' (fun f ho => (sys.frame a s s' f hst (fun hw => hDisj f ⟨hw, ho⟩)).symm)

/-! ### Part 2: Disabled-Dependent Peled C1 (`EnableClosure` in `por.rs`) -/

/-- Standard Peled C1 condition for ample set `amp` at state `s`:
along any finite path from `s` whose prefix avoids `amp`, the next enabled action (if not in
`amp`) is independent of every action in `amp`. -/
def PeledC1 {S A : Type} (step : A → S → S → Prop) (amp : A → Prop) (s : S) : Prop :=
  ∀ w s' b,
    LabeledPath step s w s' →
    (∀ a ∈ w, ¬ amp a) →
    ArmEnabled (step b) s' →
    ¬ amp b →
    ∀ a, amp a → Indep step a b

/-- Static closure `B` of arms outside `amp` as computed by `por.rs`:
1. Every arm outside `amp` dependent on any arm in `amp` belongs to `B`.
2. No arm outside `amp ∪ B` can enable any arm in `B` (guaranteed when `writes k ∩ reads B = ∅`). -/
structure EnableClosure {S A : Type} (step : A → S → S → Prop)
    (amp B : A → Prop) : Prop where
  dep_in_B : ∀ a j, amp a → ¬ amp j → ¬ Indep step a j → B j
  closed   : ∀ k j, ¬ amp k → ¬ B k → B j →
    ∀ s s', step k s s' → ArmEnabled (step j) s' → ArmEnabled (step j) s

/-- **Soundness of Disabled-Dependent C1 (`disabled_dependent_implies_peled_C1`):**
If `B` is an `EnableClosure` for `amp` and every arm in `B` is disabled at `s`, then
Peled's C1 holds at `s` for every finite path avoiding `amp`. -/
theorem disabled_dependent_implies_peled_C1 {S A : Type} {step : A → S → S → Prop}
    {amp B : A → Prop} (hCl : EnableClosure step amp B) {s : S}
    (hDis : ∀ j, B j → ¬ ArmEnabled (step j) s) :
    PeledC1 step amp s := by
  have hStayDis : ∀ {u s'} {w : List A},
      LabeledPath step u w s' →
      (∀ j, B j → ¬ ArmEnabled (step j) u) →
      (∀ a ∈ w, ¬ amp a) →
      ∀ j, B j → ¬ ArmEnabled (step j) s' := by
    intro u s' w hp
    induction hp with
    | nil _ =>
      intro hDisU _ j hBj
      exact hDisU j hBj
    | @cons u v z k rest hst _ ih =>
      intro hDisU hNoAmp j hBj
      have hkNotAmp : ¬ amp k := hNoAmp k (List.Mem.head rest)
      have hkNotB : ¬ B k := fun hBk => hDisU k hBk ⟨v, hst⟩
      have hDisV : ∀ j', B j' → ¬ ArmEnabled (step j') v := fun j' hBj' hEnV =>
        hDisU j' hBj' (hCl.closed k j' hkNotAmp hkNotB hBj' u v hst hEnV)
      have hNoAmpRest : ∀ a ∈ rest, ¬ amp a := fun a ha =>
        hNoAmp a (List.Mem.tail k ha)
      exact ih hDisV hNoAmpRest j hBj
  intro w s' b hp hNoAmp hEnB hbNotAmp a hAmpA
  have hbNotB : ¬ B b := fun hBb => hStayDis hp hDis hNoAmp b hBb hEnB
  exact Classical.byContradiction fun hNotIndep =>
    hbNotB (hCl.dep_in_B a b hAmpA hbNotAmp hNotIndep)

/-! ### Part 3: Path Commutation Lemmas (Arbitrarily Nondeterministic Arms) -/

/-- If `a` is independent of every step in `w`, and `s --w--> s₁ --a--> s₂`,
then `a` can be commuted to the front: `∃ u, step a s u ∧ LabeledPath step u w s₂`. -/
theorem commute_action_left {S A : Type} {step : A → S → S → Prop} {a : A}
    {s s₁ s₂ : S} {w : List A}
    (hp : LabeledPath step s w s₁)
    (hInd : ∀ b ∈ w, Indep step a b)
    (ha : step a s₁ s₂) :
    ∃ u, step a s u ∧ LabeledPath step u w s₂ := by
  induction hp with
  | nil _ => exact ⟨s₂, ha, .nil s₂⟩
  | @cons s v s₁ b rest hsb hrest ih =>
    have hIndB : Indep step a b := hInd b (List.Mem.head rest)
    have hIndRest : ∀ x ∈ rest, Indep step a x := fun x hx => hInd x (List.Mem.tail b hx)
    rcases ih hIndRest ha with ⟨v', hav', hrest'⟩
    rcases hIndB.comm_ba s v v' hsb hav' with ⟨u, hau, hbv'⟩
    exact ⟨u, hau, .cons hbv' hrest'⟩

/-- If `a` is enabled at `s` and independent of every step in `w` (`s --w--> s'`),
then `a` remains enabled at `s'`. -/
theorem enabled_preserved_along_indep_path {S A : Type} {step : A → S → S → Prop} {a : A}
    {s s' : S} {w : List A}
    (hp : LabeledPath step s w s')
    (hInd : ∀ b ∈ w, Indep step a b)
    (hEn : ArmEnabled (step a) s) :
    ArmEnabled (step a) s' := by
  induction hp with
  | nil _ => exact hEn
  | @cons s v s' b rest hsb _ ih =>
    have hIndB : Indep step a b := hInd b (List.Mem.head rest)
    have hIndRest : ∀ x ∈ rest, Indep step a x := fun x hx => hInd x (List.Mem.tail b hx)
    exact ih hIndRest ((hIndB.en_ba s v hsb).mp hEn)

/-- **Nondeterministic Right-Commutation (`commute_existential_right`):**
If `a` is enabled at `s` and independent of every step in `w` (`s --w--> s'`), then
there exist a successor `u` of `a` from `s` and a state `s''` with `step a s' s''`
reachable from `u` by the same action word `w` (same length!). -/
theorem commute_existential_right {S A : Type} {step : A → S → S → Prop} {a : A}
    {s s' : S} {w : List A}
    (hp : LabeledPath step s w s')
    (hInd : ∀ b ∈ w, Indep step a b)
    (hEn : ArmEnabled (step a) s) :
    ∃ u s'', step a s u ∧ LabeledPath step u w s'' ∧ step a s' s'' := by
  rcases enabled_preserved_along_indep_path hp hInd hEn with ⟨s'', has''⟩
  rcases commute_action_left hp hInd has'' with ⟨u, hau, hpw⟩
  exact ⟨u, s'', hau, hpw, has''⟩

/-- Every step in a path avoiding `amp` is independent of every `a ∈ amp` under `PeledC1`. -/
theorem peledC1_path_indep {S A : Type} {step : A → S → S → Prop} {amp : A → Prop}
    {s s' : S} {w : List A}
    (hC1 : PeledC1 step amp s)
    (hp : LabeledPath step s w s')
    (hNoAmp : ∀ x ∈ w, ¬ amp x) :
    ∀ a, amp a → ∀ b ∈ w, Indep step a b := by
  -- Prove by prefix decomposition on `w`.
  have aux : ∀ {u z : S} {pref suf : List A},
      LabeledPath step s pref u →
      (∀ x ∈ pref, ¬ amp x) →
      LabeledPath step u suf z →
      (∀ x ∈ suf, ¬ amp x) →
      ∀ a, amp a → ∀ b ∈ suf, Indep step a b := by
    intro u z pref suf hpref hNoPref hsuf
    induction hsuf generalizing pref with
    | nil _ => intro _ _ _ _ hb; cases hb
    | @cons u v z k rest hst hrest ih =>
      intro hNoSuf a hAmpA b hb
      have hkNotAmp : ¬ amp k := hNoSuf k (List.Mem.head rest)
      cases hb with
      | head _ =>
        exact hC1 pref u k hpref hNoPref ⟨v, hst⟩ hkNotAmp a hAmpA
      | tail _ hbRest =>
        have hpref' : LabeledPath step s (pref ++ [k]) v :=
          hpref.append (.cons hst (.nil v))
        have hNoPref' : ∀ x ∈ pref ++ [k], ¬ amp x := by
          intro x hx
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact hNoPref x hx1
          · cases hx2 with
            | head _ => exact hkNotAmp
            | tail _ hnil => cases hnil
        have hNoRest : ∀ x ∈ rest, ¬ amp x := fun x hx => hNoSuf x (List.Mem.tail k hx)
        exact ih hpref' hNoPref' hNoRest a hAmpA b hbRest
  exact aux (.nil s) (fun _ h => by cases h) hp hNoAmp

/-- Splits any path `w` from `s` into either:
- (1) `w` avoids `amp` completely, or
- (2) `w = pref ++ a :: suf` where `pref` avoids `amp` and `amp a`. -/
theorem split_first_in_amp {S A : Type} {step : A → S → S → Prop} {amp : A → Prop}
    {s s' : S} {w : List A} (hp : LabeledPath step s w s') :
    (∀ x ∈ w, ¬ amp x) ∨
    (∃ pref a suf u v,
      w = pref ++ a :: suf ∧
      (∀ x ∈ pref, ¬ amp x) ∧
      amp a ∧
      LabeledPath step s pref u ∧
      step a u v ∧
      LabeledPath step v suf s') := by
  induction hp with
  | nil _ => exact Or.inl (fun _ h => by cases h)
  | @cons s u s' b rest hsb hrest ih =>
    by_cases hAmpB : amp b
    · exact Or.inr ⟨[], b, rest, s, u, rfl, (fun _ h => by cases h), hAmpB, .nil s, hsb, hrest⟩
    · rcases ih with hNone | ⟨pref, a, suf, v₁, v₂, hw, hNoPref, hAmpA, hpref, ha, hsuf⟩
      · left
        intro x hx
        cases hx with
        | head _ => exact hAmpB
        | tail _ hxt => exact hNone x hxt
      · right
        refine ⟨b :: pref, a, suf, v₁, v₂, by rw [hw]; rfl, ?_, hAmpA, .cons hsb hpref, ha, hsuf⟩
        intro x hx
        cases hx with
        | head _ => exact hAmpB
        | tail _ hxt => exact hNoPref x hxt

/-! ### Part 4: Finite-Depth BFS Ample-Set POR Graph -/

/-- A completed finite-depth BFS exploration with Ample-Set POR and C3-BFS proviso
(assumptions for the exploration in `crates/spock_engine/src/search.rs`):
- `PorReach s`: states discovered in `SeenSet` during POR-BFS.
- `lvl s ≤ maxLvl`: the BFS level at which `s` was first inserted into `SeenSet`.
- Every initial state is discovered. Each non-initial discovery has a real
  incoming transition from a discovered state at a strictly smaller level.
- At every `PorReach s`, either:
  - **Full expansion**: every enabled transition `step a s s'` enters `PorReach`, OR
  - **Ample expansion** (`amp : A → Prop`):
    - **C0**: at least one `a ∈ amp` is enabled at `s`,
    - **C1**: `PeledC1 step amp s`,
    - **C2**: every `a ∈ amp` is `Invisible` wrt `Inv`,
    - **C3-BFS**: every successor `s'` of every `a ∈ amp` enters `PorReach` at strictly
      greater BFS level (`lvl s < lvl s'`). -/
structure PorBfsGraph {S A : Type}
    (Init : S → Prop) (step : A → S → S → Prop) (Inv : S → Prop) where
  PorReach : S → Prop
  lvl : S → Nat
  maxLvl : Nat
  lvl_le : ∀ s, PorReach s → lvl s ≤ maxLvl
  init_in : ∀ s, Init s → PorReach s
  discovered : ∀ s, PorReach s →
    Init s ∨ ∃ p a, PorReach p ∧ lvl p < lvl s ∧ step a p s
  expand : ∀ s, PorReach s →
    (∀ a s', step a s s' → PorReach s') ∨
    (∃ amp : A → Prop,
      (∃ a, amp a ∧ ArmEnabled (step a) s) ∧
      PeledC1 step amp s ∧
      (∀ a, amp a → Invisible step Inv a) ∧
      (∀ a s', amp a → step a s s' → PorReach s' ∧ lvl s < lvl s'))

/-- **No False Positives (`por_reach_subset_full`):**
Every state explored by POR-BFS is genuinely reachable in the full transition system. -/
theorem por_reach_subset_full {S A : Type}
    {Init : S → Prop} {step : A → S → S → Prop} {Inv : S → Prop}
    (G : PorBfsGraph Init step Inv) :
    ∀ s, G.PorReach s → Reachable Init (fullNext step) s := by
  -- A cycle of spurious discoveries cannot justify itself: each parent is earlier.
  suffices ∀ n s, G.lvl s ≤ n → G.PorReach s → Reachable Init (fullNext step) s from
    fun s hs => this (G.lvl s) s (Nat.le_refl _) hs
  intro n
  induction n with
  | zero =>
    intro s hlevel hs
    rcases G.discovered s hs with hi | ⟨p, a, hp, hlt, hstep⟩
    · exact .init hi
    · omega
  | succ n ih =>
    intro s hlevel hs
    rcases G.discovered s hs with hi | ⟨p, a, hp, hlt, hstep⟩
    · exact .init hi
    · exact .step (ih p (by omega) hp) (Or.inl ⟨a, hstep⟩)

/-- Core lexicographic induction lemma for safety preservation under POR-BFS (C0+C1+C2+C3-BFS):
from any `PorReach` state `s` that can reach a violation in `n` full-system steps, some
violation is reachable inside `G.PorReach`. -/
private theorem por_safety_from {S A : Type}
    {Init : S → Prop} {step : A → S → S → Prop} {Inv : S → Prop}
    (G : PorBfsGraph Init step Inv) :
    ∀ n d s sBad w,
      w.length = n →
      G.PorReach s →
      G.maxLvl - G.lvl s ≤ d →
      LabeledPath step s w sBad →
      ¬ Inv sBad →
      ∃ q, G.PorReach q ∧ ¬ Inv q := by
  intro n
  induction n with
  | zero =>
    intro d s sBad w hlen hs _ hp hbad
    cases hp with
    | nil _ => exact ⟨s, hs, hbad⟩
    | cons _ _ => simp at hlen
  | succ n ihN =>
    intro d
    induction d with
    | zero =>
      intro s sBad w hlen hs hdl hp hbad
      -- At `G.lvl s = G.maxLvl`, no successor can have `lvl s < lvl s' ≤ maxLvl`, so C3-BFS
      -- forces full expansion (or Subcase 2a reduces `w.length` to `n`)!
      rcases G.expand s hs with hFull | ⟨amp, ⟨a₀, hAmp₀, hEn₀⟩, hC1, hC2, hC3⟩
      · cases hp with
        | nil _ => simp at hlen
        | @cons _ u _ b rest hsb hrest =>
          have hu : G.PorReach u := hFull b u hsb
          have hlen' : rest.length = n := by simpa using hlen
          exact ihN (G.maxLvl - G.lvl u) u sBad rest hlen' hu (Nat.le_refl _) hrest hbad
      · rcases split_first_in_amp (amp := amp) hp with
          hNone | ⟨pref, a, suf, v₁, v₂, hw, hNoPref, hAmpA, hpref, ha, hsuf⟩
        · -- Subcase 2b impossible at `maxLvl`: C0 gives `u` with `lvl s < lvl u ≤ maxLvl`!
          rcases hEn₀ with ⟨u, huStep⟩
          rcases hC3 a₀ u hAmp₀ huStep with ⟨huReach, huGt⟩
          have hle : G.lvl u ≤ G.maxLvl := G.lvl_le u huReach
          have hmax : G.maxLvl ≤ G.lvl s := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hdl)
          exact absurd (Nat.lt_of_lt_of_le huGt hle) (Nat.not_lt_of_ge hmax)
        · -- Subcase 2a: commute first `a ∈ amp` left to front; remaining path has length `n`!
          have hIndPref : ∀ b ∈ pref, Indep step a b :=
            peledC1_path_indep hC1 hpref hNoPref a hAmpA
          rcases commute_action_left hpref hIndPref ha with ⟨u, hau, hpref'⟩
          rcases hC3 a u hAmpA hau with ⟨huReach, _⟩
          have hp' : LabeledPath step u (pref ++ suf) sBad := hpref'.append hsuf
          have hlen' : (pref ++ suf).length = n := by
            have h1 : (pref ++ a :: suf).length = n + 1 := by rw [← hw]; exact hlen
            simp [List.length_append] at h1 ⊢
            omega
          exact ihN (G.maxLvl - G.lvl u) u sBad (pref ++ suf) hlen' huReach (Nat.le_refl _) hp' hbad
    | succ d ihD =>
      intro s sBad w hlen hs hdl hp hbad
      rcases G.expand s hs with hFull | ⟨amp, ⟨a₀, hAmp₀, hEn₀⟩, hC1, hC2, hC3⟩
      · cases hp with
        | nil _ => simp at hlen
        | @cons _ u _ b rest hsb hrest =>
          have hu : G.PorReach u := hFull b u hsb
          have hlen' : rest.length = n := by simpa using hlen
          exact ihN (G.maxLvl - G.lvl u) u sBad rest hlen' hu (Nat.le_refl _) hrest hbad
      · rcases split_first_in_amp (amp := amp) hp with
          hNone | ⟨pref, a, suf, v₁, v₂, hw, hNoPref, hAmpA, hpref, ha, hsuf⟩
        · -- Subcase 2b: NO action in `w` belongs to `amp`. Commute `a₀ ∈ amp` right across `w`,
          -- reaching `sBad'` violating `Inv` (by C2) from `u ∈ PorReach` with `lvl u > lvl s`!
          have hIndW : ∀ b ∈ w, Indep step a₀ b :=
            peledC1_path_indep hC1 hp hNone a₀ hAmp₀
          rcases commute_existential_right hp hIndW hEn₀ with ⟨u, sBad', hau, hpw, haBad⟩
          rcases hC3 a₀ u hAmp₀ hau with ⟨huReach, huGt⟩
          have hbad' : ¬ Inv sBad' := fun hi =>
            hbad ((hC2 a₀ hAmp₀ sBad sBad' haBad).mpr hi)
          have hleS : G.lvl s ≤ G.maxLvl := G.lvl_le s hs
          have hleU : G.lvl u ≤ G.maxLvl := G.lvl_le u huReach
          have hdl' : G.maxLvl - G.lvl u ≤ d := by omega
          exact ihD u sBad' w hlen huReach hdl' hpw hbad'
        · -- Subcase 2a: commute first `a ∈ amp` left to front; remaining path has length `n`!
          have hIndPref : ∀ b ∈ pref, Indep step a b :=
            peledC1_path_indep hC1 hpref hNoPref a hAmpA
          rcases commute_action_left hpref hIndPref ha with ⟨u, hau, hpref'⟩
          rcases hC3 a u hAmpA hau with ⟨huReach, _⟩
          have hp' : LabeledPath step u (pref ++ suf) sBad := hpref'.append hsuf
          have hlen' : (pref ++ suf).length = n := by
            have h1 : (pref ++ a :: suf).length = n + 1 := by rw [← hw]; exact hlen
            simp [List.length_append] at h1 ⊢
            omega
          exact ihN (G.maxLvl - G.lvl u) u sBad (pref ++ suf) hlen' huReach (Nat.le_refl _) hp' hbad

/-- **Soundness and Completeness of BFS Ample-Set POR for Safety (`por_safety_sound_and_complete`):**
A reachable invariant violation exists in the full multi-arm transition system iff a reachable
invariant violation exists in the POR-reduced BFS graph `G` (satisfying C0, C1, C2, C3-BFS). -/
theorem por_safety_sound_and_complete {S A : Type}
    {Init : S → Prop} {step : A → S → S → Prop} {Inv : S → Prop}
    (G : PorBfsGraph Init step Inv) :
    (∃ s, Reachable Init (fullNext step) s ∧ ¬ Inv s) ↔
    (∃ q, G.PorReach q ∧ ¬ Inv q) := by
  constructor
  · rintro ⟨sBad, hr, hbad⟩
    rcases reachable_iff_labeledPath.mp hr with ⟨s₀, w, hi, hp⟩
    have hs₀ : G.PorReach s₀ := G.init_in s₀ hi
    exact por_safety_from G w.length (G.maxLvl - G.lvl s₀) s₀ sBad w rfl hs₀ (Nat.le_refl _) hp hbad
  · rintro ⟨q, hq, hbad⟩
    exact ⟨q, por_reach_subset_full G q hq, hbad⟩

/-- Core induction lemma for deadlock preservation under POR-BFS:
Subcase 2b is vacuously impossible because a deadlock has zero enabled actions! -/
private theorem por_deadlock_from {S A : Type}
    {Init : S → Prop} {step : A → S → S → Prop} {Inv Term : S → Prop}
    (G : PorBfsGraph Init step Inv) :
    ∀ n s sDead w,
      w.length = n →
      G.PorReach s →
      LabeledPath step s w sDead →
      IsDeadlock ⟨Init, fullNext step⟩ Term sDead →
      ∃ q, G.PorReach q ∧ IsDeadlock ⟨Init, fullNext step⟩ Term q := by
  intro n
  induction n with
  | zero =>
    intro s sDead w hlen hs hp hdl
    cases hp with
    | nil _ => exact ⟨s, hs, hdl⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro s sDead w hlen hs hp hdl
    rcases G.expand s hs with hFull | ⟨amp, ⟨a₀, hAmp₀, hEn₀⟩, hC1, _, hC3⟩
    · cases hp with
      | nil _ => simp at hlen
      | @cons _ u _ b rest hsb hrest =>
        have hu : G.PorReach u := hFull b u hsb
        have hlen' : rest.length = n := by simpa using hlen
        exact ih u sDead rest hlen' hu hrest hdl
    · rcases split_first_in_amp (amp := amp) hp with
        hNone | ⟨pref, a, suf, v₁, v₂, hw, hNoPref, hAmpA, hpref, ha, hsuf⟩
      · -- Subcase 2b is IMPOSSIBLE: `a₀` was enabled at `s` and independent of all of `w`,
        -- so `a₀` would still be enabled at `sDead`, contradicting `IsDeadlock`!
        have hIndW : ∀ b ∈ w, Indep step a₀ b :=
          peledC1_path_indep hC1 hp hNone a₀ hAmp₀
        rcases enabled_preserved_along_indep_path hp hIndW hEn₀ with ⟨sNext, hStepNext⟩
        exact absurd ⟨a₀, hStepNext⟩ (hdl.1 sNext)
      · -- Subcase 2a: commute first `a ∈ amp` left to front; remaining path has length `n`!
        have hIndPref : ∀ b ∈ pref, Indep step a b :=
          peledC1_path_indep hC1 hpref hNoPref a hAmpA
        rcases commute_action_left hpref hIndPref ha with ⟨u, hau, hpref'⟩
        rcases hC3 a u hAmpA hau with ⟨huReach, _⟩
        have hp' : LabeledPath step u (pref ++ suf) sDead := hpref'.append hsuf
        have hlen' : (pref ++ suf).length = n := by
          have h1 : (pref ++ a :: suf).length = n + 1 := by rw [← hw]; exact hlen
          simp [List.length_append] at h1 ⊢
          omega
        exact ih u sDead (pref ++ suf) hlen' huReach hp' hdl

/-- **Soundness and Completeness of BFS Ample-Set POR for Deadlocks (`por_deadlock_sound_and_complete`):**
A reachable non-terminal deadlock exists in the full multi-arm transition system iff one
exists in the POR-reduced BFS graph `G`. -/
theorem por_deadlock_sound_and_complete {S A : Type}
    {Init : S → Prop} {step : A → S → S → Prop} {Inv Term : S → Prop}
    (G : PorBfsGraph Init step Inv) :
    (∃ s, Reachable Init (fullNext step) s ∧ IsDeadlock ⟨Init, fullNext step⟩ Term s) ↔
    (∃ q, G.PorReach q ∧ IsDeadlock ⟨Init, fullNext step⟩ Term q) := by
  constructor
  · rintro ⟨sDead, hr, hdl⟩
    rcases reachable_iff_labeledPath.mp hr with ⟨s₀, w, hi, hp⟩
    exact por_deadlock_from G w.length s₀ sDead w rfl (G.init_in s₀ hi) hp hdl
  · rintro ⟨q, hq, hdl⟩
    exact ⟨q, por_reach_subset_full G q hq, hdl⟩

/-! ### Part 5: Sharpness Counterexample — Why C3-BFS Is Mandatory -/

/-- **Why Omitting C3-BFS Is Unsound (`por_without_c3_unsound_counterexample`):**
Consider `S = Bool × Bool` (`a` toggles freely via `flipA`, `b` flips `false → true` via
`tripB`), `Init := (false, false)`, `Inv := fun s => s.2 = false`.
- `flipA` and `tripB` are completely independent (`Indep`), and `flipA` is invisible to `Inv`.
- Choosing `amp := {flipA}` satisfies **C0, C1, and C2 at every state**!
- Yet exploring only `amp = {flipA}` visits `{(false, false), (true, false)}`, where `Inv`
  holds everywhere, **missing** the reachable violation `(false, true)` because `flipA` closes
  a cycle without C3-BFS forcing fallback! -/
theorem por_without_c3_unsound_counterexample :
    let Init : (Bool × Bool) → Prop := fun s => s = (false, false)
    let step : Bool → (Bool × Bool) → (Bool × Bool) → Prop := fun act s s' =>
      if act then s' = (!s.1, s.2) else (s.2 = false ∧ s' = (s.1, true))
    let Inv : (Bool × Bool) → Prop := fun s => s.2 = false
    let amp : Bool → Prop := fun act => act = true
    let NaiveReach : (Bool × Bool) → Prop := fun s => s.2 = false
    -- C0, C1, C2 all hold everywhere for `amp = {flipA}`:
    (∀ s, ∃ a, amp a ∧ ArmEnabled (step a) s) ∧
    (∀ s, PeledC1 step amp s) ∧
    (∀ a, amp a → Invisible step Inv a) ∧
    -- `NaiveReach` is closed under `Init` and `amp`:
    (∀ s, Init s → NaiveReach s) ∧
    (∀ s s' a, NaiveReach s → amp a → step a s s' → NaiveReach s') ∧
    -- Yet `NaiveReach` satisfies `Inv` everywhere while the full system violates `Inv`!
    (∀ s, NaiveReach s → Inv s) ∧
    (∃ s, Reachable Init (fullNext step) s ∧ ¬ Inv s) := by
  intro Init step Inv amp NaiveReach
  have hInd : Indep step true false := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨a, b⟩ ⟨a', b'⟩ hst
      simp [step] at hst
      rcases hst with ⟨rfl, rfl⟩
      constructor <;> (rintro ⟨_, hb, _⟩; exact ⟨_, hb, rfl⟩)
    · intro ⟨a, b⟩ ⟨a', b'⟩ hst
      simp [step] at hst
      rcases hst with ⟨_, rfl, rfl⟩
      constructor <;> (intro _; exact ⟨(_, _), rfl⟩)
    · intro ⟨a, b⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2
      simp [step] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩
      rcases h2 with ⟨hb, rfl, rfl⟩
      exact ⟨(a, true), ⟨hb, rfl⟩, rfl⟩
    · intro ⟨a, b⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h1 h2
      simp [step] at h1 h2
      rcases h1 with ⟨hb, rfl, rfl⟩
      rcases h2 with ⟨rfl, rfl⟩
      exact ⟨(!a₁, b), rfl, ⟨hb, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact ⟨true, rfl, ⟨(!s.1, s.2), rfl⟩⟩
  · intro s w s' b _ _ _ hbNotAmp act hAmpA
    subst hAmpA
    cases b with
    | true => exact absurd rfl hbNotAmp
    | false => exact hInd
  · intro act hAmpA s s' hst
    subst hAmpA
    simp [step] at hst
    subst hst
    exact Iff.rfl
  · intro s hi; subst hi; rfl
  · intro s s' act hs hAmpA hst
    subst hAmpA
    simp [step] at hst
    subst hst
    exact hs
  · intro s hs; exact hs
  · refine ⟨(false, true), ?_, by decide⟩
    exact .step (.init rfl) (Or.inl ⟨false, ⟨rfl, rfl⟩⟩)

/-! ### Part 6: Non-Vacuity & Adversarial Sharpness Witnesses -/

/-- **Non-Vacuity Witness for `FieldMaskSystem` + `PorBfsGraph` (`por_nonvacuous_witness`):**
Constructs a concrete 2-field, 2-arm `FieldMaskSystem` (`a: false → true`, `b: false → true`,
`Inv := fun s => s true = false`) and inhabits `PorBfsGraph` with **strict state reduction**:
- Full system reaches all 4 states, including `(false, true)`.
- `PorReach` visits only 3 states (`(false, false) → (true, false) → (true, true)`),
  strictly skipping `(false, true)` (`Reachable ∧ ¬ PorReach`).
- Instantiates `disjoint_rw_implies_indep`, `disjoint_writes_obs_implies_invisible`,
  `por_safety_sound_and_complete`, and `por_deadlock_sound_and_complete` non-vacuously. -/
theorem por_nonvacuous_witness :
    let updateF : Bool → Bool → (Bool → Bool) → (Bool → Bool) :=
      fun idx val s f => if f = idx then val else s f
    let sys : FieldMaskSystem Bool Bool Bool :=
      { reads  := fun a f => f = a
        writes := fun a f => f = a
        step   := fun a s s' => s a = false ∧ s' = updateF a true s
        frame  := by
          intro a s s' f ⟨_, hst⟩ hnw
          subst hst
          simp [updateF, hnw]
        read_det := by
          intro a s₁ s₁' s₂ ⟨hs1, hst⟩ hagree
          subst hst
          refine ⟨updateF a true s₂, ⟨by rw [hagree a rfl]; exact hs1, rfl⟩, ?_, ?_⟩
          · intro f hw; subst hw; simp [updateF]
          · intro f hnw; simp [updateF, hnw] }
    let Init : (Bool → Bool) → Prop := fun s => s false = false ∧ s true = false
    let Inv  : (Bool → Bool) → Prop := fun s => s true = false
    let s01  : Bool → Bool := fun f => f
    ∃ G : PorBfsGraph Init sys.step Inv,
      -- Strict reduction: `(false, true)` is genuinely reachable in full BFS, yet skipped by POR!
      Reachable Init (fullNext sys.step) s01 ∧ ¬ G.PorReach s01 ∧
      -- Non-trivial safety violation & deadlock caught by POR:
      (∃ q, G.PorReach q ∧ ¬ Inv q) ∧
      (∃ q, G.PorReach q ∧ IsDeadlock ⟨Init, fullNext sys.step⟩ (fun _ => False) q) := by
  intro updateF sys Init Inv s01
  have hDisj : DisjointRW sys false true := by
    refine ⟨?_, ?_, ?_⟩ <;> (intro f ⟨h1, h2⟩; subst h1; cases h2)
  have hInd : Indep sys.step false true := disjoint_rw_implies_indep sys hDisj
  have hInv : Invisible sys.step Inv false :=
    disjoint_writes_obs_implies_invisible sys (obs := fun f => f = true)
      (fun s₁ s₂ h => by simp [Inv, h true rfl])
      (fun f ⟨h1, h2⟩ => by subst h1; cases h2)
  let s00 : Bool → Bool := fun _ => false
  let s10 : Bool → Bool := fun f => !f
  let s11 : Bool → Bool := fun _ => true
  have h00_10 : sys.step false s00 s10 := ⟨rfl, by funext f; cases f <;> rfl⟩
  have h00_01 : sys.step true s00 s01 := ⟨rfl, by funext f; cases f <;> rfl⟩
  have h10_11 : sys.step true s10 s11 := ⟨rfl, by funext f; cases f <;> rfl⟩
  have hReach00 : Reachable Init (fullNext sys.step) s00 := .init ⟨rfl, rfl⟩
  have hReach01 : Reachable Init (fullNext sys.step) s01 := .step hReach00 (Or.inl ⟨true, h00_01⟩)
  let G : PorBfsGraph Init sys.step Inv :=
    { PorReach := fun s => s = s00 ∨ s = s10 ∨ s = s11
      lvl := fun s => if s false = false then 0 else if s true = false then 1 else 2
      maxLvl := 2
      lvl_le := by
        intro s _
        split
        · omega
        · split <;> omega
      init_in := by
        intro s ⟨h0, h1⟩
        left; funext f; cases f <;> assumption
      discovered := by
        intro s hs
        rcases hs with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨s00, false, Or.inl rfl, Nat.lt_succ_self 0, h00_10⟩
        · exact Or.inr ⟨s10, true, Or.inr (Or.inl rfl), Nat.lt_succ_self 1, h10_11⟩
      expand := by
        intro s hs
        rcases hs with rfl | rfl | rfl
        · -- At `s00`, take ample set `{false}` (skips `true` → skips `s01`!)
          right
          refine ⟨fun a => a = false, ?_, ?_, ?_, ?_⟩
          · exact ⟨false, rfl, ⟨s10, h00_10⟩⟩
          · intro w s' b _ _ _ hbNotA a hAmpA
            subst hAmpA
            cases b with
            | false => exact absurd rfl hbNotA
            | true => exact hInd
          · intro a hAmpA; subst hAmpA; exact hInv
          · intro a s' hAmpA ⟨_, hst⟩
            subst hAmpA; subst hst
            have hEq : updateF false true s00 = s10 := by funext f; cases f <;> rfl
            rw [hEq]
            exact ⟨Or.inr (Or.inl rfl), by decide⟩
        · -- At `s10`, full expansion (`false` is disabled, `true` goes to `s11`).
          left
          intro a s' ⟨ha, hst⟩
          cases a with
          | false => cases ha
          | true =>
            subst hst
            have hEq : updateF true true s10 = s11 := by funext f; cases f <;> rfl
            rw [hEq]
            exact Or.inr (Or.inr rfl)
        · -- At `s11`, full expansion (deadlock: no arm enabled).
          left
          intro a s' ⟨ha, _⟩
          cases a <;> cases ha }
  have hNotIn : ¬ G.PorReach s01 := by
    intro h
    rcases h with h1 | h2 | h3
    · have := congrFun h1 true; cases this
    · have := congrFun h2 false; cases this
    · have := congrFun h3 false; cases this
  have hDead11 : IsDeadlock ⟨Init, fullNext sys.step⟩ (fun _ => False) s11 := by
    refine ⟨?_, id⟩
    intro s' ⟨a, ha, _⟩
    cases a <;> cases ha
  exact ⟨G, hReach01, hNotIn, ⟨s11, Or.inr (Or.inr rfl), by decide⟩,
    ⟨s11, Or.inr (Or.inr rfl), hDead11⟩⟩

/-- **Non-Vacuity Witness for Disabled-Dependent Peled C1 (`por_disabled_dependent_nonvacuous_witness`):**
Inhabits `EnableClosure` with a **NON-EMPTY** `B = {arm1}` (where `arm0` and `arm1` conflict on
field `0`, `arm2` is disjoint on field `1`, and `arm1` is disabled at `s₀`), proving
`disabled_dependent_implies_peled_C1` is genuinely non-vacuous when `B ≠ ∅`. -/
theorem por_disabled_dependent_nonvacuous_witness :
    let step : Fin 3 → (Bool × Bool) → (Bool × Bool) → Prop := fun a s s' =>
      match a.val with
      | 0 => s.1 = false ∧ s' = (true, s.2)    -- amp: flips field 0 false → true
      | 1 => s.1 = true  ∧ s' = (false, s.2)   -- B: dependent on arm 0, disabled at s₀
      | _ => s.2 = false ∧ s' = (s.1, true)    -- outside amp ∪ B: disjoint on field 1
    let amp : Fin 3 → Prop := fun a => a = ⟨0, by decide⟩
    let B   : Fin 3 → Prop := fun a => a = ⟨1, by decide⟩
    let s0  : Bool × Bool := (false, false)
    -- `B` is non-empty, forms a valid `EnableClosure`, all `B` are disabled at `s0`,
    -- and `PeledC1` holds at `s0`!
    (∃ j, B j) ∧ EnableClosure step amp B ∧ (∀ j, B j → ¬ ArmEnabled (step j) s0) ∧
    PeledC1 step amp s0 := by
  intro step amp B s0
  have hInd02 : Indep step ⟨0, by decide⟩ ⟨2, by decide⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨a, b⟩ ⟨a', b'⟩ ⟨_, hst⟩
      cases hst
      constructor <;> (rintro ⟨_, hb, _⟩; exact ⟨_, hb, rfl⟩)
    · intro ⟨a, b⟩ ⟨a', b'⟩ ⟨_, hst⟩
      cases hst
      constructor <;> (rintro ⟨_, ha, _⟩; exact ⟨_, ha, rfl⟩)
    · intro ⟨a, b⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, h1⟩ ⟨hb, h2⟩
      cases h1; cases h2
      exact ⟨(a, true), ⟨hb, rfl⟩, ⟨ha, rfl⟩⟩
    · intro ⟨a, b⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨hb, h1⟩ ⟨ha, h2⟩
      cases h1; cases h2
      exact ⟨(true, b), ⟨ha, rfl⟩, ⟨hb, rfl⟩⟩
  have hCl : EnableClosure step amp B := by
    refine ⟨?_, ?_⟩
    · intro a j ha hj hni
      subst ha
      rcases j with ⟨jv, hjv⟩
      match jv with
      | 0 => exact absurd rfl hj
      | 1 => rfl
      | 2 => exact absurd hInd02 hni
      | _ + 3 => omega
    · intro k j hkNotA hkNotB hBj s s' hst hEn
      subst hBj
      rcases k with ⟨kv, hkv⟩
      match kv with
      | 0 => exact absurd rfl hkNotA
      | 1 => exact absurd rfl hkNotB
      | 2 =>
        rcases hst with ⟨_, rfl⟩
        rcases hEn with ⟨_, hs1, _⟩
        exact ⟨(false, s.2), hs1, rfl⟩
      | _ + 3 => omega
  have hDis : ∀ j, B j → ¬ ArmEnabled (step j) s0 := by
    intro j hBj hEn
    subst hBj
    rcases hEn with ⟨_, h1, _⟩
    cases h1
  exact ⟨⟨⟨1, by decide⟩, rfl⟩, hCl, hDis, disabled_dependent_implies_peled_C1 hCl hDis⟩

/-- **Adversarial Sharpness Witness (`por_bounded_depth_unsound_counterexample`):**
Shows why POR cannot be paired with bounded depth/state limits (matching `search.rs`'s
`options.max_distinct.is_none()` guard): in the 2-arm witness above, the full system reaches
a violation at depth `1` (`(false, true)`), while the POR-reduced BFS graph has NO violation
at depth `≤ 1` (the violation is pushed to depth `2` at `(true, true)`). -/
theorem por_bounded_depth_unsound_counterexample :
    let updateF : Bool → Bool → (Bool → Bool) → (Bool → Bool) :=
      fun idx val s f => if f = idx then val else s f
    let step : Bool → (Bool → Bool) → (Bool → Bool) → Prop :=
      fun a s s' => s a = false ∧ s' = updateF a true s
    let Init : (Bool → Bool) → Prop := fun s => s false = false ∧ s true = false
    let Inv  : (Bool → Bool) → Prop := fun s => s true = false
    let M : TransitionSystem (Bool → Bool) := ⟨Init, fullNext step⟩
    -- Full BFS catches a violation at depth 1:
    (∃ s, ReachAt M 1 s ∧ ¬ Inv s) ∧
    -- Yet the POR-reduced exploration has NO violation at depth ≤ 1:
    (∃ G : PorBfsGraph Init step Inv, ∀ s, G.PorReach s → G.lvl s ≤ 1 → Inv s) := by
  intro updateF step Init Inv M
  have hInd : Indep step false true := by
    let sys : FieldMaskSystem Bool Bool Bool :=
      { reads := fun a f => f = a, writes := fun a f => f = a, step := step,
        frame := by intro a s s' f ⟨_, hst⟩ hnw; subst hst; simp [updateF, hnw],
        read_det := by
          intro a s₁ s₁' s₂ ⟨hs1, hst⟩ hagree; subst hst
          refine ⟨updateF a true s₂, ⟨by rw [hagree a rfl]; exact hs1, rfl⟩, ?_, ?_⟩
          · intro f hw; subst hw; simp [updateF]
          · intro f hnw; simp [updateF, hnw] }
    exact disjoint_rw_implies_indep sys
      ⟨fun f ⟨h1, h2⟩ => (by subst h1; cases h2),
       fun f ⟨h1, h2⟩ => (by subst h1; cases h2),
       fun f ⟨h1, h2⟩ => (by subst h1; cases h2)⟩
  let s00 : Bool → Bool := fun _ => false
  let s10 : Bool → Bool := fun f => !f
  let s11 : Bool → Bool := fun _ => true
  have h00_10 : step false s00 s10 := ⟨rfl, by funext f; cases f <;> rfl⟩
  have h10_11 : step true s10 s11 := ⟨rfl, by funext f; cases f <;> rfl⟩
  let G : PorBfsGraph Init step Inv :=
    { PorReach := fun s => s = s00 ∨ s = s10 ∨ s = s11
      lvl := fun s => if s false = false then 0 else if s true = false then 1 else 2
      maxLvl := 2
      lvl_le := by
        intro s _
        split
        · omega
        · split <;> omega
      init_in := by intro s ⟨h0, h1⟩; left; funext f; cases f <;> assumption
      discovered := by
        intro s hs
        rcases hs with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨s00, false, Or.inl rfl, Nat.lt_succ_self 0, h00_10⟩
        · exact Or.inr ⟨s10, true, Or.inr (Or.inl rfl), Nat.lt_succ_self 1, h10_11⟩
      expand := by
        intro s hs
        rcases hs with rfl | rfl | rfl
        · right
          refine ⟨fun a => a = false, ⟨false, rfl, ⟨s10, h00_10⟩⟩, ?_, ?_, ?_⟩
          · intro w s' b _ _ _ hbNotA a hAmpA; subst hAmpA
            cases b with | false => exact absurd rfl hbNotA | true => exact hInd
          · intro a hAmpA s₁ s₂ ⟨_, hst⟩; subst hAmpA; subst hst; simp [Inv, updateF]
          · intro a s' hAmpA ⟨_, hst⟩; subst hAmpA; subst hst
            have hEq : updateF false true s00 = s10 := by funext f; cases f <;> rfl
            rw [hEq]; exact ⟨Or.inr (Or.inl rfl), by decide⟩
        · left
          intro a s' ⟨ha, hst⟩
          cases a with
          | false => cases ha
          | true =>
            subst hst
            have hEq : updateF true true s10 = s11 := by funext f; cases f <;> rfl
            rw [hEq]; exact Or.inr (Or.inr rfl)
        · left; intro a s' ⟨ha, _⟩; cases a <;> cases ha }
  refine ⟨?_, G, ?_⟩
  · refine ⟨fun f => f,
      .succ (s := s00) (.zero ⟨rfl, rfl⟩) ⟨true, rfl, by funext f; cases f <;> rfl⟩, by decide⟩
  · intro s hs hle
    rcases hs with rfl | rfl | rfl
    · rfl
    · rfl
    · simp [G, s11] at hle

end TypedTLA
