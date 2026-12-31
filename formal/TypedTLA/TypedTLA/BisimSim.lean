/-!
# Typed TLA: Paige–Tarjan Bisimulation, Split-DAG HML Witnesses, Quotient Invariance,
# and Certified Completed Simulation (`spock_diff`)

Mechanizes the mathematical core of `crates/spock_diff/src/bisim.rs`:

1. **Paige–Tarjan Partition Refinement Soundness & Completeness:**
   - Every strong bisimulation respects the initial `(label, deadlock)` partition
     (`bisim_respects_initial`), and that initial partition is already stable with respect to
     the full state space (`initial_stable_wrt_univ`), justifying `X₀ = {U}`.
   - Every binary splitter step `B ∩ pre(T)` vs `B \ pre(T)` preserves all strong
     bisimulations (`paigeTarjan_split_preserves_bisim`).
   - The Hopcroft/Paige–Tarjan three-way compound split splitting `S = B ⊔ S'` without
     scanning `D \ pre(B)` is exact (`paigeTarjan_three_way_equiv`,
     `paigeTarjan_three_way_preserves_bisim`).
   - Any stable partition IS a strong bisimulation (`stable_partition_is_bisimulation`), so
     Paige–Tarjan terminates at the exact coarsest strong bisimulation
     (`paigeTarjan_sound_and_complete`).
2. **Compact Split-DAG HML Witness Soundness:**
   - Bisimilar states satisfy identical HML formulas (`bisim_preserves_hml`).
   - The fixed live-labeled initial predicate `label(l) ∧ <> true` characterizes live states
     of label `l` (`initLiveFormula_iff`), whereas omitting `<> true` fails to separate live
     from dead states of the same label (`live_initial_hml_bug_counterexample`).
   - Every HML formula reconstructed from a valid split-tree separation (deduplicating
     opponent successors modulo strong bisimulation) genuinely separates the two states
     (`split_dag_hml_sound`).
3. **Shared Strong-Bisimulation Quotient Invariance for Completed Simulation:**
   - For BOTH strict (`allowStutter = false`) and stuttering (`allowStutter = true`)
     completed simulation, `A ⊑ B ↔ (A/~) ⊑ (B/~)` (`completedSim_quotient_iff`,
     `completedSim_quotient_strict_iff`, `completedSim_quotient_stutter_iff`).
4. **Independent Positive & Negative Certificate Soundness + Non-Vacuity Counterexamples:**
   - `verifySupportCert_sound`: verified positive support certificate implies `CompletedSim`.
   - `verifyRankCert_sound`: verified strictly decreasing negative rank certificate implies
     `¬ CompletedSim`.
   - `omitting_deadlock_breaks_completedSim`: omitting the completion/deadlock check breaks
     completed-simulation soundness.
   - `non_monotone_rank_breaks_rankCert`: allowing non-strict `rank' ≤ rank` breaks negative
     certificate soundness.
-/

namespace TypedTLA

/-! ## 1. Labeled Transition Systems & Strong Bisimulation -/

/-- A labeled transition system `(S, init, step, label)` over observable labels `L`. -/
structure LTS (S L : Type) where
  init : S → Prop
  step : S → S → Prop
  label : S → L

/-- State `s` is deadlocked iff it has no outgoing transition. -/
def LTS.dead {S L : Type} (M : LTS S L) (s : S) : Prop :=
  ∀ s', ¬ M.step s s'

/-- Existential predecessor `pre(T) = { u | ∃ v ∈ T, u → v }`. -/
def pre {S L : Type} (M : LTS S L) (T : S → Prop) (u : S) : Prop :=
  ∃ v, M.step u v ∧ T v

/-- Strong observable bisimulation relation on `M`. -/
structure IsBisimulation {S L : Type} (M : LTS S L) (R : S → S → Prop) : Prop where
  lbl : ∀ u v, R u v → M.label u = M.label v
  fwd : ∀ u v u', R u v → M.step u u' → ∃ v', M.step v v' ∧ R u' v'
  bwd : ∀ u v v', R u v → M.step v v' → ∃ u', M.step u u' ∧ R u' v'

/-- Every strong bisimulation automatically preserves deadlock status. -/
theorem IsBisimulation.dead_iff {S L : Type} {M : LTS S L} {R : S → S → Prop}
    (hR : IsBisimulation M R) {u v : S} (huv : R u v) :
    M.dead u ↔ M.dead v := by
  constructor
  · intro hdu v' hvv'
    rcases hR.bwd u v v' huv hvv' with ⟨u', huu', _⟩
    exact hdu u' huu'
  · intro hdv u' huu'
    rcases hR.fwd u v u' huv huu' with ⟨v', hvv', _⟩
    exact hdv v' hvv'

/-- Coarsest strong bisimilarity relation `u ~ v`. -/
def Bisimilar {S L : Type} (M : LTS S L) (u v : S) : Prop :=
  ∃ R, IsBisimulation M R ∧ R u v

theorem Bisimilar.refl {S L : Type} (M : LTS S L) (u : S) : Bisimilar M u u :=
  ⟨Eq, ⟨fun _ _ h => congrArg M.label h, fun _ _ u' h hu' => h ▸ ⟨u', hu', rfl⟩,
    fun _ _ v' h hv' => h ▸ ⟨v', hv', rfl⟩⟩, rfl⟩

/-! ## 2. Paige–Tarjan Partition Refinement Soundness & Completeness -/

/-- Relation `R` refines partition `P` (`R u v → P u = P v`). -/
def RespectsPartition {S B : Type} (R : S → S → Prop) (P : S → B) : Prop :=
  ∀ u v, R u v → P u = P v

/-- Set `T` is a union of `P`-blocks. -/
def UnionOfBlocks {S B : Type} (P : S → B) (T : S → Prop) : Prop :=
  ∀ u v, P u = P v → (T u ↔ T v)

/-- Partition `P` is stable with respect to splitter set `T`. -/
def StableWrt {S L B : Type} (M : LTS S L) (P : S → B) (T : S → Prop) : Prop :=
  ∀ u v, P u = P v → (pre M T u ↔ pre M T v)

/-- A partition `P` is a stable strong-bisimulation partition on `M`. -/
structure IsStablePartition {S L B : Type} (M : LTS S L) (P : S → B) : Prop where
  lbl : ∀ u v, P u = P v → M.label u = M.label v
  dead : ∀ u v, P u = P v → (M.dead u ↔ M.dead v)
  step : ∀ u v, P u = P v → ∀ u', M.step u u' → ∃ v', M.step v v' ∧ P u' = P v'

/-- Initial partition `P₀(s) = (label(s), dead(s))`. -/
def initialPartition {S L : Type} (M : LTS S L) (s : S) : L × Prop :=
  (M.label s, M.dead s)

/-- Any strong bisimulation respects the initial `(label, deadlock)` partition. -/
theorem bisim_respects_initial {S L : Type} {M : LTS S L} {R : S → S → Prop}
    (hR : IsBisimulation M R) :
    RespectsPartition R (initialPartition M) := by
  intro u v huv
  exact Prod.ext (hR.lbl u v huv) (propext (hR.dead_iff huv))

/-- The initial `(label, deadlock)` partition is automatically stable wrt the entire universe
`U`, justifying Paige–Tarjan's initial compound block `X₀ = {U}` with `count(u, U) = outdeg(u)`. -/
theorem initial_stable_wrt_univ {S L : Type} (M : LTS S L) :
    StableWrt M (initialPartition M) (fun _ => True) := by
  intro u v hp
  have hdead : M.dead u ↔ M.dead v := iff_of_eq (congrArg Prod.snd hp)
  constructor
  · rintro ⟨u', huu', _⟩
    have hndv : ¬ M.dead v := fun hdv => hdead.mpr hdv u' huu'
    by_cases hex : ∃ v', M.step v v'
    · rcases hex with ⟨v', hvv'⟩
      exact ⟨v', hvv', trivial⟩
    · exfalso
      exact hndv (fun v' hvv' => hex ⟨v', hvv'⟩)
  · rintro ⟨v', hvv', _⟩
    have hndu : ¬ M.dead u := fun hdu => hdead.mp hdu v' hvv'
    by_cases hex : ∃ u', M.step u u'
    · rcases hex with ⟨u', huu'⟩
      exact ⟨u', huu', trivial⟩
    · exfalso
      exact hndu (fun u' huu' => hex ⟨u', huu'⟩)

/-- Binary Paige–Tarjan splitter refinement: splits each block `D` into `D ∩ pre(T)` and
`D \ pre(T)`. -/
def splitPartition {S L B : Type} (M : LTS S L) (P : S → B) (T : S → Prop) (u : S) : B × Prop :=
  (P u, pre M T u)

/-- Every binary splitter step using a union of `P`-blocks preserves every strong bisimulation. -/
theorem paigeTarjan_split_preserves_bisim {S L B : Type} {M : LTS S L}
    {R : S → S → Prop} {P : S → B} {T : S → Prop}
    (hR : IsBisimulation M R)
    (hP : RespectsPartition R P)
    (hT : UnionOfBlocks P T) :
    RespectsPartition R (splitPartition M P T) := by
  intro u v huv
  refine Prod.ext (hP u v huv) (propext ⟨?_, ?_⟩)
  · rintro ⟨u', huu', hTu'⟩
    rcases hR.fwd u v u' huv huu' with ⟨v', hvv', hu'v'⟩
    exact ⟨v', hvv', (hT u' v' (hP u' v' hu'v')).mp hTu'⟩
  · rintro ⟨v', hvv', hTv'⟩
    rcases hR.bwd u v v' huv hvv' with ⟨u', huu', hu'v'⟩
    exact ⟨u', huu', (hT u' v' (hP u' v' hu'v')).mpr hTv'⟩

/-- Full compound refinement of `P` with respect to both `B_sub` and `S_rem`. -/
def splitCompound {S L B : Type} (M : LTS S L) (P : S → B) (B_sub S_rem : S → Prop) (u : S) :
    B × Prop × Prop :=
  (P u, pre M B_sub u, pre M S_rem u)

/-- Paige–Tarjan's smaller-half three-way split: splits `D` by `B_sub`, then refines ONLY
`D ∩ pre(B_sub)` by `S_rem` (never scanning `D \ pre(B_sub)`!). -/
def splitThreeWay {S L B : Type} (M : LTS S L) (P : S → B) (B_sub S_rem : S → Prop) (u : S) :
    B × Prop × Prop :=
  (P u, pre M B_sub u, pre M B_sub u ∧ pre M S_rem u)

/-- **Exactness of Paige–Tarjan's Smaller-Half Three-Way Split (`paigeTarjan_three_way_equiv`):**
When `P` is already stable wrt `S = B_sub ∪ S_rem`, splitting `D` by `B_sub` and then splitting
only `D ∩ pre(B_sub)` by `S_rem` produces the EXACT same equivalence relation as splitting by
both `B_sub` and `S_rem`. -/
theorem paigeTarjan_three_way_equiv {S L B : Type} {M : LTS S L}
    {P : S → B} {S_all B_sub S_rem : S → Prop}
    (hStab : StableWrt M P S_all)
    (hUnion : ∀ w, S_all w ↔ (B_sub w ∨ S_rem w))
    (u v : S) :
    splitCompound M P B_sub S_rem u = splitCompound M P B_sub S_rem v ↔
    splitThreeWay M P B_sub S_rem u = splitThreeWay M P B_sub S_rem v := by
  constructor
  · intro h
    have hp : P u = P v := congrArg Prod.fst h
    have hb : pre M B_sub u = pre M B_sub v := congrArg (fun x => x.2.1) h
    have hs : pre M S_rem u = pre M S_rem v := congrArg (fun x => x.2.2) h
    exact Prod.ext hp (Prod.ext hb (by dsimp only [splitThreeWay]; rw [hb, hs]))
  · intro h
    have hp : P u = P v := congrArg Prod.fst h
    have hb : pre M B_sub u = pre M B_sub v := congrArg (fun x => x.2.1) h
    have hboth : (pre M B_sub u ∧ pre M S_rem u) = (pre M B_sub v ∧ pre M S_rem v) :=
      congrArg (fun x => x.2.2) h
    refine Prod.ext hp (Prod.ext hb (propext ?_))
    by_cases hbu : pre M B_sub u
    · have hbv : pre M B_sub v := hb ▸ hbu
      constructor
      · intro hsu
        have : pre M B_sub v ∧ pre M S_rem v := hboth ▸ ⟨hbu, hsu⟩
        exact this.2
      · intro hsv
        have : pre M B_sub u ∧ pre M S_rem u := hboth.symm ▸ ⟨hbv, hsv⟩
        exact this.2
    · have hbv : ¬ pre M B_sub v := by rwa [← hb]
      -- Neither `u` nor `v` reaches `B_sub`; by stability wrt `S_all = B_sub ∪ S_rem`,
      -- `pre M S_rem u ↔ pre M S_all u ↔ pre M S_all v ↔ pre M S_rem v`!
      have hSu : pre M S_rem u ↔ pre M S_all u := by
        constructor
        · rintro ⟨w, huw, hSw⟩; exact ⟨w, huw, (hUnion w).mpr (Or.inr hSw)⟩
        · rintro ⟨w, huw, hSw⟩
          rcases (hUnion w).mp hSw with hB | hSr
          · exact False.elim (hbu ⟨w, huw, hB⟩)
          · exact ⟨w, huw, hSr⟩
      have hSv : pre M S_rem v ↔ pre M S_all v := by
        constructor
        · rintro ⟨w, hvw, hSw⟩; exact ⟨w, hvw, (hUnion w).mpr (Or.inr hSw)⟩
        · rintro ⟨w, hvw, hSw⟩
          rcases (hUnion w).mp hSw with hB | hSr
          · exact False.elim (hbv ⟨w, hvw, hB⟩)
          · exact ⟨w, hvw, hSr⟩
      exact hSu.trans ((hStab u v hp).trans hSv.symm)

/-- Three-way compound splitting preserves every strong bisimulation. -/
theorem paigeTarjan_three_way_preserves_bisim {S L B : Type} {M : LTS S L}
    {R : S → S → Prop} {P : S → B} {B_sub S_rem : S → Prop}
    (hR : IsBisimulation M R)
    (hP : RespectsPartition R P)
    (hB : UnionOfBlocks P B_sub)
    (hS : UnionOfBlocks P S_rem) :
    RespectsPartition R (splitThreeWay M P B_sub S_rem) := by
  intro u v huv
  have h1 := paigeTarjan_split_preserves_bisim hR hP hB u v huv
  have h2 := paigeTarjan_split_preserves_bisim hR hP hS u v huv
  have hp : P u = P v := hP u v huv
  have hb : pre M B_sub u = pre M B_sub v := congrArg Prod.snd h1
  have hs : pre M S_rem u = pre M S_rem v := congrArg Prod.snd h2
  exact Prod.ext hp (Prod.ext hb (by dsimp only [splitThreeWay]; rw [hb, hs]))

/-- Inductive characterization of partitions reachable via Paige–Tarjan refinement steps
(allowing arbitrary block-ID reindexing of equivalent partitions). -/
inductive PTDerived {S L : Type} (M : LTS S L) : (S → S → Prop) → Prop where
  | init : PTDerived M (fun u v => initialPartition M u = initialPartition M v)
  | split {EqP : S → S → Prop} (T : S → Prop) :
      PTDerived M EqP →
      (∀ u v, EqP u v → (T u ↔ T v)) →
      PTDerived M (fun u v => EqP u v ∧ (pre M T u ↔ pre M T v))

/-- Every strong bisimulation refines every Paige–Tarjan-derived partition. -/
theorem paigeTarjan_derived_coarser_than_bisim {S L : Type} {M : LTS S L}
    {EqP : S → S → Prop} (hd : PTDerived M EqP)
    {R : S → S → Prop} (hR : IsBisimulation M R) :
    ∀ u v, R u v → EqP u v := by
  induction hd with
  | init =>
    exact bisim_respects_initial hR
  | split T _ hT ih =>
    intro u v huv
    refine ⟨ih u v huv, ?_, ?_⟩
    · rintro ⟨u', huu', hTu'⟩
      rcases hR.fwd u v u' huv huu' with ⟨v', hvv', hu'v'⟩
      exact ⟨v', hvv', (hT u' v' (ih u' v' hu'v')).mp hTu'⟩
    · rintro ⟨v', hvv', hTv'⟩
      rcases hR.bwd u v v' huv hvv' with ⟨u', huu', hu'v'⟩
      exact ⟨u', huu', (hT u' v' (ih u' v' hu'v')).mpr hTv'⟩

/-- Conversely, every stable partition IS a strong bisimulation. -/
theorem stable_partition_is_bisimulation {S L B : Type} {M : LTS S L} {P : S → B}
    (hStab : IsStablePartition M P) :
    IsBisimulation M (fun u v => P u = P v) where
  lbl := hStab.lbl
  fwd := fun u v u' hp hu' => hStab.step u v hp u' hu'
  bwd := fun u v v' hp hv' => by
    rcases hStab.step v u hp.symm v' hv' with ⟨u', hu', hpu'⟩
    exact ⟨u', hu', hpu'.symm⟩

/-- **Paige–Tarjan Soundness & Completeness (`paigeTarjan_sound_and_complete`):**
Any stable partition `P` whose block equivalence is Paige–Tarjan-derived equals the exact
coarsest strong bisimulation (`P u = P v ↔ Bisimilar M u v`). -/
theorem paigeTarjan_sound_and_complete {S L B : Type} {M : LTS S L} {P : S → B}
    (hDer : PTDerived M (fun u v => P u = P v))
    (hStab : IsStablePartition M P) :
    ∀ u v, P u = P v ↔ Bisimilar M u v := by
  intro u v
  constructor
  · intro hp
    exact ⟨fun x y => P x = P y, stable_partition_is_bisimulation hStab, hp⟩
  · rintro ⟨R, hR, huv⟩
    exact paigeTarjan_derived_coarser_than_bisim hDer hR u v huv

/-! ## 3. Hennessy–Milner Logic & Compact Split-DAG Witness Soundness -/

/-- Hennessy–Milner Logic formulas over observable state labels `L` (matching `HmlFormula`). -/
inductive HmlFormula (L : Type) where
  | tt
  | ff
  | lbl (l : L)
  | deadlock
  | neg (φ : HmlFormula L)
  | and (φ ψ : HmlFormula L)
  | diamond (φ : HmlFormula L)

/-- Conjunction over a list of HML formulas. -/
def HmlFormula.andList {L : Type} : List (HmlFormula L) → HmlFormula L
  | [] => .tt
  | [φ] => φ
  | φ :: rest => .and φ (andList rest)

/-- Standard satisfaction semantics `M, s ⊨ φ` (matching `eval_hml`). -/
def evalHml {S L : Type} (M : LTS S L) : HmlFormula L → S → Prop
  | .tt, _ => True
  | .ff, _ => False
  | .lbl l, s => M.label s = l
  | .deadlock, s => M.dead s
  | .neg φ, s => ¬ evalHml M φ s
  | .and φ ψ, s => evalHml M φ s ∧ evalHml M ψ s
  | .diamond φ, s => ∃ s', M.step s s' ∧ evalHml M φ s'

theorem evalHml_andList_iff {S L : Type} (M : LTS S L) (fs : List (HmlFormula L)) (s : S) :
    evalHml M (HmlFormula.andList fs) s ↔ ∀ φ ∈ fs, evalHml M φ s := by
  induction fs with
  | nil =>
    simp [HmlFormula.andList, evalHml]
  | cons φ rest ih =>
    cases rest with
    | nil =>
      simp [HmlFormula.andList]
    | cons ψ tail =>
      change (evalHml M φ s ∧ evalHml M (HmlFormula.andList (ψ :: tail)) s) ↔ _
      rw [ih]
      constructor
      · intro ⟨h1, h2⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact h1
        · exact h2 x hmem
      · intro hall
        exact ⟨hall φ (List.mem_cons_self ..), fun x hx => hall x (List.mem_cons_of_mem φ hx)⟩

/-- **Hennessy–Milner Invariance (`bisim_preserves_hml`):**
Strongly bisimilar states satisfy the exact same HML formulas. -/
theorem bisim_preserves_hml {S L : Type} {M : LTS S L} {R : S → S → Prop}
    (hR : IsBisimulation M R) :
    ∀ (φ : HmlFormula L) {u v : S}, R u v → (evalHml M φ u ↔ evalHml M φ v) := by
  intro φ
  induction φ with
  | tt => intro _ _ _; exact Iff.rfl
  | ff => intro _ _ _; exact Iff.rfl
  | lbl l =>
    intro u v huv
    simp only [evalHml, hR.lbl u v huv]
  | deadlock =>
    intro u v huv
    exact hR.dead_iff huv
  | neg φ ih =>
    intro u v huv
    exact not_congr (ih huv)
  | and φ ψ ih1 ih2 =>
    intro u v huv
    exact and_congr (ih1 huv) (ih2 huv)
  | diamond φ ih =>
    intro u v huv
    constructor
    · rintro ⟨u', huu', hsat⟩
      rcases hR.fwd u v u' huv huu' with ⟨v', hvv', hu'v'⟩
      exact ⟨v', hvv', (ih hu'v').mp hsat⟩
    · rintro ⟨v', hvv', hsat⟩
      rcases hR.bwd u v v' huv hvv' with ⟨u', huu', hu'v'⟩
      exact ⟨u', huu', (ih hu'v').mpr hsat⟩

theorem bisimilar_preserves_hml {S L : Type} {M : LTS S L} {u v : S}
    (hb : Bisimilar M u v) (φ : HmlFormula L) :
    evalHml M φ u ↔ evalHml M φ v := by
  rcases hb with ⟨R, hR, huv⟩
  exact bisim_preserves_hml hR φ huv

/-- Fixed initial HML formula for a live state with observable label `l`: `label(l) ∧ <> true`. -/
def initLiveFormula {L : Type} (l : L) : HmlFormula L :=
  .and (.lbl l) (.neg .deadlock)

/-- `initLiveFormula l` characterizes live states of label `l` exactly. -/
theorem initLiveFormula_iff {S L : Type} (M : LTS S L) (l : L) (s : S) :
    evalHml M (initLiveFormula l) s ↔ M.label s = l ∧ ¬ M.dead s :=
  Iff.rfl

/-- Compact Split-DAG witness derivation reconstructing a distinguishing HML formula between
two separated states `u` and `v` (matching `distinguish_pair_hld` with opponent-successor
deduplication modulo strong bisimilarity). -/
inductive SplitSep {S L : Type} (M : LTS S L) : S → S → Type where
  | diffLabel {u v : S} (h : M.label u ≠ M.label v) : SplitSep M u v
  | deadVsLive {u v : S} (hdu : M.dead u) (hlv : ¬ M.dead v) : SplitSep M u v
  | liveVsDead {u v : S} (hlu : ¬ M.dead u) (hdv : M.dead v) : SplitSep M u v
  | splitPos {u v : S} (u' : S) (hu' : M.step u u')
      (reps : List S)
      (hcover : ∀ v', M.step v v' → ∃ w ∈ reps, Bisimilar M v' w)
      (sub : ∀ w ∈ reps, SplitSep M u' w) :
      SplitSep M u v
  | splitNeg {u v : S} (rev : SplitSep M v u) : SplitSep M u v

/-- Reconstructs the HML formula from a `SplitSep` derivation (matching `distinguish_pair_hld`). -/
def SplitSep.toFormula {S L : Type} {M : LTS S L} : {u v : S} → SplitSep M u v → HmlFormula L
  | u, _, .diffLabel _ => .lbl (M.label u)
  | _, _, .deadVsLive _ _ => .deadlock
  | _, _, .liveVsDead _ _ => .neg .deadlock
  | _, _, .splitPos _ _ reps _ sub =>
      .diamond (.andList (reps.attach.map fun ⟨w, hw⟩ => (sub w hw).toFormula))
  | _, _, .splitNeg rev => .neg rev.toFormula

/-- **Compact Split-DAG HML Witness Soundness (`split_dag_hml_sound`):**
Every HML formula reconstructed from a valid split-tree separation between `u` and `v`
holds at `u` and fails at `v`. -/
theorem split_dag_hml_sound {S L : Type} {M : LTS S L} :
    ∀ {u v : S} (d : SplitSep M u v),
      evalHml M d.toFormula u ∧ ¬ evalHml M d.toFormula v := by
  intro u v d
  induction d with
  | diffLabel h =>
    exact ⟨rfl, fun heq => h heq.symm⟩
  | deadVsLive hdu hlv =>
    exact ⟨hdu, hlv⟩
  | liveVsDead hlu hdv =>
    exact ⟨hlu, fun h => h hdv⟩
  | splitPos u' hu' reps hcover sub ih =>
    constructor
    · refine ⟨u', hu', (evalHml_andList_iff M _ u').mpr ?_⟩
      intro φ hφ
      rw [List.mem_map] at hφ
      rcases hφ with ⟨⟨w, hw⟩, _, rfl⟩
      exact (ih w hw).1
    · rintro ⟨v', hvv', hsat⟩
      rcases hcover v' hvv' with ⟨w, hw, hbis⟩
      have hall := (evalHml_andList_iff M _ v').mp hsat
      have hmem : (sub w hw).toFormula ∈
          (reps.attach.map fun ⟨x, hx⟩ => (sub x hx).toFormula) := by
        rw [List.mem_map]
        exact ⟨⟨w, hw⟩, List.mem_attach reps ⟨w, hw⟩, rfl⟩
      have hsat_v' : evalHml M (sub w hw).toFormula v' := hall _ hmem
      have hsat_w : evalHml M (sub w hw).toFormula w :=
        (bisimilar_preserves_hml hbis _).mp hsat_v'
      exact (ih w hw).2 hsat_w
  | splitNeg _ ih =>
    exact ⟨ih.2, fun h => h ih.1⟩

/-! ## 4. Shared Strong-Bisimulation Quotient Invariance for Completed Simulation -/

/-- Local compatibility of pair `(a, b)`: equal observable labels and completion/deadlock
preservation (`dead_A(a) → dead_B(b)`). -/
def LocallyCompat {S₁ S₂ L : Type} (A : LTS S₁ L) (B : LTS S₂ L) (a : S₁) (b : S₂) : Prop :=
  A.label a = B.label b ∧ (A.dead a → B.dead b)

/-- A legal match `b'` in `B` for transition `a → a'` from `b`, permitting same-label
stuttering (`b' = b`) when `allowStutter = true`. -/
def LegalMatch {S₁ S₂ L : Type} (A : LTS S₁ L) (B : LTS S₂ L) (allowStutter : Bool)
    (a a' : S₁) (b b' : S₂) : Prop :=
  B.step b b' ∨ (allowStutter = true ∧ A.label a' = A.label a ∧ b' = b)

/-- A completed simulation relation `R ⊆ S₁ × S₂` from `A` to `B`. -/
structure IsCompletedSim {S₁ S₂ L : Type} (A : LTS S₁ L) (B : LTS S₂ L) (allowStutter : Bool)
    (R : S₁ → S₂ → Prop) : Prop where
  init_cov : ∀ a₀, A.init a₀ → ∃ b₀, B.init b₀ ∧ R a₀ b₀
  compat : ∀ a b, R a b → LocallyCompat A B a b
  sim : ∀ a b a', R a b → A.step a a' →
    ∃ b', LegalMatch A B allowStutter a a' b b' ∧ R a' b'

/-- Existence of a completed simulation `A ⊑ B` (parameterized by `allowStutter`). -/
def CompletedSim {S₁ S₂ L : Type} (A : LTS S₁ L) (B : LTS S₂ L) (allowStutter : Bool) : Prop :=
  ∃ R, IsCompletedSim A B allowStutter R

/-- Under strict completed simulation (`allowStutter = false`), `dead_A(a) → dead_B(b)`
together with step matching automatically yields bidirectional `dead_A(a) ↔ dead_B(b)`. -/
theorem completedSim_strict_dead_iff {S₁ S₂ L : Type} {A : LTS S₁ L} {B : LTS S₂ L}
    {R : S₁ → S₂ → Prop} (hR : IsCompletedSim A B false R) {a : S₁} {b : S₂} (hab : R a b) :
    A.dead a ↔ B.dead b := by
  constructor
  · exact (hR.compat a b hab).2
  · intro hdb a' haa'
    rcases hR.sim a b a' hab haa' with ⟨b', hmatch, _⟩
    rcases hmatch with hstep | ⟨hfalse, _, _⟩
    · exact hdb b' hstep
    · exact Bool.noConfusion hfalse

/-- Quotient transition system `M / q` induced by a surjective strong-bisimulation map
`q : S → Q`. -/
noncomputable def QuotientLTS {S Q L : Type} (M : LTS S L) (q : S → Q)
    (hsurj : ∀ x : Q, ∃ s : S, q s = x) : LTS Q L where
  init qa := ∃ a, M.init a ∧ q a = qa
  step qa qa' := ∃ a a', q a = qa ∧ q a' = qa' ∧ M.step a a'
  label qa := M.label (Classical.choose (hsurj qa))

theorem quotient_label_eq {S Q L : Type} {M : LTS S L} {q : S → Q}
    (hsurj : ∀ x : Q, ∃ s : S, q s = x) (hStab : IsStablePartition M q) (s : S) :
    (QuotientLTS M q hsurj).label (q s) = M.label s :=
  hStab.lbl _ s (Classical.choose_spec (hsurj (q s)))

theorem quotient_step_lift {S Q L : Type} {M : LTS S L} {q : S → Q}
    (hsurj : ∀ x : Q, ∃ s : S, q s = x) (hStab : IsStablePartition M q)
    {s : S} {qa' : Q} (hstep : (QuotientLTS M q hsurj).step (q s) qa') :
    ∃ s', M.step s s' ∧ q s' = qa' := by
  rcases hstep with ⟨a, a', hqa, hqa', haa'⟩
  rcases hStab.step a s hqa a' haa' with ⟨s', hss', hqs'⟩
  exact ⟨s', hss', hqs'.symm.trans hqa'⟩

theorem quotient_dead_iff {S Q L : Type} {M : LTS S L} {q : S → Q}
    (hsurj : ∀ x : Q, ∃ s : S, q s = x) (hStab : IsStablePartition M q) (s : S) :
    (QuotientLTS M q hsurj).dead (q s) ↔ M.dead s := by
  constructor
  · intro hdq s' hss'
    exact hdq (q s') ⟨s, s', rfl, rfl, hss'⟩
  · intro hds qa' hstep
    rcases quotient_step_lift hsurj hStab hstep with ⟨s', hss', _⟩
    exact hds s' hss'

/-- **Shared Strong-Bisimulation Quotient Invariance (`completedSim_quotient_iff`):**
For BOTH `allowStutter = false` and `allowStutter = true`, `A ⊑ B ↔ (A / qA) ⊑ (B / qB)`. -/
theorem completedSim_quotient_iff {S₁ S₂ Q₁ Q₂ L : Type}
    {A : LTS S₁ L} {B : LTS S₂ L}
    {qA : S₁ → Q₁} {qB : S₂ → Q₂}
    (hsurjA : ∀ x : Q₁, ∃ a : S₁, qA a = x)
    (hsurjB : ∀ y : Q₂, ∃ b : S₂, qB b = y)
    (hStabA : IsStablePartition A qA)
    (hStabB : IsStablePartition B qB)
    (allowStutter : Bool) :
    CompletedSim A B allowStutter ↔
    CompletedSim (QuotientLTS A qA hsurjA) (QuotientLTS B qB hsurjB) allowStutter := by
  let QA := QuotientLTS A qA hsurjA
  let QB := QuotientLTS B qB hsurjB
  constructor
  · -- Direction (⇒): push concrete simulation R down to quotient pairs.
    rintro ⟨R, hR⟩
    refine ⟨fun qa qb => ∃ a b, qA a = qa ∧ qB b = qb ∧ R a b, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro qa₀ ⟨a₀, ha₀, rfl⟩
      rcases hR.init_cov a₀ ha₀ with ⟨b₀, hb₀, hab₀⟩
      exact ⟨qB b₀, ⟨b₀, hb₀, rfl⟩, a₀, b₀, rfl, rfl, hab₀⟩
    · rintro qa qb ⟨a, b, rfl, rfl, hab⟩
      have hc := hR.compat a b hab
      refine ⟨?_, ?_⟩
      · rw [quotient_label_eq hsurjA hStabA a, quotient_label_eq hsurjB hStabB b]
        exact hc.1
      · intro hda
        rw [quotient_dead_iff hsurjB hStabB b]
        exact hc.2 ((quotient_dead_iff hsurjA hStabA a).mp hda)
    · rintro qa qb qa' ⟨a, b, rfl, rfl, hab⟩ hstep
      rcases quotient_step_lift hsurjA hStabA hstep with ⟨a', haa', rfl⟩
      rcases hR.sim a b a' hab haa' with ⟨b', hmatch, ha'b'⟩
      rcases hmatch with hBstep | ⟨hstut, hlbl, hbeq⟩
      · exact ⟨qB b', Or.inl ⟨b, b', rfl, rfl, hBstep⟩, a', b', rfl, rfl, ha'b'⟩
      · refine ⟨qB b, Or.inr ⟨hstut, ?_, rfl⟩, a', b, rfl, rfl, hbeq ▸ ha'b'⟩
        rw [quotient_label_eq hsurjA hStabA a', quotient_label_eq hsurjA hStabA a]
        exact hlbl
  · -- Direction (⇐): pull quotient simulation RQ back up to concrete pairs.
    rintro ⟨RQ, hRQ⟩
    refine ⟨fun a b => RQ (qA a) (qB b), ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a₀ ha₀
      rcases hRQ.init_cov (qA a₀) ⟨a₀, ha₀, rfl⟩ with ⟨qb₀, ⟨b₀, hb₀, rfl⟩, hrel⟩
      exact ⟨b₀, hb₀, hrel⟩
    · intro a b hab
      have hc := hRQ.compat (qA a) (qB b) hab
      refine ⟨?_, ?_⟩
      · rw [← quotient_label_eq hsurjA hStabA a, ← quotient_label_eq hsurjB hStabB b]
        exact hc.1
      · intro hda
        rw [← quotient_dead_iff hsurjB hStabB b]
        exact hc.2 ((quotient_dead_iff hsurjA hStabA a).mpr hda)
    · intro a b a' hab haa'
      have hqstep : QA.step (qA a) (qA a') := ⟨a, a', rfl, rfl, haa'⟩
      rcases hRQ.sim (qA a) (qB b) (qA a') hab hqstep with ⟨qb', hmatch, hrel'⟩
      rcases hmatch with hQBstep | ⟨hstut, hlbl, hqeq⟩
      · rcases quotient_step_lift hsurjB hStabB hQBstep with ⟨b', hbb', rfl⟩
        exact ⟨b', Or.inl hbb', hrel'⟩
      · refine ⟨b, Or.inr ⟨hstut, ?_, rfl⟩, hqeq ▸ hrel'⟩
        rw [← quotient_label_eq hsurjA hStabA a', ← quotient_label_eq hsurjA hStabA a]
        exact hlbl

theorem completedSim_quotient_strict_iff {S₁ S₂ Q₁ Q₂ L : Type}
    {A : LTS S₁ L} {B : LTS S₂ L}
    {qA : S₁ → Q₁} {qB : S₂ → Q₂}
    (hsurjA : ∀ x : Q₁, ∃ a : S₁, qA a = x)
    (hsurjB : ∀ y : Q₂, ∃ b : S₂, qB b = y)
    (hStabA : IsStablePartition A qA)
    (hStabB : IsStablePartition B qB) :
    CompletedSim A B false ↔
    CompletedSim (QuotientLTS A qA hsurjA) (QuotientLTS B qB hsurjB) false :=
  completedSim_quotient_iff hsurjA hsurjB hStabA hStabB false

theorem completedSim_quotient_stutter_iff {S₁ S₂ Q₁ Q₂ L : Type}
    {A : LTS S₁ L} {B : LTS S₂ L}
    {qA : S₁ → Q₁} {qB : S₂ → Q₂}
    (hsurjA : ∀ x : Q₁, ∃ a : S₁, qA a = x)
    (hsurjB : ∀ y : Q₂, ∃ b : S₂, qB b = y)
    (hStabA : IsStablePartition A qA)
    (hStabB : IsStablePartition B qB) :
    CompletedSim A B true ↔
    CompletedSim (QuotientLTS A qA hsurjA) (QuotientLTS B qB hsurjB) true :=
  completedSim_quotient_iff hsurjA hsurjB hStabA hStabB true

/-! ## 5. Independent Positive Support & Negative Rank Certificate Soundness -/

/-- Explicit positive support certificate (matching `PositiveSupportCert`). -/
structure SupportCert (S₁ S₂ : Type) where
  inSupport : S₁ → S₂ → Prop
  initWit : S₁ → S₂
  stepWit : S₁ → S₂ → S₁ → S₂

/-- Independent verifier specification for `PositiveSupportCert`
(matching `verify_positive_support_cert`). -/
structure VerifySupportCert {S₁ S₂ L : Type} (A : LTS S₁ L) (B : LTS S₂ L)
    (allowStutter : Bool) (c : SupportCert S₁ S₂) : Prop where
  init_ok : ∀ a₀, A.init a₀ → B.init (c.initWit a₀) ∧ c.inSupport a₀ (c.initWit a₀)
  compat_ok : ∀ a b, c.inSupport a b → LocallyCompat A B a b
  step_ok : ∀ a b a', c.inSupport a b → A.step a a' →
    LegalMatch A B allowStutter a a' b (c.stepWit a b a') ∧ c.inSupport a' (c.stepWit a b a')

/-- **Positive Support Certificate Soundness (`verifySupportCert_sound`):** -/
theorem verifySupportCert_sound {S₁ S₂ L : Type} {A : LTS S₁ L} {B : LTS S₂ L}
    {allowStutter : Bool} {c : SupportCert S₁ S₂}
    (hv : VerifySupportCert A B allowStutter c) :
    CompletedSim A B allowStutter := by
  refine ⟨c.inSupport, ?_, hv.compat_ok, ?_⟩
  · intro a₀ ha₀
    exact ⟨c.initWit a₀, hv.init_ok a₀ ha₀⟩
  · intro a b a' hab haa'
    exact ⟨c.stepWit a b a', hv.step_ok a b a' hab haa'⟩

/-- Explicit negative rank certificate (matching `NegativeRankCert`). -/
structure RankCert (S₁ S₂ : Type) where
  failingInit : S₁
  inCert : S₁ → S₂ → Prop
  rank : S₁ → S₂ → Nat
  badNext : S₁ → S₂ → S₁

/-- Independent verifier specification for `NegativeRankCert`
(matching `verify_negative_rank_cert`). -/
structure VerifyRankCert {S₁ S₂ L : Type} (A : LTS S₁ L) (B : LTS S₂ L)
    (allowStutter : Bool) (c : RankCert S₁ S₂) : Prop where
  init_mem : A.init c.failingInit
  init_cover : ∀ b₀, B.init b₀ → LocallyCompat A B c.failingInit b₀ → c.inCert c.failingInit b₀
  bad_step : ∀ a b, c.inCert a b → A.step a (c.badNext a b)
  rank_descent : ∀ a b b', c.inCert a b →
    LegalMatch A B allowStutter a (c.badNext a b) b b' →
    LocallyCompat A B (c.badNext a b) b' →
    c.inCert (c.badNext a b) b' ∧ c.rank (c.badNext a b) b' < c.rank a b

/-- Strong induction helper: no pair present in a verified `RankCert` can belong to any
completed simulation relation `R`. -/
theorem rankCert_excludes_rel {S₁ S₂ L : Type} {A : LTS S₁ L} {B : LTS S₂ L}
    {allowStutter : Bool} {c : RankCert S₁ S₂}
    (hv : VerifyRankCert A B allowStutter c)
    {R : S₁ → S₂ → Prop} (hR : IsCompletedSim A B allowStutter R) :
    ∀ k a b, c.inCert a b → c.rank a b < k → ¬ R a b := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ hlt
    exact False.elim (Nat.not_lt_zero _ hlt)
  | succ k ih =>
    intro a b hmem hlt hab
    have hstep := hv.bad_step a b hmem
    rcases hR.sim a b (c.badNext a b) hab hstep with ⟨b', hmatch, hrel'⟩
    have hcomp' := hR.compat (c.badNext a b) b' hrel'
    rcases hv.rank_descent a b b' hmem hmatch hcomp' with ⟨hmem', hlt'⟩
    exact ih (c.badNext a b) b' hmem' (Nat.lt_of_lt_of_le hlt' (Nat.le_of_lt_succ hlt)) hrel'

/-- **Negative Rank Certificate Soundness (`verifyRankCert_sound`):**
A verified strictly monotone negative rank certificate proves `¬ CompletedSim A B allowStutter`. -/
theorem verifyRankCert_sound {S₁ S₂ L : Type} {A : LTS S₁ L} {B : LTS S₂ L}
    {allowStutter : Bool} {c : RankCert S₁ S₂}
    (hv : VerifyRankCert A B allowStutter c) :
    ¬ CompletedSim A B allowStutter := by
  rintro ⟨R, hR⟩
  rcases hR.init_cov c.failingInit hv.init_mem with ⟨b₀, hb₀, hrel₀⟩
  have hcomp₀ := hR.compat c.failingInit b₀ hrel₀
  have hmem₀ := hv.init_cover b₀ hb₀ hcomp₀
  exact rankCert_excludes_rel hv hR (c.rank c.failingInit b₀ + 1) c.failingInit b₀
    hmem₀ (Nat.lt_succ_self _) hrel₀

/-! ## 6. Non-Vacuity Counterexamples (Zero Premises) -/

/-- Weakened positive verifier that omits the completion/deadlock check `dead_A → dead_B`. -/
structure VerifySupportNoDeadlock {S₁ S₂ L : Type} (A : LTS S₁ L) (B : LTS S₂ L)
    (allowStutter : Bool) (c : SupportCert S₁ S₂) : Prop where
  init_ok : ∀ a₀, A.init a₀ → B.init (c.initWit a₀) ∧ c.inSupport a₀ (c.initWit a₀)
  lbl_ok : ∀ a b, c.inSupport a b → A.label a = B.label b
  step_ok : ∀ a b a', c.inSupport a b → A.step a a' →
    LegalMatch A B allowStutter a a' b (c.stepWit a b a') ∧ c.inSupport a' (c.stepWit a b a')

/-- **Counterexample 1 (`omitting_deadlock_breaks_completedSim`):**
A single deadlocked state `A` with label `0` and a single self-looping live state `B` with
label `0`: omitting the deadlock check admits a bogus positive support certificate, yet
`¬ CompletedSim A B false`! -/
theorem omitting_deadlock_breaks_completedSim :
    let A : LTS Unit Nat := { init := fun _ => True, step := fun _ _ => False, label := fun _ => 0 }
    let B : LTS Unit Nat := { init := fun _ => True, step := fun _ _ => True, label := fun _ => 0 }
    (∃ c, VerifySupportNoDeadlock A B false c) ∧ ¬ CompletedSim A B false := by
  dsimp only
  constructor
  · refine ⟨{ inSupport := fun _ _ => True, initWit := fun _ => (), stepWit := fun _ _ _ => () },
      ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ _ => rfl, fun _ _ _ _ h => False.elim h⟩⟩
  · rintro ⟨R, hR⟩
    rcases hR.init_cov () trivial with ⟨b₀, _, hab⟩
    have hdeadA : ∀ s' : Unit, ¬ False := fun _ h => h
    have hdeadB := (hR.compat () b₀ hab).2 hdeadA
    exact hdeadB () trivial

/-- Weakened negative rank verifier that relaxes strict descent `<` to non-strict `≤`. -/
structure VerifyWeakRankCert {S₁ S₂ L : Type} (A : LTS S₁ L) (B : LTS S₂ L)
    (allowStutter : Bool) (c : RankCert S₁ S₂) : Prop where
  init_mem : A.init c.failingInit
  init_cover : ∀ b₀, B.init b₀ → LocallyCompat A B c.failingInit b₀ → c.inCert c.failingInit b₀
  bad_step : ∀ a b, c.inCert a b → A.step a (c.badNext a b)
  rank_weak : ∀ a b b', c.inCert a b →
    LegalMatch A B allowStutter a (c.badNext a b) b b' →
    LocallyCompat A B (c.badNext a b) b' →
    c.inCert (c.badNext a b) b' ∧ c.rank (c.badNext a b) b' ≤ c.rank a b

/-- **Counterexample 2 (`non_monotone_rank_breaks_rankCert`):**
On identical 1-state self-loop systems `A = B`, relaxing strict rank descent `<` to `≤`
lets a circular rank-0 certificate falsely refute `CompletedSim A B false`, even though
`CompletedSim A B false` holds! -/
theorem non_monotone_rank_breaks_rankCert :
    let M : LTS Unit Nat := { init := fun _ => True, step := fun _ _ => True, label := fun _ => 0 }
    (∃ c, VerifyWeakRankCert M M false c) ∧ CompletedSim M M false := by
  dsimp only
  constructor
  · let cert : RankCert Unit Unit :=
      { failingInit := (), inCert := fun _ _ => True, rank := fun _ _ => 0,
        badNext := fun _ _ => () }
    refine ⟨cert, ⟨trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
      fun _ _ _ _ _ _ => ⟨trivial, Nat.le_refl 0⟩⟩⟩
  · refine ⟨fun _ _ => True, ⟨fun _ _ => ⟨(), trivial, trivial⟩,
      fun _ _ _ => ⟨rfl, fun h => h⟩,
      fun _ _ _ _ _ => ⟨(), Or.inl trivial, trivial⟩⟩⟩

/-- **Counterexample 3 (`live_initial_hml_bug_counterexample`):**
Two states `false` (live, self-looping) and `true` (deadlocked) sharing observable label `0`:
the old live initial predicate `.lbl 0` holds on BOTH states (failing to distinguish them),
whereas our fixed predicate `initLiveFormula 0 = .and (.lbl 0) (.neg .deadlock)` holds on the
live state and fails on the deadlocked state! -/
theorem live_initial_hml_bug_counterexample :
    let M : LTS Bool Nat :=
      { init := fun _ => True,
        step := fun s s' => s = false ∧ s' = false,
        label := fun _ => 0 }
    (evalHml M (.lbl 0) false ∧ evalHml M (.lbl 0) true) ∧
    (evalHml M (initLiveFormula 0) false ∧ ¬ evalHml M (initLiveFormula 0) true) := by
  dsimp only [evalHml, initLiveFormula, LTS.dead]
  refine ⟨⟨rfl, rfl⟩, ⟨⟨rfl, fun h => h false ⟨rfl, rfl⟩⟩, fun h => h.2 (fun _ hst => Bool.noConfusion hst.1)⟩⟩

end TypedTLA
