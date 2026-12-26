import TypedTLA.Temporal
import TypedTLA.Fixpoint
import TypedTLA.Refinement
import TypedTLA.Branching

/-!
# Typed TLA: Temporal Quantification (`\EE`, `\AA`) and While-Plus (`-+->` / `guarantees`)

Formalizes the semantics and reductions for RFD0027 under the hypotheses below.

1. **Stuttering-Equivalence Equivalence Relation (`stutterEquiv_iff_canon_eq`):**
   Constructs the canonical stutter-free behavior `canon σ` (`♮σ`), proving
   `StutterEquiv σ₁ σ₂ ↔ canon σ₁ = canon σ₂`, hence reflexivity, symmetry, and transitivity.
2. **Finite Prefixes, Safety Closure, and `guarantees` (`-+->`, Abadi & Lamport 1995):**
   - `PrefixAgree`, `PrefExt`, `SafetyClosure` (`C(P)`), `IsSafety`, and `Guarantees` (`F -+-> G`).
   - Characterizes observed prefixes with a fair suffix, keeping contract witnesses unrestricted.
   - Proves `safetyClosure_idempotent`, `guarantees_isSafety`, `guarantees_eq_closures`,
     `guarantees_implies_closure_imp`, the **Abadi–Lamport Composition Theorem**
     (`guarantees_composition`), and **stuttering invariance** (`guarantees_stutter_invariant`).
3. **1-Bit `env_ok` Monitor for Safety `guarantees` (`safety_guarantees_iff_monitor`):**
   - For safety specifications `SafetySpec InitE StepE` and `SafetySpec InitM StepM`,
     proves `Guarantees (SafetySpec InitE StepE) (SafetySpec InitM StepM) σ ↔ MonitorHolds ... σ`.
   - Proves `safetySpec_with_inv_iff` (folding state invariants into `(Init, Step)`),
     `envOk_stutter_step` (stutter-idempotence of `env_ok`, so BFS needs no synthetic stutter
     edges), and `guarantees_strict_vs_imp_witness` (`-+->` is strictly stronger than `⇒`).
4. **Finite-Domain Temporal Quantification (`\EE x: T . F` and `\AA x: T . F`):**
   - `Fintype T` typeclass (zero external dependencies) with standard instances and bridge to
     `FiniteStates`.
   - Stuttering-closed TLA+ `existsVar` (`\EE x: T . F`) and `forallVar` (`\AA x: T . F`),
     plus synchronous `existsVarSync` / `forallVarSync`, duality `forallVar_iff_neg_existsVar_neg`,
     and stuttering invariance.
5. **König's Lemma & On-the-Fly Belief-Set Subset Tracking (`safety_existsVar_iff_belief_nonempty`):**
   - Proves `konig_lemma` for finite branching over `[Fintype T]`.
   - Defines `beliefInit`, `beliefStep`, `beliefAt` (with hidden-step closure `StutterReach`)
     and proves `beliefStep_stutter_idempotent` and **both directions** of
     `safety_existsVar_iff_belief_nonempty` (completeness and soundness via König's Lemma +
     finite hidden-chain splicing), plus the synchronous version
     `safety_existsVarSync_iff_beliefSync_nonempty` and a finite-domain prophecy witness
     `prophecy_existsVar_witness`.
6. **Universal Quantification & Product-Graph Equivalence (`forallVar_iff_product`):**
   - Proves checking `forallVar F` over `(M, Fair)` equals checking `F` on all behaviors of the
     `S × T` product system `ProdInit M` / `ProdNext M` under lifted stuttering-invariant `Fair`.
7. **Phase 2 Engine Constructions (`automata.rs`, `guarantees.rs`, `exists_var.rs`):**
   - **Live-Graph Pruning & Per-SCC Degeneralization (`live_prune_preserves_language`,
     `gba_live_prune_preserves_language`, `tnba_live_prune_preserves_language`,
     `gba_degen_preserves_language`, `gba_scc_degen_preserves_language`):**
     Proves SCC stabilization (`run_eventually_in_scc`), live-state reachability exactness
     (`nba_isLive_iff_canReachAccCycle`), exact language preservation under live pruning, and
     exactness of standard and per-SCC counter degeneralization.
   - **General LTL `guarantees` Safety-Closure Automaton (`safetyClosureAut_prefix_iff`,
     `safetyClosureAut_accepts_iff`, `guarantees_general_ltl_iff`,
     `guarantees_general_ltl_bfs_iff`, `guarantees_liveness_decomp_iff`):**
     Proves that the live-pruned powerset automaton `SafetyClosureAut` decides `PrefExt` and
     `SafetyClosure`, reducing general LTL `guarantees(F, G)` to powerset-DFA monitoring.
   - **NBA Projection & Stuttering Closure (`stutterEquiv_common_refinement`,
     `projNba_accepts_iff_stutterRefines_witness`, `projNba_accepts_iff_exists_witness`):**
     Proves that lifting hidden domain `T` into `Q × T` with hidden-only stuttering closure
     `HiddenReach` yields a transition-based NBA exact for stuttering-closed `\EE x : T . F`.
   - **Weak Büchi Complementation (`miyano_hayashi_weak_complement_iff`):**
     Proves soundness and completeness of Miyano–Hayashi subset-pair `(S_set, O_set)`
     complementation for weak finite-state NBAs.
   - **Rank-Based Büchi Complementation & Tight Bound (`kv_ranking_sound`,
     `kv_ranking_breakpoint_iff`, `all_out_acc_even_rank_sound`, `all_out_acc_even_rank_iff`,
     `kv_ranking_complete_tight`, `kv_ranking_complete_cyclic_scc`,
     `kv_ranking_complete_nonAcc`, `kv_ranking_complete`):**
     Proves soundness, operational breakpoint equivalence, `all_out_acc` even-rank clamping
     soundness & completeness, and Kupferman–Vardi completeness with the tight cyclic-SCC
     bound `r_max = 2 * m`.
-/

namespace TypedTLA

open Classical

/-! ## Part 0: Canonical Stutter-Free Behavior (`♮σ`) and `StutterEquiv` Equivalence -/

/-- Counts the number of state changes along `σ` up to index `i`. -/
noncomputable def changeCount {S : Type} (σ : Behavior S) : Nat → Nat
  | 0 => 0
  | i + 1 => changeCount σ i + if σ (i + 1) = σ i then 0 else 1

private theorem changeCount_mono {S : Type} (σ : Behavior S) :
    ∀ {i j}, i ≤ j → changeCount σ i ≤ changeCount σ j := by
  intro i j hij
  induction hij with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one]
    simp only [changeCount]
    split <;> omega

private theorem changeCount_step {S : Type} (σ : Behavior S) (i : Nat) :
    changeCount σ (i + 1) = changeCount σ i ∨
    changeCount σ (i + 1) = changeCount σ i + 1 := by
  simp only [changeCount]
  by_cases h : σ (i + 1) = σ i
  · left; simp [h]
  · right; simp [h]

private theorem changeCount_eq_implies_eq {S : Type} (σ : Behavior S) :
    ∀ {i j}, changeCount σ i = changeCount σ j → σ i = σ j := by
  have hle : ∀ {i j}, i ≤ j → changeCount σ i = changeCount σ j → σ i = σ j := by
    intro i j hij
    induction hij with
    | refl => intro _; rfl
    | @step m him ih =>
      intro heq
      rw [Nat.succ_eq_add_one] at heq ⊢
      have hmono : changeCount σ i ≤ changeCount σ m := changeCount_mono σ him
      simp only [changeCount] at heq
      by_cases hst : σ (m + 1) = σ m
      · rw [hst]
        apply ih
        simp only [hst, ↓reduceIte] at heq
        omega
      · simp only [hst, ↓reduceIte] at heq
        omega
  intro i j heq
  by_cases hij : i ≤ j
  · exact hle hij heq
  · exact (hle (Nat.le_of_not_ge hij) heq.symm).symm

private theorem changeCount_surj_below {S : Type} (σ : Behavior S) :
    ∀ {i n}, n ≤ changeCount σ i → ∃ j, j ≤ i ∧ changeCount σ j = n := by
  intro i
  induction i with
  | zero =>
    intro n hn
    simp only [changeCount] at hn
    exact ⟨0, Nat.le_refl 0, by simp [changeCount]; omega⟩
  | succ m ih =>
    intro n hn
    by_cases hprev : n ≤ changeCount σ m
    · rcases ih hprev with ⟨j, hjm, hj⟩
      exact ⟨j, Nat.le_succ_of_le hjm, hj⟩
    · rcases changeCount_step σ m with hs | hs
      · omega
      · exact ⟨m + 1, Nat.le_refl _, by omega⟩

private theorem changeCount_bounded_has_max {S : Type} (σ : Behavior S)
    (hBnd : ¬ ∀ n, ∃ i, n ≤ changeCount σ i) :
    ∃ M i₀, changeCount σ i₀ = M ∧ ∀ j, changeCount σ j ≤ M := by
  rcases Classical.not_forall.mp hBnd with ⟨U, hU⟩
  have hlt : ∀ j, changeCount σ j < U := by
    intro j
    exact Classical.byContradiction fun hge => hU ⟨j, Nat.le_of_not_lt hge⟩
  -- Strong induction on an upper bound `B` with `∀ j, changeCount σ j ≤ B`.
  suffices ∀ B, (∀ j, changeCount σ j ≤ B) →
      ∃ M i₀, changeCount σ i₀ = M ∧ ∀ j, changeCount σ j ≤ M by
    exact this U (fun j => Nat.le_of_lt (hlt j))
  intro B
  induction B with
  | zero =>
    intro hle
    exact ⟨0, 0, rfl, hle⟩
  | succ b ih =>
    intro hle
    by_cases hhit : ∃ i₀, changeCount σ i₀ = b + 1
    · rcases hhit with ⟨i₀, hi₀⟩
      exact ⟨b + 1, i₀, hi₀, hle⟩
    · apply ih
      intro j
      have hj := hle j
      by_cases heq : changeCount σ j = b + 1
      · exact False.elim (hhit ⟨j, heq⟩)
      · omega

/-- Canonical stutter-free behavior `♮σ`: compresses all finite stuttering runs and keeps
any infinite constant tail as an infinite tail. -/
noncomputable def canon {S : Type} (σ : Behavior S) (n : Nat) : S :=
  if h : ∃ i, changeCount σ i = n then
    σ (Classical.choose h)
  else
    if hb : ¬ ∀ m, ∃ i, m ≤ changeCount σ i then
      σ (Classical.choose (Classical.choose_spec (changeCount_bounded_has_max σ hb)))
    else
      σ 0

private theorem canon_at_changeCount {S : Type} (σ : Behavior S) (i : Nat) :
    canon σ (changeCount σ i) = σ i := by
  have hex : ∃ j, changeCount σ j = changeCount σ i := ⟨i, rfl⟩
  simp only [canon, hex, ↓reduceDIte]
  exact changeCount_eq_implies_eq σ (Classical.choose_spec hex)

private theorem canon_of_not_hit {S : Type} (σ : Behavior S) (n : Nat)
    (hno : ¬ ∃ i, changeCount σ i = n) (hb : ¬ ∀ m, ∃ i, m ≤ changeCount σ i) :
    canon σ n = σ (Classical.choose (Classical.choose_spec (changeCount_bounded_has_max σ hb))) := by
  simp only [canon, hno, ↓reduceDIte]
  split
  · rfl
  · rename_i h; exact False.elim (h hb)

private theorem stutterRefines_canon {S : Type} (σ : Behavior S) :
    StutterRefines σ (canon σ) := by
  by_cases hunb : ∀ n, ∃ i, n ≤ changeCount σ i
  · refine ⟨changeCount σ, ⟨rfl, changeCount_step σ, hunb⟩, fun i => ?_⟩
    exact (canon_at_changeCount σ i).symm
  · have hmax := changeCount_bounded_has_max σ hunb
    let M := Classical.choose hmax
    let i₀ := Classical.choose (Classical.choose_spec hmax)
    have hi₀ : changeCount σ i₀ = M ∧ ∀ j, changeCount σ j ≤ M :=
      Classical.choose_spec (Classical.choose_spec hmax)
    let f : Nat → Nat := fun i => if i ≤ i₀ then changeCount σ i else M + (i - i₀)
    have hf : StutterMap f := by
      refine ⟨by simp [f, changeCount], ?_, ?_⟩
      · intro i
        by_cases hlt : i < i₀
        · have h1 : i ≤ i₀ := Nat.le_of_lt hlt
          have h2 : i + 1 ≤ i₀ := hlt
          simp only [f, h1, h2, ↓reduceIte]
          exact changeCount_step σ i
        · by_cases heq : i = i₀
          · subst heq
            right
            have hnot : ¬ (i₀ + 1 ≤ i₀) := by omega
            simp only [f, Nat.le_refl, ↓reduceIte, hnot, hi₀.1]
            omega
          · right
            have h1 : ¬ (i ≤ i₀) := by omega
            have h2 : ¬ (i + 1 ≤ i₀) := by omega
            simp only [f, h1, h2, ↓reduceIte]
            omega
      · intro n
        refine ⟨i₀ + n, ?_⟩
        by_cases hn : n = 0
        · subst hn; simp [f, hi₀.1]
        · have hgt : ¬ (i₀ + n ≤ i₀) := by omega
          simp only [f, hgt, ↓reduceIte]
          omega
    refine ⟨f, hf, fun i => ?_⟩
    by_cases hle : i ≤ i₀
    · simp only [f, hle, ↓reduceIte]
      exact (canon_at_changeCount σ i).symm
    · have hgt : M < M + (i - i₀) := by omega
      have hno : ¬ ∃ j, changeCount σ j = M + (i - i₀) := by
        rintro ⟨j, hj⟩
        have := hi₀.2 j
        omega
      simp only [f, hle, ↓reduceIte, canon, hno, ↓reduceDIte, hunb]
      have hci : changeCount σ i = M := by
        have h1 : M ≤ changeCount σ i := hi₀.1 ▸ changeCount_mono σ (by omega)
        have h2 : changeCount σ i ≤ M := hi₀.2 i
        omega
      exact changeCount_eq_implies_eq σ (hci.trans hi₀.1.symm)

private theorem stutterRefines_changeCount {S : Type} {σ₁ σ₂ : Behavior S} {f : Nat → Nat}
    (hf : StutterMap f) (hEq : ∀ i, σ₁ i = σ₂ (f i)) :
    ∀ i, changeCount σ₁ i = changeCount σ₂ (f i) := by
  intro i
  induction i with
  | zero => rw [hf.zero]; rfl
  | succ m ih =>
    simp only [changeCount]
    rw [ih, hEq (m + 1), hEq m]
    rcases hf.step m with hs | hs
    · rw [hs]; simp
    · rw [hs]; rfl

private theorem stutterRefines_canon_eq {S : Type} {σ₁ σ₂ : Behavior S}
    (h : StutterRefines σ₁ σ₂) : canon σ₁ = canon σ₂ := by
  rcases h with ⟨f, hf, hEq⟩
  have hcc := stutterRefines_changeCount hf hEq
  funext n
  have hexIff : (∃ i, changeCount σ₁ i = n) ↔ (∃ j, changeCount σ₂ j = n) := by
    constructor
    · rintro ⟨i, hi⟩; exact ⟨f i, by rw [← hcc i, hi]⟩
    · rintro ⟨j, hj⟩
      rcases hf.surj j with ⟨i, rfl⟩
      exact ⟨i, by rw [hcc i, hj]⟩
  by_cases hex1 : ∃ i, changeCount σ₁ i = n
  · have hex2 : ∃ j, changeCount σ₂ j = n := hexIff.mp hex1
    simp only [canon, hex1, hex2, ↓reduceDIte]
    have h1 := Classical.choose_spec hex1
    have h2 := Classical.choose_spec hex2
    rw [hEq (Classical.choose hex1)]
    apply changeCount_eq_implies_eq σ₂
    rw [← hcc (Classical.choose hex1), h1, h2]
  · have hex2 : ¬ ∃ j, changeCount σ₂ j = n := fun h2 => hex1 (hexIff.mpr h2)
    have hunbIff : (∀ m, ∃ i, m ≤ changeCount σ₁ i) ↔ (∀ m, ∃ j, m ≤ changeCount σ₂ j) := by
      constructor
      · intro h1 m; rcases h1 m with ⟨i, hi⟩; exact ⟨f i, by rw [← hcc i]; exact hi⟩
      · intro h2 m
        rcases h2 m with ⟨j, hj⟩
        rcases hf.surj j with ⟨i, rfl⟩
        exact ⟨i, by rw [hcc i]; exact hj⟩
    have hb1 : ¬ ∀ m, ∃ i, m ≤ changeCount σ₁ i := by
      intro hunb
      rcases hunb n with ⟨i, hi⟩
      rcases changeCount_surj_below σ₁ hi with ⟨j, _, hj⟩
      exact hex1 ⟨j, hj⟩
    have hb2 : ¬ ∀ m, ∃ j, m ≤ changeCount σ₂ j := fun h2 => hb1 (hunbIff.mpr h2)
    rw [canon_of_not_hit σ₁ n hex1 hb1, canon_of_not_hit σ₂ n hex2 hb2]
    generalize hspec1 : Classical.choose (Classical.choose_spec (changeCount_bounded_has_max σ₁ hb1)) = i1
    generalize hspec2 : Classical.choose (Classical.choose_spec (changeCount_bounded_has_max σ₂ hb2)) = i2
    have hi1 := Classical.choose_spec (Classical.choose_spec (changeCount_bounded_has_max σ₁ hb1))
    have hi2 := Classical.choose_spec (Classical.choose_spec (changeCount_bounded_has_max σ₂ hb2))
    rw [hspec1] at hi1
    rw [hspec2] at hi2
    have hm1 : changeCount σ₂ (f i1) ≤ changeCount σ₂ i2 := by
      have hle := hi2.2 (f i1)
      rw [hi2.1]; exact hle
    have hm2 : changeCount σ₂ i2 ≤ changeCount σ₂ (f i1) := by
      rcases hf.surj i2 with ⟨k, hk⟩
      have hle := hi1.2 k
      rw [← hi1.1, hcc k, hk, hcc i1] at hle
      exact hle
    rw [hEq i1]
    exact changeCount_eq_implies_eq σ₂ (by omega)

/-- **Canonical characterization of stuttering equivalence (`stutterEquiv_iff_canon_eq`):**
Two behaviors are stuttering-equivalent iff they have the same canonical stutter-free form `♮σ`. -/
theorem stutterEquiv_iff_canon_eq {S : Type} (σ₁ σ₂ : Behavior S) :
    StutterEquiv σ₁ σ₂ ↔ canon σ₁ = canon σ₂ := by
  constructor
  · rintro ⟨τ, h1, h2⟩
    rw [stutterRefines_canon_eq h1, stutterRefines_canon_eq h2]
  · intro heq
    refine ⟨canon σ₁, stutterRefines_canon σ₁, ?_⟩
    rw [heq]
    exact stutterRefines_canon σ₂

theorem StutterEquiv.refl {S : Type} (σ : Behavior S) : StutterEquiv σ σ :=
  (stutterEquiv_iff_canon_eq σ σ).mpr rfl

theorem StutterEquiv.symm {S : Type} {σ₁ σ₂ : Behavior S} (h : StutterEquiv σ₁ σ₂) :
    StutterEquiv σ₂ σ₁ :=
  (stutterEquiv_iff_canon_eq σ₂ σ₁).mpr ((stutterEquiv_iff_canon_eq σ₁ σ₂).mp h).symm

theorem StutterEquiv.trans {S : Type} {σ₁ σ₂ σ₃ : Behavior S}
    (h12 : StutterEquiv σ₁ σ₂) (h23 : StutterEquiv σ₂ σ₃) : StutterEquiv σ₁ σ₃ :=
  (stutterEquiv_iff_canon_eq σ₁ σ₃).mpr
    (((stutterEquiv_iff_canon_eq σ₁ σ₂).mp h12).trans
     ((stutterEquiv_iff_canon_eq σ₂ σ₃).mp h23))

/-- A behavior property `P : Behavior S → Prop` is stuttering-invariant. -/
def StutterInv {S : Type} (P : Behavior S → Prop) : Prop :=
  ∀ σ₁ σ₂, StutterEquiv σ₁ σ₂ → (P σ₁ ↔ P σ₂)

theorem stutterRefines_to_equiv {S : Type} {σ₁ σ₂ : Behavior S}
    (h : StutterRefines σ₁ σ₂) : StutterEquiv σ₁ σ₂ :=
  (stutterEquiv_iff_canon_eq σ₁ σ₂).mpr (stutterRefines_canon_eq h)

/-! ## Part 1: Finite Prefixes, Safety Closure `C(P)`, and `Guarantees` (`-+->`)

Implements Abadi & Lamport (1995, *Conjoining Specifications*, TOPLAS 17(3)):
- `PrefixAgree σ τ n`: `σ` and `τ` agree on the `n`-state prefix `0, 1, ..., n-1`
  (empty prefix when `n = 0`).
- `PrefExt P σ n`: the `n`-state prefix of `σ` extends to an infinite behavior in `P`.
- `SafetyClosure P σ` (`C(P)`): every finite prefix of `σ` extends to a behavior in `P`.
- `Guarantees F G σ` (`F -+-> G`): for every `n : Nat`, if the `n`-state prefix of `σ`
  extends to `F`, then the `(n + 1)`-state prefix of `σ` extends to `G`.
-/

/-- Two behaviors agree on their prefix of length `n` (`σ 0..n-1 = τ 0..n-1`). -/
def PrefixAgree {S : Type} (σ τ : Behavior S) (n : Nat) : Prop :=
  ∀ i, i < n → σ i = τ i

/-- The `n`-state prefix of `σ` can be extended to an infinite behavior satisfying `P`. -/
def PrefExt {S : Type} (P : Behavior S → Prop) (σ : Behavior S) (n : Nat) : Prop :=
  ∃ τ : Behavior S, PrefixAgree σ τ n ∧ P τ

/-- The safety closure `C(P)` of a temporal property `P`: every finite prefix extends to `P`. -/
def SafetyClosure {S : Type} (P : Behavior S → Prop) (σ : Behavior S) : Prop :=
  ∀ n : Nat, PrefExt P σ n

/-- A temporal property `P` is a safety property iff it equals its safety closure (`C(P) ⊆ P`). -/
def IsSafety {S : Type} (P : Behavior S → Prop) : Prop :=
  ∀ σ, SafetyClosure P σ → P σ

/-- Abadi–Lamport while-plus (`F -+-> G` / `guarantees(F, G)`):
`G` holds at least one step longer than `F` along every finite prefix. -/
def Guarantees {S : Type} (F G : Behavior S → Prop) (σ : Behavior S) : Prop :=
  ∀ n : Nat, PrefExt F σ n → PrefExt G σ (n + 1)

/-- Restricting or enlarging the set of allowed continuations bounds
    prefix extensibility in the same direction, even at the empty prefix. -/
theorem prefExt_of_subset {S : Type} {P Q : Behavior S → Prop}
    (sub : ∀ τ, P τ → Q τ) (σ : Behavior S) (n : Nat) :
    PrefExt P σ n → PrefExt Q σ n :=
  fun ⟨τ, agree, h⟩ => ⟨τ, agree, sub τ h⟩

/-- A pass needs an upper bound on F and a lower bound on G. Initially
    F has read no letters and G has read the first observed state. Each
    subsequent check keeps G one letter ahead. -/
theorem guarantees_of_prefix_bounds {S : Type} {F G : Behavior S → Prop} {σ : Behavior S}
    {upperF lowerG : Nat → Prop}
    (hF : ∀ n, PrefExt F σ n → upperF n) (hG : ∀ n, lowerG n → PrefExt G σ n)
    (initial : upperF 0 → lowerG 1) (step : ∀ n, upperF (n + 1) → lowerG (n + 2)) :
    Guarantees F G σ := by
  intro n h
  apply hG
  cases n with
  | zero => exact initial (hF 0 h)
  | succ n => exact step n (hF (n + 1) h)

/-- A counterexample needs the opposite bounds at a single observed
    prefix. At n = 0 the F witness may start outside the model graph. -/
theorem not_guarantees_of_prefix_bounds {S : Type} {F G : Behavior S → Prop} {σ : Behavior S}
    {lowerF upperG : Nat → Prop}
    (hF : ∀ n, lowerF n → PrefExt F σ n) (hG : ∀ n, PrefExt G σ n → upperG n)
    (n : Nat) (possible : lowerF n) (impossible : ¬ upperG (n + 1)) :
    ¬ Guarantees F G σ :=
  fun h => impossible (hG (n + 1) (h n (hF n possible)))

/-- A finite observation lies on a fair model behavior exactly when its
    steps are legal and its endpoint admits a fair suffix. The suffix can
    replace the unobserved tail even when the supplied behavior is unfair. -/
theorem fair_prefix_iff {S : Type} (M : TransitionSystem S)
    (fair : List (Behavior S → Prop)) (hShift : ∀ f ∈ fair, ShiftFair f)
    (s : S) (σ : Behavior S) (n : Nat) :
    PrefExt (FairValid M fair s) σ (n + 1) ↔
      σ 0 = s ∧ (∀ i, i < n → M.next (σ i) (σ (i + 1)) ∨ σ (i + 1) = σ i) ∧
      FairState M fair (σ n) := by
  constructor
  · rintro ⟨τ, agree, hv, hf⟩
    refine ⟨(agree 0 (by omega)).trans hv.1, ?_, ?_⟩
    · intro i hi
      rw [agree i (by omega), agree (i + 1) (by omega)]
      exact hv.2 i
    · rw [agree n (by omega)]
      exact ⟨τ.drop n, validFrom_drop hv n, fun f h => (hShift f h).1 τ n (hf f h)⟩
  · rintro ⟨rfl, steps, suffix⟩
    induction n generalizing σ with
    | zero =>
      rcases suffix with ⟨τ, hv, hf⟩
      refine ⟨τ, ?_, hv, hf⟩
      intro i hi
      have : i = 0 := by omega
      exact this ▸ hv.1.symm
    | succ n ih =>
      rcases ih (fun i => σ (i + 1)) (fun i hi => steps (i + 1) (by omega)) suffix with
        ⟨τ, agree, hv, hf⟩
      refine ⟨consBehavior (σ 0) τ, ?_, validFrom_cons (steps 0 (by omega)) hv,
        fun f h => (hShift f h).2 _ τ (hf f h)⟩
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact agree i (by omega)

/-- Fairness restricts the prefixes presented to the monitor. Witnesses
    for F and G still range over all typed behaviors, including behaviors
    that leave the model. At n = 0 the environment prefix is empty. -/
theorem guarantees_on_fair_paths_iff {S : Type} (M : TransitionSystem S)
    (fair : List (Behavior S → Prop)) (hShift : ∀ f ∈ fair, ShiftFair f)
    (s : S) (F G : Behavior S → Prop) :
    (∀ σ, FairValid M fair s σ → Guarantees F G σ) ↔
      ∀ (σ : Behavior S) (n : Nat), σ 0 = s →
        (∀ i, i < n → M.next (σ i) (σ (i + 1)) ∨ σ (i + 1) = σ i) →
        FairState M fair (σ n) → PrefExt F σ n → PrefExt G σ (n + 1) := by
  constructor
  · intro h σ n init steps suffix hF
    rcases (fair_prefix_iff M fair hShift s σ n).mpr ⟨init, steps, suffix⟩ with ⟨τ, ag, hv⟩
    rcases hF with ⟨ρ, a, hρ⟩
    have hFτ : PrefExt F τ n :=
      ⟨ρ, fun i hi => (ag i (by omega)).symm.trans (a i hi), hρ⟩
    rcases h τ hv n hFτ with ⟨υ, a', hυ⟩
    exact ⟨υ, fun i hi => (ag i hi).trans (a' i hi), hυ⟩
  · intro h σ hv n
    have pref : PrefExt (FairValid M fair s) σ (n + 1) := ⟨σ, fun _ _ => rfl, hv⟩
    rcases (fair_prefix_iff M fair hShift s σ n).mp pref with ⟨init, steps, suffix⟩
    exact h σ n init steps suffix

theorem prefExt_anti {S : Type} {P : Behavior S → Prop} {σ : Behavior S} {m n : Nat}
    (hmn : m ≤ n) (h : PrefExt P σ n) : PrefExt P σ m := by
  rcases h with ⟨τ, hAg, hP⟩
  exact ⟨τ, fun i hi => hAg i (Nat.lt_of_lt_of_le hi hmn), hP⟩

theorem safetyClosure_extensive {S : Type} {P : Behavior S → Prop} {σ : Behavior S}
    (h : P σ) : SafetyClosure P σ :=
  fun _ => ⟨σ, fun _ _ => rfl, h⟩

theorem prefExt_safetyClosure_iff {S : Type} (P : Behavior S → Prop) (σ : Behavior S) (n : Nat) :
    PrefExt (SafetyClosure P) σ n ↔ PrefExt P σ n := by
  constructor
  · rintro ⟨τ, hAg, hCl⟩
    rcases hCl n with ⟨ρ, hAg2, hP⟩
    exact ⟨ρ, fun i hi => (hAg i hi).trans (hAg2 i hi), hP⟩
  · rintro ⟨τ, hAg, hP⟩
    exact ⟨τ, hAg, safetyClosure_extensive hP⟩

/-- Safety closure is idempotent: `C(C(P)) ≡ C(P)`. -/
theorem safetyClosure_idempotent {S : Type} (P : Behavior S → Prop) (σ : Behavior S) :
    SafetyClosure (SafetyClosure P) σ ↔ SafetyClosure P σ := by
  constructor
  · intro h n; exact (prefExt_safetyClosure_iff P σ n).mp (h n)
  · exact safetyClosure_extensive

/-- `F -+-> G` is always a safety property, even for arbitrary liveness properties `F` and `G`. -/
theorem guarantees_isSafety {S : Type} (F G : Behavior S → Prop) :
    IsSafety (Guarantees F G) := by
  intro σ hCl n hFn
  rcases hCl (n + 1) with ⟨τ, hAg, hGuar⟩
  have hFτ : PrefExt F τ n := by
    rcases hFn with ⟨ρ, hAgρ, hFρ⟩
    exact ⟨ρ, fun i hi => (hAg i (Nat.lt_succ_of_lt hi)).symm.trans (hAgρ i hi), hFρ⟩
  rcases hGuar n hFτ with ⟨ρ, hAgρ, hGρ⟩
  exact ⟨ρ, fun i hi => (hAg i hi).trans (hAgρ i hi), hGρ⟩

/-- `F -+-> G` depends solely on the safety closures `C(F)` and `C(G)`. -/
theorem guarantees_eq_closures {S : Type} (F G : Behavior S → Prop) (σ : Behavior S) :
    Guarantees F G σ ↔ Guarantees (SafetyClosure F) (SafetyClosure G) σ := by
  simp only [Guarantees, prefExt_safetyClosure_iff]

/-- `F -+-> G` implies `C(F) ⇒ C(G)`. -/
theorem guarantees_implies_closure_imp {S : Type} {F G : Behavior S → Prop} {σ : Behavior S}
    (h : Guarantees F G σ) (hF : SafetyClosure F σ) : SafetyClosure G σ := by
  intro n
  cases n with
  | zero => exact prefExt_anti (Nat.zero_le 1) (h 0 (hF 0))
  | succ k => exact h k (hF k)

/-- **Abadi–Lamport Composition Theorem (`guarantees_composition`):**
Circular assume-guarantee reasoning with `-+->` is sound without circularity:
if `F` and `G` are satisfiable and both `F -+-> G` and `G -+-> F` hold on `σ`,
then `σ` satisfies `C(F) ∧ C(G)`. -/
theorem guarantees_composition {S : Type} {F G : Behavior S → Prop} {σ : Behavior S}
    (hFsat : ∃ τ, F τ) (hGsat : ∃ τ, G τ)
    (hFG : Guarantees F G σ) (hGF : Guarantees G F σ) :
    SafetyClosure F σ ∧ SafetyClosure G σ := by
  have hBoth : ∀ n, PrefExt F σ n ∧ PrefExt G σ n := by
    intro n
    induction n with
    | zero =>
      rcases hFsat with ⟨τF, hτF⟩
      rcases hGsat with ⟨τG, hτG⟩
      exact ⟨⟨τF, fun _ hi => by omega, hτF⟩, ⟨τG, fun _ hi => by omega, hτG⟩⟩
    | succ k ih =>
      exact ⟨hGF k ih.2, hFG k ih.1⟩
  exact ⟨fun n => (hBoth n).1, fun n => (hBoth n).2⟩

/-- Helper: collapsing stuttering steps in the prefix `0..m` of `τ` via `StutterMap f`. -/
private theorem collapse_prefix_stutters {S : Type} {σ₁ σ₂ τ : Behavior S} {f : Nat → Nat}
    (hf : StutterMap f) (hEq : ∀ i, σ₁ i = σ₂ (f i))
    (m : Nat) (hAg : ∀ r, r ≤ m → τ r = σ₁ r) :
    ∃ τ' : Behavior S, StutterRefines τ τ' ∧ ∀ j, j ≤ f m → τ' j = σ₂ j := by
  let k := f m
  let τ' : Behavior S := fun j => if j ≤ k then σ₂ j else τ (m + (j - k))
  let h : Nat → Nat := fun r => if r ≤ m then f r else k + (r - m)
  have hh : StutterMap h := by
    refine ⟨by simp [h, hf.zero], ?_, ?_⟩
    · intro r
      by_cases hlt : r < m
      · have h1 : r ≤ m := Nat.le_of_lt hlt
        have h2 : r + 1 ≤ m := hlt
        simp only [h, h1, h2, ↓reduceIte]
        exact hf.step r
      · by_cases heq : r = m
        · subst heq
          right
          simp only [h, Nat.le_refl, ↓reduceIte, show ¬ (r + 1 ≤ r) by omega, k]
          omega
        · right
          have h1 : ¬ (r ≤ m) := by omega
          have h2 : ¬ (r + 1 ≤ m) := by omega
          simp only [h, h1, h2, ↓reduceIte]
          omega
    · intro n
      refine ⟨m + n, ?_⟩
      by_cases hn : n = 0
      · subst hn; simp [h]
      · have hgt : ¬ (m + n ≤ m) := by omega
        simp only [h, hgt, ↓reduceIte]
        omega
  refine ⟨τ', ⟨h, hh, fun r => ?_⟩, fun j hj => by simp [τ', k, hj]⟩
  by_cases hr : r ≤ m
  · have hfr : f r ≤ k := hf.mono hr
    simp only [h, hr, ↓reduceIte, τ', hfr]
    rw [hAg r hr, hEq r]
  · have hgt : ¬ (k + (r - m) ≤ k) := by omega
    simp only [h, hr, ↓reduceIte, τ', hgt]
    congr 1; omega

/-- Helper: stuttering-refinement invariance of `Guarantees` for stuttering-invariant `F, G`. -/
private theorem stutterRefines_guarantees {S : Type} {F G : Behavior S → Prop}
    (hF : StutterInv F) (hG : StutterInv G) {σ₁ σ₂ : Behavior S}
    (href : StutterRefines σ₁ σ₂) :
    Guarantees F G σ₁ ↔ Guarantees F G σ₂ := by
  rcases href with ⟨f, hf, hEq⟩
  constructor
  · intro h1 n hFn
    cases n with
    | zero =>
      rcases hFn with ⟨τ, _, hFτ⟩
      rcases h1 0 ⟨τ, fun _ hi => by omega, hFτ⟩ with ⟨ρ, hAgρ, hGρ⟩
      refine ⟨ρ, fun i hi => ?_, hGρ⟩
      have hi0 : i = 0 := by omega
      subst hi0
      calc σ₂ 0 = σ₂ (f 0) := by rw [hf.zero]
        _ = σ₁ 0 := (hEq 0).symm
        _ = ρ 0 := hAgρ 0 Nat.zero_lt_one
    | succ k =>
      rcases hFn with ⟨τ, hAgτ, hFτ⟩
      rcases hf.last k with ⟨i, hfi, hfi1⟩
      let τ' : Behavior S := fun r => τ (f r)
      have hFτ' : F τ' := (hF τ' τ (stutterRefines_to_equiv ⟨f, hf, fun _ => rfl⟩)).mpr hFτ
      have hFn1 : PrefExt F σ₁ (i + 1) := by
        refine ⟨τ', fun r hr => ?_, hFτ'⟩
        have hfr : f r < k + 1 := by
          have := hf.mono (show r ≤ i by omega); omega
        simp only [τ', hEq r]
        exact hAgτ (f r) hfr
      rcases h1 (i + 1) hFn1 with ⟨ρ, hAgρ, hGρ⟩
      rcases collapse_prefix_stutters hf hEq (i + 1)
        (fun r hr => (hAgρ r (by omega)).symm) with ⟨ρ', hRef, hAgρ'⟩
      have hGρ' : G ρ' := (hG ρ ρ' (stutterRefines_to_equiv hRef)).mp hGρ
      refine ⟨ρ', fun j hj => ?_, hGρ'⟩
      have hjk : j ≤ f (i + 1) := by omega
      exact (hAgρ' j hjk).symm
  · intro h2 n hFn
    cases n with
    | zero =>
      rcases hFn with ⟨τ, _, hFτ⟩
      rcases h2 0 ⟨τ, fun _ hi => by omega, hFτ⟩ with ⟨ρ, hAgρ, hGρ⟩
      refine ⟨ρ, fun i hi => ?_, hGρ⟩
      have hi0 : i = 0 := by omega
      subst hi0
      rw [hEq 0, hf.zero]
      exact hAgρ 0 (Nat.zero_lt_one)
    | succ m =>
      rcases hFn with ⟨τ, hAgτ, hFτ⟩
      rcases collapse_prefix_stutters hf hEq m
        (fun r hr => (hAgτ r (by omega)).symm) with ⟨τ', hRef, hAgτ'⟩
      have hFτ' : F τ' := (hF τ τ' (stutterRefines_to_equiv hRef)).mp hFτ
      have hFn2 : PrefExt F σ₂ (f m + 1) :=
        ⟨τ', fun j hj => (hAgτ' j (by omega)).symm, hFτ'⟩
      rcases h2 (f m + 1) hFn2 with ⟨ρ, hAgρ, hGρ⟩
      let ρ' : Behavior S := fun r => ρ (f r)
      have hGρ' : G ρ' := (hG ρ' ρ (stutterRefines_to_equiv ⟨f, hf, fun _ => rfl⟩)).mpr hGρ
      refine ⟨ρ', fun r hr => ?_, hGρ'⟩
      have hfr : f r < f m + 2 := by
        have hle : f r ≤ f (m + 1) := hf.mono (by omega)
        rcases hf.step m with hs | hs <;> omega
      simp only [ρ', hEq r]
      exact hAgρ (f r) hfr

/-- **Stuttering Invariance of `Guarantees` (`guarantees_stutter_invariant`):**
Whenever `F` and `G` are stuttering-invariant, `F -+-> G` is stuttering-invariant. -/
theorem guarantees_stutter_invariant {S : Type} {F G : Behavior S → Prop}
    (hF : StutterInv F) (hG : StutterInv G) : StutterInv (Guarantees F G) := by
  intro σ₁ σ₂ ⟨τ, h1, h2⟩
  exact (stutterRefines_guarantees hF hG h1).trans (stutterRefines_guarantees hF hG h2).symm

/-! ## The empty prefix and realizability of eventual obligations

The continuations in `PrefExt` range over the whole state type. An accepting
cycle over propositional labels alone need not have a concrete continuation.
-/

/-- The empty prefix extends to any satisfiable assumption. The first
guarantee obligation then supplies an actual behavior satisfying `G`. -/
theorem Guarantees.satisfiable {S : Type} {F G : Behavior S → Prop} {σ : Behavior S}
    (h : Guarantees F G σ) (hF : ∃ τ, F τ) : ∃ τ, G τ := by
  obtain ⟨τ, hτ⟩ := hF
  obtain ⟨ρ, _, hρ⟩ := h 0 ⟨τ, fun _ hi => by omega, hτ⟩
  exact ⟨ρ, hρ⟩

/-- A guarantee with an impossible conclusion holds exactly when the
assumption is also impossible, even when neither reads a reachable state. -/
theorem guarantees_false_iff {S : Type} (F : Behavior S → Prop) (σ : Behavior S) :
    Guarantees F (fun _ => False) σ ↔ ¬ ∃ τ, F τ := by
  constructor
  · intro h hF
    obtain ⟨_, hFalse⟩ := h.satisfiable hF
    exact hFalse
  · rintro h n ⟨τ, _, hτ⟩
    exact False.elim (h ⟨τ, hτ⟩)

/-- Any finite prefix can be extended with an arbitrary state satisfying `P`.
When `F` is satisfiable, such a state is necessary as well. -/
theorem guarantees_eventually_state_iff {S : Type} (F : Behavior S → Prop)
    (P : S → Prop) (σ : Behavior S) :
    Guarantees F (fun τ => Satisfies τ (.eventually (.state P))) σ ↔
      ((∃ τ, F τ) → ∃ s, P s) := by
  constructor
  · intro h hF
    obtain ⟨τ, hτ⟩ := h.satisfiable hF
    obtain ⟨k, hk⟩ := hτ
    exact ⟨τ k, by simpa only [Satisfies, Behavior.drop, Nat.add_zero] using hk⟩
  · rintro h n ⟨ρ, _, hρ⟩
    obtain ⟨s, hs⟩ := h ⟨ρ, hρ⟩
    let τ : Behavior S := fun i => if i < n + 1 then σ i else s
    refine ⟨τ, fun i hi => by simp [τ, hi], n + 1, ?_⟩
    simpa [Satisfies, Behavior.drop, τ] using hs

/-! ### Representatives for integer guards on unrestricted continuations -/

/-- Every Boolean combination of comparisons of one field with these literals
    is a predicate on the list of three-way comparison results. In particular,
    all tests of this field at a single instant use the same value of `x`. -/
def integerProfile (ks : List Int) (x : Int) : List Ordering :=
  ks.map fun k => if x < k then .lt else if x = k then .eq else .gt

/-- Equality needs both cuts: the point at the literal and the point after it.
    Ordering and duplicates do not affect the existential witness. -/
def integerCuts (lo : Int) (ks : List Int) : List Int :=
  lo :: ks.flatMap fun k => [k, k + 1]

private theorem integerFloorCut (lo x : Int) (hx : lo ≤ x) (cs : List Int) :
    ∃ r ∈ lo :: cs, lo ≤ r ∧ r ≤ x ∧ ∀ c ∈ cs, c ≤ x → c ≤ r := by
  induction cs with
  | nil => exact ⟨lo, by simp, by omega, hx, by simp⟩
  | cons c cs ih =>
    obtain ⟨r, hr, hlo, hle, hmax⟩ := ih
    by_cases h : r < c ∧ c ≤ x
    · refine ⟨c, by simp, by omega, h.2, ?_⟩
      intro k hk hkx
      rcases List.mem_cons.mp hk with rfl | hk
      · omega
      · have := hmax k hk hkx
        omega
    · refine ⟨r, ?_, hlo, hle, ?_⟩
      · simp only [List.mem_cons] at hr ⊢
        exact hr.imp_right Or.inr
      · intro k hk hkx
        rcases List.mem_cons.mp hk with rfl | hk
        · omega
        · exact hmax k hk hkx

/-- Replacing a value by the last cut at or below it preserves every comparison. -/
theorem integer_guard_witness_iff (ks : List Int) (lo hi : Int) (accept : List Ordering → Prop) :
    (∃ x, lo ≤ x ∧ x ≤ hi ∧ accept (integerProfile ks x)) ↔
      ∃ x ∈ integerCuts lo ks, lo ≤ x ∧ x ≤ hi ∧ accept (integerProfile ks x) := by
  constructor
  · rintro ⟨x, hx, hhi, h⟩
    obtain ⟨r, hr, hlo, hrx, hmax⟩ :=
      integerFloorCut lo x hx (ks.flatMap fun k => [k, k + 1])
    refine ⟨r, hr, hlo, by omega, ?_⟩
    have same : integerProfile ks r = integerProfile ks x := by
      apply List.map_congr_left
      intro k hk
      have left := hmax k (List.mem_flatMap.mpr ⟨k, hk, by simp⟩)
      have right := hmax (k + 1) (List.mem_flatMap.mpr ⟨k, hk, by simp⟩)
      simp only [show r < k ↔ x < k by omega, show r = k ↔ x = k by omega]
    exact same.symm ▸ h
  · rintro ⟨x, _, hlo, hhi, h⟩
    exact ⟨x, hlo, hhi, h⟩

/-- On unbounded Int, choose endpoints strictly outside all literal values.
    On Nat (as nonnegative integers), use lo = 0 and only the upper tail.
    The strict inequalities ensure each tail has a representative even for
    guards that distinguish equality with the outermost literal. -/
theorem integer_guard_tails_iff (ks : List Int) (lo hi : Int) (natural : Bool)
    (ordered : lo ≤ hi) (low : if natural then lo = 0 else ∀ k ∈ ks, lo < k)
    (high : ∀ k ∈ ks, k < hi) (accept : List Ordering → Prop) :
    (∃ x, (natural = true → 0 ≤ x) ∧ accept (integerProfile ks x)) ↔
      ∃ x ∈ integerCuts lo ks, lo ≤ x ∧ x ≤ hi ∧ accept (integerProfile ks x) := by
  rw [← integer_guard_witness_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    let y := max lo (min x hi)
    refine ⟨y, by unfold y; omega, by unfold y; omega, ?_⟩
    have same : integerProfile ks y = integerProfile ks x := by
      apply List.map_congr_left
      intro k hk
      have above := high k hk
      have below : lo ≤ x ∨ lo < k := by
        split at low
        · left
          exact low.symm ▸ hx (by assumption)
        · exact Or.inr (low k hk)
      unfold y
      simp only [show max lo (min x hi) < k ↔ x < k by omega,
                 show max lo (min x hi) = k ↔ x = k by omega]
    exact same.symm ▸ h
  · rintro ⟨x, hlo, _, h⟩
    refine ⟨x, fun hn => ?_, h⟩
    simp [hn] at low
    omega

/-- A single field with the declared interval as its image. Every interval
    value must occur in the state type, even if it is unreachable in the model. -/
theorem guarantees_integer_guard_iff {S : Type} (F : Behavior S → Prop) (σ : Behavior S)
    (field : S → Int) (ks : List Int) (lo hi : Int)
    (image : ∀ x, (∃ s, field s = x) ↔ lo ≤ x ∧ x ≤ hi)
    (accept : List Ordering → Prop) :
    Guarantees F (fun τ => Satisfies τ
      (.eventually (.state fun s => accept (integerProfile ks (field s))))) σ ↔
      ((∃ τ, F τ) →
        ∃ x ∈ integerCuts lo ks, lo ≤ x ∧ x ≤ hi ∧ accept (integerProfile ks x)) := by
  rw [guarantees_eventually_state_iff, ← integer_guard_witness_iff]
  constructor
  · intro h hF
    obtain ⟨s, hs⟩ := h hF
    have bounds := (image (field s)).mp ⟨s, rfl⟩
    exact ⟨field s, bounds.1, bounds.2, hs⟩
  · intro h hF
    obtain ⟨x, hlo, hhi, hx⟩ := h hF
    obtain ⟨s, rfl⟩ := (image x).mpr ⟨hlo, hhi⟩
    exact ⟨s, hx⟩

/-- One comparison profile per field. Each literal list combines all tests
    of that field at the same instant, including tests in different guards. -/
def integerProfiles {Field : Type} (ks : Field → List Int) (x : Field → Int)
    (i : Field) : List Ordering := integerProfile (ks i) (x i)

/-- A single product of representatives suffices for an arbitrary predicate
    on the joint profiles. Overlapping guards must share a representative
    for each common field, even when they use different literal cuts. -/
theorem integer_guard_product_iff {Field : Type} (ks : Field → List Int)
    (lo hi : Field → Int) (accept : (Field → List Ordering) → Prop) :
    (∃ x, (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ∧ accept (integerProfiles ks x)) ↔
      ∃ r, (∀ i, r i ∈ integerCuts (lo i) (ks i) ∧ lo i ≤ r i ∧ r i ≤ hi i) ∧
        accept (integerProfiles ks r) := by
  constructor
  · rintro ⟨x, bounds, h⟩
    have pick : ∀ i, ∃ y ∈ integerCuts (lo i) (ks i),
        lo i ≤ y ∧ y ≤ hi i ∧ integerProfile (ks i) y = integerProfiles ks x i := by
      intro i
      exact (integer_guard_witness_iff (ks i) (lo i) (hi i)
        (fun p => p = integerProfiles ks x i)).mp ⟨x i, (bounds i).1, (bounds i).2, rfl⟩
    obtain ⟨r, hr⟩ := Classical.axiomOfChoice pick
    have same : integerProfiles ks r = integerProfiles ks x := funext fun i => (hr i).2.2.2
    exact ⟨r, fun i => ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1⟩, same.symm ▸ h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, fun i => (hr i).2, h⟩

/-- The state type must realize the entire joint box. Individual fields
    having the right ranges would also allow two fields that always coincide. -/
theorem guarantees_integer_guard_product_iff {S Field : Type} (F : Behavior S → Prop)
    (σ : Behavior S) (fields : S → Field → Int) (ks : Field → List Int)
    (lo hi : Field → Int)
    (image : ∀ x, (∃ s, fields s = x) ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i)
    (accept : (Field → List Ordering) → Prop) :
    Guarantees F (fun τ => Satisfies τ
      (.eventually (.state fun s => accept (integerProfiles ks (fields s))))) σ ↔
      ((∃ τ, F τ) → ∃ r, (∀ i, r i ∈ integerCuts (lo i) (ks i) ∧ lo i ≤ r i ∧ r i ≤ hi i) ∧
        accept (integerProfiles ks r)) := by
  rw [guarantees_eventually_state_iff, ← integer_guard_product_iff]
  constructor
  · intro h hF
    obtain ⟨s, hs⟩ := h hF
    exact ⟨fields s, (image _).mp ⟨s, rfl⟩, hs⟩
  · intro h hF
    obtain ⟨x, bounds, hx⟩ := h hF
    obtain ⟨s, rfl⟩ := (image x).mpr bounds
    exact ⟨s, hx⟩

/-- An eventual step requires one realizable, non-stuttering edge. It can
be appended after the required prefix, independently of the model's graph. -/
theorem guarantees_eventually_step_iff {S : Type} (F : Behavior S → Prop)
    (A : S → S → Prop) (σ : Behavior S) :
    Guarantees F (fun τ => Satisfies τ (.eventuallyStep A (.state fun _ => True))) σ ↔
      ((∃ τ, F τ) → ∃ s t, NonStutterStep A s t) := by
  constructor
  · intro h hF
    obtain ⟨τ, hτ⟩ := h.satisfiable hF
    obtain ⟨k, hk⟩ := (eventuallyStep_true_iff A τ).mp hτ
    exact ⟨τ k, τ (k + 1), hk⟩
  · rintro h n ⟨ρ, _, hρ⟩
    obtain ⟨s, t, hst⟩ := h ⟨ρ, hρ⟩
    let τ : Behavior S := fun i =>
      if i < n + 1 then σ i else if i = n + 1 then s else t
    refine ⟨τ, fun i hi => by simp [τ, hi], (eventuallyStep_true_iff A τ).mpr ⟨n + 1, ?_⟩⟩
    simpa [τ, show ¬ n + 1 < n by omega] using hst

/-- Regression case for a model with one Boolean field. A step that
preserves the only field can never witness an eventual non-stuttering step. -/
theorem guarantees_eventually_equal_counterexample (σ : Behavior Bool) :
    ¬ Guarantees (fun _ => True)
      (fun τ => Satisfies τ (.eventuallyStep Eq (.state fun _ => True))) σ := by
  rw [guarantees_eventually_step_iff]
  intro h
  obtain ⟨_, _, he, hne⟩ := h ⟨σ, trivial⟩
  exact hne he.symm

/-- Checking the realizability of each edge separately is insufficient.
The Boolean edge false → true exists, yet a behavior restricted to this
edge and stuttering cannot take that edge infinitely often. -/
theorem guarantees_one_way_counterexample (σ : Behavior Bool) :
    let A : Bool → Bool → Prop := fun s t => s = false ∧ t = true
    (∃ s t, NonStutterStep A s t) ∧
      ¬ Guarantees (fun _ => True) (fun τ =>
        NextOrStutter A τ ∧ ∀ k, ∃ m ≥ k, NonStutterStep A (τ m) (τ (m + 1))) σ := by
  intro A
  refine ⟨⟨false, true, ⟨rfl, rfl⟩, by decide⟩, ?_⟩
  intro h
  obtain ⟨τ, hNext, hInf⟩ := h.satisfiable ⟨σ, trivial⟩
  obtain ⟨m, _, hm, _⟩ := hInf 0
  have stays : ∀ j, m + 1 ≤ j → τ j = true := by
    intro j hj
    induction hj with
    | refl => exact hm.2
    | @step i _ ih =>
      rcases hNext i with hi | hi
      · exact hi.2
      · exact hi.trans ih
  obtain ⟨j, hj, hjStep, _⟩ := hInf (m + 1)
  exact Bool.noConfusion (hjStep.1.symm.trans (stays j hj))

/-! ## Part 2: Safety `guarantees` & 1-Bit `env_ok` Monitor

For safety specifications `SafetySpec Init Step := Init (σ 0) ∧ NextOrStutter Step σ`,
checking `Guarantees (SafetySpec InitE StepE) (SafetySpec InitM StepM)` reduces exactly
to tracking a single deterministic monitor bit `envOk`.
-/

/-- Canonical TLA+ safety specification: `Init(s₀) ∧ □[Step]_s`. -/
def SafetySpec {S : Type} (Init : S → Prop) (Step : S → S → Prop) (σ : Behavior S) : Prop :=
  Init (σ 0) ∧ NextOrStutter Step σ

/-- Folding a state invariant `□Inv` into `(Init, Step)`:
`Init(s₀) ∧ □Inv ∧ □[Step]_s ↔ (Init ∧ Inv)(s₀) ∧ □[Step ∧ Inv']_s`. -/
theorem safetySpec_with_inv_iff {S : Type} (Init Inv : S → Prop) (Step : S → S → Prop)
    (σ : Behavior S) :
    (Init (σ 0) ∧ (∀ i, Inv (σ i)) ∧ NextOrStutter Step σ) ↔
    SafetySpec (fun s => Init s ∧ Inv s) (fun s s' => Step s s' ∧ Inv s') σ := by
  constructor
  · rintro ⟨hInit, hInv, hNext⟩
    refine ⟨⟨hInit, hInv 0⟩, fun i => ?_⟩
    rcases hNext i with hs | hst
    · exact Or.inl ⟨hs, hInv (i + 1)⟩
    · exact Or.inr hst
  · rintro ⟨⟨hInit, hInv0⟩, hNext⟩
    have hInv : ∀ i, Inv (σ i) := by
      intro i
      induction i with
      | zero => exact hInv0
      | succ k ih =>
        rcases hNext k with ⟨_, hInv1⟩ | hst
        · exact hInv1
        · rw [hst]; exact ih
    refine ⟨hInit, hInv, fun i => ?_⟩
    rcases hNext i with ⟨hs, _⟩ | hst
    · exact Or.inl hs
    · exact Or.inr hst

/-- Finite-prefix extensibility of a `SafetySpec`: every valid finite prefix extends to an
infinite behavior by stuttering its final state forever. -/
theorem prefExt_safetySpec_succ_iff {S : Type} (Init : S → Prop) (Step : S → S → Prop)
    (σ : Behavior S) (k : Nat) :
    PrefExt (SafetySpec Init Step) σ (k + 1) ↔
      Init (σ 0) ∧ ∀ i, i < k → StepOrStutter Step (σ i) (σ (i + 1)) := by
  constructor
  · rintro ⟨τ, hAg, hInit, hNext⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hAg 0 (Nat.zero_lt_succ k)]; exact hInit
    · rw [hAg i (by omega), hAg (i + 1) (by omega)]
      exact hNext i
  · rintro ⟨hInit, hSteps⟩
    let τ : Behavior S := fun i => if i ≤ k then σ i else σ k
    refine ⟨τ, fun i hi => by simp [τ, show i ≤ k by omega], ?_, ?_⟩
    · simp [τ, hInit]
    · intro i
      by_cases hi : i < k
      · simp only [τ, show i ≤ k by omega, show i + 1 ≤ k by omega, ↓reduceIte]
        exact hSteps i hi
      · right
        by_cases heq : i = k
        · subst heq
          have hnot : ¬ (i + 1 ≤ i) := by omega
          simp [τ, hnot]
        · simp [τ, show ¬ (i ≤ k) by omega, show ¬ (i + 1 ≤ k) by omega]

theorem prefExt_safetySpec_zero_iff {S : Type} (Init : S → Prop) (Step : S → S → Prop)
    (σ : Behavior S) :
    PrefExt (SafetySpec Init Step) σ 0 ↔ ∃ s₀, Init s₀ := by
  constructor
  · rintro ⟨τ, _, hInit, _⟩; exact ⟨τ 0, hInit⟩
  · rintro ⟨s₀, hInit⟩
    exact ⟨fun _ => s₀, fun _ hi => by omega, hInit, fun _ => Or.inr rfl⟩

/-- Every `SafetySpec Init Step` is a safety property. -/
theorem safetySpec_isSafety {S : Type} (Init : S → Prop) (Step : S → S → Prop) :
    IsSafety (SafetySpec Init Step) := by
  intro σ hCl
  have h0 := (prefExt_safetySpec_succ_iff Init Step σ 0).mp (hCl 1)
  refine ⟨h0.1, fun i => ?_⟩
  have hi := (prefExt_safetySpec_succ_iff Init Step σ (i + 1)).mp (hCl (i + 2))
  exact hi.2 i (Nat.lt_succ_self i)

/-- The 1-bit deterministic `env_ok` monitor state at index `k`:
true iff `InitE (σ 0)` and every step `0..k-1` satisfied `[StepE]_s`. -/
def envOk {S : Type} (InitE : S → Prop) (StepE : S → S → Prop) (σ : Behavior S) : Nat → Prop
  | 0 => InitE (σ 0)
  | k + 1 => envOk InitE StepE σ k ∧ StepOrStutter StepE (σ k) (σ (k + 1))

theorem envOk_iff_prefix {S : Type} (InitE : S → Prop) (StepE : S → S → Prop)
    (σ : Behavior S) (k : Nat) :
    envOk InitE StepE σ k ↔
      InitE (σ 0) ∧ ∀ i, i < k → StepOrStutter StepE (σ i) (σ (i + 1)) := by
  induction k with
  | zero =>
    simp only [envOk]
    exact ⟨fun h => ⟨h, fun _ hi => by omega⟩, fun h => h.1⟩
  | succ m ih =>
    simp only [envOk, ih]
    constructor
    · rintro ⟨⟨hInit, hPrev⟩, hLast⟩
      refine ⟨hInit, fun i hi => ?_⟩
      by_cases heq : i = m
      · subst heq; exact hLast
      · exact hPrev i (by omega)
    · rintro ⟨hInit, hAll⟩
      exact ⟨⟨hInit, fun i hi => hAll i (Nat.lt_succ_of_lt hi)⟩, hAll m (Nat.lt_succ_self m)⟩

/-- **Stutter Idempotence of `env_ok` (`envOk_stutter_step`):**
A stuttering step `σ (k + 1) = σ k` never changes the `env_ok` monitor bit, so BFS over
`(user_state, env_ok)` requires no synthetic stutter edges. -/
theorem envOk_stutter_step {S : Type} (InitE : S → Prop) (StepE : S → S → Prop)
    (σ : Behavior S) (k : Nat) (hst : σ (k + 1) = σ k) :
    envOk InitE StepE σ (k + 1) ↔ envOk InitE StepE σ k := by
  simp only [envOk, StepOrStutter, hst, or_true, and_true]

/-- The 1-bit monitor acceptance condition along an infinite trace `σ`:
1. At `0`, if `InitE` is satisfiable, `InitM (σ 0)` holds.
2. At every step `k → k + 1`, if `envOk k` holds, `[StepM]_s` holds on `(σ k, σ (k + 1))`. -/
def MonitorHolds {S : Type} (InitE : S → Prop) (StepE : S → S → Prop)
    (InitM : S → Prop) (StepM : S → S → Prop) (σ : Behavior S) : Prop :=
  ((∃ s₀, InitE s₀) → InitM (σ 0)) ∧
  ∀ k : Nat, envOk InitE StepE σ k → StepOrStutter StepM (σ k) (σ (k + 1))

/-- **Exactness of the 1-Bit `env_ok` Monitor (`safety_guarantees_iff_monitor`):**
For safety specifications `(InitE, StepE)` and `(InitM, StepM)`, `guarantees` (`-+->`)
holds on an infinite trace `σ` if and only if the 1-bit `env_ok` monitor holds at every step. -/
theorem safety_guarantees_iff_monitor {S : Type}
    (InitE : S → Prop) (StepE : S → S → Prop)
    (InitM : S → Prop) (StepM : S → S → Prop)
    (σ : Behavior S) :
    Guarantees (SafetySpec InitE StepE) (SafetySpec InitM StepM) σ ↔
      MonitorHolds InitE StepE InitM StepM σ := by
  constructor
  · intro hG
    refine ⟨fun hEsat => ?_, fun k hOk => ?_⟩
    · have hM1 := hG 0 ((prefExt_safetySpec_zero_iff InitE StepE σ).mpr hEsat)
      exact ((prefExt_safetySpec_succ_iff InitM StepM σ 0).mp hM1).1
    · have hEk := (prefExt_safetySpec_succ_iff InitE StepE σ k).mpr
        ((envOk_iff_prefix InitE StepE σ k).mp hOk)
      have hMk1 := (prefExt_safetySpec_succ_iff InitM StepM σ (k + 1)).mp (hG (k + 1) hEk)
      exact hMk1.2 k (Nat.lt_succ_self k)
  · rintro ⟨hInitCheck, hStepCheck⟩ n hEn
    cases n with
    | zero =>
      have hEsat := (prefExt_safetySpec_zero_iff InitE StepE σ).mp hEn
      exact (prefExt_safetySpec_succ_iff InitM StepM σ 0).mpr
        ⟨hInitCheck hEsat, fun _ hi => by omega⟩
    | succ k =>
      have hEk := (prefExt_safetySpec_succ_iff InitE StepE σ k).mp hEn
      have hM0 : InitM (σ 0) := hInitCheck ⟨σ 0, hEk.1⟩
      refine (prefExt_safetySpec_succ_iff InitM StepM σ (k + 1)).mpr ⟨hM0, fun j hj => ?_⟩
      have hOkJ : envOk InitE StepE σ j :=
        (envOk_iff_prefix InitE StepE σ j).mpr
          ⟨hEk.1, fun i hi => hEk.2 i (by omega)⟩
      exact hStepCheck j hOkJ

/-- Simplified monitor equivalence when the environment assumption `InitE` is satisfiable. -/
theorem safety_guarantees_iff_monitor_nonempty {S : Type}
    {InitE : S → Prop} (hEsat : ∃ s₀, InitE s₀)
    (StepE : S → S → Prop) (InitM : S → Prop) (StepM : S → S → Prop)
    (σ : Behavior S) :
    Guarantees (SafetySpec InitE StepE) (SafetySpec InitM StepM) σ ↔
      (InitM (σ 0) ∧ ∀ k, envOk InitE StepE σ k → StepOrStutter StepM (σ k) (σ (k + 1))) := by
  rw [safety_guarantees_iff_monitor]
  simp only [MonitorHolds, hEsat, true_implies]

/-- **Separation Witness (`guarantees_strict_vs_imp_witness`):**
`F -+-> G` is strictly stronger than `F ⇒ G`: a behavior where both environment and system
break their step relations simultaneously on step `0 → 1` satisfies `F ⇒ G` vacuously,
yet violates `F -+-> G` (because `F` held through state `0`, so `G` must still hold on `0 → 1`). -/
theorem guarantees_strict_vs_imp_witness :
    ∃ (InitE InitM : Bool → Prop) (StepE StepM : Bool → Bool → Prop) (σ : Behavior Bool),
      (SafetySpec InitE StepE σ → SafetySpec InitM StepM σ) ∧
      ¬ Guarantees (SafetySpec InitE StepE) (SafetySpec InitM StepM) σ := by
  let InitE : Bool → Prop := fun b => b = false
  let InitM : Bool → Prop := fun b => b = false
  let StepE : Bool → Bool → Prop := fun _ _ => False
  let StepM : Bool → Bool → Prop := fun _ _ => False
  let σ : Behavior Bool := fun i => decide (i ≠ 0)
  refine ⟨InitE, InitM, StepE, StepM, σ, ?_, ?_⟩
  · intro ⟨_, hNextE⟩
    exfalso
    rcases hNextE 0 with hF | hst
    · exact hF
    · simp [σ] at hst
  · intro hG
    rw [safety_guarantees_iff_monitor] at hG
    have hOk0 : envOk InitE StepE σ 0 := by simp [envOk, InitE, σ]
    rcases hG.2 0 hOk0 with hF | hst
    · exact hF
    · simp [σ] at hst

/-! ## Part 3: Finite-Domain Temporal Quantification (`\EE x: T . F`, `\AA x: T . F`) -/

/-- A finite typed domain `T` enumerated by a complete list `elems`. -/
class Fintype (T : Type) where
  elems : List T
  complete : ∀ x : T, x ∈ elems

instance : Fintype Bool where
  elems := [false, true]
  complete := fun b => by cases b <;> simp

instance (n : Nat) : Fintype (Fin n) where
  elems := List.finRange n
  complete := fun i => List.mem_finRange i

instance {α β : Type} [Fintype α] [Fintype β] : Fintype (α × β) where
  elems := (Fintype.elems (T := α)).flatMap fun a =>
    (Fintype.elems (T := β)).map fun b => (a, b)
  complete := fun ⟨a, b⟩ => by
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨a, Fintype.complete a, b, Fintype.complete b, rfl⟩

def Fintype.toFiniteStates (T : Type) [Fintype T] : FiniteStates T where
  states := Fintype.elems
  complete := Fintype.complete

@[instance_reducible]
def FiniteStates.toFintype {T : Type} (fs : FiniteStates T) : Fintype T where
  elems := fs.states
  complete := fs.complete

/-- Combine a visible behavior `σ : Behavior S` with a hidden-variable trace `χ : Behavior T`. -/
def pairBehavior {S T : Type} (σ : Behavior S) (χ : Behavior T) : Behavior (S × T) :=
  fun i => (σ i, χ i)

/-- Synchronous (non-stutter-inserting) behavioral existential over `[Fintype T]`. -/
def existsVarSync {S T : Type} [Fintype T] (F : Behavior (S × T) → Prop) (σ : Behavior S) : Prop :=
  ∃ χ : Behavior T, F (pairBehavior σ χ)

/-- Synchronous behavioral universal over `[Fintype T]`. -/
def forallVarSync {S T : Type} [Fintype T] (F : Behavior (S × T) → Prop) (σ : Behavior S) : Prop :=
  ∀ χ : Behavior T, F (pairBehavior σ χ)

/-- TLA+ stuttering-closed temporal existential `\EE x : T . F`:
there exists a stuttering-equivalent visible behavior `σ'` and a trace `χ : Behavior T`
such that `(σ', χ) ⊨ F`. -/
def existsVar {S T : Type} [Fintype T] (F : Behavior (S × T) → Prop) (σ : Behavior S) : Prop :=
  ∃ σ' : Behavior S, StutterEquiv σ σ' ∧ ∃ χ : Behavior T, F (pairBehavior σ' χ)

/-- TLA+ stuttering-closed temporal universal `\AA x : T . F`:
for every stuttering-equivalent visible behavior `σ'` and every trace `χ : Behavior T`,
`(σ', χ) ⊨ F`. -/
def forallVar {S T : Type} [Fintype T] (F : Behavior (S × T) → Prop) (σ : Behavior S) : Prop :=
  ∀ σ' : Behavior S, StutterEquiv σ σ' → ∀ χ : Behavior T, F (pairBehavior σ' χ)

/-- `\EE x : T . F` is unconditionally stuttering-invariant. -/
theorem existsVar_stutter_invariant {S T : Type} [Fintype T] (F : Behavior (S × T) → Prop) :
    StutterInv (existsVar F) := by
  intro σ₁ σ₂ h12
  constructor
  · rintro ⟨σ', h1', χ, hF⟩
    exact ⟨σ', h12.symm.trans h1', χ, hF⟩
  · rintro ⟨σ', h2', χ, hF⟩
    exact ⟨σ', h12.trans h2', χ, hF⟩

/-- `\AA x : T . F` is unconditionally stuttering-invariant. -/
theorem forallVar_stutter_invariant {S T : Type} [Fintype T] (F : Behavior (S × T) → Prop) :
    StutterInv (forallVar F) := by
  intro σ₁ σ₂ h12
  constructor
  · intro h1 σ' h2' χ
    exact h1 σ' (h12.trans h2') χ
  · intro h2 σ' h1' χ
    exact h2 σ' (h12.symm.trans h1') χ

/-- Exact De Morgan duality: `\AA x : T . F ↔ ¬ \EE x : T . ¬ F`. -/
theorem forallVar_iff_neg_existsVar_neg {S T : Type} [Fintype T]
    (F : Behavior (S × T) → Prop) (σ : Behavior S) :
    forallVar F σ ↔ ¬ existsVar (fun ρ => ¬ F ρ) σ := by
  constructor
  · intro hA ⟨σ', heq, χ, hnot⟩
    exact hnot (hA σ' heq χ)
  · intro hNot σ' heq χ
    exact Classical.byContradiction fun hF => hNot ⟨σ', heq, χ, hF⟩

/-! ## Part 4: König's Lemma & Exact Belief-Set Subset Tracking

Proves König's Lemma over any `[Fintype T]` and establishes that on-the-fly belief-set
tracking (`BitSet<T>` in `spock_engine`) is both **sound** and **complete** for safety
specifications under `\EE x : T . F`.
-/

/-- Finite-list pigeonhole for downward-closed families of predicates over `Nat`. -/
private theorem list_infinite_pigeonhole {T : Type} (xs : List T) (Q : T → Nat → Prop)
    (hDown : ∀ x k₁ k₂, k₁ ≤ k₂ → Q x k₂ → Q x k₁)
    (hAll : ∀ k, ∃ x ∈ xs, Q x k) :
    ∃ x ∈ xs, ∀ k, Q x k := by
  induction xs with
  | nil =>
    rcases hAll 0 with ⟨_, hmem, _⟩
    cases hmem
  | cons a rest ih =>
    by_cases ha : ∀ k, Q a k
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rcases Classical.not_forall.mp ha with ⟨k₀, hk₀⟩
      have hRest : ∀ k, ∃ x ∈ rest, Q x k := by
        intro k
        rcases hAll (max k k₀) with ⟨x, hmem, hQx⟩
        rcases List.mem_cons.mp hmem with rfl | hmemRest
        · exact False.elim (hk₀ (hDown x k₀ (max k k₀) (Nat.le_max_right k k₀) hQx))
        · exact ⟨x, hmemRest, hDown x k (max k k₀) (Nat.le_max_left k k₀) hQx⟩
      rcases ih hRest with ⟨x, hmemRest, hQx⟩
      exact ⟨x, List.mem_cons_of_mem a hmemRest, hQx⟩

/-- `Reaches P Edge n x k`: from `(n, x)` there exists an `Edge`-path of length `k`
staying in `P`. -/
private def Reaches {T : Type} (P : Nat → T → Prop) (Edge : Nat → T → T → Prop) :
    Nat → T → Nat → Prop
  | n, x, 0 => P n x
  | n, x, k + 1 => P n x ∧ ∃ y, Edge n x y ∧ Reaches P Edge (n + 1) y k

private theorem reaches_head {T : Type} {P : Nat → T → Prop} {Edge : Nat → T → T → Prop}
    {n k : Nat} {x : T} (h : Reaches P Edge n x k) : P n x := by
  cases k with
  | zero => exact h
  | succ _ => exact h.1

private theorem reaches_down {T : Type} {P : Nat → T → Prop} {Edge : Nat → T → T → Prop} :
    ∀ {k₁ k₂ : Nat}, k₁ ≤ k₂ → ∀ {n x}, Reaches P Edge n x k₂ → Reaches P Edge n x k₁ := by
  have hStep : ∀ k n x, Reaches P Edge n x (k + 1) → Reaches P Edge n x k := by
    intro k
    induction k with
    | zero => intro n x h; exact h.1
    | succ m ih =>
      intro n x ⟨hP, y, hE, hR⟩
      exact ⟨hP, y, hE, ih (n + 1) y hR⟩
  intro k₁ k₂ hle
  induction hle with
  | refl => intro _ _ h; exact h
  | @step m _ ih => intro n x h; exact ih (hStep m n x h)

/-- **König's Lemma (`konig_lemma`):**
In any level-indexed DAG over a finite domain `[Fintype T]` where every level `n` is
nonempty and every node at level `n + 1` has a parent at level `n`, there exists an
infinite path `w : Nat → T` with `∀ n, P n (w n) ∧ Edge n (w n) (w (n + 1))`. -/
theorem konig_lemma {T : Type} [Fintype T]
    (P : Nat → T → Prop) (Edge : Nat → T → T → Prop)
    (hNonempty : ∀ n, ∃ x, P n x)
    (hParent : ∀ n y, P (n + 1) y → ∃ x, P n x ∧ Edge n x y) :
    ∃ w : Nat → T, (∀ n, P n (w n)) ∧ (∀ n, Edge n (w n) (w (n + 1))) := by
  have hExistsReaches : ∀ k n, ∃ x, Reaches P Edge n x k := by
    intro k
    induction k with
    | zero => intro n; exact hNonempty n
    | succ m ih =>
      intro n
      rcases ih (n + 1) with ⟨z, hz⟩
      rcases hParent n z (reaches_head hz) with ⟨x, hPx, hExz⟩
      exact ⟨x, hPx, z, hExz, hz⟩
  let Good (n : Nat) (x : T) : Prop := ∀ k, Reaches P Edge n x k
  have hRoot : ∃ x₀, Good 0 x₀ := by
    rcases list_infinite_pigeonhole (Fintype.elems (T := T)) (fun x k => Reaches P Edge 0 x k)
      (fun _ _ _ hle h => reaches_down hle h)
      (fun k => by rcases hExistsReaches k 0 with ⟨x, hx⟩; exact ⟨x, Fintype.complete x, hx⟩)
      with ⟨x₀, _, hx₀⟩
    exact ⟨x₀, hx₀⟩
  have hStep : ∀ n x, Good n x → ∃ y, Edge n x y ∧ Good (n + 1) y := by
    intro n x hGx
    rcases list_infinite_pigeonhole (Fintype.elems (T := T))
      (fun y k => Edge n x y ∧ Reaches P Edge (n + 1) y k)
      (fun _ _ _ hle ⟨hE, hR⟩ => ⟨hE, reaches_down hle hR⟩)
      (fun k => by
        rcases hGx (k + 1) with ⟨_, y, hE, hR⟩
        exact ⟨y, Fintype.complete y, hE, hR⟩)
      with ⟨y, _, hy⟩
    exact ⟨y, (hy 0).1, fun k => (hy k).2⟩
  let go : (n : Nat) → { x : T // Good n x } :=
    Nat.rec
      ⟨Classical.choose hRoot, Classical.choose_spec hRoot⟩
      (fun n prev =>
        let hNext := hStep n prev.1 prev.2
        ⟨Classical.choose hNext, (Classical.choose_spec hNext).2⟩)
  refine ⟨fun n => (go n).1, fun n => (go n).2 0, fun n => ?_⟩
  exact (Classical.choose_spec (hStep n (go n).1 (go n).2)).1

/-! ### Synchronous Belief-Set Tracking (No Hidden-Only Stuttering Steps) -/

def beliefInitSync {S T : Type} (Init : S × T → Prop) (s₀ : S) : T → Prop :=
  fun x => Init (s₀, x)

def beliefStepSync {S T : Type} (Step : (S × T) → (S × T) → Prop)
    (s s' : S) (B : T → Prop) : T → Prop :=
  fun x' => ∃ x, B x ∧ StepOrStutter Step (s, x) (s', x')

def beliefAtSync {S T : Type} (Init : S × T → Prop) (Step : (S × T) → (S × T) → Prop)
    (σ : Behavior S) : Nat → (T → Prop)
  | 0 => beliefInitSync Init (σ 0)
  | n + 1 => beliefStepSync Step (σ n) (σ (n + 1)) (beliefAtSync Init Step σ n)

/-- **Synchronous Belief-Set Exactness (`safety_existsVarSync_iff_beliefSync_nonempty`):**
For finite `T`, a synchronous witness `χ : Behavior T` for `SafetySpec Init Step` exists
iff every synchronous belief set `beliefAtSync Init Step σ n` is nonempty. -/
theorem safety_existsVarSync_iff_beliefSync_nonempty {S T : Type} [Fintype T]
    (Init : S × T → Prop) (Step : (S × T) → (S × T) → Prop) (σ : Behavior S) :
    existsVarSync (SafetySpec Init Step) σ ↔
      ∀ n : Nat, ∃ x : T, beliefAtSync Init Step σ n x := by
  constructor
  · rintro ⟨χ, hInit, hNext⟩ n
    refine ⟨χ n, ?_⟩
    induction n with
    | zero => exact hInit
    | succ k ih => exact ⟨χ k, ih, hNext k⟩
  · intro hNonempty
    rcases konig_lemma
      (beliefAtSync Init Step σ)
      (fun n x y => StepOrStutter Step (σ n, x) (σ (n + 1), y))
      hNonempty
      (fun n y hy => by rcases hy with ⟨x, hx, hst⟩; exact ⟨x, hx, hst⟩)
      with ⟨w, hwP, hwE⟩
    exact ⟨w, hwP 0, hwE⟩

/-! ### Full TLA+ Stuttering-Closed Belief-Set Tracking (`\EE x : T . F`)

In TLA+, `\EE x : T . F` allows inserting finitely many visible stuttering steps at any
state `s` while the hidden variable `x` executes internal transitions `(s, x) → (s, x')`.
Closing the belief set under `StutterReach Step s` makes `beliefStep` exact for full
stuttering-closed `\EE`, stutter-idempotent, and complete for history, finite-domain
prophecy, and stuttering auxiliary variables simultaneously. -/

/-- Reflexive-transitive closure of hidden-only steps `(s, x) → (s, x')` at fixed `s`. -/
inductive StutterReach {S T : Type} (Step : (S × T) → (S × T) → Prop) (s : S) : T → T → Prop where
  | refl (x : T) : StutterReach Step s x x
  | step {x y z : T} : Step (s, x) (s, y) → StutterReach Step s y z → StutterReach Step s x z

theorem StutterReach.trans {S T : Type} {Step : (S × T) → (S × T) → Prop} {s : S}
    {x y z : T} (h1 : StutterReach Step s x y) (h2 : StutterReach Step s y z) :
    StutterReach Step s x z := by
  induction h1 with
  | refl _ => exact h2
  | step hxy _ ih => exact .step hxy (ih h2)

theorem StutterReach.of_stepOrStutter {S T : Type} {Step : (S × T) → (S × T) → Prop} {s : S}
    {x y : T} (h : StepOrStutter Step (s, x) (s, y)) : StutterReach Step s x y := by
  rcases h with hs | hst
  · exact .step hs (.refl y)
  · cases hst; exact .refl x

/-- Initial belief set at `s₀`, closed under finite hidden-only transitions at `s₀`. -/
def beliefInit {S T : Type} (Init : S × T → Prop) (Step : (S × T) → (S × T) → Prop)
    (s₀ : S) : T → Prop :=
  fun x' => ∃ x₀, Init (s₀, x₀) ∧ StutterReach Step s₀ x₀ x'

/-- One-step belief-set image from `s` to `s'`, closed under hidden-only transitions at `s'`. -/
def beliefStep {S T : Type} (Step : (S × T) → (S × T) → Prop)
    (s s' : S) (B : T → Prop) : T → Prop :=
  fun x'' => ∃ x, B x ∧ ∃ x', StepOrStutter Step (s, x) (s', x') ∧ StutterReach Step s' x' x''

/-- Belief set along behavior `σ` at step `n`. -/
def beliefAt {S T : Type} (Init : S × T → Prop) (Step : (S × T) → (S × T) → Prop)
    (σ : Behavior S) : Nat → (T → Prop)
  | 0 => beliefInit Init Step (σ 0)
  | n + 1 => beliefStep Step (σ n) (σ (n + 1)) (beliefAt Init Step σ n)

/-- Every belief set `beliefAt Init Step σ n` is closed under `StutterReach Step (σ n)`. -/
theorem beliefAt_closed {S T : Type} (Init : S × T → Prop) (Step : (S × T) → (S × T) → Prop)
    (σ : Behavior S) (n : Nat) {x y : T}
    (hx : beliefAt Init Step σ n x) (hr : StutterReach Step (σ n) x y) :
    beliefAt Init Step σ n y := by
  cases n with
  | zero =>
    rcases hx with ⟨x₀, hInit, hr₀⟩
    exact ⟨x₀, hInit, hr₀.trans hr⟩
  | succ k =>
    rcases hx with ⟨a, ha, b, hst, hrb⟩
    exact ⟨a, ha, b, hst, hrb.trans hr⟩

/-- **Stutter Idempotence of `beliefStep` (`beliefStep_stutter_idempotent`):**
For any `B` closed under hidden-only steps at `s`, stuttering `s → s` leaves `B` unchanged.
Consequently, BFS over `(user_state, BitSet<T>)` needs no synthetic stutter edges. -/
theorem beliefStep_stutter_idempotent {S T : Type} (Step : (S × T) → (S × T) → Prop)
    (s : S) (B : T → Prop)
    (hClosed : ∀ x y, B x → StutterReach Step s x y → B y) :
    ∀ x, beliefStep Step s s B x ↔ B x := by
  intro x
  constructor
  · rintro ⟨a, ha, b, hst, hrb⟩
    exact hClosed a x ha ((StutterReach.of_stepOrStutter hst).trans hrb)
  · intro hx
    exact ⟨x, hx, x, Or.inr rfl, .refl x⟩

/-- `beliefAt` agrees at synchronized indices under stuttering refinement. -/
theorem beliefAt_stutterRefines {S T : Type} (Init : S × T → Prop)
    (Step : (S × T) → (S × T) → Prop) {σ₁ σ₂ : Behavior S} {f : Nat → Nat}
    (hf : StutterMap f) (hEq : ∀ i, σ₁ i = σ₂ (f i)) :
    ∀ i x, beliefAt Init Step σ₁ i x ↔ beliefAt Init Step σ₂ (f i) x := by
  intro i
  induction i with
  | zero =>
    intro x
    simp only [beliefAt, hEq 0, hf.zero]
  | succ k ih =>
    intro x
    have hEqPrev : σ₁ k = σ₂ (f k) := hEq k
    have hEqNext : σ₁ (k + 1) = σ₂ (f (k + 1)) := hEq (k + 1)
    rcases hf.step k with hs | hs
    · have hst : σ₁ (k + 1) = σ₁ k := by rw [hEqNext, hs, ← hEqPrev]
      simp only [beliefAt]
      rw [hst, beliefStep_stutter_idempotent Step (σ₁ k) _ (fun a b => beliefAt_closed Init Step σ₁ k)]
      rw [hs]
      exact ih x
    · simp only [beliefAt, hs]
      rw [hEqPrev, hEqNext, hs]
      constructor
      · rintro ⟨a, ha, b, hstep, hr⟩
        exact ⟨a, (ih a).mp ha, b, hstep, hr⟩
      · rintro ⟨a, ha, b, hstep, hr⟩
        exact ⟨a, (ih a).mpr ha, b, hstep, hr⟩

/-- A nonempty finite chain of hidden-only `Step` transitions at fixed `s`. -/
private structure HiddenChain {S T : Type} (Step : (S × T) → (S × T) → Prop)
    (s : S) (a b : T) where
  nodes : List T
  nonempty : nodes ≠ []
  head_eq : nodes.head nonempty = a
  last_eq : nodes.getLast nonempty = b
  steps : ∀ (r : Nat) (hr : r + 1 < nodes.length),
    Step (s, nodes[r]'(Nat.lt_of_succ_lt hr)) (s, nodes[r + 1]'hr)

private theorem list_len_pos {α : Type} {xs : List α} (hne : xs ≠ []) : 0 < xs.length := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => exact Nat.zero_lt_succ _

private theorem list_getD_eq {α : Type} (xs : List α) (i : Nat) (d : α) (h : i < xs.length) :
    xs.getD i d = xs[i]'h := by
  simp [List.getD, h]

private theorem getElem_zero_eq_head {α : Type} (xs : List α) (hne : xs ≠ []) :
    xs[0]'(list_len_pos hne) = xs.head hne := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

private theorem getElem_last_eq_getLast {α : Type} (xs : List α) (hne : xs ≠ []) :
    xs[xs.length - 1]'(Nat.sub_lt (list_len_pos hne) Nat.zero_lt_one) =
      xs.getLast hne := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      have := ih hne'
      simpa [List.getLast_cons hne'] using this

private theorem stutterReach_to_chain {S T : Type} {Step : (S × T) → (S × T) → Prop}
    {s : S} {a b : T} (h : StutterReach Step s a b) : Nonempty (HiddenChain Step s a b) := by
  induction h with
  | refl x =>
    exact ⟨⟨[x], List.cons_ne_nil _ _, rfl, rfl, fun r hr => by simp at hr⟩⟩
  | @step x y z hxy _ ih =>
    rcases ih with ⟨c⟩
    refine ⟨⟨x :: c.nodes, List.cons_ne_nil _ _, rfl, ?_, ?_⟩⟩
    · simp only [List.getLast_cons c.nonempty, c.last_eq]
    · intro r hr
      cases r with
      | zero =>
        have hhead : c.nodes[0]'(list_len_pos c.nonempty) = y :=
          (getElem_zero_eq_head c.nodes c.nonempty).trans c.head_eq
        simpa [hhead] using hxy
      | succ m =>
        exact c.steps m (by simpa using hr)

/-- Segment locator for splicing nonempty finite chains of lengths `len n > 0` into `Nat`. -/
private def locate (len : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | i + 1 =>
      let p := locate len i
      if p.2 + 1 < len p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

private theorem locate_snd_lt (len : Nat → Nat) (hlen : ∀ n, 0 < len n) (i : Nat) :
    (locate len i).2 < len (locate len i).1 := by
  induction i with
  | zero => exact hlen 0
  | succ k _ =>
    simp only [locate]
    split
    · assumption
    · exact hlen _

private theorem locate_reaches_all (len : Nat → Nat) (hlen : ∀ n, 0 < len n) :
    ∀ n, ∃ i, locate len i = (n, 0) := by
  intro n
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    rcases ih with ⟨i, hi⟩
    have hWalk : ∀ r, r < len m → locate len (i + r) = (m, r) := by
      intro r
      induction r with
      | zero => intro _; exact hi
      | succ d ihd =>
        intro hd
        have hprev := ihd (by omega)
        rw [← Nat.add_assoc]
        simp only [locate, hprev, hd, ↓reduceIte]
    have hLast := hWalk (len m - 1) (by have := hlen m; omega)
    refine ⟨i + (len m - 1) + 1, ?_⟩
    simp only [locate, hLast]
    have hnot : ¬ (len m - 1 + 1 < len m) := by have := hlen m; omega
    simp only [hnot, ↓reduceIte]

private theorem locate_fst_stutterMap (len : Nat → Nat) (hlen : ∀ n, 0 < len n) :
    StutterMap (fun i => (locate len i).1) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    simp only [locate]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro n
    rcases locate_reaches_all len hlen n with ⟨i, hi⟩
    exact ⟨i, by rw [hi]; exact Nat.le_refl n⟩

/-- **Soundness & Completeness of Belief-Set Tracking (`safety_existsVar_iff_belief_nonempty`):**
Over any finite typed domain `[Fintype T]`, a behavior `σ` satisfies `\EE x : T . SafetySpec Init Step`
if and only if every on-the-fly belief set `beliefAt Init Step σ n` is nonempty.
- **Completeness (`→`):** any stuttering-equivalent witness `(σ', χ)` projects into `beliefAt σ n`
  at every step `n`.
- **Soundness (`←`):** if every `beliefAt σ n` is nonempty, König's Lemma extracts an infinite
  witness backbone `w : Nat → T`, and splicing finite hidden-step chains produces a stuttering
  expansion `(σ', χ)` satisfying `SafetySpec Init Step`. -/
theorem safety_existsVar_iff_belief_nonempty {S T : Type} [Fintype T]
    (Init : S × T → Prop) (Step : (S × T) → (S × T) → Prop) (σ : Behavior S) :
    existsVar (SafetySpec Init Step) σ ↔
      ∀ n : Nat, ∃ x : T, beliefAt Init Step σ n x := by
  constructor
  · -- Completeness
    rintro ⟨σ', ⟨τ, ⟨f₁, hf₁, hEq₁⟩, ⟨f₂, hf₂, hEq₂⟩⟩, χ, hInit, hNext⟩ n
    have hMem : ∀ j, beliefAt Init Step σ' j (χ j) := by
      intro j
      induction j with
      | zero => exact ⟨χ 0, hInit, .refl (χ 0)⟩
      | succ k ih => exact ⟨χ k, ih, χ (k + 1), hNext k, .refl (χ (k + 1))⟩
    rcases hf₂.surj (f₁ n) with ⟨j, hj⟩
    refine ⟨χ j, ?_⟩
    have h1 := (beliefAt_stutterRefines Init Step hf₂ hEq₂ j (χ j)).mp (hMem j)
    rw [hj] at h1
    exact (beliefAt_stutterRefines Init Step hf₁ hEq₁ n (χ j)).mpr h1
  · -- Soundness via König's Lemma + hidden-chain splicing
    intro hNonempty
    let Edge (n : Nat) (x y : T) : Prop :=
      ∃ x', StepOrStutter Step (σ n, x) (σ (n + 1), x') ∧ StutterReach Step (σ (n + 1)) x' y
    rcases konig_lemma (beliefAt Init Step σ) Edge hNonempty
      (fun n y hy => by rcases hy with ⟨x, hx, x', hst, hr⟩; exact ⟨x, hx, x', hst, hr⟩)
      with ⟨w, hwP, hwE⟩
    -- Extract a finite hidden-step chain for segment 0 and each segment n + 1.
    have hSeg0 : ∃ x₀, Init (σ 0, x₀) ∧ Nonempty (HiddenChain Step (σ 0) x₀ (w 0)) := by
      rcases hwP 0 with ⟨x₀, hInit, hr⟩
      exact ⟨x₀, hInit, stutterReach_to_chain hr⟩
    have hSegSucc : ∀ n, ∃ x', StepOrStutter Step (σ n, w n) (σ (n + 1), x') ∧
        Nonempty (HiddenChain Step (σ (n + 1)) x' (w (n + 1))) := by
      intro n
      rcases hwE n with ⟨x', hst, hr⟩
      exact ⟨x', hst, stutterReach_to_chain hr⟩
    let segStart : Nat → T
      | 0 => Classical.choose hSeg0
      | n + 1 => Classical.choose (hSegSucc n)
    let segChain : (n : Nat) → HiddenChain Step (σ n) (segStart n) (w n)
      | 0 => Classical.choice (Classical.choose_spec hSeg0).2
      | n + 1 => Classical.choice (Classical.choose_spec (hSegSucc n)).2
    let len : Nat → Nat := fun n => (segChain n).nodes.length
    have hlen : ∀ n, 0 < len n := fun n => list_len_pos (segChain n).nonempty
    let f : Nat → Nat := fun i => (locate len i).1
    let σ' : Behavior S := fun i => σ (f i)
    let getSeg : Nat × Nat → T := fun p => (segChain p.1).nodes.getD p.2 (w 0)
    let χ : Behavior T := fun i => getSeg (locate len i)
    refine ⟨σ', (stutterRefines_to_equiv ⟨f, locate_fst_stutterMap len hlen, fun _ => rfl⟩).symm,
            χ, ?_, ?_⟩
    · -- Initial state
      have h0 : χ 0 = segStart 0 := by
        show getSeg (0, 0) = segStart 0
        simp only [getSeg, list_getD_eq _ _ _ (hlen 0)]
        rw [getElem_zero_eq_head _ (segChain 0).nonempty, (segChain 0).head_eq]
      simp only [pairBehavior, σ', f, locate]
      rw [h0]
      exact (Classical.choose_spec hSeg0).1
    · -- Every step is either an internal hidden step in `segChain n` or the cross-segment step
      intro i
      have hlt0 := locate_snd_lt len hlen i
      rcases hloc : locate len i with ⟨n, r⟩
      have hlt : r < (segChain n).nodes.length := by
        simpa [hloc, len] using hlt0
      by_cases hIn : r + 1 < len n
      · left
        have hloc1 : locate len (i + 1) = (n, r + 1) := by
          simp only [locate, hloc, hIn, ↓reduceIte]
        have hχi : χ i = (segChain n).nodes[r]'hlt := by
          show getSeg (locate len i) = _
          rw [hloc]
          exact list_getD_eq _ _ _ hlt
        have hIn' : r + 1 < (segChain n).nodes.length := hIn
        have hχi1 : χ (i + 1) = (segChain n).nodes[r + 1]'hIn' := by
          show getSeg (locate len (i + 1)) = _
          rw [hloc1]
          exact list_getD_eq _ _ _ hIn'
        simp only [pairBehavior, σ', f, hloc, hloc1, hχi, hχi1]
        exact (segChain n).steps r hIn'
      · have hreq : r = (segChain n).nodes.length - 1 := by
          have : ¬ (r + 1 < (segChain n).nodes.length) := hIn
          omega
        have hloc1 : locate len (i + 1) = (n + 1, 0) := by
          simp only [locate, hloc, hIn, ↓reduceIte]
        have hχi : χ i = w n := by
          have h1 : χ i = (segChain n).nodes[r]'hlt := by
            show getSeg (locate len i) = _
            rw [hloc]
            exact list_getD_eq _ _ _ hlt
          rw [h1]
          have hsub : (segChain n).nodes[r]'hlt =
              (segChain n).nodes[(segChain n).nodes.length - 1]'(Nat.sub_lt (hlen n) Nat.zero_lt_one) := by
            congr 1
          rw [hsub, getElem_last_eq_getLast _ (segChain n).nonempty, (segChain n).last_eq]
        have hχi1 : χ (i + 1) = segStart (n + 1) := by
          have h1 : χ (i + 1) = (segChain (n + 1)).nodes[0]'(hlen (n + 1)) := by
            show getSeg (locate len (i + 1)) = _
            rw [hloc1]
            exact list_getD_eq _ _ _ (hlen (n + 1))
          rw [h1, getElem_zero_eq_head _ (segChain (n + 1)).nonempty, (segChain (n + 1)).head_eq]
        simp only [pairBehavior, σ', f, hloc, hloc1, hχi, hχi1]
        exact (Classical.choose_spec (hSegSucc n)).1

/-- **Finite-Domain Prophecy Witness (`prophecy_existsVar_witness`):**
Demonstrates that `\EE x : Bool . F` (checked via `beliefAt`) automatically discharges a
prophecy-variable refinement where no state-only refinement mapping `f : Option Bool → Bool`
exists: visible state starts at `none` and transitions to `some b`, while hidden prophecy
variable `x : Bool` guesses `b` at step 0 and stays constant (`x' = x`) until verified. -/
theorem prophecy_existsVar_witness :
    let Init : Option Bool × Bool → Prop := fun p => p.1 = none
    let Step : (Option Bool × Bool) → (Option Bool × Bool) → Prop :=
      fun p q => p.1 = none ∧ q.1 = some p.2 ∧ q.2 = p.2
    -- 1. No state-only refinement mapping `f : Option Bool → Bool` works for both choices.
    (¬ ∃ f : Option Bool → Bool,
        ∀ b : Bool,
          let σ : Behavior (Option Bool) := fun i => if i = 0 then none else some b
          SafetySpec Init Step (pairBehavior σ (fun i => f (σ i)))) ∧
    -- 2. Yet `\EE x : Bool . SafetySpec Init Step` holds for BOTH `b = false` and `b = true`,
    --    and `beliefAt` tracks `{false, true}` at step 0 then `{b}` at step ≥ 1!
    (∀ b : Bool,
      let σ : Behavior (Option Bool) := fun i => if i = 0 then none else some b
      existsVar (SafetySpec Init Step) σ ∧
      (∀ x : Bool, beliefAt Init Step σ 0 x) ∧
      (∀ x : Bool, beliefAt Init Step σ 1 x ↔ x = b)) := by
  intro Init Step
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hFalse := hf false
    have hTrue := hf true
    rcases hFalse.2 0 with ⟨_, hEqF, _⟩ | hstF
    · rcases hTrue.2 0 with ⟨_, hEqT, _⟩ | hstT
      · simp [pairBehavior] at hEqF hEqT
        rw [hEqF] at hEqT
        exact Bool.noConfusion hEqT
      · simp [pairBehavior] at hstT
    · simp [pairBehavior] at hstF
  · intro b σ
    have hB0 : ∀ x : Bool, beliefAt Init Step σ 0 x := by
      intro x
      exact ⟨x, rfl, .refl x⟩
    have hB1 : ∀ x : Bool, beliefAt Init Step σ 1 x ↔ x = b := by
      intro x
      constructor
      · rintro ⟨a, _, c, hst, hrc⟩
        have hcb : c = b := by
          rcases hst with ⟨_, hq1, hq2⟩ | hstEq
          · simp only [σ] at hq1
            cases hq1; exact hq2
          · have hfst := congrArg Prod.fst hstEq
            simp [σ] at hfst
        cases hrc with
        | refl _ => exact hcb
        | step hstep _ => simp [Step, σ] at hstep
      · intro hxb
        subst hxb
        exact ⟨x, hB0 x, x, Or.inl ⟨rfl, rfl, rfl⟩, .refl x⟩
    refine ⟨?_, hB0, hB1⟩
    rw [safety_existsVar_iff_belief_nonempty]
    intro n
    cases n with
    | zero => exact ⟨b, hB0 b⟩
    | succ k =>
      refine ⟨b, ?_⟩
      induction k with
      | zero => exact (hB1 b).mpr rfl
      | succ m ihm =>
        exact ⟨b, ihm, b, Or.inr rfl, .refl b⟩

/-! ## Part 5: Universal Behavioral Quantification (`\AA x : T . F`) & Product Graph

Checking `\AA x : T . F` over a system `(M, Fair)` (with stuttering-invariant fairness `Fair`)
reduces directly to checking `F` on the `S × T` product system where `s` follows `Next_S ∨ UNCHANGED s`
and `x` ranges nondeterministically over `T`.
-/

/-- Product-system initial predicate: `s` satisfies `M.init`, `x : T` is arbitrary. -/
def ProdInit {S T : Type} (M : TransitionSystem S) : (S × T) → Prop :=
  fun p => M.init p.1

/-- Product-system transition relation: `s` steps via `[M.next]_s`, `x' : T` is arbitrary. -/
def ProdNext {S T : Type} (M : TransitionSystem S) : (S × T) → (S × T) → Prop :=
  fun p q => StepOrStutter M.next p.1 q.1

/-- **Product-Graph Equivalence for `\AA x : T . F` (`forallVar_iff_product`):**
For any transition system `M : TransitionSystem S`, stuttering-invariant fairness `Fair`,
and arbitrary temporal property `F : Behavior (S × T) → Prop` (safety or liveness),
every fair behavior of `M` satisfies `forallVar F` iff every fair behavior of the `S × T`
product system satisfies `F`. -/
theorem forallVar_iff_product {S T : Type} [Fintype T]
    (M : TransitionSystem S) (Fair : Behavior S → Prop) (hFairStut : StutterInv Fair)
    (F : Behavior (S × T) → Prop) :
    (∀ σ : Behavior S, SafetySpec M.init M.next σ → Fair σ → forallVar F σ) ↔
    (∀ ρ : Behavior (S × T),
      SafetySpec (ProdInit M) (ProdNext M) ρ → Fair (fun i => (ρ i).1) → F ρ) := by
  constructor
  · intro hAll ρ ⟨hInit, hNext⟩ hFair
    let σ : Behavior S := fun i => (ρ i).1
    let χ : Behavior T := fun i => (ρ i).2
    have hNextS : NextOrStutter M.next σ := by
      intro i
      rcases hNext i with (hs | hst) | hpair
      · exact Or.inl hs
      · exact Or.inr hst
      · exact Or.inr (congrArg Prod.fst hpair)
    have hPairEq : pairBehavior σ χ = ρ := by
      funext i; rfl
    rw [← hPairEq]
    exact hAll σ ⟨hInit, hNextS⟩ hFair σ (StutterEquiv.refl σ) χ
  · intro hProd σ hSpec hFair σ' hEq χ
    have hStut := stuttering_invariance (R := M.next) (A := M.next) hEq (.state fun _ => True)
    have hInit' : M.init (σ' 0) := by rw [← hStut.1]; exact hSpec.1
    have hNext' : NextOrStutter M.next σ' := hStut.2.1.mp hSpec.2
    have hFair' : Fair σ' := (hFairStut σ σ' hEq).mp hFair
    refine hProd (pairBehavior σ' χ) ⟨hInit', ?_⟩ hFair'
    intro i
    exact Or.inl (hNext' i)

/-- Synchronous product-graph equivalence for `forallVarSync`. -/
theorem forallVarSync_iff_product {S T : Type} [Fintype T]
    (M : TransitionSystem S) (Fair : Behavior S → Prop)
    (F : Behavior (S × T) → Prop) :
    (∀ σ : Behavior S, SafetySpec M.init M.next σ → Fair σ → forallVarSync F σ) ↔
    (∀ ρ : Behavior (S × T),
      SafetySpec (ProdInit M) (ProdNext M) ρ → Fair (fun i => (ρ i).1) → F ρ) := by
  constructor
  · intro hAll ρ ⟨hInit, hNext⟩ hFair
    let σ : Behavior S := fun i => (ρ i).1
    let χ : Behavior T := fun i => (ρ i).2
    have hNextS : NextOrStutter M.next σ := by
      intro i
      rcases hNext i with (hs | hst) | hpair
      · exact Or.inl hs
      · exact Or.inr hst
      · exact Or.inr (congrArg Prod.fst hpair)
    have hPairEq : pairBehavior σ χ = ρ := by funext i; rfl
    rw [← hPairEq]
    exact hAll σ ⟨hInit, hNextS⟩ hFair χ
  · intro hProd σ hSpec hFair χ
    refine hProd (pairBehavior σ χ) ⟨hSpec.1, fun i => Or.inl (hSpec.2 i)⟩ hFair

/-! ## Part 6: Finite Cardinality, Reachability, SCC Stabilization & Automaton Foundations -/

/-- A predicate `P : Nat → Prop` holds infinitely often (`□◇P`). -/
def InfOften (P : Nat → Prop) : Prop :=
  ∀ k : Nat, ∃ m : Nat, m ≥ k ∧ P m

private theorem exists_least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  rcases h with ⟨N, hN⟩
  suffices ∀ k, (∃ n ≤ k, P n) → ∃ n, P n ∧ ∀ m, m < n → ¬ P m from
    this N ⟨N, Nat.le_refl N, hN⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨n, hn, hPn⟩
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨0, hPn, fun _ hm => by omega⟩
  | succ k ih =>
    rintro ⟨n, hn, hPn⟩
    by_cases hPrev : ∃ m ≤ k, P m
    · exact ih hPrev
    · have hEq : n = k + 1 := Classical.byContradiction fun hne =>
        hPrev ⟨n, by omega, hPn⟩
      subst hEq
      exact ⟨k + 1, hPn, fun m hm hPm => hPrev ⟨m, by omega, hPm⟩⟩

/-- Duplicate-free list predicate. -/
private inductive NoDupList {α : Type} : List α → Prop where
  | nil : NoDupList []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDupList xs → NoDupList (x :: xs)

/-- Classical deduplication of a finite list. -/
private noncomputable def dedupList {α : Type} : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

private theorem mem_dedupList {α : Type} {xs : List α} {a : α} :
    a ∈ dedupList xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons x tl ih =>
    simp only [dedupList]
    by_cases hx : x ∈ tl
    · simp only [hx, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h); exact hx; exact h
    · simp only [hx, ↓reduceIte, List.mem_cons, ih]

private theorem noDup_dedupList {α : Type} (xs : List α) : NoDupList (dedupList xs) := by
  induction xs with
  | nil => exact .nil
  | cons x tl ih =>
    simp only [dedupList]
    by_cases hx : x ∈ tl
    · simp only [hx, ↓reduceIte]; exact ih
    · simp only [hx, ↓reduceIte]
      exact .cons (fun h => hx (mem_dedupList.mp h)) ih

/-- Number of elements of `xs` satisfying `P`. -/
private noncomputable def listCard {α : Type} (xs : List α) (P : α → Prop) : Nat :=
  match xs with
  | [] => 0
  | x :: tl => (if P x then 1 else 0) + listCard tl P

private theorem listCard_mono {α : Type} (xs : List α) {P R : α → Prop}
    (h : ∀ x, P x → R x) : listCard xs P ≤ listCard xs R := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x tl ih =>
    simp only [listCard]
    by_cases hP : P x
    · have hR : R x := h x hP
      simp only [hP, hR, ↓reduceIte]; omega
    · simp only [hP, ↓reduceIte]
      split <;> omega

private theorem listCard_strict_lt {α : Type} {xs : List α} {P R : α → Prop}
    (hSub : ∀ x, P x → R x) (hWit : ∃ x ∈ xs, R x ∧ ¬ P x) :
    listCard xs P < listCard xs R := by
  induction xs with
  | nil =>
    rcases hWit with ⟨_, hmem, _⟩
    cases hmem
  | cons a tl ih =>
    rcases hWit with ⟨x, hmem, hRx, hnPx⟩
    simp only [listCard]
    rcases List.mem_cons.mp hmem with rfl | hmemTl
    · have hle := listCard_mono tl hSub
      simp only [hnPx, hRx, ↓reduceIte]; omega
    · have hlt := ih ⟨x, hmemTl, hRx, hnPx⟩
      by_cases hPa : P a
      · have hRa := hSub a hPa
        simp only [hPa, hRa, ↓reduceIte]; omega
      · simp only [hPa, ↓reduceIte]
        split <;> omega

private theorem listCard_eq_zero_iff {α : Type} (xs : List α) (P : α → Prop) :
    listCard xs P = 0 ↔ ∀ x ∈ xs, ¬ P x := by
  induction xs with
  | nil => simp [listCard]
  | cons a tl ih =>
    simp only [listCard, List.mem_cons]
    constructor
    · intro h0 x hx
      by_cases hPa : P a
      · simp only [hPa, ↓reduceIte] at h0; omega
      · simp only [hPa, ↓reduceIte] at h0
        rcases hx with rfl | htl
        · exact hPa
        · exact (ih.mp (by omega)) x htl
    · intro hAll
      have hPa : ¬ P a := hAll a (Or.inl rfl)
      have hTl : listCard tl P = 0 := ih.mpr (fun x hx => hAll x (Or.inr hx))
      simp [hPa, hTl]

/-- Cardinality of a predicate `P : Q → Prop` over a finite domain `[Fintype Q]`. -/
noncomputable def predCard {Q : Type} [Fintype Q] (P : Q → Prop) : Nat :=
  listCard (dedupList (Fintype.elems (T := Q))) P

theorem predCard_mono {Q : Type} [Fintype Q] {P R : Q → Prop}
    (h : ∀ q, P q → R q) : predCard P ≤ predCard R :=
  listCard_mono _ h

theorem predCard_strict_lt {Q : Type} [Fintype Q] {P R : Q → Prop}
    (hSub : ∀ q, P q → R q) (hWit : ∃ q, R q ∧ ¬ P q) : predCard P < predCard R := by
  rcases hWit with ⟨q, hRq, hnPq⟩
  exact listCard_strict_lt hSub ⟨q, mem_dedupList.mpr (Fintype.complete q), hRq, hnPq⟩

theorem predCard_eq_zero_iff {Q : Type} [Fintype Q] (P : Q → Prop) :
    predCard P = 0 ↔ ∀ q, ¬ P q := by
  rw [predCard, listCard_eq_zero_iff]
  exact ⟨fun h q => h q (mem_dedupList.mpr (Fintype.complete q)), fun h q _ => h q⟩

/-- Every non-increasing `Nat` sequence eventually stabilizes. -/
private theorem nat_antitone_stabilizes (f : Nat → Nat) (hDec : ∀ i, f (i + 1) ≤ f i) :
    ∃ N, ∀ i, N ≤ i → f i = f N := by
  suffices ∀ B, (∃ N, f N ≤ B) → ∃ N, ∀ i, N ≤ i → f i = f N from
    this (f 0) ⟨0, Nat.le_refl _⟩
  intro B
  induction B with
  | zero =>
    rintro ⟨N, hN⟩
    have hMono : ∀ {a b}, a ≤ b → f b ≤ f a := by
      intro a b hab
      induction hab with
      | refl => exact Nat.le_refl _
      | @step m _ ih => exact Nat.le_trans (hDec m) ih
    refine ⟨N, fun i hi => ?_⟩
    have := hMono hi
    omega
  | succ b ih =>
    rintro ⟨N, hN⟩
    by_cases hDrop : ∃ M, N ≤ M ∧ f M ≤ b
    · rcases hDrop with ⟨M, _, hM⟩
      exact ih ⟨M, hM⟩
    · have hMono : ∀ {a b}, a ≤ b → f b ≤ f a := by
        intro a b hab
        induction hab with
        | refl => exact Nat.le_refl _
        | @step m _ ih => exact Nat.le_trans (hDec m) ih
      refine ⟨N, fun i hi => ?_⟩
      have hle : f i ≤ f N := hMono hi
      have hgt : ¬ f i ≤ b := fun h => hDrop ⟨i, hi, h⟩
      have hgtN : ¬ f N ≤ b := fun h => hDrop ⟨N, Nat.le_refl N, h⟩
      omega

/-- Every finite-domain `Q` yields a finite powerset `Fintype (Q → Prop)`. -/
private def powerList {Q : Type} : List Q → List (Q → Prop)
  | [] => [fun _ => False]
  | x :: xs => powerList xs ++ (powerList xs).map (fun P q => q = x ∨ P q)

private theorem mem_powerList {Q : Type} (xs : List Q) (P : Q → Prop)
    (hSub : ∀ q, P q → q ∈ xs) : P ∈ powerList xs := by
  induction xs generalizing P with
  | nil =>
    have hEq : P = (fun _ => False) := by
      funext q; apply propext
      exact Iff.intro (fun h => nomatch (hSub q h)) False.elim
    rw [hEq]; simp [powerList]
  | cons x tl ih =>
    let P' : Q → Prop := fun q => q ≠ x ∧ P q
    have hSub' : ∀ q, P' q → q ∈ tl := by
      intro q ⟨hne, hPq⟩
      rcases List.mem_cons.mp (hSub q hPq) with rfl | htl
      · exact False.elim (hne rfl)
      · exact htl
    have hMem' : P' ∈ powerList tl := ih P' hSub'
    simp only [powerList, List.mem_append, List.mem_map]
    by_cases hPx : P x
    · right
      refine ⟨P', hMem', ?_⟩
      funext q; apply propext
      by_cases hqx : q = x
      · subst hqx; simp [hPx]
      · simp [P', hqx]
    · left
      have hEq : P' = P := by
        funext q; apply propext
        constructor
        · exact fun h => h.2
        · intro hPq; exact ⟨fun hqx => hPx (hqx ▸ hPq), hPq⟩
      rw [← hEq]; exact hMem'

noncomputable instance {Q : Type} [Fintype Q] : Fintype (Q → Prop) where
  elems := powerList (Fintype.elems (T := Q))
  complete := fun P => mem_powerList _ P (fun q _ => Fintype.complete q)

/-- Pigeonhole on `[Fintype Q]`: an infinite sequence visiting `P` infinitely often
visits some `q` with `P q` at two distinct indices `i < j`. -/
private theorem fintype_infOften_repeat {Q : Type} [Fintype Q] (ρ : Nat → Q) (P : Q → Prop)
    (hInf : InfOften (fun i => P (ρ i))) :
    ∃ q, P q ∧ InfOften (fun i => ρ i = q) := by
  have hEx : ∀ k, ∃ q ∈ Fintype.elems (T := Q), ∃ m ≥ k, ρ m = q ∧ P q := by
    intro k
    rcases hInf k with ⟨m, hm, hPm⟩
    exact ⟨ρ m, Fintype.complete (ρ m), m, hm, rfl, hPm⟩
  rcases list_infinite_pigeonhole (Fintype.elems (T := Q))
    (fun q k => ∃ m ≥ k, ρ m = q ∧ P q)
    (fun q k₁ k₂ hle ⟨m, hm, hEq, hPq⟩ => ⟨m, Nat.le_trans hle hm, hEq, hPq⟩)
    hEx with ⟨q, _, hq⟩
  rcases hq 0 with ⟨_, _, _, hPq⟩
  exact ⟨q, hPq, fun k => by rcases hq k with ⟨m, hm, hEq, _⟩; exact ⟨m, hm, hEq⟩⟩

/-- Reflexive-transitive reachability in a directed graph `E : Q → Q → Prop`. -/
inductive GraphReach {Q : Type} (E : Q → Q → Prop) : Q → Q → Prop where
  | refl (q : Q) : GraphReach E q q
  | step {a b c : Q} : E a b → GraphReach E b c → GraphReach E a c

theorem GraphReach.trans {Q : Type} {E : Q → Q → Prop} {a b c : Q}
    (h1 : GraphReach E a b) (h2 : GraphReach E b c) : GraphReach E a c := by
  induction h1 with
  | refl _ => exact h2
  | step hab _ ih => exact .step hab (ih h2)

/-- Nonempty (1+ step) reachability in a directed graph `E : Q → Q → Prop`. -/
def GraphReachPlus {Q : Type} (E : Q → Q → Prop) (a b : Q) : Prop :=
  ∃ c, E a c ∧ GraphReach E c b

theorem GraphReachPlus.toReach {Q : Type} {E : Q → Q → Prop} {a b : Q}
    (h : GraphReachPlus E a b) : GraphReach E a b := by
  rcases h with ⟨c, hac, hcb⟩
  exact .step hac hcb

theorem GraphReachPlus.trans_reach {Q : Type} {E : Q → Q → Prop} {a b c : Q}
    (h1 : GraphReachPlus E a b) (h2 : GraphReach E b c) : GraphReachPlus E a c := by
  rcases h1 with ⟨d, had, hdb⟩
  exact ⟨d, had, hdb.trans h2⟩

theorem GraphReach.trans_plus {Q : Type} {E : Q → Q → Prop} {a b c : Q}
    (h1 : GraphReach E a b) (h2 : GraphReachPlus E b c) : GraphReachPlus E a c := by
  cases h1 with
  | refl _ => exact h2
  | step had hdb => exact ⟨_, had, hdb.trans h2.toReach⟩

/-- Mutual reachability (same strongly connected component in `E`). -/
def SameScc {Q : Type} (E : Q → Q → Prop) (a b : Q) : Prop :=
  GraphReach E a b ∧ GraphReach E b a

theorem SameScc.refl {Q : Type} {E : Q → Q → Prop} (a : Q) : SameScc E a a :=
  ⟨.refl a, .refl a⟩

theorem SameScc.symm {Q : Type} {E : Q → Q → Prop} {a b : Q} (h : SameScc E a b) :
    SameScc E b a :=
  ⟨h.2, h.1⟩

theorem SameScc.trans {Q : Type} {E : Q → Q → Prop} {a b c : Q}
    (h1 : SameScc E a b) (h2 : SameScc E b c) : SameScc E a c :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

private theorem path_to_graphReach {Q : Type} {E : Q → Q → Prop} {ρ : Nat → Q}
    (hStep : ∀ i, E (ρ i) (ρ (i + 1))) :
    ∀ {i j}, i ≤ j → GraphReach E (ρ i) (ρ j) := by
  intro i j hij
  induction hij with
  | refl => exact .refl _
  | @step m _ ih =>
    rw [Nat.succ_eq_add_one]
    exact ih.trans (.step (hStep m) (.refl _))

private theorem path_to_graphReachPlus {Q : Type} {E : Q → Q → Prop} {ρ : Nat → Q}
    (hStep : ∀ i, E (ρ i) (ρ (i + 1))) {i j : Nat} (hlt : i < j) :
    GraphReachPlus E (ρ i) (ρ j) :=
  ⟨ρ (i + 1), hStep i, path_to_graphReach hStep (Nat.succ_le_of_lt hlt)⟩

/-- **SCC Stabilization (`run_eventually_in_scc`):**
Any infinite path in a finite graph `[Fintype Q]` eventually stays forever inside a
single cyclic strongly connected component. -/
theorem run_eventually_in_scc {Q : Type} [Fintype Q] {E : Q → Q → Prop}
    (ρ : Nat → Q) (hStep : ∀ i, E (ρ i) (ρ (i + 1))) :
    ∃ N, GraphReachPlus E (ρ N) (ρ N) ∧ ∀ i, N ≤ i → SameScc E (ρ N) (ρ i) := by
  let reachCard : Nat → Nat := fun i => predCard (fun q => GraphReach E (ρ i) q)
  have hDec : ∀ i, reachCard (i + 1) ≤ reachCard i := by
    intro i
    exact predCard_mono (fun q hq => .step (hStep i) hq)
  rcases nat_antitone_stabilizes reachCard hDec with ⟨N, hStab⟩
  have hSame : ∀ i, N ≤ i → SameScc E (ρ N) (ρ i) := by
    intro i hi
    refine ⟨path_to_graphReach hStep hi, Classical.byContradiction fun hNot => ?_⟩
    have hSub : ∀ q, GraphReach E (ρ i) q → GraphReach E (ρ N) q :=
      fun q hq => (path_to_graphReach hStep hi).trans hq
    have hLt : reachCard i < reachCard N :=
      predCard_strict_lt hSub ⟨ρ N, .refl (ρ N), hNot⟩
    have hEq := hStab i hi
    omega
  refine ⟨N, ?_, hSame⟩
  exact ⟨ρ (N + 1), hStep N, (hSame (N + 1) (Nat.le_succ N)).2⟩

/-! ### Nondeterministic Büchi Automata (`NBA`), Generalized Büchi Automata (`GBA`),
    and Step-Labeled Automata (`StepNBA`, `StepTNBA`) -/

/-- Standard nondeterministic Büchi automaton (NBA) over alphabet `Alph`. -/
structure NBA (Q Alph : Type) where
  init : Q → Prop
  trans : Q → Alph → Q → Prop
  acc : Q → Prop

/-- Underlying unlabeled transition graph of an `NBA`. -/
def NBA.Edge {Q Alph : Type} (A : NBA Q Alph) (q q' : Q) : Prop :=
  ∃ a : Alph, A.trans q a q'

/-- A valid infinite run of `A` on `w : Behavior Alph`. -/
def NBA.Run {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) (ρ : Nat → Q) : Prop :=
  A.init (ρ 0) ∧ ∀ i, A.trans (ρ i) (w i) (ρ (i + 1))

/-- An accepting infinite run of `A` on `w : Behavior Alph`. -/
def NBA.AcceptingRun {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) (ρ : Nat → Q) : Prop :=
  A.Run w ρ ∧ InfOften (fun i => A.acc (ρ i))

/-- The ω-language accepted by `A`. -/
def NBA.Accepts {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) : Prop :=
  ∃ ρ : Nat → Q, A.AcceptingRun w ρ

/-- Generalized Büchi automaton (GBA) with `k` acceptance sets over alphabet `Alph`. -/
structure GBA (Q Alph : Type) (k : Nat) where
  init : Q → Prop
  trans : Q → Alph → Q → Prop
  acc : Fin k → Q → Prop

/-- Underlying unlabeled transition graph of a `GBA`. -/
def GBA.Edge {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) (q q' : Q) : Prop :=
  ∃ a : Alph, G.trans q a q'

/-- A valid infinite run of a `GBA` on `w : Behavior Alph`. -/
def GBA.Run {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) (w : Behavior Alph) (ρ : Nat → Q) : Prop :=
  G.init (ρ 0) ∧ ∀ i, G.trans (ρ i) (w i) (ρ (i + 1))

/-- An accepting infinite run of a `GBA`: visits every acceptance set infinitely often. -/
def GBA.AcceptingRun {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) (w : Behavior Alph) (ρ : Nat → Q) : Prop :=
  G.Run w ρ ∧ ∀ j : Fin k, InfOften (fun i => G.acc j (ρ i))

/-- The ω-language accepted by a `GBA`. -/
def GBA.Accepts {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) (w : Behavior Alph) : Prop :=
  ∃ ρ : Nat → Q, G.AcceptingRun w ρ

/-- Step-labeled state-based Büchi automaton over state space `S`
(matching `spock_engine`'s `Nba` with state literals and step literals). -/
structure StepNBA (Q S : Type) where
  init : Q → S → Prop
  step : Q → S → S → Q → Prop
  acc : Q → Prop

def StepNBA.Run {Q S : Type} (A : StepNBA Q S) (σ : Behavior S) (ρ : Nat → Q) : Prop :=
  A.init (ρ 0) (σ 0) ∧ ∀ i, A.step (ρ i) (σ i) (σ (i + 1)) (ρ (i + 1))

def StepNBA.AcceptingRun {Q S : Type} (A : StepNBA Q S) (σ : Behavior S) (ρ : Nat → Q) : Prop :=
  A.Run σ ρ ∧ InfOften (fun i => A.acc (ρ i))

def StepNBA.Accepts {Q S : Type} (A : StepNBA Q S) (σ : Behavior S) : Prop :=
  ∃ ρ : Nat → Q, A.AcceptingRun σ ρ

/-- Step-labeled transition-based Büchi automaton over state space `S`
(matching `ProjAutomaton` in `exists_var.rs`). -/
structure StepTNBA (Q S : Type) where
  init : Q → S → Prop
  step : Q → S → S → Q → Prop
  accStep : Q → S → S → Q → Prop

def StepTNBA.Edge {Q S : Type} (A : StepTNBA Q S) (q q' : Q) : Prop :=
  ∃ s s', A.step q s s' q'

def StepTNBA.AccEdge {Q S : Type} (A : StepTNBA Q S) (q q' : Q) : Prop :=
  ∃ s s', A.step q s s' q' ∧ A.accStep q s s' q'

def StepTNBA.Run {Q S : Type} (A : StepTNBA Q S) (σ : Behavior S) (ρ : Nat → Q) : Prop :=
  A.init (ρ 0) (σ 0) ∧ ∀ i, A.step (ρ i) (σ i) (σ (i + 1)) (ρ (i + 1))

def StepTNBA.AcceptingRun {Q S : Type} (A : StepTNBA Q S) (σ : Behavior S) (ρ : Nat → Q) : Prop :=
  A.Run σ ρ ∧ InfOften (fun i => A.accStep (ρ i) (σ i) (σ (i + 1)) (ρ (i + 1)))

def StepTNBA.Accepts {Q S : Type} (A : StepTNBA Q S) (σ : Behavior S) : Prop :=
  ∃ ρ : Nat → Q, A.AcceptingRun σ ρ

/-! ## Part 7: Live-Graph Pruning & Per-SCC Degeneralization

Mechanizes `automata::live_states`, `Nba::from_gba` (standard and per-SCC counter
degeneralization), and `ProjAutomaton::prune_live_graph`.
-/

/-- A state `q` of `A : NBA Q Alph` is *live* iff some infinite accepting run starts from `q`. -/
def NBA.IsLive {Q Alph : Type} (A : NBA Q Alph) (q : Q) : Prop :=
  ∃ (w : Behavior Alph) (ρ : Nat → Q),
    ρ 0 = q ∧ (∀ i, A.trans (ρ i) (w i) (ρ (i + 1))) ∧ InfOften (fun i => A.acc (ρ i))

/-- A state `q` of `A : NBA Q Alph` can reach an accepting cycle in `A`'s transition graph. -/
def NBA.CanReachAccCycle {Q Alph : Type} (A : NBA Q Alph) (q : Q) : Prop :=
  ∃ q_acc, GraphReach A.Edge q q_acc ∧ A.acc q_acc ∧ GraphReachPlus A.Edge q_acc q_acc

/-- Extract a finite labeled path witnessing `GraphReach (fun x y => ∃ l, trans x l y) a b`. -/
private structure LabeledPath {Q Alph : Type} (trans : Q → Alph → Q → Prop) (a b : Q) where
  len : Nat
  states : Nat → Q
  letters : (i : Nat) → i < len → Alph
  start_eq : states 0 = a
  end_eq : states len = b
  valid : ∀ (i : Nat) (hi : i < len), trans (states i) (letters i hi) (states (i + 1))

private theorem graphReach_to_labeledPath {Q Alph : Type} {trans : Q → Alph → Q → Prop}
    {a b : Q} (h : GraphReach (fun x y => ∃ l, trans x l y) a b) :
    Nonempty (LabeledPath trans a b) := by
  induction h with
  | refl x =>
    exact ⟨⟨0, fun _ => x, fun _ hi => False.elim (Nat.not_lt_zero _ hi),
      rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩⟩
  | @step x y z hxy _ ih =>
    rcases hxy with ⟨l, hl⟩
    rcases ih with ⟨p⟩
    refine ⟨⟨p.len + 1,
      fun i => match i with | 0 => x | k + 1 => p.states k,
      fun i hi => match i with | 0 => l | k + 1 => p.letters k (Nat.lt_of_succ_lt_succ hi),
      rfl, p.end_eq, ?_⟩⟩
    intro i hi
    cases i with
    | zero => simpa [p.start_eq] using hl
    | succ k => exact p.valid k (Nat.lt_of_succ_lt_succ hi)

private theorem graphReachPlus_to_labeledPath {Q Alph : Type} {trans : Q → Alph → Q → Prop}
    {a b : Q} (h : GraphReachPlus (fun x y => ∃ l, trans x l y) a b) :
    ∃ p : LabeledPath trans a b, 0 < p.len := by
  rcases h with ⟨c, ⟨l, hl⟩, hcb⟩
  rcases graphReach_to_labeledPath hcb with ⟨p⟩
  refine ⟨⟨p.len + 1,
    fun i => match i with | 0 => a | k + 1 => p.states k,
    fun i hi => match i with | 0 => l | k + 1 => p.letters k (Nat.lt_of_succ_lt_succ hi),
    rfl, p.end_eq, ?_⟩, Nat.zero_lt_succ _⟩
  intro i hi
  cases i with
  | zero => simpa [p.start_eq] using hl
  | succ k => exact p.valid k (Nat.lt_of_succ_lt_succ hi)

/-- **Exactness of Live-State Reachability (`nba_isLive_iff_canReachAccCycle`):**
In any finite-state NBA `A`, state `q` has an accepting infinite run starting at `q`
if and only if `q` can reach an accepting cycle in `A`'s transition graph. -/
theorem nba_isLive_iff_canReachAccCycle {Q Alph : Type} [Fintype Q] (A : NBA Q Alph) (q : Q) :
    A.IsLive q ↔ A.CanReachAccCycle q := by
  constructor
  · rintro ⟨w, ρ, h0, hStep, hInf⟩
    have hEdge : ∀ i, A.Edge (ρ i) (ρ (i + 1)) := fun i => ⟨w i, hStep i⟩
    rcases fintype_infOften_repeat ρ A.acc hInf with ⟨q_acc, hAcc, hRep⟩
    rcases hRep 0 with ⟨i, _, hi⟩
    rcases hRep (i + 1) with ⟨j, hj, hjEq⟩
    refine ⟨q_acc, ?_, hAcc, ?_⟩
    · rw [← h0, ← hi]
      exact path_to_graphReach hEdge (Nat.zero_le i)
    · have hCycle : GraphReachPlus A.Edge (ρ i) (ρ j) :=
        path_to_graphReachPlus hEdge (by omega)
      rwa [hi, hjEq] at hCycle
  · rintro ⟨q_acc, hReach, hAcc, hCycle⟩
    rcases graphReach_to_labeledPath hReach with ⟨pre⟩
    rcases graphReachPlus_to_labeledPath hCycle with ⟨cyc, hPos⟩
    let ρ : Nat → Q := fun i =>
      if i < pre.len then pre.states i
      else cyc.states ((i - pre.len) % cyc.len)
    let w : Behavior Alph := fun i =>
      if hi : i < pre.len then pre.letters i hi
      else cyc.letters ((i - pre.len) % cyc.len) (Nat.mod_lt _ hPos)
    refine ⟨w, ρ, ?_, ?_, ?_⟩
    · by_cases h0 : 0 < pre.len
      · simp [ρ, h0, pre.start_eq]
      · have hlen0 : pre.len = 0 := by omega
        have hEnd := pre.end_eq
        rw [hlen0, pre.start_eq] at hEnd
        simp [ρ, h0, cyc.start_eq, hEnd]
    · intro i
      by_cases hi : i < pre.len
      · by_cases hi1 : i + 1 < pre.len
        · simp only [ρ, w, hi, hi1, ↓reduceIte, ↓reduceDIte]
          exact pre.valid i hi
        · have heq : i + 1 = pre.len := by omega
          simp only [ρ, w, hi, hi1, ↓reduceIte, ↓reduceDIte]
          have hSub : (i + 1 - pre.len) % cyc.len = 0 := by rw [heq]; simp
          rw [hSub, cyc.start_eq]
          have hStep := pre.valid i hi
          rw [heq, pre.end_eq] at hStep
          exact hStep
      · have hi1 : ¬ (i + 1 < pre.len) := by omega
        simp only [ρ, w, hi, hi1, ↓reduceIte, ↓reduceDIte]
        let r := (i - pre.len) % cyc.len
        have hr : r < cyc.len := Nat.mod_lt _ hPos
        have hstep := cyc.valid r hr
        have hmod : (i + 1 - pre.len) % cyc.len = if r + 1 < cyc.len then r + 1 else 0 := by
          have hsub : i + 1 - pre.len = (i - pre.len) + 1 := by omega
          rw [hsub]
          by_cases hr1 : r + 1 < cyc.len
          · simp only [hr1, ↓reduceIte]
            calc ((i - pre.len) + 1) % cyc.len
                = ((i - pre.len) % cyc.len + 1 % cyc.len) % cyc.len := Nat.add_mod _ _ _
              _ = (r + 1) % cyc.len := by
                  rw [Nat.mod_eq_of_lt (by omega : 1 < cyc.len)]
              _ = r + 1 := Nat.mod_eq_of_lt hr1
          · have hreq : r + 1 = cyc.len := by omega
            simp only [hr1, ↓reduceIte]
            calc ((i - pre.len) + 1) % cyc.len
                = ((i - pre.len) % cyc.len + 1) % cyc.len := (Nat.mod_add_mod _ _ _).symm
              _ = cyc.len % cyc.len := by rw [hreq]
              _ = 0 := Nat.mod_self _
        rw [hmod]
        by_cases hr1 : r + 1 < cyc.len
        · simp only [hr1, ↓reduceIte]; exact hstep
        · have hreq : r + 1 = cyc.len := by omega
          simp only [hr1, ↓reduceIte]
          rw [cyc.start_eq]
          rw [hreq, cyc.end_eq] at hstep
          exact hstep
    · intro k
      let m := pre.len + k * cyc.len
      refine ⟨m, ?_, ?_⟩
      · have h1 : k ≤ k * cyc.len := Nat.le_mul_of_pos_right k hPos
        omega
      · have hnot : ¬ (m < pre.len) := by omega
        simp only [ρ, hnot, ↓reduceIte]
        have hsub : m - pre.len = k * cyc.len := by omega
        rw [hsub, Nat.mul_mod_left, cyc.start_eq]
        exact hAcc

/-- Restricting an `NBA` to states that can reach an accepting cycle (`live_states`). -/
def livePrune {Q Alph : Type} (A : NBA Q Alph) : NBA Q Alph where
  init q := A.init q ∧ A.CanReachAccCycle q
  trans q a q' := A.CanReachAccCycle q ∧ A.CanReachAccCycle q' ∧ A.trans q a q'
  acc q := A.acc q

/-- **Soundness & Completeness of Live-Graph Pruning (`live_prune_preserves_language`):**
Restricting a finite-state NBA `A` to states that can reach an accepting cycle preserves
its ω-language exactly. -/
theorem live_prune_preserves_language {Q Alph : Type} [Fintype Q] (A : NBA Q Alph) (w : Behavior Alph) :
    (livePrune A).Accepts w ↔ A.Accepts w := by
  constructor
  · rintro ⟨ρ, ⟨hInit, hTrans⟩, hInf⟩
    exact ⟨ρ, ⟨hInit.1, fun i => (hTrans i).2.2⟩, hInf⟩
  · rintro ⟨ρ, ⟨hInit, hTrans⟩, hInf⟩
    have hLive : ∀ i, A.CanReachAccCycle (ρ i) := by
      intro i
      rw [← nba_isLive_iff_canReachAccCycle]
      refine ⟨w.drop i, fun j => ρ (i + j), rfl, fun j => ?_, fun k => ?_⟩
      · simpa [Behavior.drop, Nat.add_assoc] using hTrans (i + j)
      · rcases hInf (i + k) with ⟨m, hm, hAcc⟩
        refine ⟨m - i, by omega, ?_⟩
        have hEq : i + (m - i) = m := by omega
        simpa [hEq] using hAcc
    exact ⟨ρ, ⟨⟨hInit, hLive 0⟩, fun i => ⟨hLive i, hLive (i + 1), hTrans i⟩⟩, hInf⟩

/-- A state `q` of `G : GBA Q Alph k` can reach a cyclic SCC intersecting every acceptance set. -/
def GBA.CanReachAccCycle {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) (q : Q) : Prop :=
  ∃ q_scc, GraphReach G.Edge q q_scc ∧ GraphReachPlus G.Edge q_scc q_scc ∧
    ∀ j : Fin k, ∃ qj, SameScc G.Edge q_scc qj ∧ G.acc j qj

/-- Restricting a `GBA` to live states (`automata::live_states`). -/
def gbaLivePrune {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) : GBA Q Alph k where
  init q := G.init q ∧ G.CanReachAccCycle q
  trans q a q' := G.CanReachAccCycle q ∧ G.CanReachAccCycle q' ∧ G.trans q a q'
  acc j q := G.acc j q

/-- **Soundness & Completeness of GBA Live-State Pruning (`gba_live_prune_preserves_language`):**
Matches `automata::live_states` over Tarjan SCCs in `crates/spock_engine/src/temporal_ext/automata.rs`. -/
theorem gba_live_prune_preserves_language {Q Alph : Type} [Fintype Q] {k : Nat}
    (G : GBA Q Alph k) (w : Behavior Alph) :
    (gbaLivePrune G).Accepts w ↔ G.Accepts w := by
  constructor
  · rintro ⟨ρ, ⟨hInit, hTrans⟩, hInf⟩
    exact ⟨ρ, ⟨hInit.1, fun i => (hTrans i).2.2⟩, hInf⟩
  · rintro ⟨ρ, ⟨hInit, hTrans⟩, hInf⟩
    have hEdge : ∀ i, G.Edge (ρ i) (ρ (i + 1)) := fun i => ⟨w i, hTrans i⟩
    rcases run_eventually_in_scc ρ hEdge with ⟨N, hCyc, hSame⟩
    have hLive : ∀ i, G.CanReachAccCycle (ρ i) := by
      intro i
      refine ⟨ρ N, ?_, hCyc, fun j => ?_⟩
      · by_cases hi : i ≤ N
        · exact path_to_graphReach hEdge hi
        · exact (hSame i (by omega)).2
      · rcases hInf j N with ⟨m, hm, hAcc⟩
        exact ⟨ρ m, hSame m hm, hAcc⟩
    exact ⟨ρ, ⟨⟨hInit, hLive 0⟩, fun i => ⟨hLive i, hLive (i + 1), hTrans i⟩⟩, hInf⟩

/-- A state `q` of `A : StepTNBA Q S` can reach a cyclic SCC with an internal accepting edge
(matching `ProjAutomaton::prune_live_graph` in `exists_var.rs`). -/
def StepTNBA.CanReachAccEdgeCycle {Q S : Type} (A : StepTNBA Q S) (q : Q) : Prop :=
  ∃ u v, GraphReach A.Edge q u ∧ A.AccEdge u v ∧ GraphReach A.Edge v u

/-- Live-graph pruning of a transition-based Büchi automaton (`ProjAutomaton::prune_live_graph`). -/
def tnbaLivePrune {Q S : Type} (A : StepTNBA Q S) : StepTNBA Q S where
  init q s := A.init q s ∧ A.CanReachAccEdgeCycle q
  step q s s' q' := A.CanReachAccEdgeCycle q ∧ A.CanReachAccEdgeCycle q' ∧ A.step q s s' q'
  accStep q s s' q' := A.CanReachAccEdgeCycle q ∧ A.CanReachAccEdgeCycle q' ∧ A.accStep q s s' q'

/-- **Soundness & Completeness of Transition-Based Live Pruning (`tnba_live_prune_preserves_language`):**
Matches `ProjAutomaton::prune_live_graph` in `crates/spock_engine/src/temporal_ext/exists_var.rs`. -/
theorem tnba_live_prune_preserves_language {Q S : Type} [Fintype Q]
    (A : StepTNBA Q S) (σ : Behavior S) :
    (tnbaLivePrune A).Accepts σ ↔ A.Accepts σ := by
  constructor
  · rintro ⟨ρ, ⟨hInit, hStep⟩, hInf⟩
    refine ⟨ρ, ⟨hInit.1, fun i => (hStep i).2.2⟩, fun k => ?_⟩
    rcases hInf k with ⟨m, hm, hAcc⟩
    exact ⟨m, hm, hAcc.2.2⟩
  · rintro ⟨ρ, ⟨hInit, hStep⟩, hInf⟩
    have hEdge : ∀ i, A.Edge (ρ i) (ρ (i + 1)) := fun i => ⟨σ i, σ (i + 1), hStep i⟩
    rcases run_eventually_in_scc ρ hEdge with ⟨N, _, hSame⟩
    rcases hInf N with ⟨m, hm, hAccM⟩
    have hLive : ∀ i, A.CanReachAccEdgeCycle (ρ i) := by
      intro i
      refine ⟨ρ m, ρ (m + 1), ?_, ⟨σ m, σ (m + 1), hStep m, hAccM⟩, ?_⟩
      · by_cases hi : i ≤ m
        · exact path_to_graphReach hEdge hi
        · exact (hSame i (by omega)).2.trans (hSame m hm).1
      · exact (hSame (m + 1) (by omega)).2.trans (hSame m hm).1
    refine ⟨ρ, ⟨⟨hInit, hLive 0⟩, fun i => ⟨hLive i, hLive (i + 1), hStep i⟩⟩, fun k => ?_⟩
    rcases hInf k with ⟨r, hr, hAccR⟩
    exact ⟨r, hr, hLive r, hLive (r + 1), hAccR⟩

/-! ### Counter-Based & Per-SCC GBA-to-NBA Degeneralization -/

/-- Counter-based degeneralization of a `GBA` with `k` acceptance sets into an `NBA`. -/
noncomputable def gbaDegen {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) :
    NBA (Q × Fin (max k 1)) Alph where
  init p := G.init p.1 ∧ p.2.val = 0
  trans p a p' :=
    G.trans p.1 a p'.1 ∧
    if hk : 0 < k then
      let c : Fin k := ⟨p.2.val, by omega⟩
      p'.2.val = if G.acc c p.1 then (p.2.val + 1) % k else p.2.val
    else
      p'.2.val = 0
  acc p :=
    if hk : 0 < k then
      let c : Fin k := ⟨p.2.val, by omega⟩
      p.2.val = k - 1 ∧ G.acc c p.1
    else
      True

/-- Helper: cyclic counter stepping from `0` to `len - 1` hits every `j < len`
with `hit j t` at some `t` between consecutive wraps. -/
private theorem counter_hits_every_index {len : Nat} (hlen : 0 < len)
    (hit : Nat → Nat → Prop) (c : Nat → Nat)
    (hStep : ∀ t, (hit (c t) t → c (t + 1) = (c t + 1) % len) ∧
                  (¬ hit (c t) t → c (t + 1) = c t))
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) (hStart : c t₁ = 0)
    (hEnd : c t₂ = len - 1) (hEndHit : hit (len - 1) t₂) :
    ∀ j, j < len → ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ hit j t := by
  intro j hj
  by_cases hLast : j = len - 1
  · subst hLast; exact ⟨t₂, hle, Nat.le_refl t₂, hEndHit⟩
  · have hjLt : j < len - 1 := by omega
    have hEx : ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ j + 1 ≤ c t := ⟨t₂, hle, Nat.le_refl t₂, by omega⟩
    rcases exists_least_nat hEx with ⟨t, ⟨ht1, ht2, hct⟩, hMin⟩
    have htGt : t₁ < t := Classical.byContradiction fun hle' => by
      have hEq : t = t₁ := by omega
      subst hEq; omega
    have hPrevLt : c (t - 1) < j + 1 := Classical.byContradiction fun hge =>
      hMin (t - 1) (by omega) ⟨by omega, by omega, by omega⟩
    have hSub : t - 1 + 1 = t := by omega
    rcases hStep (t - 1) with ⟨hHitStep, hNoStep⟩
    rw [hSub] at hHitStep hNoStep
    by_cases hh : hit (c (t - 1)) (t - 1)
    · have hs := hHitStep hh
      have hLtLen : c (t - 1) + 1 < len := by omega
      rw [Nat.mod_eq_of_lt hLtLen] at hs
      have hPrevEq : c (t - 1) = j := by omega
      rw [hPrevEq] at hh
      exact ⟨t - 1, by omega, by omega, hh⟩
    · have hs := hNoStep hh
      omega

/-- Helper: if `hit j` holds infinitely often for every `j < len`, then a cyclic counter
`c` (starting `< len`) hits `c t = len - 1 ∧ hit (len - 1) t` infinitely often. -/
private theorem counter_wraps_infOften {len : Nat} (hlen : 0 < len)
    (hit : Nat → Nat → Prop) (c : Nat → Nat)
    (hBound : ∀ t, c t < len)
    (hStep : ∀ t, (hit (c t) t → c (t + 1) = (c t + 1) % len) ∧
                  (¬ hit (c t) t → c (t + 1) = c t))
    (hInf : ∀ j, j < len → InfOften (fun t => hit j t)) :
    InfOften (fun t => c t = len - 1 ∧ hit (len - 1) t) := by
  have hReachEnd : ∀ d, ∀ t, len - 1 - c t = d →
      ∃ t', t' ≥ t ∧ c t' = len - 1 ∧ hit (len - 1) t' := by
    intro d
    induction d with
    | zero =>
      intro t hd
      have hct : c t = len - 1 := by have := hBound t; omega
      have hEx : ∃ t', t' ≥ t ∧ hit (len - 1) t' := hInf (len - 1) (by omega) t
      rcases exists_least_nat hEx with ⟨t', ⟨ht', hHit⟩, hMin⟩
      have hStay : ∀ s, t ≤ s → s ≤ t' → c s = len - 1 := by
        intro s hts hst'
        induction s with
        | zero =>
          have ht0 : t = 0 := by omega
          subst ht0; exact hct
        | succ m ih =>
          by_cases hmt : t ≤ m
          · have hcm := ih hmt (by omega)
            have hNotHit : ¬ hit (c m) m := by
              rw [hcm]; exact fun hh => hMin m (by omega) ⟨hmt, hh⟩
            rw [(hStep m).2 hNotHit, hcm]
          · have hEq : m + 1 = t := by omega
            rw [hEq]; exact hct
      exact ⟨t', ht', hStay t' ht' (Nat.le_refl t'), hHit⟩
    | succ d ih =>
      intro t hd
      have hctLt : c t < len - 1 := by have := hBound t; omega
      have hEx : ∃ t', t' ≥ t ∧ hit (c t) t' := hInf (c t) (hBound t) t
      rcases exists_least_nat hEx with ⟨t', ⟨ht', hHit⟩, hMin⟩
      have hStay : ∀ s, t ≤ s → s ≤ t' → c s = c t := by
        intro s hts hst'
        induction s with
        | zero =>
          have ht0 : t = 0 := by omega
          subst ht0; rfl
        | succ m ihs =>
          by_cases hmt : t ≤ m
          · have hcm := ihs hmt (by omega)
            have hNotHit : ¬ hit (c m) m := by
              rw [hcm]; exact fun hh => hMin m (by omega) ⟨hmt, hh⟩
            rw [(hStep m).2 hNotHit, hcm]
          · have hEq : m + 1 = t := by omega
            rw [hEq]
      have hct' : c t' = c t := hStay t' ht' (Nat.le_refl t')
      have hHit' : hit (c t') t' := by rw [hct']; exact hHit
      have hStepNext : c (t' + 1) = c t + 1 := by
        rw [(hStep t').1 hHit', hct']
        exact Nat.mod_eq_of_lt (by omega)
      rcases ih (t' + 1) (by omega) with ⟨t'', ht'', hEnd⟩
      exact ⟨t'', by omega, hEnd⟩
  intro k
  exact hReachEnd (len - 1 - c k) k rfl

/-- **Soundness & Completeness of Counter-Based GBA Degeneralization (`gba_degen_preserves_language`):**
Counter-based degeneralization of a `GBA` with `k` acceptance sets preserves its ω-language
exactly. -/
theorem gba_degen_preserves_language {Q Alph : Type} {k : Nat}
    (G : GBA Q Alph k) (w : Behavior Alph) :
    (gbaDegen G).Accepts w ↔ G.Accepts w := by
  by_cases hk : 0 < k
  · constructor
    · rintro ⟨r, ⟨hInit, hTrans⟩, hInf⟩
      let ρ : Nat → Q := fun i => (r i).1
      let c : Nat → Nat := fun i => (r i).2.val
      have hCBound : ∀ i, c i < k := fun i => by
        have := (r i).2.isLt; dsimp only [c]; omega
      have hGTrans : ∀ i, G.trans (ρ i) (w i) (ρ (i + 1)) := fun i => (hTrans i).1
      let hit : Nat → Nat → Prop := fun idx t =>
        if h : idx < k then G.acc ⟨idx, h⟩ (ρ t) else False
      have hCStep : ∀ i, (hit (c i) i → c (i + 1) = (c i + 1) % k) ∧
                         (¬ hit (c i) i → c (i + 1) = c i) := by
        intro i
        have hi := (hTrans i).2
        simp only [hk, ↓reduceDIte] at hi
        have hlt := hCBound i
        constructor
        · intro hh
          simp only [hit, hlt, ↓reduceDIte] at hh
          show (r (i + 1)).2.val = _
          rw [hi]
          have hh' : G.acc ⟨(r i).2.val, by omega⟩ (r i).1 := hh
          simp [hh']; rfl
        · intro hnh
          simp only [hit, hlt, ↓reduceDIte] at hnh
          show (r (i + 1)).2.val = _
          rw [hi]
          have hnh' : ¬ G.acc ⟨(r i).2.val, by omega⟩ (r i).1 := hnh
          simp [hnh']; rfl
      refine ⟨ρ, ⟨hInit.1, hGTrans⟩, fun j => ?_⟩
      intro K
      rcases hInf K with ⟨t₁, ht₁, hAcc₁⟩
      simp only [gbaDegen, hk, ↓reduceDIte] at hAcc₁
      have hc1Eq : c t₁ = k - 1 := hAcc₁.1
      have hHit1 : hit (c t₁) t₁ := by
        simp only [hit, hCBound t₁, ↓reduceDIte]
        exact hAcc₁.2
      have hCWrap : c (t₁ + 1) = 0 := by
        rw [(hCStep t₁).1 hHit1, hc1Eq, show k - 1 + 1 = k by omega, Nat.mod_self]
      rcases hInf (t₁ + 1) with ⟨t₂, ht₂, hAcc₂⟩
      simp only [gbaDegen, hk, ↓reduceDIte] at hAcc₂
      have hc2Eq : c t₂ = k - 1 := hAcc₂.1
      have hHit2 : hit (k - 1) t₂ := by
        have hlt : k - 1 < k := by omega
        simp only [hit, hlt, ↓reduceDIte]
        have hEq : (⟨(r t₂).2.val, by have := hCBound t₂; exact this⟩ : Fin k) = ⟨k - 1, hlt⟩ := by
          ext; exact hc2Eq
        rw [← hEq]; exact hAcc₂.2
      rcases counter_hits_every_index hk hit c hCStep ht₂ hCWrap hc2Eq hHit2 j.val j.isLt
        with ⟨t, htLo, _, hHitJ⟩
      simp only [hit, j.isLt, ↓reduceDIte] at hHitJ
      exact ⟨t, by omega, hHitJ⟩
    · rintro ⟨ρ, ⟨hInit, hTrans⟩, hInf⟩
      let nextC : Nat → Nat → Nat := fun qIdx cVal =>
        if h : cVal < k then
          if G.acc ⟨cVal, h⟩ (ρ qIdx) then (cVal + 1) % k else cVal
        else 0
      let c : Nat → Nat := Nat.rec 0 (fun i prev => nextC i prev)
      have hCBound : ∀ i, c i < k := by
        intro i
        induction i with
        | zero => exact hk
        | succ m ih =>
          show nextC m (c m) < k
          simp only [nextC, ih, ↓reduceDIte]
          split
          · exact Nat.mod_lt _ hk
          · exact ih
      let r : Nat → Q × Fin (max k 1) := fun i => (ρ i, ⟨c i, by have := hCBound i; omega⟩)
      let hit : Nat → Nat → Prop := fun idx t =>
        if h : idx < k then G.acc ⟨idx, h⟩ (ρ t) else False
      have hCStep : ∀ i, (hit (c i) i → c (i + 1) = (c i + 1) % k) ∧
                         (¬ hit (c i) i → c (i + 1) = c i) := by
        intro i
        have hlt := hCBound i
        constructor
        · intro hh
          simp only [hit, hlt, ↓reduceDIte] at hh
          show nextC i (c i) = _
          simp [nextC, hlt, hh]
        · intro hnh
          simp only [hit, hlt, ↓reduceDIte] at hnh
          show nextC i (c i) = _
          simp [nextC, hlt, hnh]
      refine ⟨r, ⟨⟨hInit, rfl⟩, fun i => ⟨hTrans i, ?_⟩⟩, ?_⟩
      · simp only [hk, ↓reduceDIte]
        show nextC i (c i) = _
        simp only [nextC, hCBound i, ↓reduceDIte]
        rfl
      · have hWrap := counter_wraps_infOften hk hit c hCBound hCStep
          (fun j hj => by simpa [hit, hj] using hInf ⟨j, hj⟩)
        intro K
        rcases hWrap K with ⟨m, hm, hcEq, hHit⟩
        refine ⟨m, hm, ?_⟩
        simp only [gbaDegen, hk, ↓reduceDIte]
        have hlt : k - 1 < k := by omega
        simp only [hit, hlt, ↓reduceDIte] at hHit
        refine ⟨hcEq, ?_⟩
        have hFin : (⟨c m, by have := hCBound m; exact this⟩ : Fin k) = ⟨k - 1, hlt⟩ := by
          ext; exact hcEq
        rw [hFin]; exact hHit
  · constructor
    · rintro ⟨r, ⟨hInit, hTrans⟩, _⟩
      exact ⟨fun i => (r i).1, ⟨hInit.1, fun i => (hTrans i).1⟩,
        fun j => False.elim (hk (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt))⟩
    · rintro ⟨ρ, ⟨hInit, hTrans⟩, _⟩
      let r : Nat → Q × Fin (max k 1) := fun i => (ρ i, ⟨0, by omega⟩)
      refine ⟨r, ⟨⟨hInit, rfl⟩, fun i => ⟨hTrans i, by simp [hk, r]⟩⟩, fun K => ⟨K, Nat.le_refl K, ?_⟩⟩
      simp [gbaDegen, hk]

/-- Active acceptance sets for the SCC of `q`: indices `j : Fin k` that are NOT all-true
on `q`'s SCC (matching `Nba::from_gba` in `automata.rs`). -/
private noncomputable def sccActiveSets {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) (q : Q) :
    List (Fin k) :=
  (List.finRange k).filter (fun j => decide (∃ q', SameScc G.Edge q q' ∧ ¬ G.acc j q'))

private theorem sccActiveSets_eq_of_sameScc {Q Alph : Type} {k : Nat} (G : GBA Q Alph k)
    {q₁ q₂ : Q} (h : SameScc G.Edge q₁ q₂) :
    sccActiveSets G q₁ = sccActiveSets G q₂ := by
  simp only [sccActiveSets]
  congr 1; funext j; congr 1; apply propext
  exact ⟨fun ⟨q', h1, hn⟩ => ⟨q', h.symm.trans h1, hn⟩,
         fun ⟨q', h2, hn⟩ => ⟨q', h.trans h2, hn⟩⟩

private def sccIsAcceptingCyclic {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) (q : Q) : Prop :=
  GraphReachPlus G.Edge q q ∧ ∀ j : Fin k, ∃ q', SameScc G.Edge q q' ∧ G.acc j q'

private theorem sccIsAcceptingCyclic_iff_of_sameScc {Q Alph : Type} {k : Nat} (G : GBA Q Alph k)
    {q₁ q₂ : Q} (h : SameScc G.Edge q₁ q₂) :
    sccIsAcceptingCyclic G q₁ ↔ sccIsAcceptingCyclic G q₂ := by
  constructor <;> rintro ⟨hCyc, hAll⟩
  · exact ⟨h.2.trans_plus (hCyc.trans_reach h.1),
      fun j => by rcases hAll j with ⟨q', hq', ha⟩; exact ⟨q', h.symm.trans hq', ha⟩⟩
  · exact ⟨h.1.trans_plus (hCyc.trans_reach h.2),
      fun j => by rcases hAll j with ⟨q', hq', ha⟩; exact ⟨q', h.trans hq', ha⟩⟩

/-- Deterministic next counter value for `gbaSccDegen`. -/
private noncomputable def gbaSccNextC {Q Alph : Type} {k : Nat} (G : GBA Q Alph k)
    (q : Q) (cur : Nat) (q' : Q) : Nat :=
  if SameScc G.Edge q q' then
    if sccIsAcceptingCyclic G q then
      let act := sccActiveSets G q
      if hc : cur < act.length then
        if G.acc (act[cur]'hc) q then (cur + 1) % act.length else cur
      else 0
    else 0
  else 0

/-- Per-SCC degeneralization of a `GBA` into an `NBA` (matching `Nba::from_gba` in
`crates/spock_engine/src/temporal_ext/automata.rs`):
- Non-cyclic or dead SCCs get 1 rejecting copy;
- Accepting cyclic SCCs with 0 active sets (all acceptance sets all-true) get 1 accepting copy;
- Accepting cyclic SCCs with `len ≥ 1` active sets get `len` counter copies, resetting to `0`
  on cross-SCC transitions. -/
noncomputable def gbaSccDegen {Q Alph : Type} {k : Nat} (G : GBA Q Alph k) :
    NBA (Q × Nat) Alph where
  init p := G.init p.1 ∧ p.2 = 0
  trans p a p' := G.trans p.1 a p'.1 ∧ p'.2 = gbaSccNextC G p.1 p.2 p'.1
  acc p :=
    sccIsAcceptingCyclic G p.1 ∧
    let act := sccActiveSets G p.1
    if 0 < act.length then
      ∃ hc : p.2 < act.length, p.2 = act.length - 1 ∧ G.acc (act[p.2]'hc) p.1
    else True

private theorem gbaSccNextC_inside {Q Alph : Type} {k : Nat} (G : GBA Q Alph k)
    {q q' : Q} {cur : Nat} {act : List (Fin k)}
    (hSame : SameScc G.Edge q q') (hAccScc : sccIsAcceptingCyclic G q)
    (hAct : sccActiveSets G q = act) (hc : cur < act.length) :
    (G.acc (act[cur]'hc) q → gbaSccNextC G q cur q' = (cur + 1) % act.length) ∧
    (¬ G.acc (act[cur]'hc) q → gbaSccNextC G q cur q' = cur) := by
  cases hAct
  constructor
  · intro hh
    simp only [gbaSccNextC, hSame, hAccScc, ↓reduceIte, hc, ↓reduceDIte, hh]
  · intro hnh
    simp only [gbaSccNextC, hSame, hAccScc, ↓reduceIte, hc, ↓reduceDIte, hnh]

/-- **Soundness & Completeness of Per-SCC Degeneralization (`gba_scc_degen_preserves_language`):**
Per-SCC degeneralization (`Nba::from_gba` in `automata.rs`) preserves the ω-language of any
finite-state `GBA` exactly. -/
theorem gba_scc_degen_preserves_language {Q Alph : Type} [Fintype Q] {k : Nat}
    (G : GBA Q Alph k) (w : Behavior Alph) :
    (gbaSccDegen G).Accepts w ↔ G.Accepts w := by
  constructor
  · rintro ⟨r, ⟨hInit, hTrans⟩, hInf⟩
    let ρ : Nat → Q := fun i => (r i).1
    let c : Nat → Nat := fun i => (r i).2
    have hGTrans : ∀ i, G.trans (ρ i) (w i) (ρ (i + 1)) := fun i => (hTrans i).1
    have hEdge : ∀ i, G.Edge (ρ i) (ρ (i + 1)) := fun i => ⟨w i, hGTrans i⟩
    rcases run_eventually_in_scc ρ hEdge with ⟨N, hCyc, hSame⟩
    rcases hInf N with ⟨m0, hm0, hAccM0⟩
    have hAccSccN : sccIsAcceptingCyclic G (ρ N) :=
      (sccIsAcceptingCyclic_iff_of_sameScc G (hSame m0 hm0)).mpr hAccM0.1
    let act := sccActiveSets G (ρ N)
    have hActEq : ∀ i, N ≤ i → sccActiveSets G (ρ i) = act := fun i hi =>
      sccActiveSets_eq_of_sameScc G (hSame i hi).symm
    refine ⟨ρ, ⟨hInit.1, hGTrans⟩, fun j => ?_⟩
    by_cases hAllTrue : ∀ q', SameScc G.Edge (ρ N) q' → G.acc j q'
    · intro K
      exact ⟨max K N, Nat.le_max_left K N, hAllTrue (ρ (max K N)) (hSame _ (Nat.le_max_right K N))⟩
    · have hNotAll : ∃ q', SameScc G.Edge (ρ N) q' ∧ ¬ G.acc j q' := by
        rcases Classical.not_forall.mp hAllTrue with ⟨q', hq'⟩
        exact ⟨q', Classical.not_imp.mp hq'⟩
      have hMemAct : j ∈ act := by
        simp only [act, sccActiveSets, List.mem_filter]
        exact ⟨List.mem_finRange j, decide_eq_true hNotAll⟩
      have hLenPos : 0 < act.length := by
        cases hact : act with
        | nil => rw [hact] at hMemAct; cases hMemAct
        | cons _ _ => exact Nat.zero_lt_succ _
      rcases List.getElem_of_mem hMemAct with ⟨idx, hIdxLt, hIdxEq⟩
      intro K
      rcases hInf (max K N) with ⟨t₁, ht₁, hAcc₁⟩
      have ht₁N : N ≤ t₁ := Nat.le_trans (Nat.le_max_right K N) ht₁
      have hAct₁ : sccActiveSets G (ρ t₁) = act := hActEq t₁ ht₁N
      have hAcc1' : ∃ hc : c t₁ < act.length, c t₁ = act.length - 1 ∧ G.acc (act[c t₁]'hc) (ρ t₁) := by
        have := hAcc₁.2
        rw [hAct₁] at this
        simpa [hLenPos] using this
      rcases hAcc1' with ⟨hc1Lt, hc1Eq, hHit1⟩
      have hCWrap : c (t₁ + 1) = 0 := by
        have hInside := gbaSccNextC_inside G
          ((hSame t₁ ht₁N).symm.trans (hSame (t₁ + 1) (by omega)))
          ((sccIsAcceptingCyclic_iff_of_sameScc G (hSame t₁ ht₁N)).mp hAccSccN)
          hAct₁ hc1Lt
        show (r (t₁ + 1)).2 = 0
        rw [(hTrans t₁).2, hInside.1 hHit1, show c t₁ + 1 = act.length by omega, Nat.mod_self]
      let hit' : Nat → Nat → Prop := fun d s =>
        if h : d < act.length then G.acc (act[d]'h) (ρ (t₁ + 1 + s)) else False
      let c' : Nat → Nat := fun s => c (t₁ + 1 + s)
      have hC'Bound : ∀ s, c' s < act.length := by
        intro s
        induction s with
        | zero => simpa [c', hCWrap] using hLenPos
        | succ u ih =>
          have huN : N ≤ t₁ + 1 + u := by omega
          have hInside := gbaSccNextC_inside G
            ((hSame (t₁ + 1 + u) huN).symm.trans (hSame (t₁ + 1 + u + 1) (by omega)))
            ((sccIsAcceptingCyclic_iff_of_sameScc G (hSame (t₁ + 1 + u) huN)).mp hAccSccN)
            (hActEq (t₁ + 1 + u) huN) ih
          show (r (t₁ + 1 + (u + 1))).2 < act.length
          rw [show t₁ + 1 + (u + 1) = t₁ + 1 + u + 1 by omega, (hTrans (t₁ + 1 + u)).2]
          by_cases hh : G.acc (act[c' u]'ih) (ρ (t₁ + 1 + u))
          · rw [hInside.1 hh]; exact Nat.mod_lt _ hLenPos
          · rw [hInside.2 hh]; exact ih
      have hC'Step : ∀ s, (hit' (c' s) s → c' (s + 1) = (c' s + 1) % act.length) ∧
                          (¬ hit' (c' s) s → c' (s + 1) = c' s) := by
        intro s
        have hsN : N ≤ t₁ + 1 + s := by omega
        have hInside := gbaSccNextC_inside G
          ((hSame (t₁ + 1 + s) hsN).symm.trans (hSame (t₁ + 1 + s + 1) (by omega)))
          ((sccIsAcceptingCyclic_iff_of_sameScc G (hSame (t₁ + 1 + s) hsN)).mp hAccSccN)
          (hActEq (t₁ + 1 + s) hsN) (hC'Bound s)
        constructor
        · intro hh
          simp only [hit', hC'Bound s, ↓reduceDIte] at hh
          show (r (t₁ + 1 + (s + 1))).2 = _
          rw [show t₁ + 1 + (s + 1) = t₁ + 1 + s + 1 by omega, (hTrans (t₁ + 1 + s)).2, hInside.1 hh]
        · intro hnh
          simp only [hit', hC'Bound s, ↓reduceDIte] at hnh
          show (r (t₁ + 1 + (s + 1))).2 = _
          rw [show t₁ + 1 + (s + 1) = t₁ + 1 + s + 1 by omega, (hTrans (t₁ + 1 + s)).2, hInside.2 hnh]
      rcases hInf (t₁ + 1) with ⟨t₂, ht₂, hAcc₂⟩
      have ht₂N : N ≤ t₂ := by omega
      have hAct₂ : sccActiveSets G (ρ t₂) = act := hActEq t₂ ht₂N
      have hAcc2' : ∃ hc : c t₂ < act.length, c t₂ = act.length - 1 ∧ G.acc (act[c t₂]'hc) (ρ t₂) := by
        have := hAcc₂.2
        rw [hAct₂] at this
        simpa [hLenPos] using this
      rcases hAcc2' with ⟨hc2Lt, hc2Eq, hHit2⟩
      let s₂ := t₂ - (t₁ + 1)
      have hs₂Eq : t₁ + 1 + s₂ = t₂ := by omega
      have hEndC : c' s₂ = act.length - 1 := by simpa [c', hs₂Eq] using hc2Eq
      have hEndHit : hit' (act.length - 1) s₂ := by
        have hlt : act.length - 1 < act.length := by omega
        simp only [hit', hlt, ↓reduceDIte, hs₂Eq]
        have hElem : act[c t₂]'hc2Lt = act[act.length - 1]'hlt := by congr 1
        rw [← hElem]; exact hHit2
      rcases counter_hits_every_index hLenPos hit' c' hC'Step (Nat.zero_le s₂) hCWrap
        hEndC hEndHit idx hIdxLt with ⟨s, _, _, hHitIdx⟩
      simp only [hit', hIdxLt, ↓reduceDIte, hIdxEq] at hHitIdx
      exact ⟨t₁ + 1 + s, by omega, hHitIdx⟩
  · rintro ⟨ρ, ⟨hInit, hTrans⟩, hInf⟩
    have hEdge : ∀ i, G.Edge (ρ i) (ρ (i + 1)) := fun i => ⟨w i, hTrans i⟩
    let c : Nat → Nat := Nat.rec 0 (fun i prev => gbaSccNextC G (ρ i) prev (ρ (i + 1)))
    let r : Nat → Q × Nat := fun i => (ρ i, c i)
    have hValid : (gbaSccDegen G).Run w r :=
      ⟨⟨hInit, rfl⟩, fun i => ⟨hTrans i, rfl⟩⟩
    have hExScc : ∃ N, GraphReachPlus G.Edge (ρ N) (ρ N) ∧
        ∀ i, N ≤ i → SameScc G.Edge (ρ N) (ρ i) := run_eventually_in_scc ρ hEdge
    rcases exists_least_nat hExScc with ⟨N, ⟨hCyc, hSame⟩, hMin⟩
    have hAccSccN : sccIsAcceptingCyclic G (ρ N) := by
      refine ⟨hCyc, fun j => ?_⟩
      rcases hInf j N with ⟨m, hm, hAccM⟩
      exact ⟨ρ m, hSame m hm, hAccM⟩
    have hCN0 : c N = 0 := by
      cases N with
      | zero => rfl
      | succ p =>
        have hNotSame : ¬ SameScc G.Edge (ρ p) (ρ (p + 1)) := by
          intro hS
          apply hMin p (Nat.lt_succ_self p)
          refine ⟨hS.1.trans_plus (hCyc.trans_reach hS.2), fun i hi => ?_⟩
          by_cases hip : i = p
          · subst hip; exact SameScc.refl _
          · exact hS.trans (hSame i (by omega))
        show gbaSccNextC G (ρ p) (c p) (ρ (p + 1)) = 0
        simp [gbaSccNextC, hNotSame]
    let act := sccActiveSets G (ρ N)
    have hActEq : ∀ i, N ≤ i → sccActiveSets G (ρ i) = act := fun i hi =>
      sccActiveSets_eq_of_sameScc G (hSame i hi).symm
    refine ⟨r, hValid, ?_⟩
    by_cases hLenPos : 0 < act.length
    · let hit' : Nat → Nat → Prop := fun d s =>
        if h : d < act.length then G.acc (act[d]'h) (ρ (N + s)) else False
      let c' : Nat → Nat := fun s => c (N + s)
      have hC'Bound : ∀ s, c' s < act.length := by
        intro s
        induction s with
        | zero => simpa [c', hCN0] using hLenPos
        | succ u ih =>
          have huN : N ≤ N + u := Nat.le_add_right N u
          have hInside := gbaSccNextC_inside G
            ((hSame (N + u) huN).symm.trans (hSame (N + u + 1) (by omega)))
            ((sccIsAcceptingCyclic_iff_of_sameScc G (hSame (N + u) huN)).mp hAccSccN)
            (hActEq (N + u) huN) ih
          show c (N + (u + 1)) < act.length
          rw [show N + (u + 1) = N + u + 1 by omega]
          show gbaSccNextC G (ρ (N + u)) (c' u) (ρ (N + u + 1)) < act.length
          by_cases hh : G.acc (act[c' u]'ih) (ρ (N + u))
          · rw [hInside.1 hh]; exact Nat.mod_lt _ hLenPos
          · rw [hInside.2 hh]; exact ih
      have hC'Step : ∀ s, (hit' (c' s) s → c' (s + 1) = (c' s + 1) % act.length) ∧
                          (¬ hit' (c' s) s → c' (s + 1) = c' s) := by
        intro s
        have hsN : N ≤ N + s := Nat.le_add_right N s
        have hInside := gbaSccNextC_inside G
          ((hSame (N + s) hsN).symm.trans (hSame (N + s + 1) (by omega)))
          ((sccIsAcceptingCyclic_iff_of_sameScc G (hSame (N + s) hsN)).mp hAccSccN)
          (hActEq (N + s) hsN) (hC'Bound s)
        constructor
        · intro hh
          simp only [hit', hC'Bound s, ↓reduceDIte] at hh
          show c (N + (s + 1)) = _
          rw [show N + (s + 1) = N + s + 1 by omega]
          exact hInside.1 hh
        · intro hnh
          simp only [hit', hC'Bound s, ↓reduceDIte] at hnh
          show c (N + (s + 1)) = _
          rw [show N + (s + 1) = N + s + 1 by omega]
          exact hInside.2 hnh
      have hWrap := counter_wraps_infOften hLenPos hit' c' hC'Bound hC'Step (fun d hd => by
        intro K
        rcases hInf (act[d]'hd) (N + K) with ⟨m, hm, hAccM⟩
        refine ⟨m - N, by omega, ?_⟩
        simp only [hit', hd, ↓reduceDIte]
        have hEq : N + (m - N) = m := by omega
        rw [hEq]; exact hAccM)
      intro K
      rcases hWrap K with ⟨s, hs, hcs, hHit⟩
      refine ⟨N + s, by omega, ?_, ?_⟩
      · exact (sccIsAcceptingCyclic_iff_of_sameScc G (hSame (N + s) (Nat.le_add_right N s))).mp hAccSccN
      · have hActS := hActEq (N + s) (Nat.le_add_right N s)
        rw [hActS]
        simp only [hLenPos, ↓reduceIte]
        have hlt : act.length - 1 < act.length := by omega
        simp only [hit', hlt, ↓reduceDIte] at hHit
        refine ⟨hC'Bound s, hcs, ?_⟩
        have hElem : act[c' s]'(hC'Bound s) = act[act.length - 1]'hlt := by congr 1
        rw [hElem]; exact hHit
    · intro K
      let m := max K N
      have hmN : N ≤ m := Nat.le_max_right K N
      refine ⟨m, Nat.le_max_left K N,
        (sccIsAcceptingCyclic_iff_of_sameScc G (hSame m hmN)).mp hAccSccN, ?_⟩
      rw [hActEq m hmN]
      simp [hLenPos]

/-! ## Part 8: General LTL `guarantees` (Safety-Closure Automaton Reduction)

Mechanizes `guarantees::check_ltl` in `crates/spock_engine/src/temporal_ext/guarantees.rs`:
pruning dead states (`livePrune`) turns any finite-state Büchi automaton `A` into an exact
prefix NFA (`SafetyClosureAut`) for `PrefExt A.Accepts` and `SafetyClosure A.Accepts`,
reducing general LTL `Guarantees F G` to powerset-DFA monitoring of `A_F` and `A_G`.
-/

/-- Powerset reachable-state subset of `A` after reading the `n`-letter prefix `w 0..n-1`. -/
def prefixSubset {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) : Nat → (Q → Prop)
  | 0 => A.init
  | n + 1 => fun q' => ∃ q, prefixSubset A w n q ∧ A.trans q (w n) q'

/-- `prefixSubset A w n q` holds iff some finite run on `w 0..n-1` ends in state `q`. -/
theorem prefixSubset_iff_finiteRun {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (n : Nat) (q : Q) :
    prefixSubset A w n q ↔
      ∃ ρ : Nat → Q, A.init (ρ 0) ∧ (∀ i, i < n → A.trans (ρ i) (w i) (ρ (i + 1))) ∧ ρ n = q := by
  induction n generalizing q with
  | zero =>
    constructor
    · intro hInit
      exact ⟨fun _ => q, hInit, fun _ hi => by omega, rfl⟩
    · rintro ⟨ρ, hInit, _, hEq⟩
      rw [← hEq]; exact hInit
  | succ k ih =>
    constructor
    · rintro ⟨qprev, hPrev, hStep⟩
      rcases (ih qprev).mp hPrev with ⟨ρ, hInit, hSteps, hEnd⟩
      let ρ' : Nat → Q := fun i => if i ≤ k then ρ i else q
      refine ⟨ρ', ?_, ?_, ?_⟩
      · simp [ρ', hInit]
      · intro i hi
        by_cases hik : i < k
        · simp only [ρ', show i ≤ k by omega, show i + 1 ≤ k by omega, ↓reduceIte]
          exact hSteps i hik
        · have heq : i = k := by omega
          subst heq
          simp only [ρ', Nat.le_refl, show ¬ (i + 1 ≤ i) by omega, ↓reduceIte]
          rw [hEnd]; exact hStep
      · simp [ρ', show ¬ (k + 1 ≤ k) by omega]
    · rintro ⟨ρ, hInit, hSteps, hEnd⟩
      refine ⟨ρ k, (ih (ρ k)).mpr ⟨ρ, hInit, fun i hi => hSteps i (Nat.lt_succ_of_lt hi), rfl⟩, ?_⟩
      rw [← hEnd]; exact hSteps k (Nat.lt_succ_self k)

/-- Safety-closure prefix automaton (`SafetyClosureAut`): runs the powerset construction
on the live-pruned automaton `livePrune A`. -/
def SafetyClosureAut.liveSubset {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (n : Nat) : Q → Prop :=
  prefixSubset (livePrune A) w n

/-- Finite-prefix acceptance predicate of `SafetyClosureAut`: true iff the live-pruned
powerset state after reading `w 0..n-1` is nonempty. -/
def SafetyClosureAut.acceptsPrefix {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (n : Nat) : Prop :=
  ∃ q : Q, SafetyClosureAut.liveSubset A w n q

/-- Infinite-word acceptance of `SafetyClosureAut`: every finite prefix has a live run. -/
def SafetyClosureAut.Accepts {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) : Prop :=
  ∀ n : Nat, SafetyClosureAut.acceptsPrefix A w n

/-- Live-pruned powerset subsets equal standard powerset subsets intersected with live states
(since backwards reachability preserves liveness). -/
theorem safetyClosureAut_liveSubset_iff {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (n : Nat) (q : Q) :
    SafetyClosureAut.liveSubset A w n q ↔ prefixSubset A w n q ∧ A.CanReachAccCycle q := by
  induction n generalizing q with
  | zero => rfl
  | succ k ih =>
    constructor
    · rintro ⟨p, hp, _, hLiveQ, hTrans⟩
      exact ⟨⟨p, ((ih p).mp hp).1, hTrans⟩, hLiveQ⟩
    · rintro ⟨⟨p, hp, hTrans⟩, hLiveQ⟩
      have hLiveP : A.CanReachAccCycle p := by
        rcases hLiveQ with ⟨q_acc, hReach, hAcc, hCyc⟩
        exact ⟨q_acc, .step ⟨w k, hTrans⟩ hReach, hAcc, hCyc⟩
      exact ⟨p, (ih p).mpr ⟨hp, hLiveP⟩, hLiveP, hLiveQ, hTrans⟩

/-- **Exactness of `SafetyClosureAut` on Finite Prefixes (`safetyClosureAut_prefix_iff`):**
For any finite-state NBA `A`, the live-pruned powerset automaton accepts the `n`-letter prefix
of `w` if and only if that prefix extends to an infinite word accepted by `A` (`PrefExt`). -/
theorem safetyClosureAut_prefix_iff {Q Alph : Type} [Fintype Q] (A : NBA Q Alph)
    (w : Behavior Alph) (n : Nat) :
    SafetyClosureAut.acceptsPrefix A w n ↔ PrefExt A.Accepts w n := by
  constructor
  · rintro ⟨q, hLiveSub⟩
    rcases (safetyClosureAut_liveSubset_iff A w n q).mp hLiveSub with ⟨hPref, hCyc⟩
    rcases (prefixSubset_iff_finiteRun A w n q).mp hPref with ⟨ρpre, hInit, hPreSteps, hEnd⟩
    rcases (nba_isLive_iff_canReachAccCycle A q).mpr hCyc with ⟨u, ρsuf, hSuf0, hSufSteps, hInf⟩
    let τ : Behavior Alph := fun i => if i < n then w i else u (i - n)
    let ρ : Nat → Q := fun i => if i < n then ρpre i else ρsuf (i - n)
    refine ⟨τ, fun i hi => by simp [τ, hi], ρ, ⟨?_, ?_⟩, ?_⟩
    · by_cases h0 : 0 < n
      · simp [ρ, h0, hInit]
      · have hn0 : n = 0 := by omega
        subst hn0
        simp [ρ, hSuf0, ← hEnd, hInit]
    · intro i
      by_cases hi : i < n
      · by_cases hi1 : i + 1 < n
        · simp only [ρ, τ, hi, hi1, ↓reduceIte]
          exact hPreSteps i hi
        · have heq : i + 1 = n := by omega
          simp only [ρ, τ, hi, hi1, ↓reduceIte]
          have hsub : i + 1 - n = 0 := by omega
          rw [hsub, hSuf0, ← hEnd, ← heq]
          exact hPreSteps i hi
      · have hi1 : ¬ (i + 1 < n) := by omega
        simp only [ρ, τ, hi, hi1, ↓reduceIte]
        have hsub : i + 1 - n = (i - n) + 1 := by omega
        rw [hsub]
        exact hSufSteps (i - n)
    · intro k
      rcases hInf k with ⟨m, hm, hAcc⟩
      refine ⟨n + m, by omega, ?_⟩
      have hnot : ¬ (n + m < n) := by omega
      simp only [ρ, hnot, ↓reduceIte, show n + m - n = m by omega]
      exact hAcc
  · rintro ⟨τ, hAg, ρ, ⟨hInit, hTrans⟩, hInf⟩
    refine ⟨ρ n, (safetyClosureAut_liveSubset_iff A w n (ρ n)).mpr ⟨?_, ?_⟩⟩
    · rw [prefixSubset_iff_finiteRun]
      refine ⟨ρ, hInit, fun i hi => ?_, rfl⟩
      rw [hAg i hi]; exact hTrans i
    · rw [← nba_isLive_iff_canReachAccCycle]
      refine ⟨τ.drop n, fun j => ρ (n + j), rfl, fun j => ?_, fun k => ?_⟩
      · simpa [Behavior.drop, Nat.add_assoc] using hTrans (n + j)
      · rcases hInf (n + k) with ⟨m, hm, hAcc⟩
        refine ⟨m - n, by omega, ?_⟩
        have hEq : n + (m - n) = m := by omega
        simpa [hEq] using hAcc

/-- **Exactness of `SafetyClosureAut` on Infinite Words (`safetyClosureAut_accepts_iff`):**
`SafetyClosureAut.Accepts A w` holds iff `w ∈ SafetyClosure A.Accepts`. -/
theorem safetyClosureAut_accepts_iff {Q Alph : Type} [Fintype Q] (A : NBA Q Alph)
    (w : Behavior Alph) :
    SafetyClosureAut.Accepts A w ↔ SafetyClosure A.Accepts w := by
  simp only [SafetyClosureAut.Accepts, SafetyClosure, safetyClosureAut_prefix_iff]

/-- **General LTL `guarantees` Safety-Closure Automaton Reduction (`guarantees_general_ltl_iff`):**
For arbitrary temporal properties `F, G : Behavior S → Prop` recognized by finite-state Büchi
automata `A_F` and `A_G`, `Guarantees F G σ` holds if and only if for every prefix length `n`,
whenever `SafetyClosureAut A_F` accepts the `n`-prefix of `σ`, `SafetyClosureAut A_G` accepts
the `(n + 1)`-prefix of `σ`. -/
theorem guarantees_general_ltl_iff {Q_F Q_G S : Type} [Fintype Q_F] [Fintype Q_G]
    {F G : Behavior S → Prop} (A_F : NBA Q_F S) (A_G : NBA Q_G S)
    (hF : ∀ σ, A_F.Accepts σ ↔ F σ) (hG : ∀ σ, A_G.Accepts σ ↔ G σ)
    (σ : Behavior S) :
    Guarantees F G σ ↔
      ∀ n : Nat, SafetyClosureAut.acceptsPrefix A_F σ n →
        SafetyClosureAut.acceptsPrefix A_G σ (n + 1) := by
  have hExtF : ∀ n, PrefExt A_F.Accepts σ n ↔ PrefExt F σ n := fun n =>
    ⟨fun ⟨τ, hAg, hA⟩ => ⟨τ, hAg, (hF τ).mp hA⟩, fun ⟨τ, hAg, hP⟩ => ⟨τ, hAg, (hF τ).mpr hP⟩⟩
  have hExtG : ∀ n, PrefExt A_G.Accepts σ n ↔ PrefExt G σ n := fun n =>
    ⟨fun ⟨τ, hAg, hA⟩ => ⟨τ, hAg, (hG τ).mp hA⟩, fun ⟨τ, hAg, hP⟩ => ⟨τ, hAg, (hG τ).mpr hP⟩⟩
  simp only [Guarantees, safetyClosureAut_prefix_iff, hExtF, hExtG]

/-- **BFS Monitor Decomposition for `guarantees::check_ltl` (`guarantees_general_ltl_bfs_iff`):**
Splits `guarantees_general_ltl_iff` into the depth-0 initial check and the inductive edge
check performed by `guarantees::check_ltl` in `crates/spock_engine/src/temporal_ext/guarantees.rs`. -/
theorem guarantees_general_ltl_bfs_iff {Q_F Q_G S : Type} [Fintype Q_F] [Fintype Q_G]
    {F G : Behavior S → Prop} (A_F : NBA Q_F S) (A_G : NBA Q_G S)
    (hF : ∀ σ, A_F.Accepts σ ↔ F σ) (hG : ∀ σ, A_G.Accepts σ ↔ G σ)
    (σ : Behavior S) :
    Guarantees F G σ ↔
      (SafetyClosureAut.acceptsPrefix A_F σ 0 → SafetyClosureAut.acceptsPrefix A_G σ 1) ∧
      (∀ k : Nat, SafetyClosureAut.acceptsPrefix A_F σ (k + 1) →
        SafetyClosureAut.acceptsPrefix A_G σ (k + 2)) := by
  rw [guarantees_general_ltl_iff A_F A_G hF hG σ]
  constructor
  · intro h; exact ⟨h 0, fun k => h (k + 1)⟩
  · rintro ⟨h0, hSucc⟩ n
    cases n with
    | zero => exact h0
    | succ k => exact hSucc k

/-- Whenever `G` is a safety property, `Guarantees F G σ` implies `F σ → G σ`. -/
theorem guarantees_implies_imp_of_safety {S : Type} {F G : Behavior S → Prop}
    (hGsafe : IsSafety G) {σ : Behavior S} (hGuar : Guarantees F G σ) :
    F σ → G σ :=
  fun hF => hGsafe σ (guarantees_implies_closure_imp hGuar (safetyClosure_extensive hF))

/-- **Abadi–Lamport Full Assume-Guarantee Decomposition (`guarantees_liveness_decomp_iff`):**
Conjoining `Guarantees F G` with the implication `F → G` decomposes exactly into the
safety-closure automaton monitor plus the ω-automaton implication `A_F → A_G`. -/
theorem guarantees_liveness_decomp_iff {Q_F Q_G S : Type} [Fintype Q_F] [Fintype Q_G]
    {F G : Behavior S → Prop} (A_F : NBA Q_F S) (A_G : NBA Q_G S)
    (hF : ∀ σ, A_F.Accepts σ ↔ F σ) (hG : ∀ σ, A_G.Accepts σ ↔ G σ)
    (σ : Behavior S) :
    (Guarantees F G σ ∧ (F σ → G σ)) ↔
      (∀ n : Nat, SafetyClosureAut.acceptsPrefix A_F σ n →
        SafetyClosureAut.acceptsPrefix A_G σ (n + 1)) ∧
      (A_F.Accepts σ → A_G.Accepts σ) := by
  rw [guarantees_general_ltl_iff A_F A_G hF hG σ, hF σ, hG σ]

/-! ### Finite prefixes for step-labelled automata

A transition reading a pair of states must use its target as the source of
the next transition. Carry that state alongside the control location, even
when computing possible continuations beyond the reachable model graph.
-/

/-- On input `s`, confirm the current valuation and guess its successor.
After reading `n` letters the second component predicts the letter at `n`. -/
def StepNBA.withValuation {Q S : Type} (A : StepNBA Q S) : NBA (Q × S) S where
  init p := A.init p.1 p.2
  trans p s p' := p.2 = s ∧ A.step p.1 p.2 p'.2 p'.1
  acc p := A.acc p.1


namespace StepNBA

/-! A grid of representatives for step predicates.

A transition can observe each field's class at either endpoint, and which
fields changed. The latter includes whole-state stuttering and equality of
individual fields. Picking a single canonical value for every class would
lose changes within a class. -/

variable {I Q : Type} {X Y C : I → Type}
  (p : ∀ i, X i → C i) (r : ∀ i, Y i → C i)

/-- An inhabited class needs one representative, a class with at least
two elements needs two. The representatives need not be canonical. -/
structure Covers : Prop where
  one : ∀ i x, ∃ y, r i y = p i x
  two : ∀ i x z, p i x = p i z → x ≠ z →
    ∃ a b, r i a = p i x ∧ r i b = p i x ∧ a ≠ b

def Matches (x : ∀ i, X i) (y : ∀ i, Y i) : Prop :=
  ∀ i, p i (x i) = r i (y i)

/-- Every concrete move can start at any matching representative tuple.
The successor matches all target classes and the exact change pattern. -/
theorem match_move (cover : Covers p r) (x z : ∀ i, X i) (y : ∀ i, Y i)
    (start : Matches p r x y) :
    ∃ w, Matches p r z w ∧ ∀ i, (x i = z i ↔ y i = w i) := by
  have pick : ∀ i, ∃ b, p i (z i) = r i b ∧ (x i = z i ↔ y i = b) := by
    intro i
    by_cases e : x i = z i
    · exact ⟨y i, (congrArg (p i) e.symm).trans (start i), iff_of_true e rfl⟩
    by_cases same : p i (x i) = p i (z i)
    · obtain ⟨a, b, ha, hb, ne⟩ := cover.two i _ _ same e
      by_cases eq : y i = a
      · exact ⟨b, (hb.trans same).symm, iff_of_false e (fun h => ne (eq.symm.trans h))⟩
      · exact ⟨a, (ha.trans same).symm, iff_of_false e eq⟩
    · obtain ⟨b, hb⟩ := cover.one i (z i)
      exact ⟨b, hb.symm, iff_of_false e (fun h =>
        same ((start i).trans ((congrArg (r i) h).trans hb)))⟩
  exact ⟨fun i => Classical.choose (pick i), fun i => (Classical.choose_spec (pick i)).1,
    fun i => (Classical.choose_spec (pick i)).2⟩

/-- Transport of an entire infinite run uses the chosen endpoint of each
edge as the source of the next one. Acceptance observes the same controls. -/
theorem grid_live (A : StepNBA Q (∀ i, X i)) (B : StepNBA Q (∀ i, Y i))
    (cover : Covers p r) (acc : A.acc = B.acc)
    (uniform : ∀ q x z t y w, Matches p r x y → Matches p r z w →
      (∀ i, x i = z i ↔ y i = w i) → A.step q x z t → B.step q y w t)
    (q : Q) (x : ∀ i, X i) (y : ∀ i, Y i) (start : Matches p r x y) :
    A.withValuation.IsLive (q, x) → B.withValuation.IsLive (q, y) := by
  rintro ⟨_, ρ, h0, edges, accepts⟩
  let Cell (n : Nat) := {v : ∀ i, Y i // Matches p r (ρ n).2 v}
  have first : Matches p r (ρ 0).2 y := by rw [h0]; exact start
  have next : ∀ n (v : Cell n), ∃ w : Cell (n + 1),
      B.step (ρ n).1 v.val w.val (ρ (n + 1)).1 := by
    intro n v
    obtain ⟨w, hw, change⟩ := match_move p r cover _ (ρ (n + 1)).2 _ v.property
    exact ⟨⟨w, hw⟩, uniform _ _ _ _ _ _ v.property hw change (edges n).2⟩
  let path : ∀ n, Cell n := Nat.rec (motive := Cell) ⟨y, first⟩
    fun n v => Classical.choose (next n v)
  refine ⟨fun n => (path n).val, fun n => ((ρ n).1, (path n).val),
    Prod.ext (congrArg (@Prod.fst Q (∀ i, X i)) h0) rfl, fun n => ⟨rfl, Classical.choose_spec (next n (path n))⟩, ?_⟩
  change InfOften (fun n => B.acc (ρ n).1)
  rw [← acc]
  exact accepts

/-- Exact suffix liveness at any matched last valuation. In a representative
subdomain the reverse coverage follows by including representatives into
the original field domains. -/
theorem grid_live_iff (A : StepNBA Q (∀ i, X i)) (B : StepNBA Q (∀ i, Y i))
    (forward : Covers p r) (backward : Covers r p) (acc : A.acc = B.acc)
    (uniform : ∀ q x z t y w, Matches p r x y → Matches p r z w →
      (∀ i, x i = z i ↔ y i = w i) → (A.step q x z t ↔ B.step q y w t))
    (q : Q) (x : ∀ i, X i) (y : ∀ i, Y i) (start : Matches p r x y) :
    A.withValuation.IsLive (q, x) ↔ B.withValuation.IsLive (q, y) := by
  constructor
  · exact grid_live p r A B forward acc
      (fun _ _ _ _ _ _ a b e => (uniform _ _ _ _ _ _ a b e).mp) q x y start
  · exact grid_live r p B A backward acc.symm
      (fun _ _ _ _ _ _ a b e => (uniform _ _ _ _ _ _ (fun i => (a i).symm)
        (fun i => (b i).symm) (fun i => (e i).symm)).mpr) q y x (fun i => (start i).symm)

end StepNBA


/-- The concrete product requires adjacent edges to share an endpoint. -/
theorem StepNBA.withValuation_accepts_iff {Q S : Type} (A : StepNBA Q S) (σ : Behavior S) :
    A.withValuation.Accepts σ ↔ A.Accepts σ := by
  constructor
  · rintro ⟨ρ, ⟨hInit, hStep⟩, hInf⟩
    have sync : ∀ i, (ρ i).2 = σ i := fun i => (hStep i).1
    refine ⟨fun i => (ρ i).1, ⟨?_, fun i => ?_⟩, hInf⟩
    · rw [← sync 0]
      exact hInit
    · rw [← sync i, ← sync (i + 1)]
      exact (hStep i).2
  · rintro ⟨ρ, ⟨hInit, hStep⟩, hInf⟩
    exact ⟨fun i => (ρ i, σ i), ⟨hInit, fun i => ⟨rfl, hStep i⟩⟩, hInf⟩

/-- Exact prefix extensibility for a finite step-labelled automaton. The
ordinary NBA prefix theorem now applies to *concrete* accepting cycles. -/
theorem StepNBA.withValuation_prefix_iff {Q S : Type} [Fintype Q] [Fintype S]
    (A : StepNBA Q S) (σ : Behavior S) (n : Nat) :
    SafetyClosureAut.acceptsPrefix A.withValuation σ n ↔ PrefExt A.Accepts σ n := by
  rw [safetyClosureAut_prefix_iff]
  simp only [PrefExt, StepNBA.withValuation_accepts_iff]

/-- Lift the guarantees prefix test to two step-labelled automata without
assuming that independently satisfiable step labels can be composed. -/
theorem StepNBA.guarantees_iff {Q R S : Type} [Fintype Q] [Fintype R] [Fintype S]
    (A : StepNBA Q S) (B : StepNBA R S) (σ : Behavior S) :
    Guarantees A.Accepts B.Accepts σ ↔
      ∀ n : Nat, SafetyClosureAut.acceptsPrefix A.withValuation σ n →
        SafetyClosureAut.acceptsPrefix B.withValuation σ (n + 1) := by
  simp only [Guarantees, StepNBA.withValuation_prefix_iff]

/-- A step-only automaton with uniform predicates has two tests on each
    control edge. Every literal on that edge shares the same stay/change
    decision. No test can inspect an individual endpoint. -/
def StepNBA.Uniform {Q S : Type} (A : StepNBA Q S) (stay change : Q → Q → Prop) : Prop :=
  ∀ q x y r, A.step q x y r ↔ (x = y ∧ stay q r) ∨ (x ≠ y ∧ change q r)

/-- Control graph for the suffix-liveness check. The availability of a
    distinct successor depends on the full alphabet, not the reachable graph. -/
def StepNBA.control {Q S : Type} (A : StepNBA Q S) (stay change : Q → Q → Prop)
    (canChange : Prop) : NBA Q Unit where
  init q := ∃ x, A.init q x
  trans q _ r := stay q r ∨ (canChange ∧ change q r)
  acc := A.acc

/-- Every live control path lifts from any specified valuation. A change
    can always move to at least one of two distinct alphabet elements.
    This is suffix liveness, so no initial-state assumption is required. -/
theorem StepNBA.uniform_live_iff {Q S : Type} (A : StepNBA Q S)
    {stay change : Q → Q → Prop} (uniform : A.Uniform stay change)
    (q : Q) (s : S) :
    A.withValuation.IsLive (q, s) ↔
      (A.control stay change (∃ a b : S, a ≠ b)).IsLive q := by
  constructor
  · rintro ⟨_, ρ, h0, edges, acc⟩
    refine ⟨fun _ => (), fun i => (ρ i).1, congrArg Prod.fst h0, fun i => ?_, acc⟩
    rcases (uniform _ _ _ _).mp (edges i).2 with ⟨_, h⟩ | ⟨hne, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨_, _, hne⟩, h⟩
  · rintro ⟨_, ρ, h0, edges, acc⟩
    have extend : ∀ i x, ∃ y, A.step (ρ i) x y (ρ (i + 1)) := by
      intro i x
      rcases edges i with h | ⟨⟨a, b, hab⟩, h⟩
      · exact ⟨x, (uniform _ _ _ _).mpr (.inl ⟨rfl, h⟩)⟩
      · by_cases ha : x = a
        · subst x
          exact ⟨b, (uniform _ _ _ _).mpr (.inr ⟨hab, h⟩)⟩
        · exact ⟨a, (uniform _ _ _ _).mpr (.inr ⟨ha, h⟩)⟩
    let σ : Behavior S := Nat.rec s fun i x => Classical.choose (extend i x)
    exact ⟨σ, fun i => (ρ i, σ i), Prod.ext h0 rfl,
      fun i => ⟨rfl, Classical.choose_spec (extend i (σ i))⟩, acc⟩

/-- With two distinct valuations a control edge may stay or change. -/
theorem StepNBA.uniform_multiple_live_iff {Q S : Type} (A : StepNBA Q S)
    {stay change : Q → Q → Prop} (uniform : A.Uniform stay change)
    (two : ∃ a b : S, a ≠ b) (q : Q) (s : S) :
    A.withValuation.IsLive (q, s) ↔ (A.control stay change True).IsLive q := by
  simpa only [two] using A.uniform_live_iff uniform q s

/-- On a singleton alphabet only the signed stutter test can enable an edge. -/
theorem StepNBA.uniform_singleton_live_iff {Q S : Type} [Subsingleton S] (A : StepNBA Q S)
    {stay change : Q → Q → Prop} (uniform : A.Uniform stay change)
    (q : Q) (s : S) :
    A.withValuation.IsLive (q, s) ↔ (A.control stay change False).IsLive q := by
  have one : ¬ ∃ a b : S, a ≠ b := fun ⟨a, b, h⟩ => h (Subsingleton.elim a b)
  simpa only [one] using A.uniform_live_iff uniform q s

/-! ## Part 9: NBA Projection & Stuttering Closure for `exists_var`

Mechanizes `ProjAutomaton` in `crates/spock_engine/src/temporal_ext/exists_var.rs`:
lifting the hidden variable domain `T` into automaton state `Q × T` and closing transitions
under finite hidden-only stuttering chains (`HiddenReach`) produces a transition-based NBA
`projNba A` whose language is *exact* for stuttering-closed `\EE x : T . A.Accepts`.
-/

/-- **Common Stuttering Refinement Lemma (`stutterEquiv_common_refinement`):**
If `σ₁` and `σ₂` are stuttering-equivalent, then there exists a common stuttering expansion
`σ₃` refining both `σ₁` and `σ₂`. -/
theorem stutterEquiv_common_refinement {S : Type} {σ₁ σ₂ : Behavior S}
    (hEq : StutterEquiv σ₁ σ₂) :
    ∃ σ₃ : Behavior S, StutterRefines σ₃ σ₁ ∧ StutterRefines σ₃ σ₂ := by
  rcases hEq with ⟨τ, ⟨f₁, hf₁, h1⟩, ⟨f₂, hf₂, h2⟩⟩
  -- Synchronized zip of `f₁` and `f₂` keeping `f₁ a = f₂ b` invariant.
  let stepPair : Nat × Nat → Nat × Nat := fun p =>
    let a := p.1
    let b := p.2
    if f₁ (a + 1) = f₁ a then (a + 1, b)
    else if f₂ (b + 1) = f₂ b then (a, b + 1)
    else (a + 1, b + 1)
  let seq : Nat → Nat × Nat := Nat.rec (0, 0) (fun _ p => stepPair p)
  let g₁ : Nat → Nat := fun k => (seq k).1
  let g₂ : Nat → Nat := fun k => (seq k).2
  have hInv : ∀ k, f₁ (g₁ k) = f₂ (g₂ k) := by
    intro k
    induction k with
    | zero => exact hf₁.zero.trans hf₂.zero.symm
    | succ m ih =>
      show f₁ (stepPair (seq m)).1 = f₂ (stepPair (seq m)).2
      simp only [stepPair]
      split
      · rename_i hfa
        exact hfa.trans ih
      · split
        · rename_i hfb
          exact ih.trans hfb.symm
        · rename_i hna hnb
          rcases hf₁.step (seq m).1 with h1s | h1s
          · exact False.elim (hna h1s)
          · rcases hf₂.step (seq m).2 with h2s | h2s
            · exact False.elim (hnb h2s)
            · rw [h1s, h2s]; exact congrArg (· + 1) ih
  have hStep1 : ∀ k, g₁ (k + 1) = g₁ k ∨ g₁ (k + 1) = g₁ k + 1 := by
    intro k
    show (stepPair (seq k)).1 = (seq k).1 ∨ (stepPair (seq k)).1 = (seq k).1 + 1
    simp only [stepPair]
    split
    · right; rfl
    · split
      · left; rfl
      · right; rfl
  have hStep2 : ∀ k, g₂ (k + 1) = g₂ k ∨ g₂ (k + 1) = g₂ k + 1 := by
    intro k
    show (stepPair (seq k)).2 = (seq k).2 ∨ (stepPair (seq k)).2 = (seq k).2 + 1
    simp only [stepPair]
    split
    · left; rfl
    · split
      · right; rfl
      · right; rfl
  have hSumInc : ∀ k, g₁ k + g₂ k + 1 ≤ g₁ (k + 1) + g₂ (k + 1) := by
    intro k
    show (seq k).1 + (seq k).2 + 1 ≤ (stepPair (seq k)).1 + (stepPair (seq k)).2
    simp only [stepPair]
    split
    · dsimp; omega
    · split <;> (dsimp; omega)
  have hSumGe : ∀ k, k ≤ g₁ k + g₂ k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
      have := hSumInc m
      omega
  have hMono1 : ∀ {a b}, a ≤ b → g₁ a ≤ g₁ b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      rw [Nat.succ_eq_add_one]
      rcases hStep1 m with h | h <;> omega
  have hMono2 : ∀ {a b}, a ≤ b → g₂ a ≤ g₂ b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      rw [Nat.succ_eq_add_one]
      rcases hStep2 m with h | h <;> omega
  -- Both `g₁` and `g₂` are unbounded: if `g₁` were bounded by `A`, then `g₂` is unbounded,
  -- so `f₂ (g₂ k)` grows arbitrarily large, contradicting `f₁ (g₁ k) = f₂ (g₂ k) ≤ f₁ A`.
  have hUnb1 : ∀ n, ∃ k, n ≤ g₁ k := by
    intro n
    exact Classical.byContradiction fun hNo => by
      have hLt : ∀ k, g₁ k < n := fun k =>
        Classical.byContradiction fun hge => hNo ⟨k, Nat.le_of_not_lt hge⟩
      rcases hf₂.unbounded (f₁ n + 1) with ⟨B, hB⟩
      let k := n + B
      have hSum := hSumGe k
      have hg1 : g₁ k < n := hLt k
      have hg2 : B ≤ g₂ k := by omega
      have hle1 : f₁ (g₁ k) ≤ f₁ n := hf₁.mono (Nat.le_of_lt hg1)
      have hle2 : f₂ B ≤ f₂ (g₂ k) := hf₂.mono hg2
      have hEqk := hInv k
      omega
  have hUnb2 : ∀ n, ∃ k, n ≤ g₂ k := by
    intro n
    exact Classical.byContradiction fun hNo => by
      have hLt : ∀ k, g₂ k < n := fun k =>
        Classical.byContradiction fun hge => hNo ⟨k, Nat.le_of_not_lt hge⟩
      rcases hf₁.unbounded (f₂ n + 1) with ⟨A, hA⟩
      let k := A + n
      have hSum := hSumGe k
      have hg2 : g₂ k < n := hLt k
      have hg1 : A ≤ g₁ k := by omega
      have hle2 : f₂ (g₂ k) ≤ f₂ n := hf₂.mono (Nat.le_of_lt hg2)
      have hle1 : f₁ A ≤ f₁ (g₁ k) := hf₁.mono hg1
      have hEqk := hInv k
      omega
  let σ₃ : Behavior S := fun k => σ₁ (g₁ k)
  refine ⟨σ₃, ⟨g₁, ⟨rfl, hStep1, hUnb1⟩, fun _ => rfl⟩,
             ⟨g₂, ⟨rfl, hStep2, hUnb2⟩, fun k => ?_⟩⟩
  simp only [σ₃, h1 (g₁ k), h2 (g₂ k), hInv k]

/-- Reflexive-transitive closure of hidden-only steps at fixed visible state `s` in
`A : StepNBA Q (S × T)`, recording `b = true` iff an accepting state was visited
along the hidden chain (matching `ProjAutomaton::hidden_closure` in `exists_var.rs`). -/
inductive HiddenReach {Q S T : Type} (A : StepNBA Q (S × T)) (s : S) :
    (Q × T) → (Q × T) → Bool → Prop where
  | refl (q : Q) (x : T) :
      HiddenReach A s (q, x) (q, x) (decide (A.acc q))
  | step {q₁ q₂ q₃ : Q} {x₁ x₂ x₃ : T} {b : Bool} :
      A.step q₁ (s, x₁) (s, x₂) q₂ →
      HiddenReach A s (q₂, x₂) (q₃, x₃) b →
      HiddenReach A s (q₁, x₁) (q₃, x₃) (decide (A.acc q₁) || b)

/-- Stuttering-closed existential projection of `A : StepNBA Q (S × T)` onto `S`,
lifting `T` into the automaton state `Q × T` with hidden-only stuttering edges
(matching `ProjAutomaton::post_step_raw` in `crates/spock_engine/src/temporal_ext/exists_var.rs`). -/
def projNba {Q S T : Type} (A : StepNBA Q (S × T)) : StepTNBA (Q × T) S where
  init p s := A.init p.1 (s, p.2)
  step p s s' p' :=
    ∃ pm b, HiddenReach A s p pm b ∧ A.step pm.1 (s, pm.2) (s', p'.2) p'.1
  accStep p s s' p' :=
    ∃ pm b, HiddenReach A s p pm b ∧ A.step pm.1 (s, pm.2) (s', p'.2) p'.1 ∧
      (b = true ∨ A.acc p'.1)

/-- Explicit finite hidden-step chain at fixed `s` with acceptance witness. -/
private structure HiddenRunChain {Q S T : Type} (A : StepNBA Q (S × T)) (s : S)
    (start finish : Q × T) (seenAcc : Bool) where
  nodes : List (Q × T)
  nonempty : nodes ≠ []
  head_eq : nodes.head nonempty = start
  last_eq : nodes.getLast nonempty = finish
  steps : ∀ (r : Nat) (hr : r + 1 < nodes.length),
    A.step (nodes[r]'(Nat.lt_of_succ_lt hr)).1 (s, (nodes[r]'(Nat.lt_of_succ_lt hr)).2)
           (s, (nodes[r + 1]'hr).2) (nodes[r + 1]'hr).1
  acc_wit : seenAcc = true → ∃ (r : Nat) (hr : r < nodes.length), A.acc (nodes[r]'hr).1

private theorem hiddenReach_to_chain {Q S T : Type} {A : StepNBA Q (S × T)} {s : S}
    {p pm : Q × T} {b : Bool} (h : HiddenReach A s p pm b) :
    Nonempty (HiddenRunChain A s p pm b) := by
  induction h with
  | refl q x =>
    refine ⟨⟨[(q, x)], List.cons_ne_nil _ _, rfl, rfl, fun _ hr => by simp at hr, ?_⟩⟩
    intro hb
    exact ⟨0, Nat.zero_lt_one, of_decide_eq_true hb⟩
  | @step q₁ q₂ q₃ x₁ x₂ x₃ b hst _ ih =>
    rcases ih with ⟨c⟩
    refine ⟨⟨(q₁, x₁) :: c.nodes, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩⟩
    · simp only [List.getLast_cons c.nonempty, c.last_eq]
    · intro r hr
      cases r with
      | zero =>
        have hhead : c.nodes[0]'(list_len_pos c.nonempty) = (q₂, x₂) :=
          (getElem_zero_eq_head c.nodes c.nonempty).trans c.head_eq
        simpa [hhead] using hst
      | succ m =>
        exact c.steps m (by simpa using hr)
    · intro hor
      rcases Bool.or_eq_true_iff.mp hor with h1 | h2
      · exact ⟨0, Nat.zero_lt_succ _, of_decide_eq_true h1⟩
      · rcases c.acc_wit h2 with ⟨r, hr, hAcc⟩
        exact ⟨r + 1, Nat.succ_lt_succ hr, hAcc⟩

private theorem hiddenRun_segment_to_reach {Q S T : Type} {A : StepNBA Q (S × T)}
    {σ' : Behavior S} {χ : Behavior T} {ρ : Behavior Q}
    {s : S} (hSteps : ∀ i, A.step (ρ i) (σ' i, χ i) (σ' (i + 1), χ (i + 1)) (ρ (i + 1))) :
    ∀ d a, (∀ r, r ≤ d → σ' (a + r) = s) →
      ∃ b : Bool, HiddenReach A s (ρ a, χ a) (ρ (a + d), χ (a + d)) b ∧
        (b = true ↔ ∃ r, r ≤ d ∧ A.acc (ρ (a + r))) := by
  intro d
  induction d with
  | zero =>
    intro a _
    refine ⟨decide (A.acc (ρ a)), .refl (ρ a) (χ a), ?_⟩
    constructor
    · intro h; exact ⟨0, Nat.le_refl 0, of_decide_eq_true h⟩
    · rintro ⟨r, hr, hAcc⟩
      have hr0 : r = 0 := by omega
      subst hr0; exact decide_eq_true hAcc
  | succ m ih =>
    intro a hConst
    have hRest : ∀ r, r ≤ m → σ' ((a + 1) + r) = s := fun r hr => by
      rw [show a + 1 + r = a + (r + 1) by omega]; exact hConst (r + 1) (by omega)
    rcases ih (a + 1) hRest with ⟨b, hReach, hIff⟩
    have h0 : σ' a = s := hConst 0 (Nat.zero_le _)
    have h1 : σ' (a + 1) = s := hConst 1 (by omega)
    have hStep0 : A.step (ρ a) (s, χ a) (s, χ (a + 1)) (ρ (a + 1)) := by
      have hs := hSteps a
      rwa [h0, h1] at hs
    have hEndEq : a + 1 + m = a + (m + 1) := by omega
    rw [hEndEq] at hReach
    refine ⟨decide (A.acc (ρ a)) || b, .step hStep0 hReach, ?_⟩
    rw [Bool.or_eq_true_iff, decide_eq_true_eq, hIff]
    constructor
    · rintro (hAcc0 | ⟨r, hr, hAccR⟩)
      · exact ⟨0, Nat.zero_le _, hAcc0⟩
      · exact ⟨r + 1, by omega, by simpa [show a + (r + 1) = a + 1 + r by omega] using hAccR⟩
    · rintro ⟨r, hr, hAccR⟩
      cases r with
      | zero => left; exact hAccR
      | succ r' =>
        right
        exact ⟨r', by omega, by simpa [show a + 1 + r' = a + (r' + 1) by omega] using hAccR⟩

/-- **Exactness of `projNba` with Stuttering-Refinement Witnesses (`projNba_accepts_iff_stutterRefines_witness`):**
The projected transition-based NBA `projNba A` accepts `σ : Behavior S` iff there exists a
stuttering expansion `σ'` of `σ` and a hidden-variable trace `χ : Behavior T` such that `A`
accepts `(σ', χ)`. -/
theorem projNba_accepts_iff_stutterRefines_witness {Q S T : Type}
    (A : StepNBA Q (S × T)) (σ : Behavior S) :
    (projNba A).Accepts σ ↔
      ∃ σ' : Behavior S, StutterRefines σ' σ ∧ ∃ χ : Behavior T, A.Accepts (pairBehavior σ' χ) := by
  constructor
  · -- Soundness: splice finite hidden chains via `locate` to build `(σ', χ)` and run `ρ'` of `A`.
    rintro ⟨π, ⟨hInit, hSteps⟩, hInf⟩
    have hEdgeInfo : ∀ n,
        ∃ (pm : Q × T) (b : Bool),
          HiddenReach A (σ n) (π n) pm b ∧
          A.step pm.1 (σ n, pm.2) (σ (n + 1), (π (n + 1)).2) (π (n + 1)).1 ∧
          ((projNba A).accStep (π n) (σ n) (σ (n + 1)) (π (n + 1)) → b = true ∨ A.acc (π (n + 1)).1) := by
      intro n
      by_cases hAcc : (projNba A).accStep (π n) (σ n) (σ (n + 1)) (π (n + 1))
      · rcases hAcc with ⟨pm, b, hR, hSt, hOr⟩
        exact ⟨pm, b, hR, hSt, fun _ => hOr⟩
      · rcases hSteps n with ⟨pm, b, hR, hSt⟩
        exact ⟨pm, b, hR, hSt, fun h => False.elim (hAcc h)⟩
    let pmOf : Nat → Q × T := fun n => Classical.choose (hEdgeInfo n)
    let bOf : Nat → Bool := fun n => Classical.choose (Classical.choose_spec (hEdgeInfo n))
    have hSpec : ∀ n,
        HiddenReach A (σ n) (π n) (pmOf n) (bOf n) ∧
        A.step (pmOf n).1 (σ n, (pmOf n).2) (σ (n + 1), (π (n + 1)).2) (π (n + 1)).1 ∧
        ((projNba A).accStep (π n) (σ n) (σ (n + 1)) (π (n + 1)) →
          bOf n = true ∨ A.acc (π (n + 1)).1) :=
      fun n => Classical.choose_spec (Classical.choose_spec (hEdgeInfo n))
    let chainOf : (n : Nat) → HiddenRunChain A (σ n) (π n) (pmOf n) (bOf n) :=
      fun n => Classical.choice (hiddenReach_to_chain (hSpec n).1)
    let len : Nat → Nat := fun n => (chainOf n).nodes.length
    have hlen : ∀ n, 0 < len n := fun n => list_len_pos (chainOf n).nonempty
    let f : Nat → Nat := fun i => (locate len i).1
    let σ' : Behavior S := fun i => σ (f i)
    let getNode : Nat × Nat → Q × T := fun loc => (chainOf loc.1).nodes.getD loc.2 (π 0)
    let ρ' : Nat → Q := fun i => (getNode (locate len i)).1
    let χ : Behavior T := fun i => (getNode (locate len i)).2
    have hNodeAt : ∀ i n r (hlt : r < len n), locate len i = (n, r) →
        (ρ' i, χ i) = (chainOf n).nodes[r]'hlt := by
      intro i n r hlt hloc
      show (getNode (locate len i)) = _
      rw [hloc]
      exact list_getD_eq _ _ _ hlt
    refine ⟨σ', ⟨f, locate_fst_stutterMap len hlen, fun _ => rfl⟩, χ, ρ', ⟨?_, ?_⟩, ?_⟩
    · -- Initial state
      have h0 := hNodeAt 0 0 0 (hlen 0) rfl
      rw [getElem_zero_eq_head _ (chainOf 0).nonempty, (chainOf 0).head_eq] at h0
      have hρ0 : ρ' 0 = (π 0).1 := congrArg Prod.fst h0
      have hχ0 : χ 0 = (π 0).2 := congrArg Prod.snd h0
      simp only [pairBehavior, σ', f, locate, hρ0, hχ0]
      exact hInit
    · -- Transitions
      intro i
      have hlt0 := locate_snd_lt len hlen i
      rcases hloc : locate len i with ⟨n, r⟩
      have hlt : r < len n := by simpa [hloc] using hlt0
      by_cases hIn : r + 1 < len n
      · have hloc1 : locate len (i + 1) = (n, r + 1) := by
          simp only [locate, hloc, hIn, ↓reduceIte]
        have hCur := hNodeAt i n r hlt hloc
        have hNxt := hNodeAt (i + 1) n (r + 1) hIn hloc1
        have hρi : ρ' i = ((chainOf n).nodes[r]'hlt).1 := congrArg Prod.fst hCur
        have hχi : χ i = ((chainOf n).nodes[r]'hlt).2 := congrArg Prod.snd hCur
        have hρi1 : ρ' (i + 1) = ((chainOf n).nodes[r + 1]'hIn).1 := congrArg Prod.fst hNxt
        have hχi1 : χ (i + 1) = ((chainOf n).nodes[r + 1]'hIn).2 := congrArg Prod.snd hNxt
        simp only [pairBehavior, σ', f, hloc, hloc1, hρi, hχi, hρi1, hχi1]
        exact (chainOf n).steps r hIn
      · have hreq : r = len n - 1 := by omega
        have hloc1 : locate len (i + 1) = (n + 1, 0) := by
          simp only [locate, hloc, hIn, ↓reduceIte]
        have hCur := hNodeAt i n r hlt hloc
        have hLast : (chainOf n).nodes[r]'hlt = pmOf n := by
          have hsub : (chainOf n).nodes[r]'hlt =
              (chainOf n).nodes[(chainOf n).nodes.length - 1]'(Nat.sub_lt (hlen n) Nat.zero_lt_one) := by
            congr 1
          rw [hsub, getElem_last_eq_getLast _ (chainOf n).nonempty, (chainOf n).last_eq]
        rw [hLast] at hCur
        have hNxt := hNodeAt (i + 1) (n + 1) 0 (hlen (n + 1)) hloc1
        rw [getElem_zero_eq_head _ (chainOf (n + 1)).nonempty, (chainOf (n + 1)).head_eq] at hNxt
        have hρi : ρ' i = (pmOf n).1 := congrArg Prod.fst hCur
        have hχi : χ i = (pmOf n).2 := congrArg Prod.snd hCur
        have hρi1 : ρ' (i + 1) = (π (n + 1)).1 := congrArg Prod.fst hNxt
        have hχi1 : χ (i + 1) = (π (n + 1)).2 := congrArg Prod.snd hNxt
        simp only [pairBehavior, σ', f, hloc, hloc1, hρi, hχi, hρi1, hχi1]
        exact (hSpec n).2.1
    · -- Infinitely many accepting states
      intro K
      have hfMap : StutterMap f := locate_fst_stutterMap len hlen
      rcases hInf (f K + 1) with ⟨n, hn, hAccN⟩
      have hWalk : ∀ m r, r < len m → ∃ i, locate len i = (m, r) := by
        intro m r hr
        rcases locate_reaches_all len hlen m with ⟨i₀, hi₀⟩
        refine ⟨i₀ + r, ?_⟩
        induction r with
        | zero => exact hi₀
        | succ d ih =>
          have hprev := ih (by omega)
          rw [← Nat.add_assoc]
          simp only [locate, hprev, hr, ↓reduceIte]
      have hIndexGe : ∀ m i, f K + 1 ≤ m → (locate len i).1 = m → K ≤ i := by
        intro m i hm hfi
        exact Classical.byContradiction fun hlt => by
          have hle := hfMap.mono (show i ≤ K by omega)
          show False
          have hEq : f i = m := hfi
          omega
      rcases (hSpec n).2.2 hAccN with hbTrue | hAccNext
      · rcases (chainOf n).acc_wit hbTrue with ⟨r, hr, hAccR⟩
        rcases hWalk n r hr with ⟨i, hi⟩
        have hCur := hNodeAt i n r hr hi
        have hρi : ρ' i = ((chainOf n).nodes[r]'hr).1 := congrArg Prod.fst hCur
        exact ⟨i, hIndexGe n i hn (by rw [hi]), by dsimp only; rw [hρi]; exact hAccR⟩
      · rcases hWalk (n + 1) 0 (hlen (n + 1)) with ⟨i, hi⟩
        have hCur := hNodeAt i (n + 1) 0 (hlen (n + 1)) hi
        rw [getElem_zero_eq_head _ (chainOf (n + 1)).nonempty, (chainOf (n + 1)).head_eq] at hCur
        have hρi : ρ' i = (π (n + 1)).1 := congrArg Prod.fst hCur
        exact ⟨i, hIndexGe (n + 1) i (by omega) (by rw [hi]), by dsimp only; rw [hρi]; exact hAccNext⟩
  · -- Completeness: collapse each stuttering block `[L n, R n]` of `f` into a single `projNba` transition.
    rintro ⟨σ', ⟨f, hf, hEq⟩, χ, ρ, ⟨hInit, hSteps⟩, hInf⟩
    -- `R n` is the last index mapped to `n` (`f (R n) = n ∧ f (R n + 1) = n + 1`).
    let R : Nat → Nat := fun n => Classical.choose (hf.last n)
    have hR : ∀ n, f (R n) = n ∧ f (R n + 1) = n + 1 := fun n => Classical.choose_spec (hf.last n)
    -- `L n` is the first index mapped to `n`: `L 0 = 0`, `L (n + 1) = R n + 1`.
    let L : Nat → Nat
      | 0 => 0
      | n + 1 => R n + 1
    have hLf : ∀ n, f (L n) = n := by
      intro n
      cases n with
      | zero => exact hf.zero
      | succ m => exact (hR m).2
    have hLleR : ∀ n, L n ≤ R n := by
      intro n
      cases n with
      | zero => exact Nat.zero_le _
      | succ m =>
        exact Classical.byContradiction fun hgt => by
          dsimp only [L] at hgt
          have hle := hf.mono (show R (m + 1) ≤ R m by omega)
          rw [(hR (m + 1)).1, (hR m).1] at hle
          omega
    have hBlockConst : ∀ n r, r ≤ R n - L n → σ' (L n + r) = σ n := by
      intro n r hr
      have h1 : n ≤ f (L n + r) := by
        have hm := hf.mono (Nat.le_add_right (L n) r)
        rwa [hLf n] at hm
      have h2 : f (L n + r) ≤ n := by
        have hm := hf.mono (show L n + r ≤ R n by have := hLleR n; omega)
        rwa [(hR n).1] at hm
      rw [hEq (L n + r)]
      congr 1; omega
    let π : Nat → Q × T := fun n => (ρ (L n), χ (L n))
    have hSeg : ∀ n, ∃ b : Bool,
        HiddenReach A (σ n) (π n) (ρ (R n), χ (R n)) b ∧
        (b = true ↔ ∃ r, r ≤ R n - L n ∧ A.acc (ρ (L n + r))) := by
      intro n
      rcases hiddenRun_segment_to_reach hSteps (R n - L n) (L n) (hBlockConst n)
        with ⟨b, hReach, hIff⟩
      have hEnd : L n + (R n - L n) = R n := by have := hLleR n; omega
      rw [hEnd] at hReach
      exact ⟨b, hReach, hIff⟩
    have hCross : ∀ n, A.step (ρ (R n)) (σ n, χ (R n)) (σ (n + 1), (π (n + 1)).2) (π (n + 1)).1 := by
      intro n
      have h0 : σ' (R n) = σ n := by rw [hEq (R n), (hR n).1]
      have h1 : σ' (R n + 1) = σ (n + 1) := by rw [hEq (R n + 1), (hR n).2]
      have hs := hSteps (R n)
      simp only [pairBehavior, h0, h1] at hs
      exact hs
    refine ⟨π, ⟨?_, fun n => ?_⟩, ?_⟩
    · have h0 : σ' 0 = σ 0 := by rw [hEq 0, hf.zero]
      simpa [projNba, π, L, pairBehavior, h0] using hInit
    · rcases hSeg n with ⟨b, hReach, _⟩
      exact ⟨(ρ (R n), χ (R n)), b, hReach, hCross n⟩
    · intro k
      rcases hInf (L k) with ⟨i, hi, hAccI⟩
      let n := f i
      have hnGe : k ≤ n := by
        have := hf.mono hi
        rw [hLf k] at this
        exact this
      have hiGeL : L n ≤ i := by
        cases hn : n with
        | zero => exact Nat.zero_le _
        | succ m =>
          exact Classical.byContradiction fun hlt => by
            dsimp only [L] at hlt
            have hle := hf.mono (show i ≤ R m by omega)
            rw [(hR m).1] at hle
            have : f i = m + 1 := hn
            omega
      have hiLeR : i ≤ R n := by
        exact Classical.byContradiction fun hgt => by
          have hle := hf.mono (show R n + 1 ≤ i by omega)
          rw [(hR n).2] at hle
          omega
      rcases hSeg n with ⟨b, hReach, hIff⟩
      have hbTrue : b = true :=
        hIff.mpr ⟨i - L n, by omega, by simpa [show L n + (i - L n) = i by omega] using hAccI⟩
      exact ⟨n, hnGe, (ρ (R n), χ (R n)), b, hReach, hCross n, Or.inl hbTrue⟩

/-- **Soundness & Completeness of NBA Existential Projection (`projNba_accepts_iff_exists_witness`):**
For any stuttering-invariant step-labeled NBA `A` over `S × T` (with finite hidden domain
`[Fintype T]`), the stuttering-closed projected automaton `projNba A` accepts `σ : Behavior S`
if and only if `existsVar A.Accepts σ` (`\EE x : T . A.Accepts`). -/
theorem projNba_accepts_iff_exists_witness {Q S T : Type} [Fintype T]
    (A : StepNBA Q (S × T)) (hStut : StutterInv A.Accepts) (σ : Behavior S) :
    (projNba A).Accepts σ ↔ existsVar A.Accepts σ := by
  rw [projNba_accepts_iff_stutterRefines_witness]
  constructor
  · rintro ⟨σ', hRef, χ, hAcc⟩
    exact ⟨σ', (stutterRefines_to_equiv hRef).symm, χ, hAcc⟩
  · rintro ⟨σ', hEq, χ, hAcc⟩
    rcases stutterEquiv_common_refinement hEq with ⟨σ'', hRef1, ⟨g, hg, hEq2⟩⟩
    let χ'' : Behavior T := fun i => χ (g i)
    have hPairRef : StutterRefines (pairBehavior σ'' χ'') (pairBehavior σ' χ) :=
      ⟨g, hg, fun i => Prod.ext (hEq2 i) rfl⟩
    have hAcc'' : A.Accepts (pairBehavior σ'' χ'') :=
      (hStut _ _ (stutterRefines_to_equiv hPairRef)).mpr hAcc
    exact ⟨σ'', hRef1, χ'', hAcc''⟩

/-! ## Part 10: Weak Büchi Complementation (Miyano–Hayashi)

Mechanizes `Nba::is_weak` (`automata.rs`) and `MiyanoHayashiSys` (`exists_var.rs`):
for any weak finite-state NBA (every SCC is either all-accepting or all-non-accepting),
the deterministic Miyano–Hayashi subset-pair automaton `(S_set, O_set)` accepting when
`O_set = ∅` infinitely often recognizes the exact complement language `¬ A.Accepts w`.
-/

/-- An NBA `A` is *weak* iff every SCC is either wholly accepting or wholly non-accepting
(matching `Nba::is_weak` in `crates/spock_engine/src/temporal_ext/automata.rs`). -/
def NBA.IsWeak {Q Alph : Type} (A : NBA Q Alph) : Prop :=
  ∀ q₁ q₂, SameScc A.Edge q₁ q₂ → (A.acc q₁ ↔ A.acc q₂)

/-- Deterministic Miyano–Hayashi subset-pair transition `(S, O) ↦ (S', O')` on letter `a`. -/
noncomputable def mhStep {Q Alph : Type} (A : NBA Q Alph) (a : Alph)
    (st : (Q → Prop) × (Q → Prop)) : (Q → Prop) × (Q → Prop) :=
  let S' : Q → Prop := fun q' => ∃ q, st.1 q ∧ A.trans q a q'
  let O' : Q → Prop :=
    if ∃ q, st.2 q then
      fun q' => (∃ q, st.2 q ∧ A.trans q a q') ∧ A.acc q'
    else
      fun q' => S' q' ∧ A.acc q'
  (S', O')

/-- The Miyano–Hayashi complement automaton `(S_set, O_set)` for a weak NBA `A`
(matching `MiyanoHayashiSys` in `crates/spock_engine/src/temporal_ext/exists_var.rs`). -/
noncomputable def miyanoHayashi {Q Alph : Type} (A : NBA Q Alph) :
    NBA ((Q → Prop) × (Q → Prop)) Alph where
  init st := st = (A.init, fun _ => False)
  trans st a st' := st' = mhStep A a st
  acc st := ∀ q, ¬ st.2 q

/-- Unique deterministic Miyano–Hayashi run on `w`. -/
noncomputable def mhRun {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) :
    Nat → (Q → Prop) × (Q → Prop)
  | 0 => (A.init, fun _ => False)
  | n + 1 => mhStep A (w n) (mhRun A w n)

private theorem mhRun_unique {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    {ρ : Nat → (Q → Prop) × (Q → Prop)} (hRun : (miyanoHayashi A).Run w ρ) :
    ∀ n, ρ n = mhRun A w n := by
  intro n
  induction n with
  | zero => exact hRun.1
  | succ k ih => rw [hRun.2 k, ih]; rfl

private theorem mhRun_isRun {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) :
    (miyanoHayashi A).Run w (mhRun A w) :=
  ⟨rfl, fun _ => rfl⟩

private theorem mhRun_fst_eq {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) (n : Nat) :
    (mhRun A w n).1 = prefixSubset A w n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    funext q'
    simp only [mhRun, mhStep, prefixSubset, ih]

private theorem mhRun_snd_sub_fst {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) :
    ∀ n q, (mhRun A w n).2 q → (mhRun A w n).1 q := by
  intro n
  induction n with
  | zero => intro _ h; exact False.elim h
  | succ k ih =>
    intro q' hq'
    simp only [mhRun, mhStep] at hq' ⊢
    by_cases hne : ∃ q, (mhRun A w k).2 q
    · simp only [hne, ↓reduceIte] at hq'
      rcases hq'.1 with ⟨q, hOq, hTr⟩
      exact ⟨q, ih q hOq, hTr⟩
    · simp only [hne, ↓reduceIte] at hq'
      exact hq'.1

private theorem mhRun_snd_acc {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (n : Nat) (q : Q) (h : (mhRun A w (n + 1)).2 q) : A.acc q := by
  simp only [mhRun, mhStep] at h
  by_cases hne : ∃ p, (mhRun A w n).2 p
  · simp only [hne, ↓reduceIte] at h; exact h.2
  · simp only [hne, ↓reduceIte] at h; exact h.2

/-- **Soundness & Completeness of Weak Büchi Complementation (`miyano_hayashi_weak_complement_iff`):**
For any weak finite-state NBA `A` and any infinite word `w : Behavior Alph`,
`miyanoHayashi A` accepts `w` if and only if `A` does NOT accept `w`. -/
theorem miyano_hayashi_weak_complement_iff {Q Alph : Type} [Fintype Q]
    (A : NBA Q Alph) (hWeak : A.IsWeak) (w : Behavior Alph) :
    (miyanoHayashi A).Accepts w ↔ ¬ A.Accepts w := by
  have hAccIff : (miyanoHayashi A).Accepts w ↔ InfOften (fun n => ∀ q, ¬ (mhRun A w n).2 q) := by
    constructor
    · rintro ⟨ρ, hRun, hInf⟩
      intro k
      rcases hInf k with ⟨m, hm, hAccM⟩
      rw [mhRun_unique A w hRun m] at hAccM
      exact ⟨m, hm, hAccM⟩
    · intro hInf
      exact ⟨mhRun A w, mhRun_isRun A w, hInf⟩
  rw [hAccIff]
  constructor
  · -- Soundness: if `O_n = ∅` infinitely often, then `A` has no accepting run on `w`.
    intro hInf ⟨ρ, ⟨hInit, hTrans⟩, hRunInf⟩
    have hInS : ∀ n, (mhRun A w n).1 (ρ n) := by
      intro n
      rw [mhRun_fst_eq, prefixSubset_iff_finiteRun]
      exact ⟨ρ, hInit, fun i _ => hTrans i, rfl⟩
    have hEdge : ∀ i, A.Edge (ρ i) (ρ (i + 1)) := fun i => ⟨w i, hTrans i⟩
    rcases run_eventually_in_scc ρ hEdge with ⟨N, _, hSame⟩
    rcases hRunInf N with ⟨mAcc, hmAcc, hAccM⟩
    have hAlwaysAcc : ∀ i, N ≤ i → A.acc (ρ i) := by
      intro i hi
      exact (hWeak (ρ i) (ρ mAcc) ((hSame i hi).symm.trans (hSame mAcc hmAcc))).mpr hAccM
    rcases hInf N with ⟨n₀, hn₀, hEmpty0⟩
    -- From `n₀ + 1` onward, `ρ` remains trapped inside `O_n`, contradicting `InfOften (O_n = ∅)`.
    have hInO : ∀ k, (mhRun A w (n₀ + 1 + k)).2 (ρ (n₀ + 1 + k)) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero, mhRun, mhStep]
        have hNotEx : ¬ ∃ q, (mhRun A w n₀).2 q := fun ⟨q, hq⟩ => hEmpty0 q hq
        simp only [hNotEx, ↓reduceIte]
        exact ⟨⟨ρ n₀, hInS n₀, hTrans n₀⟩, hAlwaysAcc (n₀ + 1) (by omega)⟩
      | succ d ih =>
        have hEq : n₀ + 1 + (d + 1) = (n₀ + 1 + d) + 1 := by omega
        rw [hEq]
        simp only [mhRun, mhStep]
        have hEx : ∃ q, (mhRun A w (n₀ + 1 + d)).2 q := ⟨ρ (n₀ + 1 + d), ih⟩
        simp only [hEx, ↓reduceIte]
        exact ⟨⟨ρ (n₀ + 1 + d), ih, hTrans (n₀ + 1 + d)⟩, hAlwaysAcc (n₀ + 1 + d + 1) (by omega)⟩
    rcases hInf (n₀ + 1) with ⟨m, hm, hEmptyM⟩
    have hMem := hInO (m - (n₀ + 1))
    have hSub : n₀ + 1 + (m - (n₀ + 1)) = m := by omega
    rw [hSub] at hMem
    exact hEmptyM (ρ m) hMem
  · -- Completeness: if `O_n` is nonempty from some `N` onward, König's Lemma builds an accepting run of `A`.
    intro hNotAcc
    exact Classical.byContradiction fun hNotInf => by
      rcases Classical.not_forall.mp hNotInf with ⟨N, hNoEmpty⟩
      have hNonempty : ∀ k, ∃ q, (mhRun A w (N + k)).2 q := by
        intro k
        exact Classical.byContradiction fun hNone =>
          hNoEmpty ⟨N + k, Nat.le_add_right N k, fun q hq => hNone ⟨q, hq⟩⟩
      have hParent : ∀ k q', (mhRun A w (N + (k + 1))).2 q' →
          ∃ q, (mhRun A w (N + k)).2 q ∧ A.trans q (w (N + k)) q' := by
        intro k q' hq'
        have hEq : N + (k + 1) = (N + k) + 1 := by omega
        rw [hEq] at hq'
        simp only [mhRun, mhStep, hNonempty k, ↓reduceIte] at hq'
        exact hq'.1
      rcases konig_lemma (fun k q => (mhRun A w (N + k)).2 q)
        (fun k q q' => A.trans q (w (N + k)) q') hNonempty hParent with ⟨ρtail, hTailO, hTailStep⟩
      have hStartS : prefixSubset A w N (ρtail 0) := by
        rw [← mhRun_fst_eq]
        exact mhRun_snd_sub_fst A w N (ρtail 0) (by simpa using hTailO 0)
      rcases (prefixSubset_iff_finiteRun A w N (ρtail 0)).mp hStartS with ⟨ρpre, hInit, hPreStep, hPreEnd⟩
      let ρ : Nat → Q := fun i => if i < N then ρpre i else ρtail (i - N)
      apply hNotAcc
      refine ⟨ρ, ⟨?_, ?_⟩, ?_⟩
      · by_cases h0 : 0 < N
        · simp [ρ, h0, hInit]
        · have hN0 : N = 0 := by omega
          subst hN0
          simp [ρ, ← hPreEnd, hInit]
      · intro i
        by_cases hi : i < N
        · by_cases hi1 : i + 1 < N
          · simp only [ρ, hi, hi1, ↓reduceIte]
            exact hPreStep i hi
          · have heq : i + 1 = N := by omega
            simp only [ρ, hi, hi1, ↓reduceIte]
            have hsub : i + 1 - N = 0 := by omega
            rw [hsub, ← hPreEnd, ← heq]
            exact hPreStep i hi
        · have hi1 : ¬ (i + 1 < N) := by omega
          simp only [ρ, hi, hi1, ↓reduceIte]
          have hsub : i + 1 - N = (i - N) + 1 := by omega
          rw [hsub]
          have hst := hTailStep (i - N)
          have hadd : N + (i - N) = i := by omega
          rwa [hadd] at hst
      · intro k
        refine ⟨N + k + 1, by omega, ?_⟩
        have hnot : ¬ (N + k + 1 < N) := by omega
        simp only [ρ, hnot, ↓reduceIte]
        have hsub : N + k + 1 - N = k + 1 := by omega
        rw [hsub]
        have hO := hTailO (k + 1)
        have hadd : N + (k + 1) = (N + k) + 1 := by omega
        rw [hadd] at hO
        exact mhRun_snd_acc A w (N + k) (ρtail (k + 1)) hO

/-! ## Part 11: Rank-Based Büchi Complementation (Kupferman–Vardi), Tight Bound & `all_out_acc`

Mechanizes `RankComplementSys`, `ProjAutomaton::compute_r_max`, and `is_all_out_acc` clamping
in `crates/spock_engine/src/temporal_ext/exists_var.rs`:
- Defines `OddRanking` over the run DAG `prefixSubset A w` and proves soundness
  (`kv_ranking_sound`) and equivalence with the operational breakpoint obligation set `O_set`
  (`kv_ranking_breakpoint_iff`).
- Proves `all_out_acc_even_rank_sound` / `all_out_acc_even_rank_iff`: clamping states whose
  outgoing transitions are all accepting (`AlwaysAccNext`) to even rank is sound and
  preserves completeness without increasing `r_max`.
- Proves Kupferman–Vardi completeness with the tight bound `r_max = 2 * m` where `m` bounds
  active non-`AlwaysAccNext` states in cyclic SCCs of the powerset automaton
  (`kv_ranking_complete_tight`, `kv_ranking_complete_cyclic_scc`, `kv_ranking_complete_nonAcc`,
  and `kv_ranking_complete`).
-/

/-- A valid Kupferman–Vardi odd ranking `rank : Nat → Q → Nat` on the run DAG of `A` on `w`,
bounded by `r_max`. -/
structure OddRanking {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (r_max : Nat) (rank : Nat → Q → Nat) : Prop where
  bounded : ∀ i q, prefixSubset A w i q → rank i q ≤ r_max
  monotone : ∀ i q q', prefixSubset A w i q → A.trans q (w i) q' →
    rank (i + 1) q' ≤ rank i q
  acc_even : ∀ i q, prefixSubset A w i q → A.acc q → rank i q % 2 = 0
  runs_odd : ∀ ρ, A.Run w ρ → ∃ N, ∀ i, N ≤ i → rank i (ρ i) % 2 = 1

/-- States that are either accepting or whose every outgoing transition lands in an accepting
state (state-based counterpart of `is_all_out_acc` in `exists_var.rs`). -/
def AlwaysAccNext {Q Alph : Type} (A : NBA Q Alph) (q : Q) : Prop :=
  A.acc q ∨ ∀ a q', A.trans q a q' → A.acc q'

/-- Clamps `AlwaysAccNext` states down to even rank (`ub` clamped to even in `RankComplementSys`). -/
noncomputable def clampEven {Q Alph : Type} (A : NBA Q Alph) (rank : Nat → Q → Nat)
    (i : Nat) (q : Q) : Nat :=
  if AlwaysAccNext A q ∧ rank i q % 2 = 1 then rank i q - 1 else rank i q

/-- **Soundness of Kupferman–Vardi Odd Ranking (`kv_ranking_sound`):**
If a valid odd ranking exists on the run DAG of `w`, then `w` has NO accepting run in `A`. -/
theorem kv_ranking_sound {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (r_max : Nat) (rank : Nat → Q → Nat) (hRank : OddRanking A w r_max rank) :
    ¬ A.Accepts w := by
  rintro ⟨ρ, hRun, hInf⟩
  rcases hRank.runs_odd ρ hRun with ⟨N, hOdd⟩
  rcases hInf N with ⟨m, hm, hAccM⟩
  have hPref : prefixSubset A w m (ρ m) :=
    (prefixSubset_iff_finiteRun A w m (ρ m)).mpr ⟨ρ, hRun.1, fun i _ => hRun.2 i, rfl⟩
  have hEven := hRank.acc_even m (ρ m) hPref hAccM
  have hOddM := hOdd m hm
  omega

/-- Operational breakpoint obligation set `O_set` along a level ranking `rank`
(matching `o_set` in `RankComplementSys::expand` in `exists_var.rs`). -/
noncomputable def kvObligation {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (rank : Nat → Q → Nat) : Nat → (Q → Prop)
  | 0 => fun _ => False
  | i + 1 =>
      if ∃ q, kvObligation A w rank i q then
        fun q' =>
          (∃ q, kvObligation A w rank i q ∧ A.trans q (w i) q' ∧ rank (i + 1) q' = rank i q) ∧
          rank (i + 1) q' % 2 = 0
      else
        fun q' => prefixSubset A w (i + 1) q' ∧ rank (i + 1) q' % 2 = 0

private theorem kvObligation_sub_prefix {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (rank : Nat → Q → Nat) :
    ∀ i q, kvObligation A w rank i q → prefixSubset A w i q := by
  intro i
  induction i with
  | zero => intro _ h; exact False.elim h
  | succ k ih =>
    intro q' hq'
    simp only [kvObligation] at hq'
    by_cases hne : ∃ q, kvObligation A w rank k q
    · simp only [hne, ↓reduceIte] at hq'
      rcases hq'.1 with ⟨q, hOq, hTr, _⟩
      exact ⟨q, ih q hOq, hTr⟩
    · simp only [hne, ↓reduceIte] at hq'
      exact hq'.1

private theorem kvObligation_even {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (rank : Nat → Q → Nat) (i : Nat) (q : Q) (h : kvObligation A w rank (i + 1) q) :
    rank (i + 1) q % 2 = 0 := by
  simp only [kvObligation] at h
  by_cases hne : ∃ p, kvObligation A w rank i p
  · simp only [hne, ↓reduceIte] at h; exact h.2
  · simp only [hne, ↓reduceIte] at h; exact h.2

/-- **Operational Breakpoint Equivalence (`kv_ranking_breakpoint_iff`):**
For any bounded, monotone, accepting-even level ranking `rank` on a finite-state NBA `A`,
the global odd-ranking condition (`OddRanking`) holds if and only if the operational
breakpoint obligation set `kvObligation` empties infinitely often (`o_set.is_empty()` in
`RankComplementSys`). -/
theorem kv_ranking_breakpoint_iff {Q Alph : Type} [Fintype Q]
    (A : NBA Q Alph) (w : Behavior Alph) (r_max : Nat) (rank : Nat → Q → Nat)
    (hBnd : ∀ i q, prefixSubset A w i q → rank i q ≤ r_max)
    (hMono : ∀ i q q', prefixSubset A w i q → A.trans q (w i) q' → rank (i + 1) q' ≤ rank i q)
    (hAccEven : ∀ i q, prefixSubset A w i q → A.acc q → rank i q % 2 = 0) :
    OddRanking A w r_max rank ↔ InfOften (fun i => ∀ q, ¬ kvObligation A w rank i q) := by
  constructor
  · intro hRank
    exact Classical.byContradiction fun hNotInf => by
      rcases Classical.not_forall.mp hNotInf with ⟨N, hNoEmpty⟩
      have hNonempty : ∀ k, ∃ q, kvObligation A w rank (N + k) q := fun k =>
        Classical.byContradiction fun hNone =>
          hNoEmpty ⟨N + k, Nat.le_add_right N k, fun q hq => hNone ⟨q, hq⟩⟩
      have hParent : ∀ k q', kvObligation A w rank (N + (k + 1)) q' →
          ∃ q, kvObligation A w rank (N + k) q ∧
            (A.trans q (w (N + k)) q' ∧ rank (N + (k + 1)) q' = rank (N + k) q) := by
        intro k q' hq'
        have hEq : N + (k + 1) = (N + k) + 1 := by omega
        rw [hEq] at hq' ⊢
        simp only [kvObligation, hNonempty k, ↓reduceIte] at hq'
        rcases hq'.1 with ⟨q, hOq, hTr, hEqR⟩
        exact ⟨q, hOq, hTr, hEqR⟩
      rcases konig_lemma (fun k q => kvObligation A w rank (N + k) q)
        (fun k q q' => A.trans q (w (N + k)) q' ∧ rank (N + (k + 1)) q' = rank (N + k) q)
        hNonempty hParent with ⟨ρtail, hTailO, hTailStep⟩
      have hStart : prefixSubset A w N (ρtail 0) :=
        kvObligation_sub_prefix A w rank N (ρtail 0) (by simpa using hTailO 0)
      rcases (prefixSubset_iff_finiteRun A w N (ρtail 0)).mp hStart with ⟨ρpre, hInit, hPreStep, hPreEnd⟩
      let ρ : Nat → Q := fun i => if i < N then ρpre i else ρtail (i - N)
      have hRun : A.Run w ρ := by
        refine ⟨?_, ?_⟩
        · by_cases h0 : 0 < N
          · simp [ρ, h0, hInit]
          · have hN0 : N = 0 := by omega
            subst hN0; simp [ρ, ← hPreEnd, hInit]
        · intro i
          by_cases hi : i < N
          · by_cases hi1 : i + 1 < N
            · simp only [ρ, hi, hi1, ↓reduceIte]; exact hPreStep i hi
            · have heq : i + 1 = N := by omega
              simp only [ρ, hi, hi1, ↓reduceIte]
              have hsub : i + 1 - N = 0 := by omega
              rw [hsub, ← hPreEnd, ← heq]; exact hPreStep i hi
          · have hi1 : ¬ (i + 1 < N) := by omega
            simp only [ρ, hi, hi1, ↓reduceIte]
            have hsub : i + 1 - N = (i - N) + 1 := by omega
            rw [hsub]
            have hst := (hTailStep (i - N)).1
            have hadd : N + (i - N) = i := by omega
            rwa [hadd] at hst
      rcases hRank.runs_odd ρ hRun with ⟨M, hOdd⟩
      let i := max M (N + 1)
      have hOddI := hOdd i (Nat.le_max_left M (N + 1))
      have hNotLt : ¬ (i < N) := by omega
      have hρi : ρ i = ρtail (i - N) := by simp [ρ, hNotLt]
      have hO := hTailO (i - N)
      have hAdd : N + (i - N) = (i - 1) + 1 := by omega
      have hSub1 : (i - 1) + 1 = i := by omega
      rw [hAdd] at hO
      have hEvenI := kvObligation_even A w rank (i - 1) (ρtail (i - N)) hO
      rw [hSub1, ← hρi] at hEvenI
      omega
  · intro hInf
    refine ⟨hBnd, hMono, hAccEven, fun ρ hRun => ?_⟩
    have hPref : ∀ i, prefixSubset A w i (ρ i) := fun i =>
      (prefixSubset_iff_finiteRun A w i (ρ i)).mpr ⟨ρ, hRun.1, fun j _ => hRun.2 j, rfl⟩
    have hDec : ∀ i, rank (i + 1) (ρ (i + 1)) ≤ rank i (ρ i) := fun i =>
      hMono i (ρ i) (ρ (i + 1)) (hPref i) (hRun.2 i)
    rcases nat_antitone_stabilizes (fun i => rank i (ρ i)) hDec with ⟨N, hStab⟩
    have hOddN : rank N (ρ N) % 2 = 1 := Classical.byContradiction fun hNotOdd => by
      have hEvenN : rank N (ρ N) % 2 = 0 := by omega
      rcases hInf N with ⟨n₀, hn₀, hEmpty0⟩
      have hInO : ∀ k, kvObligation A w rank (n₀ + 1 + k) (ρ (n₀ + 1 + k)) := by
        intro k
        induction k with
        | zero =>
          simp only [Nat.add_zero, kvObligation]
          have hNotEx : ¬ ∃ q, kvObligation A w rank n₀ q := fun ⟨q, hq⟩ => hEmpty0 q hq
          simp only [hNotEx, ↓reduceIte]
          exact ⟨hPref (n₀ + 1), by rw [hStab (n₀ + 1) (by omega)]; exact hEvenN⟩
        | succ d ih =>
          have hEq : n₀ + 1 + (d + 1) = (n₀ + 1 + d) + 1 := by omega
          rw [hEq]
          simp only [kvObligation]
          have hEx : ∃ q, kvObligation A w rank (n₀ + 1 + d) q := ⟨ρ (n₀ + 1 + d), ih⟩
          simp only [hEx, ↓reduceIte]
          have hEqR : rank (n₀ + 1 + d + 1) (ρ (n₀ + 1 + d + 1)) =
              rank (n₀ + 1 + d) (ρ (n₀ + 1 + d)) := by
            rw [hStab (n₀ + 1 + d + 1) (by omega), hStab (n₀ + 1 + d) (by omega)]
          exact ⟨⟨ρ (n₀ + 1 + d), ih, hRun.2 (n₀ + 1 + d), hEqR⟩,
                 by rw [hStab (n₀ + 1 + d + 1) (by omega)]; exact hEvenN⟩
      rcases hInf (n₀ + 1) with ⟨m, hm, hEmptyM⟩
      have hMem := hInO (m - (n₀ + 1))
      have hSub : n₀ + 1 + (m - (n₀ + 1)) = m := by omega
      rw [hSub] at hMem
      exact hEmptyM (ρ m) hMem
    exact ⟨N, fun i hi => by rw [hStab i hi]; exact hOddN⟩

/-- **Soundness & Completeness Preservation of `all_out_acc` Even-Rank Clamping
(`all_out_acc_even_rank_sound`):**
Clamping `AlwaysAccNext` states (`all_out_acc` in `RankComplementSys`) to even rank
transforms any valid odd ranking into a valid odd ranking of the same bound `r_max`
in which `AlwaysAccNext` states never receive an odd rank. -/
theorem all_out_acc_even_rank_sound {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (r_max : Nat) (rank : Nat → Q → Nat) (hRank : OddRanking A w r_max rank) :
    OddRanking A w r_max (clampEven A rank) ∧
      (∀ i q, prefixSubset A w i q → AlwaysAccNext A q → clampEven A rank i q % 2 = 0) := by
  have hClampLe : ∀ i q, clampEven A rank i q ≤ rank i q := by
    intro i q; simp only [clampEven]; split <;> omega
  have hClampEven : ∀ i q, AlwaysAccNext A q → clampEven A rank i q % 2 = 0 := by
    intro i q hAll
    simp only [clampEven]
    by_cases hOdd : rank i q % 2 = 1
    · simp [hAll, hOdd]; omega
    · simp [hOdd]; omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i q _ hAll => hClampEven i q hAll⟩
  · -- Bounded
    intro i q hPref
    exact Nat.le_trans (hClampLe i q) (hRank.bounded i q hPref)
  · -- Monotone
    intro i q q' hPref hTrans
    have hPref' : prefixSubset A w (i + 1) q' := ⟨q, hPref, hTrans⟩
    have hLe := hRank.monotone i q q' hPref hTrans
    by_cases hDec : AlwaysAccNext A q ∧ rank i q % 2 = 1
    · rcases hDec.1 with hAccQ | hAllNext
      · have hEvenQ := hRank.acc_even i q hPref hAccQ
        omega
      · have hAccQ' : A.acc q' := hAllNext (w i) q' hTrans
        have hEvenQ' := hRank.acc_even (i + 1) q' hPref' hAccQ'
        have hStepLe : rank (i + 1) q' ≤ rank i q - 1 := by omega
        have hClampQ : clampEven A rank i q = rank i q - 1 := by simp [clampEven, hDec]
        rw [hClampQ]
        exact Nat.le_trans (hClampLe (i + 1) q') hStepLe
    · have hClampQ : clampEven A rank i q = rank i q := by simp [clampEven, hDec]
      rw [hClampQ]
      exact Nat.le_trans (hClampLe (i + 1) q') hLe
  · -- Accepting states stay even
    intro i q hPref hAcc
    exact hClampEven i q (Or.inl hAcc)
  · -- Every infinite run still stabilizes at an odd rank
    intro ρ hRun
    rcases hRank.runs_odd ρ hRun with ⟨N, hOdd⟩
    have hPref : ∀ i, prefixSubset A w i (ρ i) := fun i =>
      (prefixSubset_iff_finiteRun A w i (ρ i)).mpr ⟨ρ, hRun.1, fun j _ => hRun.2 j, rfl⟩
    refine ⟨N, fun i hi => ?_⟩
    have hNotAll : ¬ AlwaysAccNext A (ρ i) := by
      rintro (hAcc | hAllNext)
      · have := hRank.acc_even i (ρ i) (hPref i) hAcc
        have := hOdd i hi
        omega
      · have hAcc1 : A.acc (ρ (i + 1)) := hAllNext (w i) (ρ (i + 1)) (hRun.2 i)
        have := hRank.acc_even (i + 1) (ρ (i + 1)) (hPref (i + 1)) hAcc1
        have := hOdd (i + 1) (by omega)
        omega
    have hNot : ¬ (AlwaysAccNext A (ρ i) ∧ rank i (ρ i) % 2 = 1) := fun h => hNotAll h.1
    simp only [clampEven, hNot, ↓reduceIte]
    exact hOdd i hi

/-- Equivalence form of `all_out_acc` clamping: restricting `AlwaysAccNext` states to even
ranks is both sound and complete for any rank bound `r_max`. -/
theorem all_out_acc_even_rank_iff {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (r_max : Nat) :
    (∃ rank, OddRanking A w r_max rank ∧
      ∀ i q, prefixSubset A w i q → AlwaysAccNext A q → rank i q % 2 = 0) ↔
    (∃ rank, OddRanking A w r_max rank) := by
  constructor
  · rintro ⟨rank, hRank, _⟩; exact ⟨rank, hRank⟩
  · rintro ⟨rank, hRank⟩
    exact ⟨clampEven A rank, all_out_acc_even_rank_sound A w r_max rank hRank⟩

/-! ### Kupferman–Vardi Iterative DAG Pruning & Tight `2 * m` Completeness -/

/-- An infinite path in subgraph `G` of the run DAG of `A` on `w` starting at `(i, q)`. -/
private def DagPath {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (G : Nat → Q → Prop) (i : Nat) (q : Q) (π : Nat → Q) : Prop :=
  π 0 = q ∧ ∀ t, G (i + t) (π t) ∧ A.trans (π t) (w (i + t)) (π (t + 1))

/-- A vertex `(i, q)` is endangered in `G` iff no infinite path in `G` starts at `(i, q)`. -/
private def DagEndangered {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (G : Nat → Q → Prop) (i : Nat) (q : Q) : Prop :=
  ¬ ∃ π, DagPath A w G i q π

/-- Finite reachability inside subgraph `G` of the run DAG. -/
private inductive DagReach {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (G : Nat → Q → Prop) : Nat → Q → Nat → Q → Prop where
  | refl {i : Nat} {q : Q} : G i q → DagReach A w G i q i q
  | step {i j : Nat} {q q' q'' : Q} :
      G i q → A.trans q (w i) q' → DagReach A w G (i + 1) q' j q'' →
      DagReach A w G i q j q''

private theorem dagReach_dst {Q Alph : Type} {A : NBA Q Alph} {w : Behavior Alph}
    {G : Nat → Q → Prop} {i j : Nat} {q q' : Q}
    (h : DagReach A w G i q j q') : G j q' := by
  induction h with
  | refl hG => exact hG
  | step _ _ _ ih => exact ih

private theorem dagReach_le {Q Alph : Type} {A : NBA Q Alph} {w : Behavior Alph}
    {G : Nat → Q → Prop} {i j : Nat} {q q' : Q}
    (h : DagReach A w G i q j q') : i ≤ j := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step _ _ _ ih => omega

private theorem dagReach_trans {Q Alph : Type} {A : NBA Q Alph} {w : Behavior Alph}
    {G : Nat → Q → Prop} {i j k : Nat} {q₁ q₂ q₃ : Q}
    (h1 : DagReach A w G i q₁ j q₂) (h2 : DagReach A w G j q₂ k q₃) :
    DagReach A w G i q₁ k q₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hG hTr _ ih => exact .step hG hTr (ih h2)

/-- A vertex `(i, q)` is *accepting-free (safe)* in `G` iff no vertex reachable from `(i, q)`
in `G` is accepting. -/
private def DagSafe {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (G : Nat → Q → Prop) (i : Nat) (q : Q) : Prop :=
  ∀ j q', DagReach A w G i q j q' → ¬ A.acc q'

/-- The KV iterative DAG pruning hierarchy `G_0 ⊇ G_1 ⊇ G_2 ⊇ ...`:
- Even stages `2k → 2k + 1` remove endangered (finite-subtree) vertices (assigned rank `2k`).
- Odd stages `2k + 1 → 2k + 2` remove accepting-free (safe) vertices (assigned rank `2k + 1`). -/
private def kvSubgraph {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) :
    Nat → (Nat → Q → Prop)
  | 0 => prefixSubset A w
  | r + 1 =>
      if r % 2 = 0 then
        fun i q => kvSubgraph A w r i q ∧ ¬ DagEndangered A w (kvSubgraph A w r) i q
      else
        fun i q => kvSubgraph A w r i q ∧ ¬ DagSafe A w (kvSubgraph A w r) i q

private theorem kvSubgraph_step_sub {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (r i : Nat) (q : Q) (h : kvSubgraph A w (r + 1) i q) : kvSubgraph A w r i q := by
  simp only [kvSubgraph] at h
  split at h <;> exact h.1

private theorem kvSubgraph_anti {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) {i : Nat} {q : Q}
    (h : kvSubgraph A w r₂ i q) : kvSubgraph A w r₁ i q := by
  induction hle with
  | refl => exact h
  | @step m _ ih => exact ih (kvSubgraph_step_sub A w m i q h)

private theorem kvSubgraph_even_step {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (k i : Nat) (q : Q) :
    kvSubgraph A w (2 * k + 1) i q ↔
      kvSubgraph A w (2 * k) i q ∧ ¬ DagEndangered A w (kvSubgraph A w (2 * k)) i q := by
  simp [kvSubgraph]

private theorem kvSubgraph_odd_step {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (k i : Nat) (q : Q) :
    kvSubgraph A w (2 * k + 2) i q ↔
      kvSubgraph A w (2 * k + 1) i q ∧ ¬ DagSafe A w (kvSubgraph A w (2 * k + 1)) i q := by
  simp [kvSubgraph]

private theorem kvSubgraph_backward {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph) :
    ∀ r i q q', prefixSubset A w i q → A.trans q (w i) q' →
      kvSubgraph A w r (i + 1) q' → kvSubgraph A w r i q := by
  intro r
  induction r with
  | zero => intro i q _ hPref _ _; exact hPref
  | succ m ih =>
    intro i q q' hPref hTr hNext
    simp only [kvSubgraph] at hNext ⊢
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte] at hNext ⊢
      refine ⟨ih i q q' hPref hTr hNext.1, ?_⟩
      intro hEnd
      apply hNext.2
      intro ⟨π, hπ0, hπStep⟩
      apply hEnd
      let π' : Nat → Q := fun t => match t with | 0 => q | d + 1 => π d
      refine ⟨π', rfl, fun t => ?_⟩
      cases t with
      | zero =>
        refine ⟨ih i q q' hPref hTr hNext.1, ?_⟩
        simpa [π', hπ0] using hTr
      | succ d =>
        have hs := hπStep d
        simpa [π', show i + (d + 1) = i + 1 + d by omega] using hs
    · simp only [hm, ↓reduceIte] at hNext ⊢
      have hInM : kvSubgraph A w m i q := ih i q q' hPref hTr hNext.1
      refine ⟨hInM, ?_⟩
      intro hSafe
      apply hNext.2
      intro j q'' hReach
      exact hSafe j q'' (.step hInM hTr hReach)

/-- Every vertex in an odd-indexed KV subgraph `G (2k + 1)` starts an infinite path
staying wholly inside `G (2k + 1)`. -/
private theorem kvSubgraph_odd_has_path {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (k i : Nat) (q : Q) (h : kvSubgraph A w (2 * k + 1) i q) :
    ∃ π, DagPath A w (kvSubgraph A w (2 * k + 1)) i q π := by
  rw [kvSubgraph_even_step] at h
  have hEx : ∃ π, DagPath A w (kvSubgraph A w (2 * k)) i q π :=
    Classical.byContradiction h.2
  rcases hEx with ⟨π, hπ0, hπStep⟩
  refine ⟨π, hπ0, fun t => ⟨?_, (hπStep t).2⟩⟩
  rw [kvSubgraph_even_step]
  refine ⟨(hπStep t).1, fun hEnd => hEnd ⟨fun d => π (t + d), rfl, fun d => ?_⟩⟩
  have hs := hπStep (t + d)
  simpa [Nat.add_assoc] using hs

/-- Finite path segment extracted from `DagReach A w G i q j q'`. -/
private structure DagSeg {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (G : Nat → Q → Prop) (i j : Nat) (q q' : Q) where
  nodes : Nat → Q
  start_eq : nodes 0 = q
  end_eq : nodes (j - i) = q'
  steps : ∀ r, r < j - i → A.trans (nodes r) (w (i + r)) (nodes (r + 1))

private theorem dagReach_to_seg {Q Alph : Type} {A : NBA Q Alph} {w : Behavior Alph}
    {G : Nat → Q → Prop} {i j : Nat} {q q' : Q}
    (h : DagReach A w G i q j q') : Nonempty (DagSeg A w G i j q q') := by
  induction h with
  | @refl i q _ =>
    exact ⟨⟨fun _ => q, rfl, rfl, fun _ hr => by omega⟩⟩
  | @step i j q q₁ q₂ _ hTr hRest ih =>
    rcases ih with ⟨s⟩
    have hle : i + 1 ≤ j := dagReach_le hRest
    refine ⟨⟨fun r => match r with | 0 => q | d + 1 => s.nodes d, rfl, ?_, ?_⟩⟩
    · have hsub : j - i = (j - (i + 1)) + 1 := by omega
      rw [hsub]; exact s.end_eq
    · intro r hr
      cases r with
      | zero => simpa [s.start_eq] using hTr
      | succ d =>
        have hd : d < j - (i + 1) := by omega
        have hs := s.steps d hd
        simpa [show i + (d + 1) = i + 1 + d by omega] using hs

/-- Helper: prepend a prefix from `0` to `i₀` onto an infinite path starting at `(i₀, q₀)`
in `prefixSubset A w` to obtain a full run of `A` on `w`. -/
private theorem dagPath_extend_to_run {Q Alph : Type} {A : NBA Q Alph} {w : Behavior Alph}
    {i₀ : Nat} {q₀ : Q} {π : Nat → Q}
    (hPref : prefixSubset A w i₀ q₀)
    (hπ0 : π 0 = q₀) (hπSteps : ∀ t, A.trans (π t) (w (i₀ + t)) (π (t + 1))) :
    ∃ ρ : Nat → Q, A.Run w ρ ∧ ∀ t, ρ (i₀ + t) = π t := by
  rcases (prefixSubset_iff_finiteRun A w i₀ q₀).mp hPref with ⟨ρpre, hInit, hPreSteps, hPreEnd⟩
  let ρ : Nat → Q := fun i => if i < i₀ then ρpre i else π (i - i₀)
  refine ⟨ρ, ⟨?_, ?_⟩, fun t => ?_⟩
  · by_cases h0 : 0 < i₀
    · simp [ρ, h0, hInit]
    · have hi0 : i₀ = 0 := by omega
      subst hi0; simp [ρ, hπ0, ← hPreEnd, hInit]
  · intro i
    by_cases hi : i < i₀
    · by_cases hi1 : i + 1 < i₀
      · simp only [ρ, hi, hi1, ↓reduceIte]; exact hPreSteps i hi
      · have heq : i + 1 = i₀ := by omega
        simp only [ρ, hi, hi1, ↓reduceIte]
        have hsub : i + 1 - i₀ = 0 := by omega
        rw [hsub, hπ0, ← hPreEnd, ← heq]; exact hPreSteps i hi
    · have hi1 : ¬ (i + 1 < i₀) := by omega
      simp only [ρ, hi, hi1, ↓reduceIte]
      have hsub : i + 1 - i₀ = (i - i₀) + 1 := by omega
      rw [hsub]
      have hs := hπSteps (i - i₀)
      have hadd : i₀ + (i - i₀) = i := by omega
      rwa [hadd] at hs
  · have hnot : ¬ (i₀ + t < i₀) := by omega
    simp [ρ, hnot]

/-- **KV Safe-Vertex Existence Lemma (`kvSubgraph_odd_exists_safe`):**
When `¬ A.Accepts w`, any nonempty odd-indexed KV subgraph `G (2k + 1)` contains at least
one accepting-free (`DagSafe`) vertex. -/
private theorem kvSubgraph_odd_exists_safe {Q Alph : Type} (A : NBA Q Alph) (w : Behavior Alph)
    (hNotAcc : ¬ A.Accepts w) (k : Nat)
    (hNe : ∃ i₀ q₀, kvSubgraph A w (2 * k + 1) i₀ q₀) :
    ∃ i q, kvSubgraph A w (2 * k + 1) i q ∧ DagSafe A w (kvSubgraph A w (2 * k + 1)) i q := by
  exact Classical.byContradiction fun hNoSafe => by
    let G := kvSubgraph A w (2 * k + 1)
    -- Every vertex in `G` can reach some accepting vertex in `G` in `≥ 1` step!
    have hNextAcc : ∀ i q, G i q →
        ∃ j q', i < j ∧ G j q' ∧ A.acc q' ∧ Nonempty (DagSeg A w G i j q q') := by
      intro i q hGq
      rcases kvSubgraph_odd_has_path A w k i q hGq with ⟨π, hπ0, hπStep⟩
      have hGq1 : G (i + 1) (π 1) := (hπStep 1).1
      have hTr0 : A.trans q (w i) (π 1) := by simpa [hπ0] using (hπStep 0).2
      have hNotSafe1 : ¬ DagSafe A w G (i + 1) (π 1) := fun hs => hNoSafe ⟨i + 1, π 1, hGq1, hs⟩
      have hExAcc : ∃ j q', DagReach A w G (i + 1) (π 1) j q' ∧ A.acc q' := by
        rcases Classical.not_forall.mp hNotSafe1 with ⟨j, hj⟩
        rcases Classical.not_forall.mp hj with ⟨q', hq'⟩
        rcases Classical.not_imp.mp hq' with ⟨hR, hnA⟩
        exact ⟨j, q', hR, Classical.byContradiction hnA⟩
      rcases hExAcc with ⟨j, q', hR, hAcc'⟩
      have hFullR : DagReach A w G i q j q' := .step hGq hTr0 hR
      have hij : i < j := by have := dagReach_le hR; omega
      exact ⟨j, q', hij, dagReach_dst hR, hAcc', dagReach_to_seg hFullR⟩
    rcases hNe with ⟨i₀, q₀, hGq0⟩
    -- Build an infinite chain of accepting checkpoints `(pos n, st n)` with strictly increasing `pos n`.
    let ckpt : Nat → { p : Nat × Q // G p.1 p.2 } :=
      Nat.rec ⟨(i₀, q₀), hGq0⟩ (fun _ prev =>
        let h := hNextAcc prev.1.1 prev.1.2 prev.2
        let j := Classical.choose h
        let q' := Classical.choose (Classical.choose_spec h)
        ⟨(j, q'), (Classical.choose_spec (Classical.choose_spec h)).2.1⟩)
    let pos : Nat → Nat := fun n => (ckpt n).1.1
    let st : Nat → Q := fun n => (ckpt n).1.2
    have hCkptStep : ∀ n,
        pos n < pos (n + 1) ∧ A.acc (st (n + 1)) ∧
        Nonempty (DagSeg A w G (pos n) (pos (n + 1)) (st n) (st (n + 1))) := by
      intro n
      have hspec := Classical.choose_spec (Classical.choose_spec
        (hNextAcc (ckpt n).1.1 (ckpt n).1.2 (ckpt n).2))
      exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2⟩
    let seg : (n : Nat) → DagSeg A w G (pos n) (pos (n + 1)) (st n) (st (n + 1)) :=
      fun n => Classical.choice (hCkptStep n).2.2
    let len : Nat → Nat := fun n => pos (n + 1) - pos n
    have hlen : ∀ n, 0 < len n := fun n => by dsimp only [len]; have := (hCkptStep n).1; omega
    have hLocTime : ∀ t, pos (locate len t).1 + (locate len t).2 = i₀ + t := by
      intro t
      induction t with
      | zero => rfl
      | succ u ih =>
        have hlt := locate_snd_lt len hlen u
        rcases hloc : locate len u with ⟨n, r⟩
        rw [hloc] at ih hlt
        dsimp only at ih hlt
        simp only [locate, hloc]
        by_cases hIn : r + 1 < len n
        · simp only [hIn, ↓reduceIte]; omega
        · simp only [hIn, ↓reduceIte]
          have hStep := (hCkptStep n).1
          dsimp only [len] at hlt hIn
          omega
    let π : Nat → Q := fun t => (seg (locate len t).1).nodes (locate len t).2
    have hπAt : ∀ t n r, locate len t = (n, r) → π t = (seg n).nodes r := by
      intro t n r h
      show (seg (locate len t).1).nodes (locate len t).2 = _
      rw [h]
    have hπ0 : π 0 = q₀ := (seg 0).start_eq
    have hπSteps : ∀ t, A.trans (π t) (w (i₀ + t)) (π (t + 1)) := by
      intro t
      have hlt0 := locate_snd_lt len hlen t
      have hTime := hLocTime t
      rcases hloc : locate len t with ⟨n, r⟩
      rw [hloc] at hlt0 hTime
      dsimp only at hlt0 hTime
      have hStepSeg := (seg n).steps r hlt0
      rw [hTime] at hStepSeg
      rw [hπAt t n r hloc]
      by_cases hIn : r + 1 < len n
      · have hloc1 : locate len (t + 1) = (n, r + 1) := by
          simp only [locate, hloc, hIn, ↓reduceIte]
        rw [hπAt (t + 1) n (r + 1) hloc1]
        exact hStepSeg
      · have hreq : r + 1 = pos (n + 1) - pos n := by dsimp only [len] at hlt0 hIn; omega
        have hloc1 : locate len (t + 1) = (n + 1, 0) := by
          simp only [locate, hloc, hIn, ↓reduceIte]
        rw [hπAt (t + 1) (n + 1) 0 hloc1, (seg (n + 1)).start_eq]
        rw [hreq, (seg n).end_eq] at hStepSeg
        exact hStepSeg
    have hPref0 : prefixSubset A w i₀ q₀ := kvSubgraph_anti A w (Nat.zero_le _) hGq0
    rcases dagPath_extend_to_run hPref0 hπ0 hπSteps with ⟨ρ, hRun, hTailEq⟩
    apply hNotAcc
    refine ⟨ρ, hRun, fun K => ?_⟩
    rcases locate_reaches_all len hlen (K + 1) with ⟨t, ht⟩
    have hTime := hLocTime t
    rw [ht] at hTime
    dsimp only at hTime
    have hPosGe : ∀ n, i₀ + n ≤ pos n := by
      intro n
      induction n with
      | zero => exact Nat.le_refl _
      | succ m ih => have := (hCkptStep m).1; omega
    have hPosK : K ≤ i₀ + t := by have := hPosGe (K + 1); omega
    refine ⟨i₀ + t, hPosK, ?_⟩
    dsimp only
    rw [hTailEq t, hπAt t (K + 1) 0 ht, (seg (K + 1)).start_eq]
    exact (hCkptStep K).2.1

/-- **KV Width-Shrink Lemma (`kvSubgraph_empty_at_bound`):**
If `¬ A.Accepts w` and after some threshold `L₀` every level of the run DAG has at most `m`
active states that are NOT `AlwaysAccNext`, then `kvSubgraph A w (2 * m + 1)` is completely
empty at EVERY level `i : Nat`. -/
private theorem kvSubgraph_empty_at_bound {Q Alph : Type} [Fintype Q]
    (A : NBA Q Alph) (w : Behavior Alph) (hNotAcc : ¬ A.Accepts w) (m : Nat)
    (hBound : ∃ L₀, ∀ j, L₀ ≤ j →
      predCard (fun q => prefixSubset A w j q ∧ ¬ AlwaysAccNext A q) ≤ m) :
    ∀ i q, ¬ kvSubgraph A w (2 * m + 1) i q := by
  -- Induction on `k ≤ m`: either `G (2k + 1)` is empty or the eventual non-`AlwaysAccNext` width is `≤ m - k`.
  have hWidth : ∀ k, k ≤ m →
      (∀ i q, ¬ kvSubgraph A w (2 * k + 1) i q) ∨
      ∃ L, ∀ j, L ≤ j →
        predCard (fun q => kvSubgraph A w (2 * k) j q ∧ ¬ AlwaysAccNext A q) ≤ m - k := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      simpa [kvSubgraph] using hBound
    | succ d ih =>
      intro hle
      rcases ih (by omega) with hEmpty | ⟨L, hL⟩
      · left
        intro i q hIn
        exact hEmpty i q (kvSubgraph_anti A w (by omega) hIn)
      · by_cases hNe : ∃ i₀ q₀, kvSubgraph A w (2 * d + 1) i₀ q₀
        · rcases kvSubgraph_odd_exists_safe A w hNotAcc d hNe with ⟨iStar, qStar, hInStar, hSafeStar⟩
          rcases kvSubgraph_odd_has_path A w d iStar qStar hInStar with ⟨π, hπ0, hπStep⟩
          right
          refine ⟨max L iStar, fun j hj => ?_⟩
          let t := j - iStar
          have htEq : iStar + t = j := by omega
          have hReachPath : ∀ u, DagReach A w (kvSubgraph A w (2 * d + 1)) iStar qStar (iStar + u) (π u) := by
            intro u
            induction u with
            | zero => simpa [hπ0] using DagReach.refl hInStar
            | succ v ihv =>
              have hStepV : DagReach A w (kvSubgraph A w (2 * d + 1)) (iStar + v) (π v)
                  (iStar + (v + 1)) (π (v + 1)) := by
                have hAdd : iStar + (v + 1) = (iStar + v) + 1 := by omega
                rw [hAdd]
                exact .step (hπStep v).1 (hπStep v).2 (.refl (by simpa [hAdd] using (hπStep (v + 1)).1))
              exact dagReach_trans ihv hStepV
          -- Every vertex `(iStar + t, π t)` on the safe path is safe, non-`AlwaysAccNext`, and removed in `G (2d + 2)`.
          have hSafeT : DagSafe A w (kvSubgraph A w (2 * d + 1)) j (π t) := by
            intro j' q' hR
            have hR' : DagReach A w (kvSubgraph A w (2 * d + 1)) (iStar + t) (π t) j' q' := by
              rwa [htEq]
            exact hSafeStar j' q' (dagReach_trans (hReachPath t) hR')
          have hInOddJ : kvSubgraph A w (2 * d + 1) j (π t) := by
            simpa [htEq] using (hπStep t).1
          have hInEvenJ : kvSubgraph A w (2 * d) j (π t) :=
            kvSubgraph_step_sub A w (2 * d) j (π t) hInOddJ
          have hNotNextJ : ¬ kvSubgraph A w (2 * (d + 1)) j (π t) := by
            have hEq2 : 2 * (d + 1) = 2 * d + 2 := by omega
            rw [hEq2, kvSubgraph_odd_step]
            intro h; exact h.2 hSafeT
          have hNotAllAcc : ¬ AlwaysAccNext A (π t) := by
            rintro (hAccT | hAllOut)
            · exact hSafeT j (π t) (.refl hInOddJ) hAccT
            · have hTrT : A.trans (π t) (w j) (π (t + 1)) := by
                simpa [htEq] using (hπStep t).2
              have hIn1 : kvSubgraph A w (2 * d + 1) (j + 1) (π (t + 1)) := by
                simpa [show iStar + (t + 1) = j + 1 by omega] using (hπStep (t + 1)).1
              exact hSafeT (j + 1) (π (t + 1)) (.step hInOddJ hTrT (.refl hIn1))
                (hAllOut (w j) (π (t + 1)) hTrT)
          have hSub : ∀ q, (kvSubgraph A w (2 * (d + 1)) j q ∧ ¬ AlwaysAccNext A q) →
                           (kvSubgraph A w (2 * d) j q ∧ ¬ AlwaysAccNext A q) :=
            fun q ⟨hIn, hN⟩ => ⟨kvSubgraph_anti A w (by omega) hIn, hN⟩
          have hLt := predCard_strict_lt hSub
            ⟨π t, ⟨hInEvenJ, hNotAllAcc⟩, fun h => hNotNextJ h.1⟩
          have hLeJ := hL j (Nat.le_trans (Nat.le_max_left L iStar) hj)
          omega
        · left
          intro i q hIn
          exact hNe ⟨i, q, kvSubgraph_anti A w (by omega) hIn⟩
  rcases hWidth m (Nat.le_refl m) with hEmpty | ⟨L, hL⟩
  · exact hEmpty
  · intro i₀ q₀ hIn0
    -- If `G (2m + 1)` were nonempty, its infinite path crosses `L`, after which every state is `AlwaysAccNext`,
    -- yielding an accepting run of `A` on `w`!
    rcases kvSubgraph_odd_has_path A w m i₀ q₀ hIn0 with ⟨π, hπ0, hπStep⟩
    have hPref0 : prefixSubset A w i₀ q₀ := kvSubgraph_anti A w (Nat.zero_le _) hIn0
    rcases dagPath_extend_to_run hPref0 hπ0 (fun t => (hπStep t).2) with ⟨ρ, hRun, hTailEq⟩
    apply hNotAcc
    refine ⟨ρ, hRun, fun K => ?_⟩
    let t := max K L
    have hjGe : L ≤ i₀ + t := by omega
    have hCard0 : predCard (fun q => kvSubgraph A w (2 * m) (i₀ + t) q ∧ ¬ AlwaysAccNext A q) = 0 := by
      have := hL (i₀ + t) hjGe; omega
    have hNone := (predCard_eq_zero_iff _).mp hCard0 (π t)
    have hIn2m : kvSubgraph A w (2 * m) (i₀ + t) (π t) :=
      kvSubgraph_step_sub A w (2 * m) (i₀ + t) (π t) (hπStep t).1
    have hAllAcc : AlwaysAccNext A (π t) :=
      Classical.byContradiction fun hNot => hNone ⟨hIn2m, hNot⟩
    rcases hAllAcc with hAccT | hAllOut
    · exact ⟨i₀ + t, by omega, by dsimp only; rw [hTailEq t]; exact hAccT⟩
    · refine ⟨i₀ + (t + 1), by omega, ?_⟩
      dsimp only
      rw [hTailEq (t + 1)]
      exact hAllOut (w (i₀ + t)) (π (t + 1)) (hπStep t).2

/-- **Tight Completeness of Kupferman–Vardi Odd Ranking (`kv_ranking_complete_tight`):**
If `w` has NO accepting run in `A` and eventually at most `m` active states per level are
not `AlwaysAccNext`, then there exists a valid odd ranking bounded by `2 * m` in which
every `AlwaysAccNext` state has even rank. -/
theorem kv_ranking_complete_tight {Q Alph : Type} [Fintype Q]
    (A : NBA Q Alph) (w : Behavior Alph) (hNotAcc : ¬ A.Accepts w) (m : Nat)
    (hBound : ∃ L₀, ∀ j, L₀ ≤ j →
      predCard (fun q => prefixSubset A w j q ∧ ¬ AlwaysAccNext A q) ≤ m) :
    ∃ rank : Nat → Q → Nat,
      OddRanking A w (2 * m) rank ∧
      (∀ i q, prefixSubset A w i q → AlwaysAccNext A q → rank i q % 2 = 0) := by
  have hEmpty := kvSubgraph_empty_at_bound A w hNotAcc m hBound
  have hExRank : ∀ i q, ∃ r, ¬ kvSubgraph A w (r + 1) i q := fun i q => ⟨2 * m, hEmpty i q⟩
  -- `kvRank i q` is the least `r` such that `(i, q) ∉ G (r + 1)`.
  let kvRank : Nat → Q → Nat := fun i q => Classical.choose (exists_least_nat (hExRank i q))
  have hSpec : ∀ i q, ¬ kvSubgraph A w (kvRank i q + 1) i q ∧
      ∀ r, r < kvRank i q → kvSubgraph A w (r + 1) i q := by
    intro i q
    have hs := Classical.choose_spec (exists_least_nat (hExRank i q))
    exact ⟨hs.1, fun r hr => Classical.byContradiction (hs.2 r hr)⟩
  have hInSelf : ∀ i q, prefixSubset A w i q → kvSubgraph A w (kvRank i q) i q := by
    intro i q hPref
    cases hr : kvRank i q with
    | zero => exact hPref
    | succ r' => exact (hSpec i q).2 r' (by omega)
  have hBnd : ∀ i q, prefixSubset A w i q → kvRank i q ≤ 2 * m := by
    intro i q _
    exact Classical.byContradiction fun hgt =>
      (hSpec i q).2 (2 * m) (by omega) |> hEmpty i q
  have hMono : ∀ i q q', prefixSubset A w i q → A.trans q (w i) q' →
      kvRank (i + 1) q' ≤ kvRank i q := by
    intro i q q' hPref hTr
    exact Classical.byContradiction fun hgt => by
      have hInNext : kvSubgraph A w (kvRank i q + 1) (i + 1) q' :=
        (hSpec (i + 1) q').2 (kvRank i q) (by omega)
      exact (hSpec i q).1 (kvSubgraph_backward A w (kvRank i q + 1) i q q' hPref hTr hInNext)
  have hAllEven : ∀ i q, prefixSubset A w i q → AlwaysAccNext A q → kvRank i q % 2 = 0 := by
    intro i q hPref hAll
    exact Classical.byContradiction fun hNotEven => by
      let k := kvRank i q / 2
      have hEq : kvRank i q = 2 * k + 1 := by omega
      have hInOdd : kvSubgraph A w (2 * k + 1) i q := by rw [← hEq]; exact hInSelf i q hPref
      have hNotInNext : ¬ kvSubgraph A w (2 * k + 2) i q := by
        have hEq2 : kvRank i q + 1 = 2 * k + 2 := by omega
        rw [← hEq2]; exact (hSpec i q).1
      rw [kvSubgraph_odd_step] at hNotInNext
      have hSafe : DagSafe A w (kvSubgraph A w (2 * k + 1)) i q :=
        Classical.byContradiction fun hns => hNotInNext ⟨hInOdd, hns⟩
      rcases hAll with hAccQ | hAllNext
      · exact hSafe i q (.refl hInOdd) hAccQ
      · rcases kvSubgraph_odd_has_path A w k i q hInOdd with ⟨π, hπ0, hπStep⟩
        have hTr0 : A.trans q (w i) (π 1) := by simpa [hπ0] using (hπStep 0).2
        have hIn1 : kvSubgraph A w (2 * k + 1) (i + 1) (π 1) := (hπStep 1).1
        exact hSafe (i + 1) (π 1) (.step hInOdd hTr0 (.refl hIn1)) (hAllNext (w i) (π 1) hTr0)
  have hRunsOdd : ∀ ρ, A.Run w ρ → ∃ N, ∀ i, N ≤ i → kvRank i (ρ i) % 2 = 1 := by
    intro ρ hRun
    have hPref : ∀ i, prefixSubset A w i (ρ i) := fun i =>
      (prefixSubset_iff_finiteRun A w i (ρ i)).mpr ⟨ρ, hRun.1, fun j _ => hRun.2 j, rfl⟩
    have hDec : ∀ i, kvRank (i + 1) (ρ (i + 1)) ≤ kvRank i (ρ i) := fun i =>
      hMono i (ρ i) (ρ (i + 1)) (hPref i) (hRun.2 i)
    rcases nat_antitone_stabilizes (fun i => kvRank i (ρ i)) hDec with ⟨N, hStab⟩
    refine ⟨N, fun i hi => ?_⟩
    rw [hStab i hi]
    exact Classical.byContradiction fun hNotOdd => by
      let k := kvRank N (ρ N) / 2
      have hEq : kvRank N (ρ N) = 2 * k := by omega
      have hPath : DagPath A w (kvSubgraph A w (2 * k)) N (ρ N) (fun t => ρ (N + t)) := by
        refine ⟨rfl, fun t => ⟨?_, hRun.2 (N + t)⟩⟩
        have hEqT : kvRank (N + t) (ρ (N + t)) = 2 * k := by
          rw [hStab (N + t) (Nat.le_add_right N t), hEq]
        rw [← hEqT]
        exact hInSelf (N + t) (ρ (N + t)) (hPref (N + t))
      have hInNext : kvSubgraph A w (2 * k + 1) N (ρ N) := by
        rw [kvSubgraph_even_step]
        exact ⟨by simpa using (hPath.2 0).1, fun hEnd => hEnd ⟨fun t => ρ (N + t), hPath⟩⟩
      have hEq1 : kvRank N (ρ N) + 1 = 2 * k + 1 := by omega
      rw [← hEq1] at hInNext
      exact (hSpec N (ρ N)).1 hInNext
  exact ⟨kvRank, ⟨hBnd, hMono, fun i q hp ha => hAllEven i q hp (Or.inl ha), hRunsOdd⟩, hAllEven⟩

/-- Transition graph of the deterministic powerset automaton of `A`
(matching the subset exploration in `ProjAutomaton::compute_r_max` in `exists_var.rs`). -/
def SubsetEdge {Q Alph : Type} (A : NBA Q Alph) (S₁ S₂ : Q → Prop) : Prop :=
  ∃ a : Alph, S₂ = fun q' => ∃ q, S₁ q ∧ A.trans q a q'

/-- **Tight Cyclic-SCC Rank Bound Completeness (`kv_ranking_complete_cyclic_scc`):**
Matches `ProjAutomaton::compute_r_max` in `crates/spock_engine/src/temporal_ext/exists_var.rs`:
if `m` bounds the number of active non-`AlwaysAccNext` states in every cyclic SCC of the
powerset automaton, then every word `w` rejected by `A` admits a valid odd ranking bounded
by `2 * m`. -/
theorem kv_ranking_complete_cyclic_scc {Q Alph : Type} [Fintype Q]
    (A : NBA Q Alph) (w : Behavior Alph) (hNotAcc : ¬ A.Accepts w) (m : Nat)
    (hCycBound : ∀ S : Q → Prop, GraphReachPlus (SubsetEdge A) S S →
      predCard (fun q => S q ∧ ¬ AlwaysAccNext A q) ≤ m) :
    ∃ rank : Nat → Q → Nat,
      OddRanking A w (2 * m) rank ∧
      (∀ i q, prefixSubset A w i q → AlwaysAccNext A q → rank i q % 2 = 0) := by
  have hStep : ∀ i, SubsetEdge A (prefixSubset A w i) (prefixSubset A w (i + 1)) :=
    fun i => ⟨w i, rfl⟩
  rcases run_eventually_in_scc (prefixSubset A w) hStep with ⟨L₀, hCyc, hSame⟩
  refine kv_ranking_complete_tight A w hNotAcc m ⟨L₀, fun j hj => ?_⟩
  have hSj := hSame j hj
  have hCycJ : GraphReachPlus (SubsetEdge A) (prefixSubset A w j) (prefixSubset A w j) :=
    hSj.2.trans_plus (hCyc.trans_reach hSj.1)
  exact hCycBound (prefixSubset A w j) hCycJ

/-- **Completeness with Non-`AlwaysAccNext` Bound (`kv_ranking_complete_nonAcc`):**
If `w` has NO accepting run in `A`, there exists a valid odd ranking bounded by
`2 * m`, where `m` is the number of states that are not `AlwaysAccNext`. -/
theorem kv_ranking_complete_nonAcc {Q Alph : Type} [Fintype Q]
    (A : NBA Q Alph) (w : Behavior Alph) (hNotAcc : ¬ A.Accepts w) :
    ∃ rank : Nat → Q → Nat,
      OddRanking A w (2 * predCard (fun q => ¬ AlwaysAccNext A q)) rank ∧
      (∀ i q, prefixSubset A w i q → AlwaysAccNext A q → rank i q % 2 = 0) := by
  refine kv_ranking_complete_tight A w hNotAcc (predCard (fun q => ¬ AlwaysAccNext A q))
    ⟨0, fun j _ => predCard_mono (fun _ h => h.2)⟩

/-- **Classical Kupferman–Vardi Completeness (`kv_ranking_complete`):**
If `w` has NO accepting run in a finite-state NBA `A`, there exists a valid odd ranking
on the run DAG of `w` bounded by `2 * |Q|`. -/
theorem kv_ranking_complete {Q Alph : Type} [Fintype Q]
    (A : NBA Q Alph) (w : Behavior Alph) (hNotAcc : ¬ A.Accepts w) :
    ∃ rank : Nat → Q → Nat,
      OddRanking A w (2 * predCard (fun _ : Q => True)) rank := by
  rcases kv_ranking_complete_nonAcc A w hNotAcc with ⟨rank, hRank, _⟩
  have hLe : predCard (fun q => ¬ AlwaysAccNext A q) ≤ predCard (fun _ : Q => True) :=
    predCard_mono (fun _ _ => trivial)
  exact ⟨rank, ⟨fun i q hp => Nat.le_trans (hRank.bounded i q hp) (by omega),
                hRank.monotone, hRank.acc_even, hRank.runs_odd⟩⟩

end TypedTLA
