/-!
# Typed TLA: RFD0016 Guard & Write Coverage Transforms

Mechanizes Spock's program-transformation coverage engines in
`crates/spock_engine/src/requires.rs` (guard / unique-cause MC/DC coverage) and
`crates/spock_engine/src/writes.rs` (weak-mutation write coverage):

1. **Stuttering-Probe Augmentation Preservation (`probe_augment_reach_iff`,
   `probe_augment_minDist_iff`, `probe_augment_safety_iff`,
   `probe_first_witness_is_shortest`, `probe_step_property_counterexample`)**:
   - Proves that adding any family of stuttering probe actions `Probe_g(s, args)` (which
     either stop or yield `s` unchanged) preserves the exact reachable state set, exact
     shortest BFS distance to every state, and every state invariant — and that BFS's first
     witness to probe `g` has exact minimal prefix length `d` in the original model.
   - Exhibits the sharpness counterexample showing why `cover_requires` and `cover_writes`
     clear `step_properties` on the augmented copy: stuttering probes violate non-stuttering
     step properties even when the base model satisfies them.
2. **Conjunction Splitting Equivalence (`splitRequire_eval_eq`, `splitRequire_atomic`)**:
   - Proves `requires.rs`'s `split` transform (`require a && b; body` → `require a; require b; body`)
     preserves exact step semantics while decomposing every guard into atomic conjuncts.
3. **Unique-Cause MC/DC & Short-Circuit Guard Refusal (`uniqueCause_goal_iff`,
   `uniqueCause_any_goal_iff`, `shortCircuit_goal_iff`, `uniqueCause_implies_shortCircuit`,
   `shortCircuit_avoids_undef_witness`)**:
   - Proves exact equivalence between `enabled(a#k(args)) ∧ ¬enabled(a(args))` and
     unique-cause MC/DC refusal (both for straight-line guard lists and for guards inside
     `any` choices).
   - Proves exact equivalence of `Form::ShortCircuit` (`require` prefix holds, `k`-th guard
     fails, later guards and body are NOT evaluated) and exhibits the concrete
     `require k in m; require m[k] > 0` witness where `UniqueCause` hits undefinedness while
     `ShortCircuit` succeeds cleanly.
4. **Tail-Call Caller Wrapping (`tailCall_wrapper_sound_and_complete`)**:
   - Proves `bind_goal_probes`'s synthesized probe-only caller wrappers fire at `s` iff the
     caller's own guard holds at `s` and the callee's stuttering probe fires on `(s, args)`.
5. **Write-Mutation Dual Evaluation & Probe Non-Interference (`writeGoal_sound_and_complete`,
   `writeGoal_vs_guardGoal_separation_witness`, `writeGoal_blame_drop_preserves_remaining`)**:
   - Proves `writes.rs`'s twin-computation goal `a!k` fires at `(s, args)` iff `a` is enabled
     under original guards and the mutant writes a strictly different successor state.
   - Exhibits the Paxos highest-vs-lowest ballot witness where every guard goal passes yet
     write-coverage catches the flipped-extremum bug.
   - Proves that dropping an undefined mutant goal in `cover_writes`'s retry loop has zero
     effect on the reachability or witnesses of all remaining defined goals.
-/

namespace TypedTLA

/-! ### Part 1: Stuttering-Probe Augmentation Preservation (`requires.rs` & `writes.rs`) -/

/-- A labeled transition system `(Init, Next)` over state space `S`. -/
structure CovLTS (S : Type) where
  Init : S → Prop
  Next : S → S → Prop

/-- `k`-step reachability in a `CovLTS`. -/
inductive CovReachK {S : Type} (M : CovLTS S) : Nat → S → Prop where
  | zero {s} : M.Init s → CovReachK M 0 s
  | step {k s s'} : CovReachK M k s → M.Next s s' → CovReachK M (k + 1) s'

/-- Unbounded reachability. -/
def CovReach {S : Type} (M : CovLTS S) (s : S) : Prop :=
  ∃ k, CovReachK M k s

/-- Exact shortest BFS distance `d` from `Init` to `s`. -/
def CovMinDist {S : Type} (M : CovLTS S) (s : S) (d : Nat) : Prop :=
  CovReachK M d s ∧ ∀ k < d, ¬ CovReachK M k s

/-- A family of stuttering probes indexed by goal ID `G` and argument type `Arg`:
    each probe `P g s a` is a predicate on `(s, a)` that, when enabled, yields the stutter
    step `s → s`. -/
abbrev StutterProbes (S G Arg : Type) := G → S → Arg → Prop

/-- The augmented transition system formed by adding stuttering probes `P` to `M`:
    `Next_aug s s' ↔ M.Next s s' ∨ (s' = s ∧ ∃ g a, P g s a)`. -/
def augmentProbes {S G Arg : Type} (M : CovLTS S) (P : StutterProbes S G Arg) : CovLTS S where
  Init := M.Init
  Next := fun s s' => M.Next s s' ∨ (s' = s ∧ ∃ g a, P g s a)

private theorem covReachK_mono_augment {S G Arg : Type}
    (M : CovLTS S) (P : StutterProbes S G Arg) :
    ∀ {k s}, CovReachK M k s → CovReachK (augmentProbes M P) k s := by
  intro k s h
  induction h with
  | zero hi => exact .zero hi
  | step _ hstep ih => exact .step ih (Or.inl hstep)

private theorem covReachK_augment_le {S G Arg : Type}
    (M : CovLTS S) (P : StutterProbes S G Arg) :
    ∀ {k s}, CovReachK (augmentProbes M P) k s → ∃ k' ≤ k, CovReachK M k' s := by
  intro k s h
  induction h with
  | zero hi => exact ⟨0, Nat.le_refl 0, .zero hi⟩
  | step _ hstep ih =>
    rcases ih with ⟨k', hk', hreach⟩
    cases hstep with
    | inl hbase => exact ⟨k' + 1, Nat.succ_le_succ hk', .step hreach hbase⟩
    | inr hstut =>
      rcases hstut with ⟨rfl, _⟩
      exact ⟨k', Nat.le_trans hk' (Nat.le_succ _), hreach⟩

/-- **Stuttering-Probe Reachability Invariance (`probe_augment_reach_iff`):**
    Adding any family of stuttering probes `P` leaves the reachable state set identical! -/
theorem probe_augment_reach_iff {S G Arg : Type}
    (M : CovLTS S) (P : StutterProbes S G Arg) (s : S) :
    CovReach (augmentProbes M P) s ↔ CovReach M s := by
  constructor
  · rintro ⟨k, hk⟩
    rcases covReachK_augment_le M P hk with ⟨k', _, hr⟩
    exact ⟨k', hr⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, covReachK_mono_augment M P hk⟩

/-- **Stuttering-Probe Exact Shortest-Distance Invariance (`probe_augment_minDist_iff`):**
    Adding stuttering probes NEVER changes the exact shortest BFS distance to any state! -/
theorem probe_augment_minDist_iff {S G Arg : Type}
    (M : CovLTS S) (P : StutterProbes S G Arg) (s : S) (d : Nat) :
    CovMinDist (augmentProbes M P) s d ↔ CovMinDist M s d := by
  constructor
  · rintro ⟨hd, hmin⟩
    rcases covReachK_augment_le M P hd with ⟨k', hk', hr⟩
    have hkeq : k' = d := by
      by_cases hlt : k' < d
      · exact absurd (covReachK_mono_augment M P hr) (hmin k' hlt)
      · omega
    subst hkeq
    refine ⟨hr, fun k hlt hbase => hmin k hlt (covReachK_mono_augment M P hbase)⟩
  · rintro ⟨hd, hmin⟩
    refine ⟨covReachK_mono_augment M P hd, fun k hlt haug => ?_⟩
    rcases covReachK_augment_le M P haug with ⟨k', hk', hr⟩
    exact hmin k' (Nat.lt_of_le_of_lt hk' hlt) hr

/-- **Stuttering-Probe Safety Preservation (`probe_augment_safety_iff`):**
    Every state invariant holds on the augmented model iff it holds on the original model. -/
theorem probe_augment_safety_iff {S G Arg : Type}
    (M : CovLTS S) (P : StutterProbes S G Arg) (Inv : S → Prop) :
    (∀ s, CovReach (augmentProbes M P) s → Inv s) ↔ (∀ s, CovReach M s → Inv s) := by
  constructor
  · intro h s hs; exact h s ((probe_augment_reach_iff M P s).2 hs)
  · intro h s hs; exact h s ((probe_augment_reach_iff M P s).1 hs)

/-- **BFS First Probe Witness Is Exact Shortest (`probe_first_witness_is_shortest`):**
    If BFS on `augmentProbes M P` first reaches a state `s` enabling probe `g` (at argument `a`)
    at depth `d` (meaning no augmented path of length `< d` reaches any state enabling `g`),
    then `s` is reachable in the **original** model `M` in exact shortest length `d`, and NO
    behavior of `M` shorter than `d` can reach ANY state where probe `g` is enabled! -/
theorem probe_first_witness_is_shortest {S G Arg : Type}
    (M : CovLTS S) (P : StutterProbes S G Arg) (g : G) (s : S) (a : Arg) (d : Nat)
    (hreach : CovReachK (augmentProbes M P) d s)
    (henabled : P g s a)
    (hfirst : ∀ k < d, ∀ s' a', CovReachK (augmentProbes M P) k s' → ¬ P g s' a') :
    CovReachK M d s ∧
    (∀ k < d, ∀ s' a', CovReachK M k s' → ¬ P g s' a') := by
  rcases covReachK_augment_le M P hreach with ⟨k', hk', hr⟩
  have hkeq : k' = d := by
    by_cases hlt : k' < d
    · exact absurd henabled (hfirst k' hlt s a (covReachK_mono_augment M P hr))
    · omega
  subst hkeq
  refine ⟨hr, fun k hlt s' a' hbase => hfirst k hlt s' a' (covReachK_mono_augment M P hbase)⟩

/-- **Sharpness Witness: Why `cover_requires` & `cover_writes` Clear `step_properties`
    (`probe_step_property_counterexample`):**
    A model `M` toggling `0 → 1 → 0` satisfies the non-stuttering step property `s' ≠ s` on
    every step, yet adding an enabled stuttering probe violates `s' ≠ s` at the initial state! -/
theorem probe_step_property_counterexample :
    ∃ (M : CovLTS Bool) (P : StutterProbes Bool Unit Unit),
      (∀ s s', CovReach M s → M.Next s s' → s' ≠ s) ∧
      (∃ s s', CovReach (augmentProbes M P) s ∧ (augmentProbes M P).Next s s' ∧ s' = s) := by
  let M : CovLTS Bool := { Init := fun s => s = false, Next := fun s s' => s' = !s }
  let P : StutterProbes Bool Unit Unit := fun _ _ _ => True
  refine ⟨M, P, ?_, ?_⟩
  · intro s s' _ hnext
    cases s <;> cases s' <;> simp [M] at hnext ⊢
  · refine ⟨false, false, ⟨0, .zero rfl⟩, Or.inr ⟨rfl, (), (), trivial⟩, rfl⟩

/-! ### Part 2: Conjunction Splitting Equivalence (`split` in `requires.rs`) -/

/-- Guard boolean expression tree (modeling `ExprKind::Binary(BinOp::And, ..)` vs atomic atoms). -/
inductive GuardExpr (S Arg : Type) where
  | atom (p : S → Arg → Bool)
  | and (a b : GuardExpr S Arg)

/-- Evaluates a `GuardExpr` on `(s, a)`. -/
def GuardExpr.eval {S Arg : Type} : GuardExpr S Arg → S → Arg → Bool
  | .atom p, s, a => p s a
  | .and x y, s, a => x.eval s a && y.eval s a

/-- Flattens a `GuardExpr` into its list of atomic conjunct predicates in left-to-right order
    (matching `conjuncts` in `requires.rs`). -/
def GuardExpr.conjuncts {S Arg : Type} : GuardExpr S Arg → List (S → Arg → Bool)
  | .atom p => [p]
  | .and x y => x.conjuncts ++ y.conjuncts

/-- A structured action step with `require` guards, `yield`, `stop`, and `any`. -/
inductive CovStep (S Arg : Type) where
  | yield (f : S → Arg → S)
  | stop
  | req (g : GuardExpr S Arg) (thenStep : CovStep S Arg)
  | any (branches : List (CovStep S Arg))

/-- Nondeterministic step semantics: `step.eval s a` returns the list of successor states
    yielded by `step` on `(s, a)` (empty list = disabled / stopped). -/
def CovStep.eval {S Arg : Type} : CovStep S Arg → S → Arg → List S
  | .yield f, s, a => [f s a]
  | .stop, _, _ => []
  | .req g t, s, a => if g.eval s a then t.eval s a else []
  | .any bs, s, a => bs.flatMap (fun b => b.eval s a)

/-- Wraps `thenStep` with nested atomic `req (.atom p)` in order. -/
def wrapReqs {S Arg : Type} : List (S → Arg → Bool) → CovStep S Arg → CovStep S Arg
  | [], t => t
  | p :: ps, t => .req (.atom p) (wrapReqs ps t)

/-- `split` transform from `requires.rs`: decomposes every conjunction `require a && b; body`
    into nested atomic requires `require a; require b; body`. -/
def CovStep.split {S Arg : Type} : CovStep S Arg → CovStep S Arg
  | .yield f => .yield f
  | .stop => .stop
  | .req g t => wrapReqs g.conjuncts t.split
  | .any bs => .any (bs.map CovStep.split)

/-- Predicate asserting that every `require` in a `CovStep` is atomic (no top-level `&&`). -/
def CovStep.allAtomic {S Arg : Type} : CovStep S Arg → Prop
  | .yield _ => True
  | .stop => True
  | .req (.atom _) t => t.allAtomic
  | .req (.and _ _) _ => False
  | .any bs => ∀ b ∈ bs, b.allAtomic

private theorem wrapReqs_eval {S Arg : Type} (ps : List (S → Arg → Bool))
    (t : CovStep S Arg) (s : S) (a : Arg) :
    (wrapReqs ps t).eval s a = if ps.all (fun p => p s a) then t.eval s a else [] := by
  induction ps with
  | nil => simp [wrapReqs]
  | cons p ps ih =>
    simp only [wrapReqs, CovStep.eval, GuardExpr.eval, List.all_cons, ih]
    by_cases hp : p s a = true <;> simp [hp]

private theorem conjuncts_all_eq_eval {S Arg : Type} (g : GuardExpr S Arg) (s : S) (a : Arg) :
    g.conjuncts.all (fun p => p s a) = g.eval s a := by
  induction g with
  | atom p => simp [GuardExpr.conjuncts, GuardExpr.eval]
  | and x y ihx ihy =>
    simp [GuardExpr.conjuncts, GuardExpr.eval, List.all_append, ihx, ihy]

private theorem wrapReqs_allAtomic {S Arg : Type} (ps : List (S → Arg → Bool))
    (t : CovStep S Arg) (ht : t.allAtomic) :
    (wrapReqs ps t).allAtomic := by
  induction ps with
  | nil => exact ht
  | cons _ _ ih => simp [wrapReqs, CovStep.allAtomic, ih]

mutual
/-- **Conjunction Splitting Semantic Equivalence (`splitRequire_eval_eq`):**
    Replacing `require a && b; body` with `require a; require b; body` via `CovStep.split`
    preserves exact step evaluation on every state and argument! -/
theorem splitRequire_eval_eq {S Arg : Type} :
    ∀ (step : CovStep S Arg) (s : S) (a : Arg), step.split.eval s a = step.eval s a
  | .yield _, _, _ => by simp [CovStep.split, CovStep.eval]
  | .stop, _, _ => by simp [CovStep.split, CovStep.eval]
  | .req g t, s, a => by
    simp only [CovStep.split, wrapReqs_eval, conjuncts_all_eq_eval, CovStep.eval]
    rw [splitRequire_eval_eq t s a]
  | .any bs, s, a => by
    simp only [CovStep.split, CovStep.eval]
    exact splitRequire_eval_list bs s a

private theorem splitRequire_eval_list {S Arg : Type} :
    ∀ (bs : List (CovStep S Arg)) (s : S) (a : Arg),
      (bs.map CovStep.split).flatMap (fun b => b.eval s a) = bs.flatMap (fun b => b.eval s a)
  | [], _, _ => rfl
  | b :: rest, s, a => by
    simp only [List.map_cons, List.flatMap_cons,
      splitRequire_eval_eq b s a, splitRequire_eval_list rest s a]
end

mutual
/-- **Conjunction Splitting Atomicity (`splitRequire_atomic`):**
    Every `require` node in `step.split` is atomic (no remaining conjunctions). -/
theorem splitRequire_atomic {S Arg : Type} : ∀ (step : CovStep S Arg), step.split.allAtomic
  | .yield _ => by simp [CovStep.split, CovStep.allAtomic]
  | .stop => by simp [CovStep.split, CovStep.allAtomic]
  | .req g t => by
    simp only [CovStep.split]
    exact wrapReqs_allAtomic g.conjuncts t.split (splitRequire_atomic t)
  | .any bs => by
    simp only [CovStep.split, CovStep.allAtomic]
    exact splitRequire_atomic_list bs

private theorem splitRequire_atomic_list {S Arg : Type} :
    ∀ (bs : List (CovStep S Arg)), ∀ b ∈ bs.map CovStep.split, b.allAtomic
  | [], _, h => by cases h
  | x :: xs, b, h => by
    rw [List.map_cons] at h
    cases h with
    | head => exact splitRequire_atomic x
    | tail _ hm => exact splitRequire_atomic_list xs b hm
end

/-! ### Part 3: Unique-Cause MC/DC & Short-Circuit Guard Refusal (`requires.rs`) -/

/-- A straight-line action with an ordered list of total atomic guards `guards` and a
    possibly-stopping body predicate `bodyEnabled`. -/
structure GuardedAction (S Arg : Type) where
  guards : List (S → Arg → Bool)
  bodyEnabled : S → Arg → Bool

/-- An action is enabled iff every guard holds AND its body is enabled. -/
def GuardedAction.enabled {S Arg : Type} (act : GuardedAction S Arg) (s : S) (a : Arg) : Prop :=
  (∀ i (hi : i < act.guards.length), act.guards[i] s a = true) ∧ act.bodyEnabled s a = true

/-- `a#k` under `Form::UniqueCause`: negates guard `k` and keeps every other guard and body. -/
def GuardedAction.negatedUniqueCause {S Arg : Type} (act : GuardedAction S Arg) (k : Nat)
    (s : S) (a : Arg) : Prop :=
  (∀ i (hi : i < act.guards.length),
    (if i = k then !(act.guards[i] s a) else act.guards[i] s a) = true) ∧
  act.bodyEnabled s a = true

/-- `a#k` under `Form::ShortCircuit`: requires guards `0 .. k-1` to hold and guard `k` to fail,
    then immediately yields `self` (without evaluating guards `> k` or the body!). -/
def GuardedAction.negatedShortCircuit {S Arg : Type} (act : GuardedAction S Arg) (k : Nat)
    (s : S) (a : Arg) : Prop :=
  ∃ hk : k < act.guards.length,
    (∀ i (hi : i < k), (act.guards[i]'(Nat.lt_trans hi hk)) s a = true) ∧
    act.guards[k] s a = false

/-- **Unique-Cause MC/DC Soundness & Completeness (`uniqueCause_goal_iff`):**
    For any guard index `k < act.guards.length`, the `requires.rs` goal condition
    `enabled(a#k(s, a)) ∧ ¬enabled(a(s, a))` holds **if and only if**:
    1. guard `k` is FALSE on `(s, a)`,
    2. EVERY other guard `j ≠ k` is TRUE on `(s, a)`, and
    3. the action body is enabled on `(s, a)` — i.e., guard `k` ALONE refuses `(s, a)`! -/
theorem uniqueCause_goal_iff {S Arg : Type} (act : GuardedAction S Arg)
    (k : Nat) (hk : k < act.guards.length) (s : S) (a : Arg) :
    (act.negatedUniqueCause k s a ∧ ¬ act.enabled s a) ↔
    (act.guards[k] s a = false ∧
      (∀ i (hi : i < act.guards.length), i ≠ k → act.guards[i] s a = true) ∧
      act.bodyEnabled s a = true) := by
  constructor
  · rintro ⟨⟨hneg, hbody⟩, _⟩
    refine ⟨?_, ?_, hbody⟩
    · have hk' := hneg k hk
      simp only [↓reduceIte, Bool.not_eq_true'] at hk'
      exact hk'
    · intro i hi hne
      have hi' := hneg i hi
      simp only [hne, ↓reduceIte] at hi'
      exact hi'
  · rintro ⟨hkf, hoth, hbody⟩
    refine ⟨⟨?_, hbody⟩, ?_⟩
    · intro i hi
      by_cases hik : i = k
      · subst hik; simp [hkf]
      · simp [hik, hoth i hi hik]
    · rintro ⟨hall, _⟩
      have := hall k hk
      rw [hkf] at this
      exact Bool.false_ne_true this

/-- **Unique-Cause MC/DC Inside `any` Choices (`uniqueCause_any_goal_iff`):**
    When an action nondeterministically chooses `c ∈ choices` (`any`), `requires.rs` negates
    guard `k` in every choice (`a#k`). The goal `enabled(a#k) ∧ ¬enabled(a)` holds **iff**:
    - there exists some choice `c` where guard `k` alone is false (all other guards & body hold),
    - AND NO choice `c'` satisfies all guards and body (so `a` is genuinely disabled)! -/
theorem uniqueCause_any_goal_iff {S Arg Choice : Type}
    (branch : Choice → GuardedAction S Arg)
    (k : Nat) (hk : ∀ c, k < (branch c).guards.length) (s : S) (a : Arg) :
    ((∃ c, (branch c).negatedUniqueCause k s a) ∧ ¬ (∃ c, (branch c).enabled s a)) ↔
    ((∃ c, ((branch c).guards[k]'(hk c)) s a = false ∧
           (∀ i (hi : i < (branch c).guards.length), i ≠ k → (branch c).guards[i] s a = true) ∧
           (branch c).bodyEnabled s a = true) ∧
     (∀ c', ¬ (branch c').enabled s a)) := by
  constructor
  · rintro ⟨⟨c, hc⟩, hnone⟩
    have hnotc : ¬ (branch c).enabled s a := fun h => hnone ⟨c, h⟩
    exact ⟨⟨c, (uniqueCause_goal_iff (branch c) k (hk c) s a).1 ⟨hc, hnotc⟩⟩,
           fun c' h => hnone ⟨c', h⟩⟩
  · rintro ⟨⟨c, huc⟩, hnone⟩
    refine ⟨⟨c, ((uniqueCause_goal_iff (branch c) k (hk c) s a).2 huc).1⟩, ?_⟩
    rintro ⟨c', hc'⟩
    exact hnone c' hc'

/-- **Short-Circuit Guard Refusal Soundness & Completeness (`shortCircuit_goal_iff`):**
    Under `Form::ShortCircuit`, `enabled(a#k_sc(s, a)) ∧ ¬enabled(a(s, a))` holds **iff**
    every earlier guard `i < k` holds AND guard `k` fails (without touching guards `> k`
    or `bodyEnabled`)! -/
theorem shortCircuit_goal_iff {S Arg : Type} (act : GuardedAction S Arg)
    (k : Nat) (hk : k < act.guards.length) (s : S) (a : Arg) :
    (act.negatedShortCircuit k s a ∧ ¬ act.enabled s a) ↔
    ((∀ i (hi : i < k), (act.guards[i]'(Nat.lt_trans hi hk)) s a = true) ∧
      act.guards[k] s a = false) := by
  constructor
  · rintro ⟨⟨_, hpre, hkf⟩, _⟩
    exact ⟨hpre, hkf⟩
  · rintro ⟨hpre, hkf⟩
    refine ⟨⟨hk, hpre, hkf⟩, ?_⟩
    rintro ⟨hall, _⟩
    have := hall k hk
    rw [hkf] at this
    exact Bool.false_ne_true this

/-- **Monotonicity of Fallback (`uniqueCause_implies_shortCircuit`):**
    Every `Form::UniqueCause` refusal witness is automatically a `Form::ShortCircuit` witness. -/
theorem uniqueCause_implies_shortCircuit {S Arg : Type} (act : GuardedAction S Arg)
    (k : Nat) (hk : k < act.guards.length) (s : S) (a : Arg)
    (huc : act.negatedUniqueCause k s a ∧ ¬ act.enabled s a) :
    act.negatedShortCircuit k s a ∧ ¬ act.enabled s a := by
  have ⟨hkf, hoth, _⟩ := (uniqueCause_goal_iff act k hk s a).1 huc
  exact (shortCircuit_goal_iff act k hk s a).2
    ⟨fun i hi => hoth i (Nat.lt_trans hi hk) (Nat.ne_of_lt hi), hkf⟩

/-- Partial guard evaluation modeling runtime errors (`none` = undefined, e.g., `m[k]` when `k ∉ m`). -/
def evalPartialGuards {S Arg : Type} (s : S) (a : Arg) : List (S → Arg → Option Bool) → Option Bool
  | [] => some true
  | g :: gs =>
    match g s a with
    | none => none
    | some false => some false
    | some true => evalPartialGuards s a gs

/-- **Short-Circuit Avoids Undefinedness Witness (`shortCircuit_avoids_undef_witness`):**
    Models `require k in m; require m[k] > 0;` where `k = 0` is absent from `m = []`:
    - `UniqueCause` negates guard 0 (`!(k in m) = true`) and evaluates guard 1 (`m[k] > 0`),
      hitting `none` (undefined map lookup!).
    - `ShortCircuit` negates guard 0 and immediately yields `self` without evaluating guard 1,
      cleanly returning `some true` (enabled refusal witness)! -/
theorem shortCircuit_avoids_undef_witness :
    let m : List (Nat × Int) := []
    let g0 : Unit → Nat → Option Bool := fun _ k => some (m.any (fun p => p.1 == k))
    let g1 : Unit → Nat → Option Bool := fun _ k =>
      match m.find? (fun p => p.1 == k) with
      | some (_, v) => some (decide (v > 0))
      | none => none
    let negG0 : Unit → Nat → Option Bool := fun s k => (g0 s k).map (!·)
    -- UniqueCause evaluates [negG0, g1] -> undefined (`none`)!
    evalPartialGuards () 0 [negG0, g1] = none ∧
    -- ShortCircuit evaluates only [negG0] -> defined refusal (`some true`)!
    evalPartialGuards () 0 [negG0] = some true ∧
    -- Original action evaluates [g0, g1] -> short-circuits cleanly to `some false` (disabled)!
    evalPartialGuards () 0 [g0, g1] = some false := by
  decide

/-! ### Part 4: Tail-Call Caller Wrapping (`bind_goal_probes` in `requires.rs`) -/

/-- A caller action that checks `callerGuard(s, arg)` and tail-calls `callee(s, calleeArg(s, arg))`
    on `self` unchanged (or stops on non-target branches). -/
structure TailCaller (S Arg CalleeArg : Type) where
  callerGuard : S → Arg → Bool
  calleeArg : S → Arg → CalleeArg

/-- Compile the target tail call to a guard, a callee probe and a stuttering yield. -/
def wrapCallerProbe {S Arg CalleeArg : Type}
    (caller : TailCaller S Arg CalleeArg)
    (goalProbe : S → CalleeArg → Bool) : CovStep S Arg :=
  .req (.atom caller.callerGuard)
    (.req (.atom fun s arg => goalProbe s (caller.calleeArg s arg)) (.yield fun s _ => s))

/-- The wrapper's operational successors are exactly the original state when the
    caller guard and the callee probe at the translated argument both hold. -/
theorem tailCall_wrapper_sound_and_complete {S Arg CalleeArg : Type}
    (caller : TailCaller S Arg CalleeArg)
    (goalProbe : S → CalleeArg → Bool)
    (s s' : S) (arg : Arg) :
    s' ∈ (wrapCallerProbe caller goalProbe).eval s arg ↔
    s' = s ∧ caller.callerGuard s arg = true ∧ goalProbe s (caller.calleeArg s arg) = true := by
  cases hg : caller.callerGuard s arg <;>
    cases hp : goalProbe s (caller.calleeArg s arg) <;>
      simp [wrapCallerProbe, CovStep.eval, GuardExpr.eval, hg, hp]

/-! ### Part 5: Write-Mutation Dual Evaluation & Non-Interference (`writes.rs`) -/

/-- An action with original guard `guard`, original successor computation `origNext`,
    and a weak mutant successor computation `mutNext` (`writes.rs`). -/
structure WriteMutant (S Arg : Type) where
  guard : S → Arg → Bool
  origNext : S → Arg → S
  mutNext : S → Arg → S

/-- The `writes.rs` goal action `a!k(s, arg)`: runs under the ORIGINAL guard `guard(s, arg)`,
    computes `s_orig = origNext(s, arg)` and `s_mut = mutNext(s, arg)` side by side, and yields
    the stutter step `s` iff `s_mut ≠ s_orig`. -/
def WriteMutant.goalEnabled {S Arg : Type} (wm : WriteMutant S Arg) (s : S) (arg : Arg) : Prop :=
  wm.guard s arg = true ∧ wm.mutNext s arg ≠ wm.origNext s arg

/-- Compile the original guard and the distinguishing test to a stuttering probe. -/
def WriteMutant.probe {S Arg : Type} [DecidableEq S] (wm : WriteMutant S Arg) : CovStep S Arg :=
  .req (.atom wm.guard)
    (.req (.atom fun s a => decide (wm.mutNext s a ≠ wm.origNext s a)) (.yield fun s _ => s))

/-- An operational write probe emits exactly the unmodified input state when
    the guarded mutant distinguishes the input from the original action. -/
theorem writeGoal_sound_and_complete {S Arg : Type} [DecidableEq S]
    (wm : WriteMutant S Arg) (s s' : S) (arg : Arg) :
    s' ∈ wm.probe.eval s arg ↔ s' = s ∧ wm.goalEnabled s arg := by
  cases hg : wm.guard s arg <;>
    by_cases he : wm.mutNext s arg = wm.origNext s arg <;>
      simp [WriteMutant.probe, WriteMutant.goalEnabled, CovStep.eval, GuardExpr.eval, hg, he]

/-- **Paxos Extremum Separation Witness (`writeGoal_vs_guardGoal_separation_witness`):**
    Direct mechanization of `writes.rs`'s motivating Paxos example:
    An action `propose` guarded only by `votes ≠ []` chooses the value of the highest-ballot
    vote (`maxByBallot`), while the `Op::Flip` mutant chooses the lowest-ballot vote (`minByBallot`).
    - On the single-vote state `[(1, 10)]`, the guard holds (`votes ≠ []`), AND on `[]` the
      guard fails — so EVERY guard goal (`requires.rs`) is already 100% satisfied without ever
      visiting a two-vote state!
    - On the single-vote state `[(1, 10)]`, the mutant writes the SAME value `10` as original!
    - On the two-vote state `[(1, 10), (2, 20)]`, the write goal `a!k` fires because original
      writes `20` while the `Op::Flip` mutant writes `10 ≠ 20`! -/
theorem writeGoal_vs_guardGoal_separation_witness :
    let Vote := Nat × Nat
    let guard : List Vote → Unit → Bool := fun vs _ => !vs.isEmpty
    let maxVal : List Vote → Unit → Nat := fun vs _ =>
      (vs.foldl (fun best v => if v.1 ≥ best.1 then v else best) (0, 0)).2
    let minVal : List Vote → Unit → Nat := fun vs _ =>
      match vs with
      | [] => 0
      | v0 :: rest => (rest.foldl (fun best v => if v.1 ≤ best.1 then v else best) v0).2
    let wm : WriteMutant (List Vote) Unit :=
      { guard := guard,
        origNext := fun vs u => [(0, maxVal vs u)],
        mutNext := fun vs u => [(0, minVal vs u)] }
    -- Guard-coverage witness pair: `[]` fails guard, `[(1, 10)]` passes guard:
    guard [] () = false ∧
    guard [(1, 10)] () = true ∧
    -- On that guard-covered state `[(1, 10)]`, original & mutant write the SAME value (not caught!):
    ¬ wm.goalEnabled [(1, 10)] () ∧
    -- On the two-vote state `[(1, 10), (2, 20)]`, write-coverage CATCHES the `Op::Flip` bug!
    wm.goalEnabled [(1, 10), (2, 20)] () := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro ⟨_, hne⟩
    exact hne rfl
  · refine ⟨rfl, ?_⟩
    intro h
    cases h

/-- Dropping a set `dropped` of undefined goals from a probe family `P` (as in `cover_writes`'s
    blame-and-retry loop). -/
def filterProbes {S G Arg : Type} (P : StutterProbes S G Arg) (dropped : G → Prop) :
    StutterProbes S G Arg :=
  fun g s a => ¬ dropped g ∧ P g s a

/-- **Blame-Drop Non-Interference (`writeGoal_blame_drop_preserves_remaining`):**
    In `cover_writes`'s retry loop, dropping any set `dropped` of undefined mutant goals
    leaves BOTH the reachable state set AND the exact shortest witness depth of every
    surviving goal `g` (`¬ dropped g`) **completely unchanged**! -/
theorem writeGoal_blame_drop_preserves_remaining {S G Arg : Type}
    (M : CovLTS S) (P : StutterProbes S G Arg) (dropped : G → Prop)
    (g : G) (hkeep : ¬ dropped g) (s : S) (a : Arg) (d : Nat) :
    (CovMinDist (augmentProbes M (filterProbes P dropped)) s d ∧ filterProbes P dropped g s a) ↔
    (CovMinDist (augmentProbes M P) s d ∧ P g s a) := by
  rw [probe_augment_minDist_iff M (filterProbes P dropped) s d,
      probe_augment_minDist_iff M P s d]
  simp [filterProbes, hkeep]

end TypedTLA
