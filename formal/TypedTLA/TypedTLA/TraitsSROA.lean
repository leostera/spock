import TypedTLA.Temporal
import TypedTLA.COI

/-!
# Typed TLA: Traits, Linearity, Inter-Procedural Commit Rule & SROA Flattening

Mechanizes Spock's opaque `any Trait` linearity & inter-procedural commit rule
(`crates/spock_types/src/lower/traits.rs`) and Scalar Replacement of Aggregates (SROA)
subfield flattening (`crates/spock_ir/src/sroa.rs`):

1. **Linearity of Opaque `any Trait` Handles (`linearity_no_double_consume`)**:
   - Models `&self` borrows vs `self`-consuming transitions over linear trait handles with
     fresh SSA local IDs.
   - Proves any statically linear step never consumes a handle twice (`Nodup consumed`) and
     never consumes a borrowed handle along any execution path.
2. **Inter-Procedural Commit Rule Soundness (`canStop_sound`, `performsEffect_sound`, `commit_rule_sound`)**:
   - Conservative inter-procedural call-graph closure conditions `performsEffect` and `canStop` matching
     `check_commit_rules` in `crates/spock_types/src/lower/traits.rs`.
   - Proves that once a program passes `CommitStepOk`, NO execution path can ever fail
     (`stop` / empty `one_of` / stopping helper) after executing a direct or transitive
     `self`-consuming opaque trait action!
   - Concrete sharpness witness (`commit_rule_necessary_counterexample`) showing an unchecked
     guard or stopping helper after a consuming trait call discards the committed effect.
3. **SROA `FieldMap` Flattening / Unflattening Bijection (`sroa_unflatten_flatten_eq`, `sroa_flatten_unflatten_eq`)**:
   - Exact recursive `FieldMap` (`leaf flatIdx` / `struct fields`) matching `crates/spock_ir/src/sroa.rs`.
   - Proves `unflatten (flatten s) = s` and `flatten (unflatten f) = f` on all leaf slots for
     any disjoint `FieldMap`.
4. **SROA Exact Bisimulation & Full Preservation (`sroa_k_step_reach_iff`, `sroa_safety_deadlock_iff`,
   `sroa_temporal_iff`, `sroa_fairness_iff`, `sroa_trace_unflatten_iff`)**:
   - The concrete `sroaStateIso` below instantiates the transport laws. For a system defined
     by transport, any state isomorphism yields a strong bisimulation preserving
     exact `k`-step reachability, distinct state bijection, safety invariants, shortest
     counterexample depth, deadlocks, full `TemporalFormula` (including step predicates, `WF`,
     and `SF`), and 1:1 trace decoding. Identifying an independently rewritten program
     with the transported system is a separate obligation.
-/

namespace TypedTLA

/-! ### Part 1: Linearity of Opaque `any Trait` Handles (`&self` vs `self`) -/

/-- Linear action step operating on opaque trait handles (`Nat`). -/
inductive LinStep where
  | yield (outs : List Nat)
  | borrowUse (h : Nat) (k : LinStep)
  | consumeUse (h hNew : Nat) (k : LinStep)
  | ite (t f : LinStep)
  | any (a b : LinStep)

/-- Removes the first occurrence of `x` from `xs`. -/
def removeFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then ys else y :: removeFirst x ys

theorem mem_removeFirst_imp {x y : Nat} {xs : List Nat} (h : y ∈ removeFirst x xs) :
    y ∈ xs := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    unfold removeFirst at h
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte] at h
      exact List.mem_cons_of_mem z h
    · simp only [hzx, ↓reduceIte] at h
      cases h with
      | head => exact List.mem_cons_self
      | tail _ hm => exact List.mem_cons_of_mem z (ih hm)

theorem not_mem_removeFirst_of_nodup {x : Nat} {xs : List Nat} (hnd : xs.Nodup) :
    x ∉ removeFirst x xs := by
  induction xs with
  | nil => intro h; cases h
  | cons z zs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hz_not, hzs_nd⟩
    unfold removeFirst
    by_cases hzx : z = x
    · subst hzx
      simp only [↓reduceIte]
      exact hz_not
    · simp only [hzx, ↓reduceIte]
      intro hm
      cases hm with
      | head => exact hzx rfl
      | tail _ hmem => exact ih hzs_nd hmem

theorem nodup_removeFirst {x : Nat} {xs : List Nat} (hnd : xs.Nodup) :
    (removeFirst x xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hz_not, hzs_nd⟩
    unfold removeFirst
    by_cases hzx : z = x
    · simp only [hzx, ↓reduceIte]
      exact hzs_nd
    · simp only [hzx, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun hm => hz_not (mem_removeFirst_imp hm), ih hzs_nd⟩

/-- Static linearity check matching `check_step_lin` in `crates/spock_types/src/lower/traits.rs`:
    tracks owned `live` handles, `&self` `borrowed` handles, and already-`consumed` SSA handles.
    - `borrowUse h`: `h` must be live or borrowed (never already consumed).
    - `consumeUse h hNew`: `h` MUST be owned-live (not borrowed, not consumed), `hNew` is fresh
      (not in `live`, `borrowed`, or `consumed`), `h` moves from `live` to `consumed`, and `hNew`
      becomes live. -/
inductive LinCheck : List Nat → List Nat → List Nat → LinStep → Prop where
  | yield {live borrowed consumed outs} :
      (∀ h ∈ outs, h ∈ live) →
      LinCheck live borrowed consumed (.yield outs)
  | borrowUse {live borrowed consumed h k} :
      (h ∈ live ∨ h ∈ borrowed) →
      LinCheck live borrowed consumed k →
      LinCheck live borrowed consumed (.borrowUse h k)
  | consumeUse {live borrowed consumed h hNew k} :
      h ∈ live →
      hNew ∉ live →
      hNew ∉ borrowed →
      hNew ∉ consumed →
      LinCheck (hNew :: removeFirst h live) borrowed (h :: consumed) k →
      LinCheck live borrowed consumed (.consumeUse h hNew k)
  | ite {live borrowed consumed t f} :
      LinCheck live borrowed consumed t →
      LinCheck live borrowed consumed f →
      LinCheck live borrowed consumed (.ite t f)
  | any {live borrowed consumed a b} :
      LinCheck live borrowed consumed a →
      LinCheck live borrowed consumed b →
      LinCheck live borrowed consumed (.any a b)

/-- Operational execution trace recording the sequence of consumed handle IDs along a path. -/
inductive LinPath : LinStep → List Nat → Prop where
  | yield {outs} : LinPath (.yield outs) []
  | borrowUse {h k cs} : LinPath k cs → LinPath (.borrowUse h k) cs
  | consumeUse {h hNew k cs} : LinPath k cs → LinPath (.consumeUse h hNew k) (h :: cs)
  | iteLeft {t f cs} : LinPath t cs → LinPath (.ite t f) cs
  | iteRight {t f cs} : LinPath f cs → LinPath (.ite t f) cs
  | anyLeft {a b cs} : LinPath a cs → LinPath (.any a b) cs
  | anyRight {a b cs} : LinPath b cs → LinPath (.any a b) cs

private theorem linearity_invariant
    {live borrowed consumed : List Nat} {step : LinStep}
    (hc : LinCheck live borrowed consumed step) :
    ∀ {cs}, LinPath step cs →
      live.Nodup →
      (∀ x, x ∈ live → x ∉ borrowed) →
      (∀ x, x ∈ live → x ∉ consumed) →
      cs.Nodup ∧ (∀ x ∈ cs, x ∉ borrowed) ∧ (∀ x ∈ cs, x ∉ consumed) := by
  induction hc with
  | yield _ =>
    intro cs hp _ _ _
    cases hp
    exact ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | borrowUse _ _ ih =>
    intro cs hp hnd hdisB hdisC
    cases hp with
    | borrowUse hp' => exact ih hp' hnd hdisB hdisC
  | @consumeUse live borrowed consumed h hNew k hmem hnewL hnewB hnewC _ ih =>
    intro cs hp hnd hdisB hdisC
    cases hp with
    | consumeUse hp' =>
      have hne : hNew ≠ h := fun heq => hnewL (heq ▸ hmem)
      have hnd' : (hNew :: removeFirst h live).Nodup :=
        List.nodup_cons.mpr ⟨fun hm => hnewL (mem_removeFirst_imp hm), nodup_removeFirst hnd⟩
      have hdisB' : ∀ x, x ∈ hNew :: removeFirst h live → x ∉ borrowed := by
        intro x hx
        cases hx with
        | head => exact hnewB
        | tail _ hm => exact hdisB x (mem_removeFirst_imp hm)
      have hdisC' : ∀ x, x ∈ hNew :: removeFirst h live → x ∉ h :: consumed := by
        intro x hx hm
        cases hx with
        | head =>
          cases hm with
          | head => exact hne rfl
          | tail _ hmc => exact hnewC hmc
        | tail _ hml =>
          cases hm with
          | head => exact not_mem_removeFirst_of_nodup hnd hml
          | tail _ hmc => exact hdisC x (mem_removeFirst_imp hml) hmc
      rcases ih hp' hnd' hdisB' hdisC' with ⟨hcs_nd, hcsB, hcsC⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hmem_cs => hcsC h hmem_cs List.mem_cons_self, hcs_nd⟩, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact hdisB h hmem
        | tail _ hm => exact hcsB x hm
      · intro x hx
        cases hx with
        | head => exact hdisC h hmem
        | tail _ hm => exact fun hmc => hcsC x hm (List.mem_cons_of_mem h hmc)
  | ite _ _ iht ihf =>
    intro cs hp hnd hdisB hdisC
    cases hp with
    | iteLeft hp' => exact iht hp' hnd hdisB hdisC
    | iteRight hp' => exact ihf hp' hnd hdisB hdisC
  | any _ _ iha ihb =>
    intro cs hp hnd hdisB hdisC
    cases hp with
    | anyLeft hp' => exact iha hp' hnd hdisB hdisC
    | anyRight hp' => exact ihb hp' hnd hdisB hdisC

/-- **Linearity No-Double-Consume & Borrow-Protection Theorem (`linearity_no_double_consume`):**
    For any statically linear action starting with disjoint owned (`live`) and `&self` (`borrowed`)
    trait handles, NO execution path ever consumes the same handle twice or consumes a borrowed
    handle! -/
theorem linearity_no_double_consume
    {live borrowed : List Nat} {step : LinStep}
    (hc : LinCheck live borrowed [] step)
    (hnd : live.Nodup) (hdisB : ∀ x, x ∈ live → x ∉ borrowed)
    {cs : List Nat} (hp : LinPath step cs) :
    cs.Nodup ∧ (∀ x ∈ cs, x ∉ borrowed) := by
  have h := linearity_invariant hc hp hnd hdisB (fun _ _ hm => nomatch hm)
  exact ⟨h.1, h.2.1⟩

/-! ### Part 2: Inter-Procedural Commit Rule Soundness (`check_commit_rules`) -/

/-- Inter-procedural action step AST modeling `crates/spock_types/src/lower/traits.rs`:
    - `yield`: always succeeds (produces a successor state).
    - `stop`: guard failure (`require` / empty `any {}`, produces 0 successors).
    - `oneOfSet nonEmpty k`: chooses from a runtime set; if `nonEmpty = false`, stops!
    - `ite cond t f` / `any a b`: control-flow branching.
    - `bind callee isOpaqueEffect k`: invokes action `callee` (marking `isOpaqueEffect = true`
      for direct `self`-consuming opaque trait calls), then continues with `k`. -/
inductive EffectStep where
  | yield
  | stop
  | oneOfSet (nonEmpty : Bool) (thenStep : EffectStep)
  | ite (cond : Bool) (t f : EffectStep)
  | any (a b : EffectStep)
  | bind (callee : Nat) (isOpaqueEffect : Bool) (thenStep : EffectStep)

/-- A program is a table mapping each `ActionId` (`Nat`) to its `EffectStep` body. -/
abbrev ActionProg := Nat → EffectStep

/-- Static syntactic predicates matching `step_directly_can_stop` & `visit` in `traits.rs`. -/
def EffectStep.directlyCanStop : EffectStep → Bool
  | .yield          => false
  | .stop           => true
  | .oneOfSet _ _   => true
  | .ite _ t f      => t.directlyCanStop || f.directlyCanStop
  | .any a b        => a.directlyCanStop || b.directlyCanStop
  | .bind _ _ k     => k.directlyCanStop

def EffectStep.directlyPerformsEffect : EffectStep → Bool
  | .yield          => false
  | .stop           => false
  | .oneOfSet _ k   => k.directlyPerformsEffect
  | .ite _ t f      => t.directlyPerformsEffect || f.directlyPerformsEffect
  | .any a b        => a.directlyPerformsEffect || b.directlyPerformsEffect
  | .bind _ eff k   => eff || k.directlyPerformsEffect

def EffectStep.callsAction (target : Nat) : EffectStep → Bool
  | .yield          => false
  | .stop           => false
  | .oneOfSet _ k   => k.callsAction target
  | .ite _ t f      => t.callsAction target || f.callsAction target
  | .any a b        => a.callsAction target || b.callsAction target
  | .bind c _ k     => decide (c = target) || k.callsAction target

/-- Fixed-point closure of `canStop` matching step 2 of `check_commit_rules` in `traits.rs`. -/
structure CanStopClosed (prog : ActionProg) (canStop : Nat → Bool) : Prop where
  direct : ∀ a, (prog a).directlyCanStop = true → canStop a = true
  trans  : ∀ a c, (prog a).callsAction c = true → canStop c = true → canStop a = true

/-- Fixed-point closure of `performsEffect` matching step 1 of `check_commit_rules` in `traits.rs`. -/
structure PerformsEffectClosed (prog : ActionProg) (performsEffect : Nat → Bool) : Prop where
  direct : ∀ a, (prog a).directlyPerformsEffect = true → performsEffect a = true
  trans  : ∀ a c, (prog a).callsAction c = true → performsEffect c = true → performsEffect a = true

/-- Static commit-rule checker matching `check_commit_step` in `crates/spock_types/src/lower/traits.rs`:
    once `committed = true`, no `stop`, no `oneOfSet`, and no `bind` to a `canStop` callee is allowed! -/
def CommitStepOk (performsEffect canStop : Nat → Bool) : Bool → EffectStep → Prop
  | _, .yield => True
  | committed, .stop => committed = false
  | committed, .oneOfSet _ k =>
      committed = false ∧ CommitStepOk performsEffect canStop false k
  | committed, .ite _ t f =>
      CommitStepOk performsEffect canStop committed t ∧
      CommitStepOk performsEffect canStop committed f
  | committed, .any a b =>
      CommitStepOk performsEffect canStop committed a ∧
      CommitStepOk performsEffect canStop committed b
  | committed, .bind callee isEff k =>
      (committed = true → canStop callee = false) ∧
      CommitStepOk performsEffect canStop (committed || isEff || performsEffect callee) k

/-- Operational predicate: `step` can stop/fail within `fuel` call depth (either directly
    via `stop` / empty `oneOfSet`, or inside a callee, or in its continuation). -/
def StepCanStop (prog : ActionProg) : Nat → EffectStep → Prop
  | 0, _ => False
  | _ + 1, .yield => False
  | _ + 1, .stop => True
  | n + 1, .oneOfSet nonEmpty k => nonEmpty = false ∨ StepCanStop prog (n + 1) k
  | n + 1, .ite _ t f => StepCanStop prog (n + 1) t ∨ StepCanStop prog (n + 1) f
  | n + 1, .any a b => StepCanStop prog (n + 1) a ∨ StepCanStop prog (n + 1) b
  | n + 1, .bind callee _ k => StepCanStop prog n (prog callee) ∨ StepCanStop prog (n + 1) k

/-- Operational predicate: `step` can execute a direct or transitive opaque trait effect
    within `fuel` call depth. -/
def StepPerformsEffect (prog : ActionProg) : Nat → EffectStep → Prop
  | 0, _ => False
  | _ + 1, .yield => False
  | _ + 1, .stop => False
  | n + 1, .oneOfSet _ k => StepPerformsEffect prog (n + 1) k
  | n + 1, .ite _ t f => StepPerformsEffect prog (n + 1) t ∨ StepPerformsEffect prog (n + 1) f
  | n + 1, .any a b => StepPerformsEffect prog (n + 1) a ∨ StepPerformsEffect prog (n + 1) b
  | n + 1, .bind callee isEff k =>
      isEff = true ∨ StepPerformsEffect prog n (prog callee) ∨ StepPerformsEffect prog (n + 1) k

/-- Operational commit violation: starting with commit state `committed`, executing `step`
    (within `fuel` call depth) encounters a failure (`stop` or empty `oneOfSet`) AFTER a
    consuming opaque trait effect has been performed! -/
def CanFailAfterCommit (prog : ActionProg) : Nat → Bool → EffectStep → Prop
  | 0, _, _ => False
  | _ + 1, _, .yield => False
  | _ + 1, committed, .stop => committed = true
  | n + 1, committed, .oneOfSet nonEmpty k =>
      (committed = true ∧ nonEmpty = false) ∨ CanFailAfterCommit prog (n + 1) committed k
  | n + 1, committed, .ite _ t f =>
      CanFailAfterCommit prog (n + 1) committed t ∨
      CanFailAfterCommit prog (n + 1) committed f
  | n + 1, committed, .any a b =>
      CanFailAfterCommit prog (n + 1) committed a ∨
      CanFailAfterCommit prog (n + 1) committed b
  | n + 1, committed, .bind callee isEff k =>
      -- Violation occurs if:
      -- (1) already committed and `callee` itself can stop, OR
      -- (2) `callee` internally fails after committing an effect, OR
      -- (3) continuation `k` fails after `committed || isEff || callee_performed_effect`!
      (committed = true ∧ StepCanStop prog n (prog callee)) ∨
      CanFailAfterCommit prog n committed (prog callee) ∨
      CanFailAfterCommit prog (n + 1) (committed || isEff) k ∨
      (StepPerformsEffect prog n (prog callee) ∧ CanFailAfterCommit prog (n + 1) true k)

private theorem canStop_step_helper {prog : ActionProg} {canStop : Nat → Bool}
    (hcl : CanStopClosed prog canStop) :
    ∀ fuel s,
      StepCanStop prog (fuel + 1) s →
      (s.directlyCanStop = true ∨ ∃ c, s.callsAction c = true ∧ canStop c = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs
    induction s with
    | yield => simp only [StepCanStop] at hs
    | stop => left; rfl
    | oneOfSet _ _ _ => left; rfl
    | ite _ t f iht ihf =>
      simp only [StepCanStop] at hs
      rcases hs with ht | hf
      · rcases iht ht with hd | ⟨c, hc, hcs⟩
        · left; simp [EffectStep.directlyCanStop, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩
      · rcases ihf hf with hd | ⟨c, hc, hcs⟩
        · left; simp [EffectStep.directlyCanStop, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩
    | any a b iha ihb =>
      simp only [StepCanStop] at hs
      rcases hs with ha | hb
      · rcases iha ha with hd | ⟨c, hc, hcs⟩
        · left; simp [EffectStep.directlyCanStop, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩
      · rcases ihb hb with hd | ⟨c, hc, hcs⟩
        · left; simp [EffectStep.directlyCanStop, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩
    | bind callee _ k ihk =>
      simp only [StepCanStop] at hs
      rcases hs with hcal | hk
      · exact False.elim hcal
      · rcases ihk hk with hd | ⟨c, hc, hcs⟩
        · left; exact hd
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩
  | succ fuel ihFuel =>
    intro s hs
    induction s with
    | yield => simp only [StepCanStop] at hs
    | stop => left; rfl
    | oneOfSet _ _ _ => left; rfl
    | ite _ t f iht ihf =>
      simp only [StepCanStop] at hs
      rcases hs with ht | hf
      · rcases iht ht with hd | ⟨c, hc, hcs⟩
        · left; simp [EffectStep.directlyCanStop, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩
      · rcases ihf hf with hd | ⟨c, hc, hcs⟩
        · left; simp [EffectStep.directlyCanStop, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩
    | any a b iha ihb =>
      simp only [StepCanStop] at hs
      rcases hs with ha | hb
      · rcases iha ha with hd | ⟨c, hc, hcs⟩
        · left; simp [EffectStep.directlyCanStop, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩
      · rcases ihb hb with hd | ⟨c, hc, hcs⟩
        · left; simp [EffectStep.directlyCanStop, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩
    | bind callee _ k ihk =>
      simp only [StepCanStop] at hs
      rcases hs with hcal | hk
      · rcases ihFuel (prog callee) hcal with hd | ⟨c, hc, hcs⟩
        · right; exact ⟨callee, by simp [EffectStep.callsAction], hcl.direct callee hd⟩
        · right; exact ⟨callee, by simp [EffectStep.callsAction], hcl.trans callee c hc hcs⟩
      · rcases ihk hk with hd | ⟨c, hc, hcs⟩
        · left; exact hd
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hcs⟩

/-- **Soundness of Inter-Procedural `canStop` Fixed Point (`canStop_sound`):**
    If `canStop a = false`, then action `a` NEVER stops at any call depth `fuel`. -/
theorem canStop_sound {prog : ActionProg} {canStop : Nat → Bool}
    (hcl : CanStopClosed prog canStop) (fuel a : Nat)
    (hstep : StepCanStop prog fuel (prog a)) : canStop a = true := by
  cases fuel with
  | zero => simp only [StepCanStop] at hstep
  | succ n =>
    rcases canStop_step_helper hcl n (prog a) hstep with hd | ⟨c, hc, hcs⟩
    · exact hcl.direct a hd
    · exact hcl.trans a c hc hcs

private theorem performsEffect_step_helper {prog : ActionProg} {performsEffect : Nat → Bool}
    (hcl : PerformsEffectClosed prog performsEffect) :
    ∀ fuel s,
      StepPerformsEffect prog (fuel + 1) s →
      (s.directlyPerformsEffect = true ∨ ∃ c, s.callsAction c = true ∧ performsEffect c = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs
    induction s with
    | yield => simp only [StepPerformsEffect] at hs
    | stop => simp only [StepPerformsEffect] at hs
    | oneOfSet _ k ihk => simp only [StepPerformsEffect] at hs; exact ihk hs
    | ite _ t f iht ihf =>
      simp only [StepPerformsEffect] at hs
      rcases hs with ht | hf
      · rcases iht ht with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩
      · rcases ihf hf with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩
    | any a b iha ihb =>
      simp only [StepPerformsEffect] at hs
      rcases hs with ha | hb
      · rcases iha ha with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩
      · rcases ihb hb with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩
    | bind callee isEff k ihk =>
      simp only [StepPerformsEffect] at hs
      rcases hs with heff | hcal | hk
      · left; simp [EffectStep.directlyPerformsEffect, heff]
      · exact False.elim hcal
      · rcases ihk hk with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩
  | succ fuel ihFuel =>
    intro s hs
    induction s with
    | yield => simp only [StepPerformsEffect] at hs
    | stop => simp only [StepPerformsEffect] at hs
    | oneOfSet _ k ihk => simp only [StepPerformsEffect] at hs; exact ihk hs
    | ite _ t f iht ihf =>
      simp only [StepPerformsEffect] at hs
      rcases hs with ht | hf
      · rcases iht ht with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩
      · rcases ihf hf with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩
    | any a b iha ihb =>
      simp only [StepPerformsEffect] at hs
      rcases hs with ha | hb
      · rcases iha ha with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩
      · rcases ihb hb with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩
    | bind callee isEff k ihk =>
      simp only [StepPerformsEffect] at hs
      rcases hs with heff | hcal | hk
      · left; simp [EffectStep.directlyPerformsEffect, heff]
      · rcases ihFuel (prog callee) hcal with hd | ⟨c, hc, hpe⟩
        · right; exact ⟨callee, by simp [EffectStep.callsAction], hcl.direct callee hd⟩
        · right; exact ⟨callee, by simp [EffectStep.callsAction], hcl.trans callee c hc hpe⟩
      · rcases ihk hk with hd | ⟨c, hc, hpe⟩
        · left; simp [EffectStep.directlyPerformsEffect, hd]
        · right; exact ⟨c, by simp [EffectStep.callsAction, hc], hpe⟩

/-- **Soundness of Inter-Procedural `performsEffect` Fixed Point (`performsEffect_sound`):**
    If `performsEffect a = false`, then action `a` NEVER performs a direct or transitive
    consuming opaque trait effect at any call depth `fuel`. -/
theorem performsEffect_sound {prog : ActionProg} {performsEffect : Nat → Bool}
    (hcl : PerformsEffectClosed prog performsEffect) (fuel a : Nat)
    (heff : StepPerformsEffect prog fuel (prog a)) : performsEffect a = true := by
  cases fuel with
  | zero => simp only [StepPerformsEffect] at heff
  | succ n =>
    rcases performsEffect_step_helper hcl n (prog a) heff with hd | ⟨c, hc, hpe⟩
    · exact hcl.direct a hd
    · exact hcl.trans a c hc hpe

private theorem commitStepOk_mono {pe cs : Nat → Bool} {s : EffectStep} :
    CommitStepOk pe cs true s → CommitStepOk pe cs false s := by
  induction s with
  | yield => intro _; trivial
  | stop => intro h; cases h
  | oneOfSet _ _ _ => intro h; cases h.1
  | ite _ t f iht ihf => intro ⟨ht, hf⟩; exact ⟨iht ht, ihf hf⟩
  | any a b iha ihb => intro ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
  | bind callee isEff k ihk =>
    intro ⟨_, hk⟩
    refine ⟨(fun h => by cases h), ?_⟩
    cases isEff <;> cases hpe : pe callee
    · exact ihk hk
    · simpa [hpe] using hk
    · simpa [hpe] using hk
    · simpa [hpe] using hk

private theorem canFailAfterCommit_imp_canStop {prog : ActionProg} :
    ∀ fuel committed s, CanFailAfterCommit prog fuel committed s → StepCanStop prog fuel s := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp only [CanFailAfterCommit] at h
  | succ n ih =>
    intro committed s h
    induction s generalizing committed with
    | yield => simp only [CanFailAfterCommit] at h
    | stop => simp only [StepCanStop]
    | oneOfSet nonEmpty k ihk =>
      simp only [CanFailAfterCommit] at h
      simp only [StepCanStop]
      rcases h with ⟨_, hne⟩ | hk
      · exact Or.inl hne
      · exact Or.inr (ihk committed hk)
    | ite _ t f iht ihf =>
      simp only [CanFailAfterCommit] at h
      simp only [StepCanStop]
      rcases h with ht | hf
      · exact Or.inl (iht committed ht)
      · exact Or.inr (ihf committed hf)
    | any a b iha ihb =>
      simp only [CanFailAfterCommit] at h
      simp only [StepCanStop]
      rcases h with ha | hb
      · exact Or.inl (iha committed ha)
      · exact Or.inr (ihb committed hb)
    | bind callee isEff k ihk =>
      simp only [CanFailAfterCommit] at h
      simp only [StepCanStop]
      rcases h with ⟨_, hcal⟩ | hcalFail | hk1 | ⟨_, hk2⟩
      · exact Or.inl hcal
      · exact Or.inl (ih committed (prog callee) hcalFail)
      · exact Or.inr (ihk (committed || isEff) hk1)
      · exact Or.inr (ihk true hk2)

private theorem commit_rule_sound_step {prog : ActionProg} {pe cs : Nat → Bool}
    (hpe : PerformsEffectClosed prog pe) (hcs : CanStopClosed prog cs)
    (hAll : ∀ a, CommitStepOk pe cs false (prog a)) :
    ∀ fuel committed s,
      CommitStepOk pe cs committed s →
      ¬ CanFailAfterCommit prog fuel committed s := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp only [CanFailAfterCommit] at h
  | succ n ihFuel =>
    intro committed s hok hfail
    induction s generalizing committed with
    | yield => simp only [CanFailAfterCommit] at hfail
    | stop =>
      simp only [CommitStepOk] at hok
      simp only [CanFailAfterCommit] at hfail
      rw [hok] at hfail; cases hfail
    | oneOfSet nonEmpty k ihk =>
      simp only [CanFailAfterCommit] at hfail
      rcases hok with ⟨hcomm, hk⟩
      rcases hfail with ⟨hct, _⟩ | hkf
      · rw [hcomm] at hct; cases hct
      · rw [hcomm] at hkf; exact ihk false hk hkf
    | ite _ t f iht ihf =>
      simp only [CanFailAfterCommit] at hfail
      rcases hfail with ht | hf
      · exact iht committed hok.1 ht
      · exact ihf committed hok.2 hf
    | any a b iha ihb =>
      simp only [CanFailAfterCommit] at hfail
      rcases hfail with ha | hb
      · exact iha committed hok.1 ha
      · exact ihb committed hok.2 hb
    | bind callee isEff k ihk =>
      simp only [CanFailAfterCommit] at hfail
      rcases hok with ⟨hnoStop, hk⟩
      rcases hfail with ⟨hct, hcalStop⟩ | hcalFail | hkFail | ⟨hcalEff, hkFailTrue⟩
      · have htrue : cs callee = true := canStop_sound hcs n callee hcalStop
        have hfalse : cs callee = false := hnoStop hct
        rw [htrue] at hfalse; cases hfalse
      · cases committed
        · exact ihFuel false (prog callee) (hAll callee) hcalFail
        · have hcalStop : StepCanStop prog n (prog callee) :=
            canFailAfterCommit_imp_canStop n true (prog callee) hcalFail
          have htrue : cs callee = true := canStop_sound hcs n callee hcalStop
          have hfalse : cs callee = false := hnoStop rfl
          rw [htrue] at hfalse; cases hfalse
      · cases hcb : (committed || isEff)
        · cases hpec : pe callee
          · simp only [hcb, hpec, Bool.false_or] at hk
            exact ihk false hk (by simpa [hcb] using hkFail)
          · simp only [hcb, hpec, Bool.false_or] at hk
            exact ihk false (commitStepOk_mono hk) (by simpa [hcb] using hkFail)
        · simp only [hcb, Bool.true_or] at hk
          exact ihk true hk (by simpa [hcb] using hkFail)
      · have hpec : pe callee = true := performsEffect_sound hpe n callee hcalEff
        have hkTrue : CommitStepOk pe cs true k := by
          simpa [hpec, Bool.or_true] using hk
        exact ihk true hkTrue hkFailTrue

/-- **Inter-Procedural Commit Rule Soundness (`commit_rule_sound`):**
    If every action in `prog` passes Spock's inter-procedural commit rule (`CommitStepOk` with
    closed `performsEffect` and `canStop`), then NO action at ANY call depth can EVER fail
    (`stop`, empty `one_of`, or stopping helper) after performing a direct or transitive
    `self`-consuming opaque trait action! -/
theorem commit_rule_sound {prog : ActionProg} {pe cs : Nat → Bool}
    (hpe : PerformsEffectClosed prog pe) (hcs : CanStopClosed prog cs)
    (hAll : ∀ a, CommitStepOk pe cs false (prog a))
    (fuel a : Nat) :
    ¬ CanFailAfterCommit prog fuel false (prog a) :=
  commit_rule_sound_step hpe hcs hAll fuel false (prog a) (hAll a)

/-- **Commit Rule Necessity Witness (`commit_rule_necessary_counterexample`):**
    A caller that executes a consuming opaque trait call (`bind 1 true stop`) followed by a
    failing `require` (`stop`) violates `CanFailAfterCommit` and is statically rejected by
    `CommitStepOk` under ANY closed `(pe, cs)`. -/
theorem commit_rule_necessary_counterexample :
    let prog : ActionProg := fun
      | 0 => .bind 1 true .stop
      | _ => .yield
    CanFailAfterCommit prog 2 false (prog 0) ∧
    (∀ pe cs, ¬ CommitStepOk pe cs false (prog 0)) := by
  intro prog
  refine ⟨?_, ?_⟩
  · -- `bind 1 true stop` commits (`false || true = true`) then hits `stop`!
    simp only [prog, CanFailAfterCommit, Bool.false_or]
    right; right; left
    trivial
  · intro pe cs ⟨_, hstop⟩
    simp only [Bool.false_or, Bool.true_or, CommitStepOk] at hstop
    cases hstop

/-! ### Part 3: SROA `FieldMap` Flattening / Unflattening Bijection (`sroa.rs`) -/

/-- Exact recursive `FieldMap` from `crates/spock_ir/src/sroa.rs`:
    either a leaf flat-field index, or a nested struct whose fields map recursively. -/
inductive FieldMap where
  | leaf (flatIdx : Nat)
  | struct (fields : List FieldMap)

/-- Nested state/field value matching `FieldMap` (`scalar` for leaf, `record` for struct). -/
inductive SroaVal (V : Type) where
  | scalar (v : V)
  | record (fields : List (SroaVal V))

/-- All flat field indices referenced by a `FieldMap`, in left-to-right order. -/
def FieldMap.leaves : FieldMap → List Nat
  | .leaf i      => [i]
  | .struct fms  => leavesList fms
where
  leavesList : List FieldMap → List Nat
    | []       => []
    | fm :: rs => fm.leaves ++ leavesList rs

mutual
/-- Shape conformance: a `SroaVal V` matches a `FieldMap`. -/
inductive MatchesShape {V : Type} : FieldMap → SroaVal V → Prop where
  | leaf {i v} : MatchesShape (.leaf i) (.scalar v)
  | struct {fms vs} :
      MatchesShapeList fms vs →
      MatchesShape (.struct fms) (.record vs)

inductive MatchesShapeList {V : Type} : List FieldMap → List (SroaVal V) → Prop where
  | nil : MatchesShapeList [] []
  | cons {fm fms v vs} :
      MatchesShape fm v →
      MatchesShapeList fms vs →
      MatchesShapeList (fm :: fms) (v :: vs)
end

/-- Exact reconstruction `unflatten_one` from `crates/spock_ir/src/sroa.rs`. -/
def unflattenOne {V : Type} (flat : Nat → V) : FieldMap → SroaVal V
  | .leaf i     => .scalar (flat i)
  | .struct fms => .record (unflattenList flat fms)
where
  unflattenList (flat : Nat → V) : List FieldMap → List (SroaVal V)
    | []       => []
    | fm :: rs => unflattenOne flat fm :: unflattenList flat rs

/-- Flattens a nested `SroaVal V` into flat array `base : Nat → V` according to `FieldMap`. -/
def flattenInto {V : Type} : FieldMap → SroaVal V → (Nat → V) → (Nat → V)
  | .leaf i, .scalar v, base => fun j => if j = i then v else base j
  | .struct fms, .record vs, base => flattenList fms vs base
  | _, _, base => base
where
  flattenList : List FieldMap → List (SroaVal V) → (Nat → V) → (Nat → V)
    | [], _, base => base
    | _, [], base => base
    | fm :: fms, v :: vs, base => flattenList fms vs (flattenInto fm v base)

private theorem flattenInto_agrees_outside {V : Type} :
    ∀ (fm : FieldMap) (v : SroaVal V) (base : Nat → V) (j : Nat),
      j ∉ fm.leaves → flattenInto fm v base j = base j
  | .leaf i, .scalar val, base, j, hj => by
    have hne : j ≠ i := fun heq => hj (heq ▸ List.mem_cons_self)
    simp [flattenInto, hne]
  | .leaf _, .record _, _, _, _ => rfl
  | .struct _, .scalar _, _, _, _ => rfl
  | .struct fms, .record vs, base, j, hj => by
    simp only [FieldMap.leaves] at hj
    exact flattenList_agrees_outside fms vs base j hj
where
  flattenList_agrees_outside :
      ∀ (fms : List FieldMap) (vs : List (SroaVal V)) (base : Nat → V) (j : Nat),
        j ∉ FieldMap.leaves.leavesList fms → flattenInto.flattenList fms vs base j = base j
    | [], _, _, _, _ => rfl
    | _ :: _, [], _, _, _ => rfl
    | fm :: fms, v :: vs, base, j, hj => by
      simp only [FieldMap.leaves.leavesList, List.mem_append, not_or] at hj
      simp only [flattenInto.flattenList]
      rw [flattenList_agrees_outside fms vs (flattenInto fm v base) j hj.2]
      exact flattenInto_agrees_outside fm v base j hj.1

private theorem unflattenOne_congr {V : Type} :
    ∀ (fm : FieldMap) (f₁ f₂ : Nat → V),
      (∀ i ∈ fm.leaves, f₁ i = f₂ i) →
      unflattenOne f₁ fm = unflattenOne f₂ fm
  | .leaf i, f₁, f₂, h => by
    simp only [unflattenOne]
    exact congrArg SroaVal.scalar (h i List.mem_cons_self)
  | .struct fms, f₁, f₂, h => by
    simp only [unflattenOne]
    simp only [FieldMap.leaves] at h
    exact congrArg SroaVal.record (unflattenList_congr fms f₁ f₂ h)
where
  unflattenList_congr :
      ∀ (fms : List FieldMap) (f₁ f₂ : Nat → V),
        (∀ i ∈ FieldMap.leaves.leavesList fms, f₁ i = f₂ i) →
        unflattenOne.unflattenList f₁ fms = unflattenOne.unflattenList f₂ fms
    | [], _, _, _ => rfl
    | fm :: fms, f₁, f₂, h => by
      simp only [unflattenOne.unflattenList]
      congr 1
      · exact unflattenOne_congr fm f₁ f₂ (fun i hi => h i (List.mem_append_left _ hi))
      · exact unflattenList_congr fms f₁ f₂ (fun i hi => h i (List.mem_append_right _ hi))

private theorem nodup_append_split {α : Type} {xs ys : List α} (h : (xs ++ ys).Nodup) :
    xs.Nodup ∧ ys.Nodup ∧ (∀ x, x ∈ xs → x ∉ ys) := by
  induction xs with
  | nil => exact ⟨List.nodup_nil, h, fun _ hm => nomatch hm⟩
  | cons a as ih =>
    simp only [List.cons_append] at h
    rcases List.nodup_cons.mp h with ⟨ha_not, hrest⟩
    simp only [List.mem_append, not_or] at ha_not
    rcases ih hrest with ⟨has_nd, hys_nd, hdis⟩
    refine ⟨List.nodup_cons.mpr ⟨ha_not.1, has_nd⟩, hys_nd, ?_⟩
    intro x hx
    cases hx with
    | head => exact ha_not.2
    | tail _ hm => exact hdis x hm

/-- **SROA Round-Trip 1 (`sroa_unflatten_flatten_eq`):**
    For any disjoint `FieldMap` (`fm.leaves.Nodup`) and shape-conforming nested state `v`,
    flattening `v` and then unflattening via `UnflattenPlan::unflatten_fields` recovers `v`
    identically! -/
theorem sroa_unflatten_flatten_eq {V : Type} :
    ∀ (fm : FieldMap) (v : SroaVal V) (base : Nat → V),
      fm.leaves.Nodup →
      MatchesShape fm v →
      unflattenOne (flattenInto fm v base) fm = v
  | .leaf i, .scalar val, base, _, .leaf => by
    simp [flattenInto, unflattenOne]
  | .struct fms, .record vs, base, hnd, .struct hfor => by
    simp only [flattenInto, unflattenOne]
    simp only [FieldMap.leaves] at hnd
    exact congrArg SroaVal.record (unflattenList_flattenList fms vs base hnd hfor)
where
  unflattenList_flattenList :
      ∀ (fms : List FieldMap) (vs : List (SroaVal V)) (base : Nat → V),
        (FieldMap.leaves.leavesList fms).Nodup →
        MatchesShapeList fms vs →
        unflattenOne.unflattenList (flattenInto.flattenList fms vs base) fms = vs
    | [], [], _, _, .nil => rfl
    | fm :: fms, v :: vs, base, hnd, .cons hm hrest => by
      simp only [FieldMap.leaves.leavesList] at hnd
      rcases nodup_append_split hnd with ⟨hnd1, hnd2, hdis⟩
      simp only [flattenInto.flattenList, unflattenOne.unflattenList]
      congr 1
      · have hag : ∀ i ∈ fm.leaves,
            flattenInto.flattenList fms vs (flattenInto fm v base) i = flattenInto fm v base i :=
          fun i hi => flattenInto_agrees_outside.flattenList_agrees_outside fms vs (flattenInto fm v base) i (hdis i hi)
        rw [unflattenOne_congr fm _ _ hag]
        exact sroa_unflatten_flatten_eq fm v base hnd1 hm
      · exact unflattenList_flattenList fms vs (flattenInto fm v base) hnd2 hrest

/-- **SROA Round-Trip 2 (`sroa_flatten_unflatten_eq`):**
    Unflattening a flat array `flat` and re-flattening agrees with `flat` on every leaf index
    `i ∈ fm.leaves`! -/
theorem sroa_flatten_unflatten_eq {V : Type} :
    ∀ (fm : FieldMap) (flat base : Nat → V),
      fm.leaves.Nodup →
      ∀ i ∈ fm.leaves, flattenInto fm (unflattenOne flat fm) base i = flat i
  | .leaf k, flat, base, _, i, hi => by
    have hik : i = k := by cases hi with | head => rfl | tail _ h => cases h
    subst hik
    simp [unflattenOne, flattenInto]
  | .struct fms, flat, base, hnd, i, hi => by
    simp only [FieldMap.leaves] at hnd hi
    exact flattenList_unflattenList fms flat base hnd i hi
where
  flattenList_unflattenList :
      ∀ (fms : List FieldMap) (flat base : Nat → V),
        (FieldMap.leaves.leavesList fms).Nodup →
        ∀ i ∈ FieldMap.leaves.leavesList fms,
          flattenInto.flattenList fms (unflattenOne.unflattenList flat fms) base i = flat i
    | [], _, _, _, _, hi => nomatch hi
    | fm :: fms, flat, base, hnd, i, hi => by
      simp only [FieldMap.leaves.leavesList] at hnd hi
      rcases nodup_append_split hnd with ⟨hnd1, hnd2, hdis⟩
      simp only [unflattenOne.unflattenList, flattenInto.flattenList]
      rcases List.mem_append.mp hi with hi1 | hi2
      · rw [flattenInto_agrees_outside.flattenList_agrees_outside fms _ _ i (hdis i hi1)]
        exact sroa_flatten_unflatten_eq fm flat base hnd1 i hi1
      · exact flattenList_unflattenList fms flat (flattenInto fm (unflattenOne flat fm) base) hnd2 i hi2

/-! ### Part 4: SROA Exact State-Space & Trace Bisimulation Preservation -/

/-- A state-space isomorphism `φ : S → F`, `ψ : F → S` (instantiated by SROA's
    `flatten` / `unflatten` bijection). -/
structure StateIso (S F : Type) where
  toFlat   : S → F
  fromFlat : F → S
  left_inv  : ∀ s, fromFlat (toFlat s) = s
  right_inv : ∀ f, toFlat (fromFlat f) = f

/-- Reconstruction always produces the record shape specified by the layout. -/
theorem unflattenOne_matchesShape {V : Type} (flat : Nat → V) :
    ∀ fm, MatchesShape fm (unflattenOne flat fm)
  | .leaf _ => .leaf
  | .struct fms => .struct (go fms)
where
  go : ∀ fms, MatchesShapeList fms (unflattenOne.unflattenList flat fms)
    | [] => .nil
    | fm :: fms => .cons (unflattenOne_matchesShape flat fm) (go fms)

/-- A layout with distinct leaves gives a genuine state isomorphism. Use a
fixed padding value at each unused index, since reconstruction cannot recover
arbitrary data stored outside the leaves. -/
def sroaStateIso {V : Type} (fm : FieldMap) (base : Nat → V) (hnd : fm.leaves.Nodup) :
    StateIso {v : SroaVal V // MatchesShape fm v}
             {flat : Nat → V // ∀ i, i ∉ fm.leaves → flat i = base i} where
  toFlat v := ⟨flattenInto fm v.val base, flattenInto_agrees_outside fm v.val base⟩
  fromFlat f := ⟨unflattenOne f.val fm, unflattenOne_matchesShape f.val fm⟩
  left_inv v := _root_.Subtype.ext (sroa_unflatten_flatten_eq fm v.val base hnd v.property)
  right_inv f := by
    apply _root_.Subtype.ext
    funext i
    by_cases hi : i ∈ fm.leaves
    · exact sroa_flatten_unflatten_eq fm f.val base hnd i hi
    · exact (flattenInto_agrees_outside fm (unflattenOne f.val fm) base i hi).trans
        (f.property i hi).symm

/-- Flat transition system induced by transport along `iso : StateIso S F`. -/
def transportSystem {S F : Type} (iso : StateIso S F) (M : TransitionSystem S) :
    TransitionSystem F where
  init f    := M.init (iso.fromFlat f)
  next f f' := M.next (iso.fromFlat f) (iso.fromFlat f')

/-- Transport a `TemporalFormula S` to `TemporalFormula F` along `iso`. -/
def transportFormula {S F : Type} (iso : StateIso S F) :
    TemporalFormula S → TemporalFormula F
  | .state P            => .state (fun f => P (iso.fromFlat f))
  | .neg φ              => .neg (transportFormula iso φ)
  | .and φ ψ            => .and (transportFormula iso φ) (transportFormula iso ψ)
  | .or φ ψ             => .or (transportFormula iso φ) (transportFormula iso ψ)
  | .always φ           => .always (transportFormula iso φ)
  | .eventually φ       => .eventually (transportFormula iso φ)
  | .leadsTo φ ψ        => .leadsTo (transportFormula iso φ) (transportFormula iso ψ)
  | .alwaysStep A ψ     => .alwaysStep (fun f f' => A (iso.fromFlat f) (iso.fromFlat f')) (transportFormula iso ψ)
  | .eventuallyStep A ψ => .eventuallyStep (fun f f' => A (iso.fromFlat f) (iso.fromFlat f')) (transportFormula iso ψ)

/-- **SROA Exact `k`-Step Reachability Bijection (`sroa_k_step_reach_iff`):**
    A state `s` is reachable at BFS depth `k` in `M` **iff** `iso.toFlat s` is reachable at
    BFS depth `k` in the flattened system `transportSystem iso M`. -/
theorem sroa_k_step_reach_iff {S F : Type} (iso : StateIso S F) (M : TransitionSystem S) :
    ∀ k s, ReachAt M k s ↔ ReachAt (transportSystem iso M) k (iso.toFlat s) := by
  intro k
  induction k with
  | zero =>
    intro s
    constructor
    · intro h; cases h with
      | zero hi => exact .zero (by simpa [transportSystem, iso.left_inv] using hi)
    · intro h; cases h with
      | zero hi => exact .zero (by simpa [transportSystem, iso.left_inv] using hi)
  | succ k ih =>
    intro s'
    constructor
    · intro h; cases h with
      | @succ _ s _ hr hstep =>
        exact .succ ((ih s).mp hr) (by simpa [transportSystem, iso.left_inv] using hstep)
    · intro h; cases h with
      | @succ _ f _ hr hstep =>
        have hr' : ReachAt M k (iso.fromFlat f) := (ih (iso.fromFlat f)).mpr (by rwa [iso.right_inv])
        exact .succ hr' (by simpa [transportSystem, iso.left_inv] using hstep)

/-- **SROA Exact Safety & Deadlock Equivalence (`sroa_safety_deadlock_iff`):**
    Flattening preserves exact safety invariants, shortest violation depth, and deadlocks. -/
theorem sroa_safety_deadlock_iff {S F : Type} (iso : StateIso S F)
    (M : TransitionSystem S) (Inv Term : S → Prop) :
    let MF := transportSystem iso M
    let InvF : F → Prop := fun f => Inv (iso.fromFlat f)
    let TermF : F → Prop := fun f => Term (iso.fromFlat f)
    (∀ k, (∃ s, ReachAt M k s ∧ ¬ Inv s) ↔ (∃ f, ReachAt MF k f ∧ ¬ InvF f)) ∧
    (∀ k, (∃ s, ReachAt M k s ∧ IsDeadlock M Term s) ↔
          (∃ f, ReachAt MF k f ∧ IsDeadlock MF TermF f)) := by
  intro MF InvF TermF
  have hdl : ∀ s, IsDeadlock M Term s ↔ IsDeadlock MF TermF (iso.toFlat s) := by
    intro s
    unfold IsDeadlock
    constructor
    · rintro ⟨hno, hnt⟩
      refine ⟨fun f' hf => hno (iso.fromFlat f') (by simpa [MF, transportSystem, iso.left_inv] using hf), ?_⟩
      simpa [TermF, iso.left_inv] using hnt
    · rintro ⟨hno, hnt⟩
      refine ⟨fun s' hs => hno (iso.toFlat s') (by simpa [MF, transportSystem, iso.left_inv] using hs), ?_⟩
      simpa [TermF, iso.left_inv] using hnt
  refine ⟨fun k => ?_, fun k => ?_⟩
  · constructor
    · rintro ⟨s, hr, hni⟩
      exact ⟨iso.toFlat s, (sroa_k_step_reach_iff iso M k s).mp hr, by simpa [InvF, iso.left_inv] using hni⟩
    · rintro ⟨f, hr, hni⟩
      refine ⟨iso.fromFlat f, (sroa_k_step_reach_iff iso M k (iso.fromFlat f)).mpr ?_, hni⟩
      rwa [iso.right_inv]
  · constructor
    · rintro ⟨s, hr, hd⟩
      exact ⟨iso.toFlat s, (sroa_k_step_reach_iff iso M k s).mp hr, (hdl s).mp hd⟩
    · rintro ⟨f, hr, hd⟩
      refine ⟨iso.fromFlat f, (sroa_k_step_reach_iff iso M k (iso.fromFlat f)).mpr (by rwa [iso.right_inv]), ?_⟩
      exact (hdl (iso.fromFlat f)).mpr (by rwa [iso.right_inv])

/-- **SROA Full Temporal Logic Preservation (`sroa_temporal_iff`):**
    Flattening preserves satisfaction of EVERY `TemporalFormula` (including `alwaysStep` and
    `eventuallyStep`!) on every behavior `σ`. -/
theorem sroa_temporal_iff {S F : Type} (iso : StateIso S F) :
    ∀ (φ : TemporalFormula S) (σ : Behavior S),
      Satisfies σ φ ↔ Satisfies (fun i => iso.toFlat (σ i)) (transportFormula iso φ) := by
  intro φ
  induction φ with
  | state P =>
    intro σ
    simp [transportFormula, Satisfies, iso.left_inv]
  | neg φ ih =>
    intro σ; exact not_congr (ih σ)
  | and φ ψ ih₁ ih₂ =>
    intro σ; exact and_congr (ih₁ σ) (ih₂ σ)
  | or φ ψ ih₁ ih₂ =>
    intro σ; exact or_congr (ih₁ σ) (ih₂ σ)
  | always φ ih =>
    intro σ
    simp only [transportFormula, Satisfies]
    exact forall_congr' (fun k => ih (σ.drop k))
  | eventually φ ih =>
    intro σ
    simp only [transportFormula, Satisfies]
    exact exists_congr (fun k => ih (σ.drop k))
  | leadsTo φ ψ ih₁ ih₂ =>
    intro σ
    simp only [transportFormula, Satisfies]
    exact forall_congr' (fun k =>
      imp_congr (ih₁ (σ.drop k)) (exists_congr (fun m => and_congr Iff.rfl (ih₂ (σ.drop m)))))
  | alwaysStep A ψ ih =>
    intro σ
    simp only [transportFormula, Satisfies, StepOrStutter, iso.left_inv]
    refine forall_congr' (fun k => or_congr (or_congr Iff.rfl ?_) (ih (σ.drop k)))
    constructor
    · intro h; exact congrArg iso.toFlat h
    · intro h; have := congrArg iso.fromFlat h; simpa [iso.left_inv] using this
  | eventuallyStep A ψ ih =>
    intro σ
    simp only [transportFormula, Satisfies, NonStutterStep, iso.left_inv]
    refine exists_congr (fun k => and_congr (and_congr Iff.rfl ?_) (ih (σ.drop k)))
    constructor
    · intro hne heq; have := congrArg iso.fromFlat heq; simp [iso.left_inv] at this; exact hne this
    · intro hne heq; exact hne (congrArg iso.toFlat heq)

/-- **SROA Fairness Preservation (`sroa_fairness_iff`):**
    Flattening preserves `WeakFair` and `StrongFair` identically for every action `A`. -/
theorem sroa_fairness_iff {S F : Type} (iso : StateIso S F)
    (A : S → S → Prop) (σ : Behavior S) :
    let AF : F → F → Prop := fun f f' => A (iso.fromFlat f) (iso.fromFlat f')
    let σF : Behavior F := fun i => iso.toFlat (σ i)
    (WeakFair A σ ↔ WeakFair AF σF) ∧ (StrongFair A σ ↔ StrongFair AF σF) := by
  intro AF σF
  have hNonStut : ∀ s s', NonStutterStep A s s' ↔ NonStutterStep AF (iso.toFlat s) (iso.toFlat s') := by
    intro s s'
    simp only [NonStutterStep, AF, iso.left_inv]
    refine and_congr Iff.rfl ⟨fun hne heq => ?_, fun hne heq => hne (congrArg iso.toFlat heq)⟩
    have := congrArg iso.fromFlat heq
    simp [iso.left_inv] at this
    exact hne this
  have hEnab : ∀ s, Enabled A s ↔ Enabled AF (iso.toFlat s) := by
    intro s
    constructor
    · rintro ⟨s', hns⟩; exact ⟨iso.toFlat s', (hNonStut s s').mp hns⟩
    · rintro ⟨f', hns⟩
      refine ⟨iso.fromFlat f', (hNonStut s (iso.fromFlat f')).mpr ?_⟩
      rwa [iso.right_inv]
  constructor
  · exact or_congr
      (forall_congr' fun k => exists_congr fun m => and_congr Iff.rfl (not_congr (hEnab (σ m))))
      (forall_congr' fun k => exists_congr fun m => and_congr Iff.rfl (hNonStut (σ m) (σ (m + 1))))
  · exact or_congr
      (exists_congr fun k => forall_congr' fun m => imp_congr Iff.rfl (not_congr (hEnab (σ m))))
      (forall_congr' fun k => exists_congr fun m => and_congr Iff.rfl (hNonStut (σ m) (σ (m + 1))))

/-- **SROA Concrete Trace Unflattening Exactness (`sroa_trace_unflatten_iff`):**
    A finite flat trace `tr` is valid in `transportSystem iso M` **iff** `tr.map iso.fromFlat`
    is a valid concrete trace in `M`. -/
theorem sroa_trace_unflatten_iff {S F : Type} (iso : StateIso S F)
    (M : TransitionSystem S) (tr : List F) :
    ValidFiniteTrace (transportSystem iso M) tr ↔
    ValidFiniteTrace M (tr.map iso.fromFlat) := by
  constructor
  · intro h
    induction h with
    | single hi => exact .single hi
    | snoc _ hstep ih =>
      simp only [List.map_append, List.map_cons, List.map_nil] at ih ⊢
      exact .snoc ih hstep
  · intro h
    have aux : ∀ trS, ValidFiniteTrace M trS →
        ∀ trF, trF.map iso.fromFlat = trS → ValidFiniteTrace (transportSystem iso M) trF := by
      intro trS hS
      induction hS with
      | single hi =>
        intro trF heq
        cases trF with
        | nil => cases heq
        | cons f0 rest =>
          cases rest with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons.injEq] at heq
            exact .single (by simp only [transportSystem]; rw [heq.1]; exact hi)
          | cons _ _ => simp at heq
      | @snoc tr0 s s' _ hstep ih =>
        intro trF heq
        have hlen : trF.length = tr0.length + 2 := by
          have := congrArg List.length heq
          simp at this
          omega
        have htrF_split : ∃ pref f1 f2, trF = pref ++ [f1, f2] := by
          cases hrev : trF.reverse with
          | nil =>
            have h1 := congrArg List.length hrev
            simp only [List.length_reverse, List.length_nil] at h1
            omega
          | cons f2 r2 =>
            cases r2 with
            | nil =>
              have h1 := congrArg List.length hrev
              simp only [List.length_reverse, List.length_cons, List.length_nil] at h1
              omega
            | cons f1 r3 =>
              refine ⟨r3.reverse, f1, f2, ?_⟩
              have := congrArg List.reverse hrev
              simp [List.reverse_reverse, List.append_assoc] at this
              exact this
        rcases htrF_split with ⟨pref, f1, f2, rfl⟩
        simp only [List.map_append, List.map_cons, List.map_nil] at heq
        have hlen_pref : (pref.map iso.fromFlat).length = tr0.length := by
          have h1 := congrArg List.length heq
          simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at h1 ⊢
          omega
        have hparts := List.append_inj heq hlen_pref
        have htail := hparts.2
        simp only [List.cons.injEq, and_true] at htail
        have hpref_eq : (pref ++ [f1]).map iso.fromFlat = tr0 ++ [s] := by
          simp [hparts.1, htail.1]
        have hprev := ih (pref ++ [f1]) hpref_eq
        exact .snoc hprev (by simp only [transportSystem, htail.1, htail.2]; exact hstep)
    exact aux (tr.map iso.fromFlat) h tr rfl

end TypedTLA
