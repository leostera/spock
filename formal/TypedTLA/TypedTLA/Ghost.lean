import TypedTLA.Temporal
import TypedTLA.COI

/-!
# Typed TLA: `#field` Ghost Fields & Non-Interference

Mechanizes Spock's `#field` ghost-field non-interference checker (`crates/spock_types/src/lower/ghost.rs`)
and ghost-field erasure / COI projection (`crates/spock_ir/src/coi.rs`):

1. **Static Taint Analysis Soundness (`ghost_taint_expr_noninterf`, `ghost_taint_check_sound`)**:
   - Models actions with `guard`, `if`, `let`, `any`, `choose`, and `yield (obs, ghost)` over
     split state `O × G` (observable non-ghost fields `O`, ghost fields `G`).
   - Proves that Spock's static taint discipline (forbidding ghost reads or tainted locals in
     guards, branches, choice domains, and observable `yield` fields while allowing them freely
     in ghost-field expressions and tainted locals) guarantees semantic non-interference:
     ghost state never influences action enabling or observable next states.
2. **Exact Safety & Deadlock Preservation (`ghost_erasure_safety_iff`, `ghost_erasure_deadlock_iff`)**:
   - Non-interfering ghost erasure preserves exact `k`-step reachability, safety invariants,
     shortest counterexample depth, and deadlocks on all non-ghost properties.
3. **Exact LTL Liveness & Fairness Preservation (`ghost_erasure_ltl_iff`, `ghost_erasure_fair_liveness_iff`)**:
   - Every concrete `NextOrStutter` behavior projects to an observable `NextOrStutter` behavior,
     and every observable `NextOrStutter` behavior lifts step-by-step to a concrete behavior
     with identical observable projection, preserving all state-only LTL properties (`□`, `◇`, `⇝`).
   - Under `NoGhostOnlyStutter` (the condition enforced by `mark_ghost_only_stutter_writes` in
     `crates/spock_ir/src/coi.rs`), `Enabled`, `WeakFair`, and `StrongFair` are also preserved
     identically, yielding exact fair liveness equivalence!
4. **Sharpness Counterexample (`ghost_only_stutter_liveness_counterexample`)**:
   - Shows why `coi.rs` must retain a ghost field that is the sole modified field of a yield
     when fairness/temporal formulas are present: flipping only a ghost field is a concrete
     non-stuttering step (`⟨A⟩`) whose observable projection is a stutter, breaking `WF(A)`.
-/

namespace TypedTLA

/-! ### Part 1: Static Ghost Taint Checker & Non-Interference Soundness (`ghost.rs`) -/

/-- Expression language over observable state `O`, ghost state `G`, and local variables `Nat → V`. -/
inductive GExpr (O G V : Type) where
  | const (v : V)
  | var (x : Nat)
  | obsRead (f : O → V)
  | ghostRead (f : O → G → V)
  | unOp (op : V → V) (e : GExpr O G V)
  | binOp (op : V → V → V) (e₁ e₂ : GExpr O G V)
  | ite (c : GExpr O G V) (isTrue : V → Bool) (t f : GExpr O G V)

/-- Big-step evaluation of `GExpr` in state `(o, g)` and local environment `env`. -/
def evalGExpr {O G V : Type} (o : O) (g : G) (env : Nat → V) : GExpr O G V → V
  | .const v        => v
  | .var x          => env x
  | .obsRead f      => f o
  | .ghostRead f    => f o g
  | .unOp op e      => op (evalGExpr o g env e)
  | .binOp op e₁ e₂ => op (evalGExpr o g env e₁) (evalGExpr o g env e₂)
  | .ite c p t f    => if p (evalGExpr o g env c) then evalGExpr o g env t else evalGExpr o g env f

/-- Static ghost-freedom predicate matching `expr_reads_ghost` in `crates/spock_types/src/lower/ghost.rs`:
    an expression is clean under taint map `taint` iff it never reads a ghost field or tainted local. -/
def GExpr.Clean {O G V : Type} (taint : Nat → Bool) : GExpr O G V → Prop
  | .const _        => True
  | .var x          => taint x = false
  | .obsRead _      => True
  | .ghostRead _    => False
  | .unOp _ e       => e.Clean taint
  | .binOp _ e₁ e₂  => e₁.Clean taint ∧ e₂.Clean taint
  | .ite c _ t f    => c.Clean taint ∧ t.Clean taint ∧ f.Clean taint

/-- Two local environments agree on all untainted locals. -/
def EnvAgreeClean {V : Type} (taint : Nat → Bool) (env₁ env₂ : Nat → V) : Prop :=
  ∀ x, taint x = false → env₁ x = env₂ x

/-- Helper: updating local `x` to `v` in an environment. -/
def envUpdate {V : Type} (env : Nat → V) (x : Nat) (v : V) : Nat → V :=
  fun y => if y = x then v else env y

/-- Helper: updating taint status of local `x`. -/
def taintUpdate (taint : Nat → Bool) (x : Nat) (b : Bool) : Nat → Bool :=
  fun y => if y = x then b else taint y

/-- **Expression Non-Interference (`ghost_taint_expr_noninterf`):**
    Any statically clean expression evaluates to the exact same value regardless of ghost state
    `g₁, g₂` and regardless of values stored in tainted locals. -/
theorem ghost_taint_expr_noninterf {O G V : Type}
    {taint : Nat → Bool} {env₁ env₂ : Nat → V} (o : O) (g₁ g₂ : G)
    (hEnv : EnvAgreeClean taint env₁ env₂) :
    ∀ e : GExpr O G V, e.Clean taint →
      evalGExpr o g₁ env₁ e = evalGExpr o g₂ env₂ e := by
  intro e hc
  induction e with
  | const v => rfl
  | var x => exact hEnv x hc
  | obsRead f => rfl
  | ghostRead _ => exact False.elim hc
  | unOp op e ih =>
    simp only [evalGExpr]
    exact congrArg op (ih hc)
  | binOp op e₁ e₂ ih₁ ih₂ =>
    simp only [evalGExpr]
    rw [ih₁ hc.1, ih₂ hc.2]
  | ite c p t f ihc iht ihf =>
    simp only [evalGExpr]
    rw [ihc hc.1, iht hc.2.1, ihf hc.2.2]

/-- Action step AST over split state `O × G`, matching Spock's `ir::Step`. -/
inductive GStep (O G V : Type) where
  | stop
  | yield (obsExpr : GExpr O G V) (toObs : V → O) (ghostExpr : GExpr O G V) (toGhost : V → G)
  | guard (cond : GExpr O G V) (isTrue : V → Bool) (thenStep : GStep O G V)
  | letBind (x : Nat) (rhs : GExpr O G V) (thenStep : GStep O G V)
  | ite (cond : GExpr O G V) (isTrue : V → Bool) (thenStep elseStep : GStep O G V)
  | any (s₁ s₂ : GStep O G V)
  | choose (x : Nat) (dom : GExpr O G V) (elems : V → List V) (thenStep : GStep O G V)

/-- Nondeterministic big-step successor relation of `GStep`. -/
inductive EvalGStep {O G V : Type} :
    O → G → (Nat → V) → GStep O G V → O × G → Prop where
  | yield {o g env oe toO ge toG} :
      EvalGStep o g env (.yield oe toO ge toG) (toO (evalGExpr o g env oe), toG (evalGExpr o g env ge))
  | guard {o g env c p s res} :
      p (evalGExpr o g env c) = true →
      EvalGStep o g env s res →
      EvalGStep o g env (.guard c p s) res
  | letBind {o g env x rhs s res} :
      EvalGStep o g (envUpdate env x (evalGExpr o g env rhs)) s res →
      EvalGStep o g env (.letBind x rhs s) res
  | iteTrue {o g env c p t f res} :
      p (evalGExpr o g env c) = true →
      EvalGStep o g env t res →
      EvalGStep o g env (.ite c p t f) res
  | iteFalse {o g env c p t f res} :
      p (evalGExpr o g env c) = false →
      EvalGStep o g env f res →
      EvalGStep o g env (.ite c p t f) res
  | anyLeft {o g env s₁ s₂ res} :
      EvalGStep o g env s₁ res →
      EvalGStep o g env (.any s₁ s₂) res
  | anyRight {o g env s₁ s₂ res} :
      EvalGStep o g env s₂ res →
      EvalGStep o g env (.any s₁ s₂) res
  | choose {o g env x dom elems s v res} :
      v ∈ elems (evalGExpr o g env dom) →
      EvalGStep o g (envUpdate env x v) s res →
      EvalGStep o g env (.choose x dom elems s) res

/-- Static non-interference discipline matching `check_step` in `crates/spock_types/src/lower/ghost.rs`:
    - `yield`: observable expression MUST be clean; ghost expression may freely read ghost state!
    - `guard` / `ite` / `choose`: condition/domain MUST be clean.
    - `letBind`: if `rhs` is clean, `x` becomes untainted; otherwise `x` is marked tainted (allowed
      only for computing ghost fields!). -/
inductive StepNonInterf {O G V : Type} : (Nat → Bool) → GStep O G V → Prop where
  | stop {taint} : StepNonInterf taint .stop
  | yield {taint oe toO ge toG} :
      oe.Clean taint →
      StepNonInterf taint (.yield oe toO ge toG)
  | guard {taint c p s} :
      c.Clean taint →
      StepNonInterf taint s →
      StepNonInterf taint (.guard c p s)
  | letClean {taint x rhs s} :
      rhs.Clean taint →
      StepNonInterf (taintUpdate taint x false) s →
      StepNonInterf taint (.letBind x rhs s)
  | letTainted {taint x rhs s} :
      StepNonInterf (taintUpdate taint x true) s →
      StepNonInterf taint (.letBind x rhs s)
  | ite {taint c p t f} :
      c.Clean taint →
      StepNonInterf taint t →
      StepNonInterf taint f →
      StepNonInterf taint (.ite c p t f)
  | any {taint s₁ s₂} :
      StepNonInterf taint s₁ →
      StepNonInterf taint s₂ →
      StepNonInterf taint (.any s₁ s₂)
  | choose {taint x dom elems s} :
      dom.Clean taint →
      StepNonInterf (taintUpdate taint x false) s →
      StepNonInterf taint (.choose x dom elems s)

private theorem envAgreeClean_update_clean {V : Type} {taint : Nat → Bool}
    {env₁ env₂ : Nat → V} {x : Nat} {v : V}
    (h : EnvAgreeClean taint env₁ env₂) :
    EnvAgreeClean (taintUpdate taint x false) (envUpdate env₁ x v) (envUpdate env₂ x v) := by
  intro y hy
  unfold envUpdate
  by_cases hxy : y = x
  · simp [hxy]
  · simp only [hxy, ↓reduceIte]
    unfold taintUpdate at hy
    simp only [hxy, ↓reduceIte] at hy
    exact h y hy

private theorem envAgreeClean_update_tainted {V : Type} {taint : Nat → Bool}
    {env₁ env₂ : Nat → V} {x : Nat} {v₁ v₂ : V}
    (h : EnvAgreeClean taint env₁ env₂) :
    EnvAgreeClean (taintUpdate taint x true) (envUpdate env₁ x v₁) (envUpdate env₂ x v₂) := by
  intro y hy
  unfold taintUpdate at hy
  by_cases hxy : y = x
  · simp [hxy] at hy
  · simp only [hxy, ↓reduceIte] at hy
    unfold envUpdate
    simp only [hxy, ↓reduceIte]
    exact h y hy

/-- One-direction non-interference simulation for statically checked `GStep`s. -/
private theorem ghost_taint_step_sim {O G V : Type}
    {taint : Nat → Bool} {step : GStep O G V} (hni : StepNonInterf taint step) :
    ∀ {o : O} {g₁ g₂ : G} {env₁ env₂ : Nat → V} {o' : O} {g₁' : G},
      EnvAgreeClean taint env₁ env₂ →
      EvalGStep o g₁ env₁ step (o', g₁') →
      ∃ g₂', EvalGStep o g₂ env₂ step (o', g₂') := by
  induction hni with
  | stop =>
    intro _ _ _ _ _ _ _ _ heval
    cases heval
  | @yield taint oe toO ge toG hclean =>
    intro o g₁ g₂ env₁ env₂ o' g₁' hEnv heval
    cases heval
    have hobs := ghost_taint_expr_noninterf o g₁ g₂ hEnv oe hclean
    refine ⟨toG (evalGExpr o g₂ env₂ ge), ?_⟩
    rw [hobs]
    exact .yield
  | @guard taint c p s hc _ ih =>
    intro o g₁ g₂ env₁ env₂ o' g₁' hEnv heval
    cases heval with
    | guard hp hs =>
      have hce := ghost_taint_expr_noninterf o g₁ g₂ hEnv c hc
      rcases ih hEnv hs with ⟨g₂', hs₂⟩
      exact ⟨g₂', .guard (hce ▸ hp) hs₂⟩
  | @letClean taint x rhs s hrhs _ ih =>
    intro o g₁ g₂ env₁ env₂ o' g₁' hEnv heval
    cases heval with
    | letBind hs =>
      have hre := ghost_taint_expr_noninterf o g₁ g₂ hEnv rhs hrhs
      have hEnv' := envAgreeClean_update_clean (x := x) (v := evalGExpr o g₁ env₁ rhs) hEnv
      have hEnv'' : EnvAgreeClean (taintUpdate taint x false)
          (envUpdate env₁ x (evalGExpr o g₁ env₁ rhs))
          (envUpdate env₂ x (evalGExpr o g₂ env₂ rhs)) := by
        rw [← hre]; exact hEnv'
      rcases ih hEnv'' hs with ⟨g₂', hs₂⟩
      exact ⟨g₂', .letBind hs₂⟩
  | @letTainted taint x rhs s _ ih =>
    intro o g₁ g₂ env₁ env₂ o' g₁' hEnv heval
    cases heval with
    | letBind hs =>
      have hEnv' := envAgreeClean_update_tainted
        (x := x) (v₁ := evalGExpr o g₁ env₁ rhs) (v₂ := evalGExpr o g₂ env₂ rhs) hEnv
      rcases ih hEnv' hs with ⟨g₂', hs₂⟩
      exact ⟨g₂', .letBind hs₂⟩
  | @ite taint c p t f hc _ _ iht ihf =>
    intro o g₁ g₂ env₁ env₂ o' g₁' hEnv heval
    have hce := ghost_taint_expr_noninterf o g₁ g₂ hEnv c hc
    cases heval with
    | iteTrue hp ht =>
      rcases iht hEnv ht with ⟨g₂', ht₂⟩
      exact ⟨g₂', .iteTrue (hce ▸ hp) ht₂⟩
    | iteFalse hp hf =>
      rcases ihf hEnv hf with ⟨g₂', hf₂⟩
      exact ⟨g₂', .iteFalse (hce ▸ hp) hf₂⟩
  | any _ _ ih₁ ih₂ =>
    intro o g₁ g₂ env₁ env₂ o' g₁' hEnv heval
    cases heval with
    | anyLeft h1 =>
      rcases ih₁ hEnv h1 with ⟨g₂', h2⟩
      exact ⟨g₂', .anyLeft h2⟩
    | anyRight h1 =>
      rcases ih₂ hEnv h1 with ⟨g₂', h2⟩
      exact ⟨g₂', .anyRight h2⟩
  | @choose taint x dom elems s hdom _ ih =>
    intro o g₁ g₂ env₁ env₂ o' g₁' hEnv heval
    cases heval with
    | choose hmem hs =>
      have hde := ghost_taint_expr_noninterf o g₁ g₂ hEnv dom hdom
      rcases ih (envAgreeClean_update_clean hEnv) hs with ⟨g₂', hs₂⟩
      exact ⟨g₂', .choose (hde ▸ hmem) hs₂⟩

/-- **Soundness of Spock's Static `#field` Ghost Non-Interference Checker (`ghost_taint_check_sound`):**
    If an action passes `StepNonInterf`, then for any observable state `o`, any two ghost states
    `g₁, g₂`, and any observable next state `o'`, `(o, g₁)` can step to some `(o', g₁')` **iff**
    `(o, g₂)` can step to some `(o', g₂')`. In particular, ghost fields never affect enabling or
    observable next states. -/
theorem ghost_taint_check_sound {O G V : Type}
    {step : GStep O G V} (hni : StepNonInterf (fun _ => false) step)
    (env : Nat → V) (o o' : O) (g₁ g₂ : G) :
    (∃ g₁', EvalGStep o g₁ env step (o', g₁')) ↔
    (∃ g₂', EvalGStep o g₂ env step (o', g₂')) := by
  have hRefl : EnvAgreeClean (fun _ => false) env env := fun _ _ => rfl
  constructor
  · rintro ⟨g₁', h⟩; exact ghost_taint_step_sim hni hRefl h
  · rintro ⟨g₂', h⟩; exact ghost_taint_step_sim hni hRefl h

/-! ### Part 2: Ghost Erasure — Safety, Deadlock, LTL & Fair Liveness Equivalence -/

/-- A split transition system `M` over `O × G` (observable × ghost) is ghost-non-interfering
    with erased observable system `M_O` over `O` when:
    - initial observable states match `M_O.init`,
    - every concrete step projects to an `M_O.next` step,
    - every `M_O.next` step lifts from ANY ghost state `g` to some successor ghost state `g'`. -/
structure GhostErasureValid {O G : Type}
    (M : TransitionSystem (O × G)) (M_O : TransitionSystem O) : Prop where
  init_proj : ∀ s, M.init s → M_O.init s.1
  init_lift : ∀ o, M_O.init o → ∃ g, M.init (o, g)
  next_proj : ∀ s s', M.next s s' → M_O.next s.1 s'.1
  next_lift : ∀ o g o', M_O.next o o' → ∃ g', M.next (o, g) (o', g')

/-- A checked action induces a transition system on observable and ghost state. -/
def ghostActionSystem {O G V : Type} (init : O × G → Prop)
    (env : Nat → V) (step : GStep O G V) : TransitionSystem (O × G) where
  init := init
  next := fun s t => EvalGStep s.1 s.2 env step t

/-- Project away the initial ghost and both ghost endpoints of each transition. -/
def eraseGhostSystem {O G : Type} (M : TransitionSystem (O × G)) : TransitionSystem O where
  init := fun o => ∃ g, M.init (o, g)
  next := fun o o' => ∃ g g', M.next (o, g) (o', g')

/-- Taint checking supplies the missing lift from every source ghost, even
    when an erased step was witnessed by a different ghost value. -/
theorem ghost_taint_erasure_valid {O G V : Type} (init : O × G → Prop)
    (env : Nat → V) {step : GStep O G V} (hni : StepNonInterf (fun _ => false) step) :
    GhostErasureValid (ghostActionSystem init env step)
      (eraseGhostSystem (ghostActionSystem init env step)) where
  init_proj := fun s hs => ⟨s.2, hs⟩
  init_lift := fun _ hs => hs
  next_proj := fun s t h => ⟨s.2, t.2, h⟩
  next_lift := by
    rintro o g o' ⟨g₀, hg₀⟩
    exact (ghost_taint_check_sound hni env o o' g₀ g).mp hg₀

/-- Non-interfering ghost erasure induces a valid `CoiValid` projection for any observable
    invariant `Inv_O` and observable terminal predicate `Term_O`. -/
theorem GhostErasureValid.toCoiValid {O G : Type}
    {M : TransitionSystem (O × G)} {M_O : TransitionSystem O}
    (h : GhostErasureValid M M_O) (Inv_O Term_O : O → Prop) :
    CoiValid M (fun s => Inv_O s.1) (fun s => Term_O s.1) M_O Inv_O Term_O where
  init_proj := h.init_proj
  init_lift := h.init_lift
  next_proj := h.next_proj
  next_lift := h.next_lift
  inv_proj  := fun _ => Iff.rfl
  term_proj := fun _ => Iff.rfl

/-- **Ghost Erasure Exact Safety & Shortest-Depth Equivalence (`ghost_erasure_safety_iff`):**
    Erasing ghost fields preserves safety invariants and exact shortest counterexample depth
    on all non-ghost properties. -/
theorem ghost_erasure_safety_iff {O G : Type}
    {M : TransitionSystem (O × G)} {M_O : TransitionSystem O}
    (h : GhostErasureValid M M_O) (Inv_O : O → Prop) :
    ((∀ s, Reachable M.init M.next s → Inv_O s.1) ↔
     (∀ o, Reachable M_O.init M_O.next o → Inv_O o)) ∧
    (∀ k, (∃ s, ReachAt M k s ∧ ¬ Inv_O s.1) ↔ (∃ o, ReachAt M_O k o ∧ ¬ Inv_O o)) := by
  have hcoi := h.toCoiValid Inv_O (fun _ => False)
  refine ⟨?_, coi_shortest_violation_depth hcoi⟩
  constructor
  · intro hM o hro
    rcases (coi_reachable_iff hcoi o).mpr hro with ⟨g, hr⟩
    exact hM (o, g) hr
  · intro hMO s hrs
    exact hMO s.1 ((coi_reachable_iff hcoi s.1).mp ⟨s.2, hrs⟩)

/-- **Ghost Erasure Exact Deadlock Equivalence (`ghost_erasure_deadlock_iff`):**
    Erasing ghost fields preserves reachable deadlocks and shortest deadlock depth on all
    non-ghost terminal predicates. -/
theorem ghost_erasure_deadlock_iff {O G : Type}
    {M : TransitionSystem (O × G)} {M_O : TransitionSystem O}
    (h : GhostErasureValid M M_O) (Term_O : O → Prop) :
    ((∃ s, Reachable M.init M.next s ∧ IsDeadlock M (fun s => Term_O s.1) s) ↔
     (∃ o, Reachable M_O.init M_O.next o ∧ IsDeadlock M_O Term_O o)) ∧
    (∀ k, (∃ s, ReachAt M k s ∧ IsDeadlock M (fun s => Term_O s.1) s) ↔
          (∃ o, ReachAt M_O k o ∧ IsDeadlock M_O Term_O o)) := by
  have hcoi := h.toCoiValid (fun _ => True) Term_O
  exact ⟨coi_deadlock_sound_and_complete hcoi, coi_deadlock_at_depth_iff hcoi⟩

/-! ### Part 3: Full LTL Liveness & Fairness Preservation under Ghost Erasure -/

/-- State-only LTL temporal formulas over state space `S` (matching `temporal_is_state_only`
    in `crates/spock_ir/src/coi.rs`: state predicates, boolean connectives, `□`, `◇`, `⇝`). -/
inductive StateTemporalFormula (S : Type) where
  | state (P : S → Prop)
  | neg (φ : StateTemporalFormula S)
  | and (φ ψ : StateTemporalFormula S)
  | or (φ ψ : StateTemporalFormula S)
  | always (φ : StateTemporalFormula S)
  | eventually (φ : StateTemporalFormula S)
  | leadsTo (φ ψ : StateTemporalFormula S)

/-- Embeds a `StateTemporalFormula S` into full `TemporalFormula S`. -/
def StateTemporalFormula.toTemporal {S : Type} : StateTemporalFormula S → TemporalFormula S
  | .state P        => .state P
  | .neg φ          => .neg φ.toTemporal
  | .and φ ψ        => .and φ.toTemporal ψ.toTemporal
  | .or φ ψ         => .or φ.toTemporal ψ.toTemporal
  | .always φ       => .always φ.toTemporal
  | .eventually φ   => .eventually φ.toTemporal
  | .leadsTo φ ψ    => .leadsTo φ.toTemporal ψ.toTemporal

/-- Lifts a non-ghost `StateTemporalFormula O` to `StateTemporalFormula (O × G)` by evaluating
    every atomic state predicate on the observable projection `s.1`. -/
def StateTemporalFormula.liftObs {O G : Type} :
    StateTemporalFormula O → StateTemporalFormula (O × G)
  | .state P        => .state (fun s => P s.1)
  | .neg φ          => .neg φ.liftObs
  | .and φ ψ        => .and φ.liftObs ψ.liftObs
  | .or φ ψ         => .or φ.liftObs ψ.liftObs
  | .always φ       => .always φ.liftObs
  | .eventually φ   => .eventually φ.liftObs
  | .leadsTo φ ψ    => .leadsTo φ.liftObs ψ.liftObs

/-- Any behavior `σ` over `O × G` satisfies `φ.liftObs` iff its observable projection
    `fun i => (σ i).1` satisfies `φ`. -/
theorem satisfies_liftObs_iff {O G : Type} (φ : StateTemporalFormula O) :
    ∀ σ : Behavior (O × G),
      Satisfies σ φ.liftObs.toTemporal ↔
      Satisfies (fun i => (σ i).1) φ.toTemporal := by
  induction φ with
  | state P => intro σ; exact Iff.rfl
  | neg φ ih => intro σ; exact not_congr (ih σ)
  | and φ ψ ih₁ ih₂ => intro σ; exact and_congr (ih₁ σ) (ih₂ σ)
  | or φ ψ ih₁ ih₂ => intro σ; exact or_congr (ih₁ σ) (ih₂ σ)
  | always φ ih =>
    intro σ
    simp only [StateTemporalFormula.liftObs, StateTemporalFormula.toTemporal, Satisfies]
    exact forall_congr' (fun k => ih (σ.drop k))
  | eventually φ ih =>
    intro σ
    simp only [StateTemporalFormula.liftObs, StateTemporalFormula.toTemporal, Satisfies]
    exact exists_congr (fun k => ih (σ.drop k))
  | leadsTo φ ψ ih₁ ih₂ =>
    intro σ
    simp only [StateTemporalFormula.liftObs, StateTemporalFormula.toTemporal, Satisfies]
    exact forall_congr' (fun k =>
      imp_congr (ih₁ (σ.drop k)) (exists_congr (fun m => and_congr Iff.rfl (ih₂ (σ.drop m)))))

/-- Step-by-step ghost lifting of an infinite `NextOrStutter` observable behavior `τ : Nat → O`
    into a concrete `NextOrStutter` behavior `σ : Nat → O × G` with `(σ i).1 = τ i` for all `i`.
    On observable stutters `τ (i+1) = τ i`, the lifted ghost state also stutters (`g_{i+1} = g_i`)! -/
theorem ghost_lift_behavior {O G : Type}
    {M : TransitionSystem (O × G)} {M_O : TransitionSystem O}
    (h : GhostErasureValid M M_O)
    (τ : Behavior O) (hinit : M_O.init (τ 0)) (hnext : NextOrStutter M_O.next τ) :
    ∃ σ : Behavior (O × G),
      (∀ i, (σ i).1 = τ i) ∧
      M.init (σ 0) ∧
      NextOrStutter M.next σ := by
  -- Define the lifted ghost state sequence by primitive recursion using `Classical.choose`.
  have hg₀_ex : ∃ g, M.init (τ 0, g) := h.init_lift (τ 0) hinit
  let stepGhost : Nat → G → G := fun i g =>
    @dite _ (M_O.next (τ i) (τ (i + 1))) (Classical.propDecidable _)
      (fun hst => Classical.choose (h.next_lift (τ i) g (τ (i + 1)) hst))
      (fun _ => g)
  let gSeq : Nat → G := fun n => Nat.rec (Classical.choose hg₀_ex) stepGhost n
  let σ : Behavior (O × G) := fun i => (τ i, gSeq i)
  refine ⟨σ, fun _ => rfl, Classical.choose_spec hg₀_ex, ?_⟩
  intro i
  show M.next (τ i, gSeq i) (τ (i + 1), stepGhost i (gSeq i)) ∨
       (τ (i + 1), stepGhost i (gSeq i)) = (τ i, gSeq i)
  dsimp only [stepGhost]
  by_cases hst : M_O.next (τ i) (τ (i + 1))
  · left
    simp only [hst, ↓reduceDIte]
    exact Classical.choose_spec (h.next_lift (τ i) (gSeq i) (τ (i + 1)) hst)
  · right
    simp only [hst, ↓reduceDIte]
    have heq : τ (i + 1) = τ i := (hnext i).resolve_left hst
    rw [heq]

/-- **Ghost Erasure Exact Unfair LTL Liveness Equivalence (`ghost_erasure_ltl_iff`):**
    For EVERY state-only LTL formula `φ` over observable state `O`, all `NextOrStutter`
    behaviors of `M` satisfy `φ.liftObs` **iff** all `NextOrStutter` behaviors of `M_O`
    satisfy `φ`. -/
theorem ghost_erasure_ltl_iff {O G : Type}
    {M : TransitionSystem (O × G)} {M_O : TransitionSystem O}
    (h : GhostErasureValid M M_O) (φ : StateTemporalFormula O) :
    (∀ σ, M.init (σ 0) → NextOrStutter M.next σ → Satisfies σ φ.liftObs.toTemporal) ↔
    (∀ τ, M_O.init (τ 0) → NextOrStutter M_O.next τ → Satisfies τ φ.toTemporal) := by
  constructor
  · intro hM τ hinit hnext
    rcases ghost_lift_behavior h τ hinit hnext with ⟨σ, hproj, hMinit, hMnext⟩
    have hsat := hM σ hMinit hMnext
    rw [satisfies_liftObs_iff] at hsat
    have hfun : (fun i => (σ i).1) = τ := funext hproj
    rwa [hfun] at hsat
  · intro hMO σ hinit hnext
    rw [satisfies_liftObs_iff]
    have hinitO : M_O.init (σ 0).1 := h.init_proj (σ 0) hinit
    have hnextO : NextOrStutter M_O.next (fun i => (σ i).1) := by
      intro i
      rcases hnext i with hn | heq
      · exact Or.inl (h.next_proj _ _ hn)
      · exact Or.inr (congrArg Prod.fst heq)
    exact hMO (fun i => (σ i).1) hinitO hnextO

/-- A fairness sub-action `A` on `O × G` aligns with an observable fairness action `A_O` on `O`
    and obeys `coi.rs`'s `mark_ghost_only_stutter_writes` discipline when:
    1. `A` projects to `A_O` and lifts from any ghost state, AND
    2. `A` never performs a ghost-only change (`no_ghost_only_stutter`): if `A (o, g) (o, g')`,
       then `g' = g`, so concrete non-stuttering `⟨A⟩` coincides 1:1 with observable `⟨A_O⟩`! -/
structure FairActionGhostAligned {O G : Type}
    (A : (O × G) → (O × G) → Prop) (A_O : O → O → Prop) : Prop where
  act_proj : ∀ s s', A s s' → A_O s.1 s'.1
  act_lift : ∀ o g o', A_O o o' → ∃ g', A (o, g) (o', g')
  no_ghost_only_stutter : ∀ s s', A s s' → s'.1 = s.1 → s'.2 = s.2

theorem aligned_nonStutter_iff {O G : Type}
    {A : (O × G) → (O × G) → Prop} {A_O : O → O → Prop}
    (hA : FairActionGhostAligned A A_O) (s s' : O × G) (hStep : A s s') :
    NonStutterStep A s s' ↔ NonStutterStep A_O s.1 s'.1 := by
  constructor
  · rintro ⟨_, hne⟩
    refine ⟨hA.act_proj s s' hStep, ?_⟩
    intro heq1
    have heq2 := hA.no_ghost_only_stutter s s' hStep heq1
    exact hne (Prod.ext heq1 heq2)
  · rintro ⟨_, hne1⟩
    refine ⟨hStep, ?_⟩
    intro heq
    exact hne1 (congrArg Prod.fst heq)

theorem aligned_enabled_iff {O G : Type}
    {A : (O × G) → (O × G) → Prop} {A_O : O → O → Prop}
    (hA : FairActionGhostAligned A A_O) (s : O × G) :
    Enabled A s ↔ Enabled A_O s.1 := by
  constructor
  · rintro ⟨s', hstep, hne⟩
    exact ⟨s'.1, (aligned_nonStutter_iff hA s s' hstep).mp ⟨hstep, hne⟩⟩
  · rintro ⟨o', hstepO, hneO⟩
    rcases hA.act_lift s.1 s.2 o' hstepO with ⟨g', hstep⟩
    exact ⟨(o', g'), (aligned_nonStutter_iff hA s (o', g') hstep).mpr ⟨hstepO, hneO⟩⟩

/-- **Ghost Erasure Exact Fair Liveness Equivalence (`ghost_erasure_fair_liveness_iff`):**
    When `M` and `M_O` are ghost-erasure aligned and the fairness action `A` (with `A ⊆ M.next`,
    `A_O ⊆ M_O.next`) obeys `FairActionGhostAligned` (matching `mark_ghost_only_stutter_writes`
    in `crates/spock_ir/src/coi.rs`), then erasing ghost fields preserves **exact Weak Fairness
    (`WF`) and Strong Fairness (`SF`) LTL liveness verdicts**! -/
theorem ghost_erasure_fair_liveness_iff {O G : Type}
    {M : TransitionSystem (O × G)} {M_O : TransitionSystem O}
    {A : (O × G) → (O × G) → Prop} {A_O : O → O → Prop}
    (h : GhostErasureValid M M_O)
    (hA : FairActionGhostAligned A A_O)
    (hA_sub : ∀ s s', A s s' → M.next s s')
    (φ : StateTemporalFormula O) :
    -- Exact Weak Fairness preservation:
    ((∀ σ, M.init (σ 0) → NextOrStutter M.next σ → WeakFair A σ →
        Satisfies σ φ.liftObs.toTemporal) ↔
     (∀ τ, M_O.init (τ 0) → NextOrStutter M_O.next τ → WeakFair A_O τ →
        Satisfies τ φ.toTemporal)) ∧
    -- Exact Strong Fairness preservation:
    ((∀ σ, M.init (σ 0) → NextOrStutter M.next σ → StrongFair A σ →
        Satisfies σ φ.liftObs.toTemporal) ↔
     (∀ τ, M_O.init (τ 0) → NextOrStutter M_O.next τ → StrongFair A_O τ →
        Satisfies τ φ.toTemporal)) := by
  -- Helper: lift `τ` so every `A_O` step lifts specifically via `hA.act_lift` (hence is an `A` step!).
  have liftFair : ∀ τ : Behavior O, M_O.init (τ 0) → NextOrStutter M_O.next τ →
      ∃ σ : Behavior (O × G),
        (∀ i, (σ i).1 = τ i) ∧
        M.init (σ 0) ∧
        NextOrStutter M.next σ ∧
        (∀ i, NonStutterStep A_O (τ i) (τ (i + 1)) → NonStutterStep A (σ i) (σ (i + 1))) := by
    intro τ hinit hnext
    have hg₀_ex := h.init_lift (τ 0) hinit
    let stepGhost : Nat → G → G := fun i g =>
      @dite _ (A_O (τ i) (τ (i + 1))) (Classical.propDecidable _)
        (fun hact => Classical.choose (hA.act_lift (τ i) g (τ (i + 1)) hact))
        (fun _ =>
          @dite _ (M_O.next (τ i) (τ (i + 1))) (Classical.propDecidable _)
            (fun hst => Classical.choose (h.next_lift (τ i) g (τ (i + 1)) hst))
            (fun _ => g))
    let gSeq : Nat → G := fun n => Nat.rec (Classical.choose hg₀_ex) stepGhost n
    let σ : Behavior (O × G) := fun i => (τ i, gSeq i)
    refine ⟨σ, fun _ => rfl, Classical.choose_spec hg₀_ex, ?_, ?_⟩
    · intro i
      show M.next (τ i, gSeq i) (τ (i + 1), stepGhost i (gSeq i)) ∨
           (τ (i + 1), stepGhost i (gSeq i)) = (τ i, gSeq i)
      dsimp only [stepGhost]
      by_cases hact : A_O (τ i) (τ (i + 1))
      · left
        simp only [hact, ↓reduceDIte]
        exact hA_sub _ _ (Classical.choose_spec (hA.act_lift (τ i) (gSeq i) (τ (i + 1)) hact))
      · by_cases hst : M_O.next (τ i) (τ (i + 1))
        · left
          simp only [hact, hst, ↓reduceDIte]
          exact Classical.choose_spec (h.next_lift (τ i) (gSeq i) (τ (i + 1)) hst)
        · right
          simp only [hact, hst, ↓reduceDIte]
          have heq : τ (i + 1) = τ i := (hnext i).resolve_left hst
          rw [heq]
    · intro i ⟨hact, hne⟩
      show NonStutterStep A (τ i, gSeq i) (τ (i + 1), stepGhost i (gSeq i))
      dsimp only [stepGhost]
      simp only [hact, ↓reduceDIte]
      have hstep := Classical.choose_spec (hA.act_lift (τ i) (gSeq i) (τ (i + 1)) hact)
      exact (aligned_nonStutter_iff hA _ _ hstep).mpr ⟨hact, hne⟩
  -- Helper: project `WF A σ → WF A_O (proj σ)` and `SF A σ → SF A_O (proj σ)`
  have projWF : ∀ σ, WeakFair A σ → WeakFair A_O (fun i => (σ i).1) := by
    intro σ hwf
    rcases hwf with hdis | hact
    · left
      intro k
      rcases hdis k with ⟨m, hmk, hne⟩
      exact ⟨m, hmk, fun he => hne ((aligned_enabled_iff hA (σ m)).mpr he)⟩
    · right
      intro k
      rcases hact k with ⟨m, hmk, hns⟩
      exact ⟨m, hmk, (aligned_nonStutter_iff hA (σ m) (σ (m + 1)) hns.1).mp hns⟩
  have projSF : ∀ σ, StrongFair A σ → StrongFair A_O (fun i => (σ i).1) := by
    intro σ hsf
    rcases hsf with hdis | hact
    · left
      rcases hdis with ⟨k, hk⟩
      exact ⟨k, fun m hmk he => hk m hmk ((aligned_enabled_iff hA (σ m)).mpr he)⟩
    · right
      intro k
      rcases hact k with ⟨m, hmk, hns⟩
      exact ⟨m, hmk, (aligned_nonStutter_iff hA (σ m) (σ (m + 1)) hns.1).mp hns⟩
  constructor
  · -- Weak Fairness biconditional
    constructor
    · intro hM τ hinit hnext hwfO
      rcases liftFair τ hinit hnext with ⟨σ, hproj, hMinit, hMnext, hActLift⟩
      have hwfM : WeakFair A σ := by
        rcases hwfO with hdis | hact
        · left
          intro k
          rcases hdis k with ⟨m, hmk, hne⟩
          refine ⟨m, hmk, fun he => hne ?_⟩
          rw [← hproj m]
          exact (aligned_enabled_iff hA (σ m)).mp he
        · right
          intro k
          rcases hact k with ⟨m, hmk, hns⟩
          exact ⟨m, hmk, hActLift m hns⟩
      have hsat := hM σ hMinit hMnext hwfM
      rw [satisfies_liftObs_iff] at hsat
      have hfun : (fun i => (σ i).1) = τ := funext hproj
      rwa [hfun] at hsat
    · intro hMO σ hinit hnext hwfM
      rw [satisfies_liftObs_iff]
      have hinitO := h.init_proj (σ 0) hinit
      have hnextO : NextOrStutter M_O.next (fun i => (σ i).1) := fun i =>
        match hnext i with
        | Or.inl hn => Or.inl (h.next_proj _ _ hn)
        | Or.inr heq => Or.inr (congrArg Prod.fst heq)
      exact hMO (fun i => (σ i).1) hinitO hnextO (projWF σ hwfM)
  · -- Strong Fairness biconditional
    constructor
    · intro hM τ hinit hnext hsfO
      rcases liftFair τ hinit hnext with ⟨σ, hproj, hMinit, hMnext, hActLift⟩
      have hsfM : StrongFair A σ := by
        rcases hsfO with hdis | hact
        · left
          rcases hdis with ⟨k, hk⟩
          refine ⟨k, fun m hmk he => hk m hmk ?_⟩
          rw [← hproj m]
          exact (aligned_enabled_iff hA (σ m)).mp he
        · right
          intro k
          rcases hact k with ⟨m, hmk, hns⟩
          exact ⟨m, hmk, hActLift m hns⟩
      have hsat := hM σ hMinit hMnext hsfM
      rw [satisfies_liftObs_iff] at hsat
      have hfun : (fun i => (σ i).1) = τ := funext hproj
      rwa [hfun] at hsat
    · intro hMO σ hinit hnext hsfM
      rw [satisfies_liftObs_iff]
      have hinitO := h.init_proj (σ 0) hinit
      have hnextO : NextOrStutter M_O.next (fun i => (σ i).1) := fun i =>
        match hnext i with
        | Or.inl hn => Or.inl (h.next_proj _ _ hn)
        | Or.inr heq => Or.inr (congrArg Prod.fst heq)
      exact hMO (fun i => (σ i).1) hinitO hnextO (projSF σ hsfM)

/-! ### Part 4: Sharpness Counterexample for Ghost-Only Stutter Writes (`coi.rs`) -/

/-- **Sharpness Counterexample (`ghost_only_stutter_liveness_counterexample`):**
    Explains why `crates/spock_ir/src/coi.rs` (`mark_ghost_only_stutter_writes`) MUST keep a
    ghost field live when fairness/temporal formulas exist and an action modifies ONLY that
    ghost field:
    - State `(o : Bool, g : Bool)`, initially `(false, false)`.
    - Action `M.next` can either flip ONLY the ghost bit `(o, g) ↦ (o, !g)` OR set `o := true`.
    - `M` is ghost-non-interfering (`GhostErasureValid M M_O`), yet under `WF(M.next)`:
      - In `M`, infinitely alternating `(false, false) ↔ (false, true)` IS a weakly fair
        behavior (every step is non-stuttering because `g` flips!), violating `◇(o = true)`.
      - In `M_O` (ghost erased), `false → false` is a stutter so `WF(M_O.next)` forces
        `false → true`, falsely declaring `◇(o = true)` valid! -/
theorem ghost_only_stutter_liveness_counterexample :
    ∃ (M : TransitionSystem (Bool × Bool)) (M_O : TransitionSystem Bool),
      GhostErasureValid M M_O ∧
      -- Concrete `M` has a weakly fair behavior violating `◇(o = true)`:
      (∃ σ, M.init (σ 0) ∧ NextOrStutter M.next σ ∧ WeakFair M.next σ ∧
        ¬ Satisfies σ (StateTemporalFormula.eventually (.state (fun b => b = true))).liftObs.toTemporal) ∧
      -- Erased `M_O` satisfies `◇(o = true)` on EVERY weakly fair behavior:
      (∀ τ, M_O.init (τ 0) → NextOrStutter M_O.next τ → WeakFair M_O.next τ →
        Satisfies τ (StateTemporalFormula.eventually (.state (fun b => b = true))).toTemporal) := by
  let M : TransitionSystem (Bool × Bool) := {
    init := fun s => s = (false, false)
    next := fun s s' =>
      (s'.1 = s.1 ∧ s'.2 = !s.2) ∨ (s'.1 = true ∧ s'.2 = s.2)
  }
  let M_O : TransitionSystem Bool := {
    init := fun o => o = false
    next := fun o o' => o' = o ∨ o' = true
  }
  refine ⟨M, M_O, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hi; rw [hi]
    · intro o hi; exact ⟨false, by rw [hi]⟩
    · intro s s' hn
      rcases hn with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exact Or.inr h1
    · intro o g o' hn
      rcases hn with rfl | rfl
      · exact ⟨!g, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨g, Or.inr ⟨rfl, rfl⟩⟩
  · -- Alternating `(false, false), (false, true), ...` is weakly fair in `M`!
    let σ : Behavior (Bool × Bool) := fun i => (false, i % 2 == 1)
    have hflip : ∀ i, ((i + 1) % 2 == 1) = !(i % 2 == 1) := by
      intro i
      cases h : i % 2 with
      | zero =>
        have h1 : (i + 1) % 2 = 1 := by omega
        simp [h1]
      | succ m =>
        have hm : m = 0 := by omega
        subst hm
        have h1 : (i + 1) % 2 = 0 := by omega
        simp [h1]
    refine ⟨σ, rfl, ?_, ?_, ?_⟩
    · intro i
      left; left
      exact ⟨rfl, hflip i⟩
    · right
      intro k
      refine ⟨k, Nat.le_refl k, Or.inl ⟨rfl, hflip k⟩, ?_⟩
      intro heq
      have h2 := congrArg Prod.snd heq
      change ((k + 1) % 2 == 1) = (k % 2 == 1) at h2
      rw [hflip k] at h2
      generalize (k % 2 == 1) = b at h2
      cases b <;> cases h2
    · intro ⟨k, hk⟩
      simp [StateTemporalFormula.liftObs, StateTemporalFormula.toTemporal, Satisfies,
        Behavior.drop, σ] at hk
  · -- In `M_O`, `Enabled M_O.next false` holds (`true ≠ false`), so `WF` forces `τ` to reach `true`!
    intro τ _ _ hwf
    rcases hwf with hdis | hact
    · rcases hdis 0 with ⟨m, _, hne⟩
      cases hm : τ m
      · exfalso
        apply hne
        rw [hm]
        exact ⟨true, Or.inr rfl, by decide⟩
      · exact ⟨m, by simp [StateTemporalFormula.toTemporal, Satisfies, Behavior.drop, hm]⟩
    · rcases hact 0 with ⟨m, _, hstep, hne⟩
      rcases hstep with heq | htrue
      · exact absurd heq hne
      · exact ⟨m + 1, by simp [StateTemporalFormula.toTemporal, Satisfies, Behavior.drop, htrue]⟩

end TypedTLA
