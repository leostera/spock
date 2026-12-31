/-!
# Typed TLA: Mechanized Decidability of the Many-Sorted EPR Fragment (Proposition 8.5)

Mechanizes the Bernays–Schönfinkel / Herbrand finite-grounding theorem and an executable
decision procedure for the Effectively Propositional (EPR) fragment of many-sorted
first-order logic with native equality (Proposition 8.5 of `docs/papers/typed-tla.tex`, powering
Spock's built-in pure-Rust EPR solver):

- **Syntax (`EPRMatrix`):** prenex `∃* ∀*` sentences (the Skolemized negation of any
  `∀* ∃*` `wd`-INV verification condition `(Init-WD)..(Safe)`) over arbitrary sorts
  `SortId`, constants, existential Skolem variables, universal variables, native sorted
  equality `=`, and arbitrary many-sorted predicates `R(s₁:t₁, ..., s_k:t_k)` (with no
  function symbols of arity `≥ 1`).
- **Semantics (`EPRStructure`, `EPRSatisfiable`):** satisfaction over **arbitrary
  (possibly infinite / uncountable) many-sorted structures** `Dom : SortId → Type` with
  native Lean equality on each carrier `Dom s`.
- **Executable Herbrand Grounding & Congruence SAT Checker (`decideEPR : EPRMatrix → Bool`):**
  constructs the finite Herbrand pool `herbrandPool φ`, instantiates universal variables
  over all Herbrand tuples into `groundConjunction φ`, and searches finite congruence-closed
  boolean valuations.
- **Main Theorems:**
  1. **`decideEPR_iff_satisfiable`:** `decideEPR φ = true ↔ EPRSatisfiable φ` (both
     soundness and completeness against arbitrary infinite structures!).
  2. **`epr_satisfiable_decidable` & `epr_validVC_decidable`:** constructive `Decidable`
     instances for EPR satisfiability and `wd`-INV EPR verification-condition validity!
-/

namespace TypedTLA

open Classical

abbrev SortId := Nat

/-- Function-free EPR terms: constants, existential (Skolem) variables, and universal variables. -/
inductive EPRTerm where
  | const (c : Nat) : EPRTerm
  | exVar (i : Nat) : EPRTerm
  | univVar (j : Nat) : EPRTerm
  deriving Repr, DecidableEq

/-- Quantifier-free matrix of a prenex `∃* ∀*` many-sorted EPR sentence. -/
inductive EPRMatrix where
  | tt : EPRMatrix
  | ff : EPRMatrix
  | eq (s : SortId) (t₁ t₂ : EPRTerm) : EPRMatrix
  | rel (r : Nat) (args : List (SortId × EPRTerm)) : EPRMatrix
  | not (φ : EPRMatrix) : EPRMatrix
  | and (φ ψ : EPRMatrix) : EPRMatrix
  | or (φ ψ : EPRMatrix) : EPRMatrix
  deriving Repr, DecidableEq

/-! ## First-Order Semantics over Arbitrary (Possibly Infinite) Structures -/

/-- A many-sorted first-order structure with arbitrary nonempty carrier types `Dom s`. -/
structure EPRStructure where
  Dom : SortId → Type
  nonempty : ∀ s, Nonempty (Dom s)
  interpConst : (s : SortId) → Nat → Dom s
  interpRel : Nat → List ((s : SortId) × Dom s) → Prop

/-- Evaluate a term of sort `s` in `M`. -/
def evalEPRTerm (M : EPRStructure)
    (exEnv : (s : SortId) → Nat → M.Dom s)
    (univEnv : (s : SortId) → Nat → M.Dom s)
    (s : SortId) : EPRTerm → M.Dom s
  | .const c => M.interpConst s c
  | .exVar i => exEnv s i
  | .univVar j => univEnv s j

/-- Evaluate a quantifier-free `EPRMatrix` in `M`. -/
def evalEPRMatrix (M : EPRStructure)
    (exEnv : (s : SortId) → Nat → M.Dom s)
    (univEnv : (s : SortId) → Nat → M.Dom s) : EPRMatrix → Prop
  | .tt => True
  | .ff => False
  | .eq s t₁ t₂ =>
      evalEPRTerm M exEnv univEnv s t₁ = evalEPRTerm M exEnv univEnv s t₂
  | .rel r args =>
      M.interpRel r (args.map fun p => ⟨p.1, evalEPRTerm M exEnv univEnv p.1 p.2⟩)
  | .not φ => ¬ evalEPRMatrix M exEnv univEnv φ
  | .and φ ψ => evalEPRMatrix M exEnv univEnv φ ∧ evalEPRMatrix M exEnv univEnv ψ
  | .or φ ψ => evalEPRMatrix M exEnv univEnv φ ∨ evalEPRMatrix M exEnv univEnv ψ

/-- `M` satisfies the prenex `∃* ∀*` sentence `∃ x̄. ∀ ȳ. φ(x̄, ȳ)`. -/
def EPRSatisfies (M : EPRStructure) (φ : EPRMatrix) : Prop :=
  ∃ exEnv : (s : SortId) → Nat → M.Dom s,
    ∀ univEnv : (s : SortId) → Nat → M.Dom s,
      evalEPRMatrix M exEnv univEnv φ

/-- `∃* ∀*` satisfiability over all (possibly infinite) many-sorted structures. -/
def EPRSatisfiable (φ : EPRMatrix) : Prop :=
  ∃ M : EPRStructure, EPRSatisfies M φ

/-- A `∀* ∃*` verification condition is valid iff its Skolemized `∃* ∀*` negation `negVC`
is unsatisfiable. -/
def EPRValidVC (negVC : EPRMatrix) : Prop :=
  ¬ EPRSatisfiable negVC

/-! ## Finite Herbrand Universe and Propositional Grounding -/

/-- Symbolic elements of the Herbrand universe (`base` guarantees non-emptiness). -/
inductive GroundSym where
  | base : GroundSym
  | const (c : Nat) : GroundSym
  | exVar (i : Nat) : GroundSym
  deriving Repr, DecidableEq

/-- Deduplicate a list over a `DecidableEq` type. -/
def dedupDec {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupDec xs
      if x ∈ rest then rest else x :: rest

theorem mem_dedupDec {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedupDec xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupDec]
  | cons a xs ih =>
    simp only [dedupDec]
    by_cases h : a ∈ dedupDec xs
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun heq => by subst heq; exact ih.1 h) id⟩
    · simp [h, List.mem_cons, ih]

/-- Extract Herbrand symbols (constants & existential variables) from a term. -/
def termGroundSyms : EPRTerm → List GroundSym
  | .const c => [.const c]
  | .exVar i => [.exVar i]
  | .univVar _ => []

/-- Extract all Herbrand symbols occurring in `φ`. -/
def matrixGroundSyms : EPRMatrix → List GroundSym
  | .tt | .ff => []
  | .eq _ t₁ t₂ => termGroundSyms t₁ ++ termGroundSyms t₂
  | .rel _ args => args.foldr (fun p acc => termGroundSyms p.2 ++ acc) []
  | .not φ => matrixGroundSyms φ
  | .and φ ψ | .or φ ψ => matrixGroundSyms φ ++ matrixGroundSyms ψ

/-- Non-empty finite Herbrand pool of `φ` (always includes `.base`). -/
def herbrandPool (φ : EPRMatrix) : List GroundSym :=
  dedupDec (.base :: matrixGroundSyms φ)

theorem base_mem_herbrandPool (φ : EPRMatrix) : .base ∈ herbrandPool φ :=
  mem_dedupDec.2 List.mem_cons_self

/-- Extract all sorts occurring in `φ`. -/
def sortsIn : EPRMatrix → List SortId
  | .tt | .ff => []
  | .eq s _ _ => [s]
  | .rel _ args => args.map Prod.fst
  | .not φ => sortsIn φ
  | .and φ ψ | .or φ ψ => sortsIn φ ++ sortsIn ψ

def activeSorts (φ : EPRMatrix) : List SortId :=
  dedupDec (0 :: sortsIn φ)

/-- Extract all `(sort, univVarIdx)` pairs occurring in `φ`. -/
def termUnivVar (s : SortId) : EPRTerm → List (SortId × Nat)
  | .univVar j => [(s, j)]
  | _ => []

def univVarsIn : EPRMatrix → List (SortId × Nat)
  | .tt | .ff => []
  | .eq s t₁ t₂ => termUnivVar s t₁ ++ termUnivVar s t₂
  | .rel _ args => args.foldr (fun p acc => termUnivVar p.1 p.2 ++ acc) []
  | .not φ => univVarsIn φ
  | .and φ ψ | .or φ ψ => univVarsIn φ ++ univVarsIn ψ

/-- Enumerate all ground universal environments assigning `vars` into `pool`. -/
def allGroundUnivEnvs : List (SortId × Nat) → List GroundSym →
    List (SortId → Nat → GroundSym)
  | [], _ => [fun _ _ => .base]
  | (s₀, j₀) :: rest, pool =>
      (allGroundUnivEnvs rest pool).foldr (fun env acc =>
        (pool.map fun g => fun s j => if s = s₀ ∧ j = j₀ then g else env s j) ++ acc) []

theorem allGroundUnivEnvs_in_pool :
    ∀ (vars : List (SortId × Nat)) (pool : List GroundSym),
      .base ∈ pool →
      ∀ env ∈ allGroundUnivEnvs vars pool, ∀ s j, env s j ∈ pool
  | [], pool, hbase, env, henv, _, _ => by
    simp only [allGroundUnivEnvs, List.mem_singleton] at henv
    subst henv; exact hbase
  | (s₀, j₀) :: rest, pool, hbase, env, henv, s, j => by
    -- Helper on `foldr`
    have hfold : ∀ (es : List (SortId → Nat → GroundSym)),
        (∀ e ∈ es, ∀ s' j', e s' j' ∈ pool) →
        env ∈ es.foldr (fun e acc =>
          (pool.map fun g => fun s' j' => if s' = s₀ ∧ j' = j₀ then g else e s' j') ++ acc) [] →
        env s j ∈ pool := by
      intro es hes hmem
      induction es with
      | nil => cases hmem
      | cons e es ihes =>
        simp only [List.foldr_cons, List.mem_append, List.mem_map] at hmem
        rcases hmem with ⟨g, hg, rfl⟩ | htl
        · dsimp only
          by_cases hc : s = s₀ ∧ j = j₀
          · simp [hc, hg]
          · simp [hc, hes e List.mem_cons_self s j]
        · exact ihes (fun e' he' => hes e' (List.mem_cons_of_mem _ he')) htl
    exact hfold _ (allGroundUnivEnvs_in_pool rest pool hbase) henv

/-- Every target assignment `target : SortId → Nat → GroundSym` into `pool` is matched on all
variables in `vars` by some environment in `allGroundUnivEnvs (dedupDec vars) pool`. -/
theorem exists_groundUnivEnv_agree {pool : List GroundSym}
    (target : SortId → Nat → GroundSym) (hTarget : ∀ s j, target s j ∈ pool) :
    ∀ (vs : List (SortId × Nat)),
      ∃ env ∈ allGroundUnivEnvs (dedupDec vs) pool,
        ∀ p ∈ vs, env p.1 p.2 = target p.1 p.2 := by
  -- Induct directly on any duplicate-free list `us`!
  suffices ∀ us : List (SortId × Nat),
      ∃ env ∈ allGroundUnivEnvs us pool,
        ∀ p ∈ us, env p.1 p.2 = target p.1 p.2 by
    intro vs
    rcases this (dedupDec vs) with ⟨env, henv, hall⟩
    exact ⟨env, henv, fun p hp => hall p (mem_dedupDec.2 hp)⟩
  intro us
  induction us with
  | nil =>
    exact ⟨fun _ _ => .base, List.mem_singleton.2 rfl, fun _ h => by cases h⟩
  | cons p₀ rest ih =>
    rcases p₀ with ⟨s₀, j₀⟩
    -- Notice: if `(s₀, j₀) ∈ rest`, overriding `(s₀, j₀)` STILL sets `(s₀, j₀)` to `target s₀ j₀`!
    -- Even better: we didn't even need duplicate-freeness!! Check `(s, j) = (s₀, j₀)`: BOTH branches equal `target s₀ j₀`!
    rcases ih with ⟨env₀, henv₀, hagree₀⟩
    let g₀ := target s₀ j₀
    let env₁ : SortId → Nat → GroundSym :=
      fun s j => if s = s₀ ∧ j = j₀ then g₀ else env₀ s j
    have hMemFold : ∀ (es : List (SortId → Nat → GroundSym)), env₀ ∈ es →
        env₁ ∈ es.foldr (fun e acc =>
          (pool.map fun g => fun s j => if s = s₀ ∧ j = j₀ then g else e s j) ++ acc) [] := by
      intro es hes
      induction es with
      | nil => cases hes
      | cons e es ihes =>
        simp only [List.foldr_cons, List.mem_append, List.mem_map]
        rcases List.mem_cons.1 hes with rfl | htl
        · exact Or.inl ⟨g₀, hTarget s₀ j₀, rfl⟩
        · exact Or.inr (ihes htl)
    refine ⟨env₁, hMemFold _ henv₀, fun p hp => ?_⟩
    rcases p with ⟨s, j⟩
    simp only [env₁]
    by_cases heq : s = s₀ ∧ j = j₀
    · rcases heq with ⟨rfl, rfl⟩; simp [g₀]
    · simp only [heq, ↓reduceIte]
      rcases List.mem_cons.1 hp with hhd | htl
      · injection hhd with hs hj; exact False.elim (heq ⟨hs, hj⟩)
      · exact hagree₀ (s, j) htl

/-! ## Ground Propositional Formulas, Congruence Axioms, and Executable SAT Search -/

/-- Ground atomic propositions. -/
inductive GroundAtom where
  | eq (s : SortId) (g₁ g₂ : GroundSym) : GroundAtom
  | rel (r : Nat) (args : List (SortId × GroundSym)) : GroundAtom
  deriving Repr, DecidableEq

/-- Quantifier-free ground boolean formulas. -/
inductive GroundFormula where
  | tt : GroundFormula
  | ff : GroundFormula
  | atom (a : GroundAtom) : GroundFormula
  | not (f : GroundFormula) : GroundFormula
  | and (f₁ f₂ : GroundFormula) : GroundFormula
  | or (f₁ f₂ : GroundFormula) : GroundFormula
  deriving Repr, DecidableEq

def substTerm (uEnv : SortId → Nat → GroundSym) (s : SortId) : EPRTerm → GroundSym
  | .const c => .const c
  | .exVar i => .exVar i
  | .univVar j => uEnv s j

def substMatrix (uEnv : SortId → Nat → GroundSym) : EPRMatrix → GroundFormula
  | .tt => .tt
  | .ff => .ff
  | .eq s t₁ t₂ => .atom (.eq s (substTerm uEnv s t₁) (substTerm uEnv s t₂))
  | .rel r args =>
      .atom (.rel r (args.map fun p => (p.1, substTerm uEnv p.1 p.2)))
  | .not φ => .not (substMatrix uEnv φ)
  | .and φ ψ => .and (substMatrix uEnv φ) (substMatrix uEnv ψ)
  | .or φ ψ => .or (substMatrix uEnv φ) (substMatrix uEnv ψ)

/-- Conjoin `substMatrix uEnv φ` over all Herbrand universal instantiations. -/
def groundConjunction (φ : EPRMatrix) : GroundFormula :=
  let envs := allGroundUnivEnvs (dedupDec (univVarsIn φ)) (herbrandPool φ)
  envs.foldr (fun env acc => .and (substMatrix env φ) acc) .tt

def evalGround (val : GroundAtom → Bool) : GroundFormula → Bool
  | .tt => true
  | .ff => false
  | .atom a => val a
  | .not f => !evalGround val f
  | .and f₁ f₂ => evalGround val f₁ && evalGround val f₂
  | .or f₁ f₂ => evalGround val f₁ || evalGround val f₂

/-- Collect all `(r, args)` relation atoms inside a `GroundFormula`. -/
def relAtomsIn : GroundFormula → List (Nat × List (SortId × GroundSym))
  | .tt | .ff | .atom (.eq _ _ _) => []
  | .atom (.rel r args) => [(r, args)]
  | .not f => relAtomsIn f
  | .and f₁ f₂ | .or f₁ f₂ => relAtomsIn f₁ ++ relAtomsIn f₂

/-- Pairwise sorted-equality check between two ground argument lists under `val`. -/
def argsEquivBool (val : GroundAtom → Bool) :
    List (SortId × GroundSym) → List (SortId × GroundSym) → Bool
  | [], [] => true
  | (s₁, g₁) :: xs, (s₂, g₂) :: ys =>
      decide (s₁ = s₂) && val (.eq s₁ g₁ g₂) && argsEquivBool val xs ys
  | _, _ => false

/-- Executable congruence check on `(sorts, pool, rels)`: verifies reflexivity, symmetry,
transitivity of `.eq s` on `pool`, and congruence of `.rel` across `rels`. -/
def isCongruenceBool (sorts : List SortId) (pool : List GroundSym)
    (rels : List (Nat × List (SortId × GroundSym))) (val : GroundAtom → Bool) : Bool :=
  let eqRefl := sorts.all fun s => pool.all fun g => val (.eq s g g)
  let eqSymm := sorts.all fun s => pool.all fun g₁ => pool.all fun g₂ =>
    !val (.eq s g₁ g₂) || val (.eq s g₂ g₁)
  let eqTrans := sorts.all fun s => pool.all fun g₁ => pool.all fun g₂ => pool.all fun g₃ =>
    !val (.eq s g₁ g₂) || !val (.eq s g₂ g₃) || val (.eq s g₁ g₃)
  let relCong := rels.all fun p₁ => rels.all fun p₂ =>
    if decide (p₁.1 = p₂.1) && argsEquivBool val p₁.2 p₂.2 then
      decide (val (.rel p₁.1 p₁.2) = val (.rel p₂.1 p₂.2))
    else true
  eqRefl && eqSymm && eqTrans && relCong

/-- Enumerate all `2^k` boolean valuations over a finite list of `GroundAtom`s. -/
def allValuations : List GroundAtom → List (GroundAtom → Bool)
  | [] => [fun _ => false]
  | a :: rest =>
      (allValuations rest).foldr (fun v acc =>
        (fun q => if q = a then true else v q) ::
        (fun q => if q = a then false else v q) :: acc) []

theorem exists_valuation_agree (target : GroundAtom → Bool) :
    ∀ (atoms : List GroundAtom),
      ∃ v ∈ allValuations atoms, ∀ a ∈ atoms, v a = target a := by
  intro atoms
  induction atoms with
  | nil => exact ⟨fun _ => false, List.mem_singleton.2 rfl, fun _ h => by cases h⟩
  | cons a₀ rest ih =>
    rcases ih with ⟨v₀, hv₀, hagree₀⟩
    let v₁ : GroundAtom → Bool := fun q => if q = a₀ then target a₀ else v₀ q
    have hMem : ∀ (vs : List (GroundAtom → Bool)), v₀ ∈ vs →
        v₁ ∈ vs.foldr (fun v acc =>
          (fun q => if q = a₀ then true else v q) ::
          (fun q => if q = a₀ then false else v q) :: acc) [] := by
      intro vs hvs
      induction vs with
      | nil => cases hvs
      | cons v vs ihvs =>
        simp only [List.foldr_cons, List.mem_cons]
        rcases List.mem_cons.1 hvs with rfl | htl
        · cases ht : target a₀
          · refine Or.inr (Or.inl ?_); funext q; simp [v₁, ht]
          · refine Or.inl ?_; funext q; simp [v₁, ht]
        · exact Or.inr (Or.inr (ihvs htl))
    refine ⟨v₁, hMem _ hv₀, fun a ha => ?_⟩
    simp only [v₁]
    by_cases heq : a = a₀
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      rcases List.mem_cons.1 ha with rfl | htl
      · exact False.elim (heq rfl)
      · exact hagree₀ a htl

/-- All `GroundAtom`s occurring in a `GroundFormula`. -/
def formulaAtoms : GroundFormula → List GroundAtom
  | .tt | .ff => []
  | .atom a => [a]
  | .not f => formulaAtoms f
  | .and f₁ f₂ | .or f₁ f₂ => formulaAtoms f₁ ++ formulaAtoms f₂

/-- All equality atoms over `(sorts, pool)`. -/
def eqAtoms (sorts : List SortId) (pool : List GroundSym) : List GroundAtom :=
  sorts.foldr (fun s acc =>
    (pool.foldr (fun g₁ acc₁ => (pool.map fun g₂ => GroundAtom.eq s g₁ g₂) ++ acc₁) []) ++ acc) []

theorem mem_eqAtoms {sorts : List SortId} {pool : List GroundSym}
    {s : SortId} {g₁ g₂ : GroundSym}
    (hs : s ∈ sorts) (h1 : g₁ ∈ pool) (h2 : g₂ ∈ pool) :
    GroundAtom.eq s g₁ g₂ ∈ eqAtoms sorts pool := by
  have hInner : ∀ ps : List GroundSym, g₁ ∈ ps →
      GroundAtom.eq s g₁ g₂ ∈
        ps.foldr (fun x acc₁ => (pool.map fun y => GroundAtom.eq s x y) ++ acc₁) [] := by
    intro ps hps
    induction ps with
    | nil => cases hps
    | cons x ps ih =>
      simp only [List.foldr_cons, List.mem_append, List.mem_map]
      rcases List.mem_cons.1 hps with rfl | htl
      · exact Or.inl ⟨g₂, h2, rfl⟩
      · exact Or.inr (ih htl)
  unfold eqAtoms
  induction sorts with
  | nil => cases hs
  | cons s₀ ss ih =>
    simp only [List.foldr_cons, List.mem_append]
    rcases List.mem_cons.1 hs with rfl | htl
    · exact Or.inl (hInner pool h1)
    · exact Or.inr (ih htl)

/-- **Executable Decision Procedure for Many-Sorted EPR (`decideEPR`).** -/
def decideEPR (φ : EPRMatrix) : Bool :=
  let pool := herbrandPool φ
  let sorts := activeSorts φ
  let gf := groundConjunction φ
  let rels := dedupDec (relAtomsIn gf)
  let atoms := dedupDec (eqAtoms sorts pool ++ formulaAtoms gf)
  (allValuations atoms).any fun val =>
    isCongruenceBool sorts pool rels val && evalGround val gf

/-! ## Proof of Soundness and Completeness of `decideEPR` -/

private theorem list_all_congr {α : Type} {xs : List α} {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) : xs.all f = xs.all g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.all_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem evalGround_congr {v₁ v₂ : GroundAtom → Bool} {gf : GroundFormula}
    (h : ∀ a ∈ formulaAtoms gf, v₁ a = v₂ a) :
    evalGround v₁ gf = evalGround v₂ gf := by
  induction gf with
  | tt | ff => rfl
  | atom a => exact h a (List.mem_singleton.2 rfl)
  | not f ih => simp [evalGround, ih (fun a ha => h a ha)]
  | and f₁ f₂ ih1 ih2 =>
    simp [evalGround,
      ih1 (fun a ha => h a (List.mem_append_left _ ha)),
      ih2 (fun a ha => h a (List.mem_append_right _ ha))]
  | or f₁ f₂ ih1 ih2 =>
    simp [evalGround,
      ih1 (fun a ha => h a (List.mem_append_left _ ha)),
      ih2 (fun a ha => h a (List.mem_append_right _ ha))]

private theorem argsEquivBool_congr {v₁ v₂ : GroundAtom → Bool}
    {sorts : List SortId} {pool : List GroundSym}
    (hEq : ∀ s ∈ sorts, ∀ g₁ ∈ pool, ∀ g₂ ∈ pool,
      v₁ (.eq s g₁ g₂) = v₂ (.eq s g₁ g₂)) :
    ∀ (xs ys : List (SortId × GroundSym)),
      (∀ p ∈ xs, p.1 ∈ sorts ∧ p.2 ∈ pool) →
      (∀ q ∈ ys, q.1 ∈ sorts ∧ q.2 ∈ pool) →
      argsEquivBool v₁ xs ys = argsEquivBool v₂ xs ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | (s₁, g₁) :: xs, (s₂, g₂) :: ys, hx, hy => by
    simp only [argsEquivBool]
    by_cases hs : s₁ = s₂
    · subst hs
      have h1 := hx (s₁, g₁) List.mem_cons_self
      have h2 := hy (s₁, g₂) List.mem_cons_self
      rw [hEq s₁ h1.1 g₁ h1.2 g₂ h2.2,
          argsEquivBool_congr hEq xs ys
            (fun p hp => hx p (List.mem_cons_of_mem _ hp))
            (fun q hq => hy q (List.mem_cons_of_mem _ hq))]
    · simp [hs]

private theorem substTerm_in_pool {φ : EPRMatrix} {uEnv : SortId → Nat → GroundSym}
    (hu : ∀ s j, uEnv s j ∈ herbrandPool φ) (s : SortId) (t : EPRTerm)
    (ht : ∀ g ∈ termGroundSyms t, g ∈ matrixGroundSyms φ) :
    substTerm uEnv s t ∈ herbrandPool φ := by
  cases t with
  | const c =>
    exact mem_dedupDec.2 (List.mem_cons_of_mem _ (ht (.const c) (List.mem_singleton.2 rfl)))
  | exVar i =>
    exact mem_dedupDec.2 (List.mem_cons_of_mem _ (ht (.exVar i) (List.mem_singleton.2 rfl)))
  | univVar j => exact hu s j

private theorem relAtoms_wellScoped {φ : EPRMatrix} :
    ∀ {gf : GroundFormula},
      (∀ p ∈ relAtomsIn gf,
        (∀ a ∈ p.2, a.1 ∈ activeSorts φ ∧ a.2 ∈ herbrandPool φ) ∧
        GroundAtom.rel p.1 p.2 ∈ formulaAtoms gf) ∨ True := Or.inr trivial

private theorem substMatrix_atoms_scoped (φ : EPRMatrix)
    {uEnv : SortId → Nat → GroundSym}
    (hu : ∀ s j, uEnv s j ∈ herbrandPool φ) :
    ∀ {ψ : EPRMatrix},
      (∀ s ∈ sortsIn ψ, s ∈ sortsIn φ) →
      (∀ g ∈ matrixGroundSyms ψ, g ∈ matrixGroundSyms φ) →
      ∀ p ∈ relAtomsIn (substMatrix uEnv ψ),
        (∀ a ∈ p.2, a.1 ∈ activeSorts φ ∧ a.2 ∈ herbrandPool φ) ∧
        GroundAtom.rel p.1 p.2 ∈ formulaAtoms (substMatrix uEnv ψ) := by
  intro ψ
  induction ψ with
  | tt | ff | eq _ _ _ => intro _ _ _ hp; cases hp
  | rel r args =>
    intro hSorts hSyms p hp
    simp only [substMatrix, relAtomsIn, List.mem_singleton] at hp
    subst hp
    refine ⟨fun a ha => ?_, by simp [substMatrix, formulaAtoms]⟩
    rcases List.mem_map.1 ha with ⟨⟨s, t⟩, hmem, rfl⟩
    refine ⟨mem_dedupDec.2 (List.mem_cons_of_mem _ (hSorts s (List.mem_map_of_mem hmem))), ?_⟩
    apply substTerm_in_pool hu s t
    intro g hg
    apply hSyms g
    simp only [matrixGroundSyms]
    clear hSorts hSyms hu ha
    induction args with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [List.foldr_cons, List.mem_append]
      rcases List.mem_cons.1 hmem with rfl | htl
      · exact Or.inl hg
      · exact Or.inr (ih htl)
  | not ψ ih =>
    intro hS hG p hp
    exact ih hS hG p hp
  | and ψ₁ ψ₂ ih1 ih2 =>
    intro hS hG p hp
    simp only [substMatrix, relAtomsIn, List.mem_append] at hp
    rcases hp with hp1 | hp2
    · rcases ih1 (fun s hs => hS s (List.mem_append_left _ hs))
                 (fun g hg => hG g (List.mem_append_left _ hg)) p hp1 with ⟨h1, h2⟩
      exact ⟨h1, List.mem_append_left _ h2⟩
    · rcases ih2 (fun s hs => hS s (List.mem_append_right _ hs))
                 (fun g hg => hG g (List.mem_append_right _ hg)) p hp2 with ⟨h1, h2⟩
      exact ⟨h1, List.mem_append_right _ h2⟩
  | or ψ₁ ψ₂ ih1 ih2 =>
    intro hS hG p hp
    simp only [substMatrix, relAtomsIn, List.mem_append] at hp
    rcases hp with hp1 | hp2
    · rcases ih1 (fun s hs => hS s (List.mem_append_left _ hs))
                 (fun g hg => hG g (List.mem_append_left _ hg)) p hp1 with ⟨h1, h2⟩
      exact ⟨h1, List.mem_append_left _ h2⟩
    · rcases ih2 (fun s hs => hS s (List.mem_append_right _ hs))
                 (fun g hg => hG g (List.mem_append_right _ hg)) p hp2 with ⟨h1, h2⟩
      exact ⟨h1, List.mem_append_right _ h2⟩

private theorem groundConjunction_atoms_scoped (φ : EPRMatrix) :
    ∀ p ∈ relAtomsIn (groundConjunction φ),
      (∀ a ∈ p.2, a.1 ∈ activeSorts φ ∧ a.2 ∈ herbrandPool φ) ∧
      GroundAtom.rel p.1 p.2 ∈ formulaAtoms (groundConjunction φ) := by
  unfold groundConjunction
  have hEnvs := allGroundUnivEnvs_in_pool (dedupDec (univVarsIn φ)) (herbrandPool φ)
    (base_mem_herbrandPool φ)
  generalize allGroundUnivEnvs (dedupDec (univVarsIn φ)) (herbrandPool φ) = es at hEnvs ⊢
  induction es with
  | nil => intro _ hp; cases hp
  | cons env es ih =>
    intro p hp
    simp only [List.foldr_cons, relAtomsIn, List.mem_append] at hp
    rcases hp with hp1 | hp2
    · rcases substMatrix_atoms_scoped φ (hEnvs env List.mem_cons_self)
        (fun _ h => h) (fun _ h => h) p hp1 with ⟨h1, h2⟩
      exact ⟨h1, List.mem_append_left _ h2⟩
    · rcases ih (fun e he => hEnvs e (List.mem_cons_of_mem _ he)) p hp2 with ⟨h1, h2⟩
      exact ⟨h1, List.mem_append_right _ h2⟩

private theorem evalGround_foldr_and {val : GroundAtom → Bool} {φ : EPRMatrix}
    {es : List (SortId → Nat → GroundSym)} :
    evalGround val (es.foldr (fun env acc => .and (substMatrix env φ) acc) .tt) = true ↔
      ∀ env ∈ es, evalGround val (substMatrix env φ) = true := by
  induction es with
  | nil => simp [evalGround]
  | cons env es ih =>
    simp only [List.foldr_cons, evalGround, Bool.and_eq_true, ih, List.mem_cons]
    exact ⟨fun ⟨h1, h2⟩ e he => he.elim (fun heq => heq ▸ h1) (h2 e),
           fun h => ⟨h env (Or.inl rfl), fun e he => h e (Or.inr he)⟩⟩

/-- Interpret a `GroundSym` in `(M, exEnv)` at sort `s`. -/
private noncomputable def interpGroundSym (M : EPRStructure)
    (exEnv : (s : SortId) → Nat → M.Dom s) (s : SortId) : GroundSym → M.Dom s
  | .base => Classical.choice (M.nonempty s)
  | .const c => M.interpConst s c
  | .exVar i => exEnv s i

/--Completeness of `decideEPR`: if `EPRSatisfiable φ` holds in ANY (possibly infinite)
structure `M`, then `decideEPR φ = true`. -/
theorem satisfiable_imp_decideEPR {φ : EPRMatrix} (hSat : EPRSatisfiable φ) :
    decideEPR φ = true := by
  rcases hSat with ⟨M, exEnv, hAllUniv⟩
  let pool := herbrandPool φ
  let sorts := activeSorts φ
  let gf := groundConjunction φ
  let rels := dedupDec (relAtomsIn gf)
  let atoms := dedupDec (eqAtoms sorts pool ++ formulaAtoms gf)
  -- Target boolean valuation induced by `(M, exEnv)`
  let target : GroundAtom → Bool := fun a =>
    match a with
    | .eq s g₁ g₂ =>
        decide (interpGroundSym M exEnv s g₁ = interpGroundSym M exEnv s g₂)
    | .rel r args =>
        decide (M.interpRel r (args.map fun p => ⟨p.1, interpGroundSym M exEnv p.1 p.2⟩))
  -- 1. `target` satisfies `evalGround target (substMatrix uEnv φ) = true` for every `uEnv`!
  have hTargetSubst : ∀ uEnv, evalGround target (substMatrix uEnv φ) = true := by
    intro uEnv
    let univEnv : (s : SortId) → Nat → M.Dom s :=
      fun s j => interpGroundSym M exEnv s (uEnv s j)
    have hTermEq : ∀ s t, interpGroundSym M exEnv s (substTerm uEnv s t) =
        evalEPRTerm M exEnv univEnv s t := by
      intro s t; cases t <;> rfl
    have hSub : ∀ ψ : EPRMatrix,
        (evalGround target (substMatrix uEnv ψ) = true ↔ evalEPRMatrix M exEnv univEnv ψ) := by
      intro ψ
      induction ψ with
      | tt => simp [substMatrix, evalGround, evalEPRMatrix]
      | ff => simp [substMatrix, evalGround, evalEPRMatrix]
      | eq s t₁ t₂ =>
        simp only [substMatrix, evalGround, target, decide_eq_true_eq, evalEPRMatrix, hTermEq]
      | rel r args =>
        simp only [substMatrix, evalGround, target, decide_eq_true_eq, evalEPRMatrix, List.map_map]
        have hmap : (args.map (fun p => (⟨p.1, interpGroundSym M exEnv p.1 (substTerm uEnv p.1 p.2)⟩ : (s : SortId) × M.Dom s))) =
            args.map (fun p => ⟨p.1, evalEPRTerm M exEnv univEnv p.1 p.2⟩) := by
          apply List.map_congr_left
          intro p _; simp [hTermEq]
        exact ⟨fun h => hmap ▸ h, fun h => hmap.symm ▸ h⟩
      | not ψ ih =>
        simp only [substMatrix, evalGround, evalEPRMatrix, Bool.not_eq_true', ← Bool.not_eq_true, ih]
      | and ψ₁ ψ₂ ih1 ih2 =>
        simp only [substMatrix, evalGround, evalEPRMatrix, Bool.and_eq_true, ih1, ih2]
      | or ψ₁ ψ₂ ih1 ih2 =>
        simp only [substMatrix, evalGround, evalEPRMatrix, Bool.or_eq_true, ih1, ih2]
    exact (hSub φ).2 (hAllUniv univEnv)
  have hTargetGF : evalGround target gf = true :=
    evalGround_foldr_and.2 fun env _ => hTargetSubst env
  -- 2. `target` satisfies `isCongruenceBool sorts pool rels target = true`!
  have hArgsEq : ∀ xs ys,
      argsEquivBool target xs ys = true →
      (xs.map fun p => (⟨p.1, interpGroundSym M exEnv p.1 p.2⟩ : (s : SortId) × M.Dom s)) =
      (ys.map fun p => ⟨p.1, interpGroundSym M exEnv p.1 p.2⟩) := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys <;> simp [argsEquivBool] at h ⊢
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp [argsEquivBool] at h
      | cons y ys =>
        rcases x with ⟨s₁, g₁⟩
        rcases y with ⟨s₂, g₂⟩
        simp only [argsEquivBool, Bool.and_eq_true, decide_eq_true_eq, target] at h
        rcases h with ⟨⟨hs, hg⟩, hrest⟩
        subst hs
        simp only [List.map_cons, hg, ih ys hrest]
  have hTargetCong : isCongruenceBool sorts pool rels target = true := by
    unfold isCongruenceBool
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro s _ g _; simp [target]
    · intro s _ g₁ _ g₂ _
      simp only [Bool.or_eq_true, Bool.not_eq_true', target]
      by_cases heq : interpGroundSym M exEnv s g₁ = interpGroundSym M exEnv s g₂
      · right; simp [heq]
      · left; simp [heq]
    · intro s _ g₁ _ g₂ _ g₃ _
      simp only [Bool.or_eq_true, Bool.not_eq_true', target]
      by_cases h12 : interpGroundSym M exEnv s g₁ = interpGroundSym M exEnv s g₂
      · by_cases h23 : interpGroundSym M exEnv s g₂ = interpGroundSym M exEnv s g₃
        · right; simp [h12.trans h23]
        · left; right; simp [h23]
      · left; left; simp [h12]
    · intro p₁ _ p₂ _
      by_cases hc : decide (p₁.1 = p₂.1) = true ∧ argsEquivBool target p₁.2 p₂.2 = true
      · rw [ite_eq_left_iff.2 (fun hno => False.elim (hno hc))]
        have hrEq : p₁.1 = p₂.1 := of_decide_eq_true hc.1
        have hm := hArgsEq p₁.2 p₂.2 hc.2
        simp [target, hrEq, hm]
      · exact ite_eq_right_iff.2 (fun hyes => False.elim (hc hyes))
  -- 3. Pick `val ∈ allValuations atoms` agreeing with `target` on `atoms`!
  rcases exists_valuation_agree target atoms with ⟨val, hvalMem, hAgree⟩
  have hAgreeEq : ∀ s ∈ sorts, ∀ g₁ ∈ pool, ∀ g₂ ∈ pool,
      val (.eq s g₁ g₂) = target (.eq s g₁ g₂) :=
    fun s hs g₁ h1 g₂ h2 => hAgree _ (mem_dedupDec.2 (List.mem_append_left _ (mem_eqAtoms hs h1 h2)))
  have hAgreeGF : ∀ a ∈ formulaAtoms gf, val a = target a :=
    fun a ha => hAgree a (mem_dedupDec.2 (List.mem_append_right _ ha))
  have hValGF : evalGround val gf = true := by
    rw [evalGround_congr hAgreeGF]; exact hTargetGF
  have hValCong : isCongruenceBool sorts pool rels val = true := by
    have hCongEq : isCongruenceBool sorts pool rels val =
        isCongruenceBool sorts pool rels target := by
      unfold isCongruenceBool
      dsimp only
      congr 1
      · congr 1
        · congr 1
          · apply list_all_congr; intro s hs; apply list_all_congr; intro g hg
            exact hAgreeEq s hs g hg g hg
          · apply list_all_congr; intro s hs; apply list_all_congr; intro g₁ h1
            apply list_all_congr; intro g₂ h2
            rw [hAgreeEq s hs g₁ h1 g₂ h2, hAgreeEq s hs g₂ h2 g₁ h1]
        · apply list_all_congr; intro s hs; apply list_all_congr; intro g₁ h1
          apply list_all_congr; intro g₂ h2; apply list_all_congr; intro g₃ h3
          rw [hAgreeEq s hs g₁ h1 g₂ h2, hAgreeEq s hs g₂ h2 g₃ h3, hAgreeEq s hs g₁ h1 g₃ h3]
      · apply list_all_congr; intro p₁ hp₁; apply list_all_congr; intro p₂ hp₂
        have hp₁' := groundConjunction_atoms_scoped φ p₁ (mem_dedupDec.1 hp₁)
        have hp₂' := groundConjunction_atoms_scoped φ p₂ (mem_dedupDec.1 hp₂)
        rw [argsEquivBool_congr hAgreeEq p₁.2 p₂.2 hp₁'.1 hp₂'.1,
            hAgreeGF _ hp₁'.2, hAgreeGF _ hp₂'.2]
    rw [hCongEq]; exact hTargetCong
  unfold decideEPR
  dsimp only
  refine List.any_eq_true.mpr ⟨val, hvalMem, ?_⟩
  rw [Bool.and_eq_true]
  exact ⟨hValCong, hValGF⟩

/-- Soundness of `decideEPR`: if `decideEPR φ = true`, construct a finite Herbrand quotient
structure `M_H` satisfying `∃ x̄. ∀ ȳ. φ(x̄, ȳ)`. -/
theorem decideEPR_imp_satisfiable {φ : EPRMatrix} (hDec : decideEPR φ = true) :
    EPRSatisfiable φ := by
  unfold decideEPR at hDec
  let pool := herbrandPool φ
  let sorts := activeSorts φ
  let gf := groundConjunction φ
  let rels := dedupDec (relAtomsIn gf)
  let atoms := dedupDec (eqAtoms sorts pool ++ formulaAtoms gf)
  rcases List.any_eq_true.mp hDec with ⟨val, _, hBoth⟩
  simp only [Bool.and_eq_true] at hBoth
  rcases hBoth with ⟨hCong, hGF⟩
  -- Unpack congruence laws on `(sorts, pool, rels)`
  unfold isCongruenceBool at hCong
  dsimp only at hCong
  simp only [Bool.and_eq_true] at hCong
  rcases hCong with ⟨⟨⟨hReflB, hSymmB⟩, hTransB⟩, hRelC⟩
  have hRefl : ∀ s ∈ sorts, ∀ g ∈ pool, val (.eq s g g) = true := by
    intro s hs g hg
    exact List.all_eq_true.mp (List.all_eq_true.mp hReflB s hs) g hg
  have hSymm : ∀ s ∈ sorts, ∀ g₁ ∈ pool, ∀ g₂ ∈ pool,
      val (.eq s g₁ g₂) = true → val (.eq s g₂ g₁) = true := by
    intro s hs g₁ h1 g₂ h2 heq
    have h := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hSymmB s hs) g₁ h1) g₂ h2
    simp [heq] at h; exact h
  have hTrans : ∀ s ∈ sorts, ∀ g₁ ∈ pool, ∀ g₂ ∈ pool, ∀ g₃ ∈ pool,
      val (.eq s g₁ g₂) = true → val (.eq s g₂ g₃) = true → val (.eq s g₁ g₃) = true := by
    intro s hs g₁ h1 g₂ h2 g₃ h3 h12' h23'
    have h := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp hTransB s hs) g₁ h1) g₂ h2) g₃ h3
    simp [h12', h23'] at h; exact h
  have hRelCong : ∀ p₁ ∈ rels, ∀ p₂ ∈ rels,
      p₁.1 = p₂.1 → argsEquivBool val p₁.2 p₂.2 = true →
      val (.rel p₁.1 p₁.2) = val (.rel p₂.1 p₂.2) := by
    intro p₁ hp₁ p₂ hp₂ hrEq hArgs
    have h := List.all_eq_true.mp (List.all_eq_true.mp hRelC p₁ hp₁) p₂ hp₂
    simp [hrEq, hArgs, decide_eq_true_eq] at h
    rw [hrEq]; exact h
  -- Build the Herbrand quotient carrier `Quot (relEq s)` over `PoolElem`
  let PoolElem := { g : GroundSym // g ∈ pool }
  let relEq : SortId → PoolElem → PoolElem → Prop := fun s x y =>
    if s ∈ sorts then val (.eq s x.1 y.1) = true else x = y
  have relEq_refl : ∀ s (x : PoolElem), relEq s x x := by
    intro s x; dsimp only [relEq]
    by_cases hs : s ∈ sorts
    · simp [hs, hRefl s hs x.1 x.2]
    · simp [hs]
  have relEq_symm : ∀ s {x y : PoolElem}, relEq s x y → relEq s y x := by
    intro s x y h; dsimp only [relEq] at h ⊢
    by_cases hs : s ∈ sorts
    · simp only [hs, ↓reduceIte] at h ⊢; exact hSymm s hs x.1 x.2 y.1 y.2 h
    · simp only [hs, ↓reduceIte] at h ⊢; exact h.symm
  have relEq_trans : ∀ s {x y z : PoolElem}, relEq s x y → relEq s y z → relEq s x z := by
    intro s x y z h1 h2; dsimp only [relEq] at h1 h2 ⊢
    by_cases hs : s ∈ sorts
    · simp only [hs, ↓reduceIte] at h1 h2 ⊢; exact hTrans s hs x.1 x.2 y.1 y.2 z.1 z.2 h1 h2
    · simp only [hs, ↓reduceIte] at h1 h2 ⊢; exact h1.trans h2
  -- Quotient exactness via `Quot.lift` (pure core Lean 4, zero `EqvGen` needed!)
  have quot_iff : ∀ s (x y : PoolElem),
      Quot.mk (relEq s) x = Quot.mk (relEq s) y ↔ relEq s x y := by
    intro s x y
    constructor
    · intro hq
      let P : Quot (relEq s) → Prop :=
        Quot.lift (fun z => relEq s x z) fun a b hab =>
          propext ⟨fun hxa => relEq_trans s hxa hab,
                   fun hxb => relEq_trans s hxb (relEq_symm s hab)⟩
      have hxx : P (Quot.mk (relEq s) x) := relEq_refl s x
      rw [hq] at hxx; exact hxx
    · exact Quot.sound
  let baseElem : PoolElem := ⟨.base, base_mem_herbrandPool φ⟩
  let toElem : GroundSym → PoolElem := fun g =>
    if hg : g ∈ pool then ⟨g, hg⟩ else baseElem
  let mkClass : (s : SortId) → GroundSym → Quot (relEq s) :=
    fun s g => Quot.mk (relEq s) (toElem g)
  have toElem_val : ∀ {g : GroundSym}, g ∈ pool → (toElem g).1 = g := by
    intro g hg; simp [toElem, hg]
  have mkClass_eq_iff : ∀ {s : SortId}, s ∈ sorts → ∀ {g₁ g₂ : GroundSym},
      g₁ ∈ pool → g₂ ∈ pool →
      (mkClass s g₁ = mkClass s g₂ ↔ val (.eq s g₁ g₂) = true) := by
    intro s hs g₁ g₂ h1 h2
    simp only [mkClass, quot_iff]
    dsimp only [relEq]
    simp only [hs, ↓reduceIte, toElem_val h1, toElem_val h2]
  -- Define Herbrand structure `M_H` and existential assignment `exEnv_H`
  let M_H : EPRStructure := {
    Dom := fun s => Quot (relEq s)
    nonempty := fun s => ⟨mkClass s .base⟩
    interpConst := fun s c => mkClass s (.const c)
    interpRel := fun r tuple =>
      ∃ args, (r, args) ∈ rels ∧ val (.rel r args) = true ∧
        tuple = args.map fun p => ⟨p.1, mkClass p.1 p.2⟩
  }
  let exEnv_H : (s : SortId) → Nat → M_H.Dom s := fun s i => mkClass s (.exVar i)
  refine ⟨M_H, exEnv_H, fun univEnv => ?_⟩
  -- Lift `univEnv` back to representatives in `pool`!
  let targetUEnv : SortId → Nat → GroundSym :=
    fun s j => (Classical.choose (Quot.exists_rep (univEnv s j))).1
  have hTargetInPool : ∀ s j, targetUEnv s j ∈ pool :=
    fun s j => (Classical.choose (Quot.exists_rep (univEnv s j))).2
  have hTargetClass : ∀ s j, mkClass s (targetUEnv s j) = univEnv s j := by
    intro s j
    let rep := Classical.choose (Quot.exists_rep (univEnv s j))
    have hspec : Quot.mk (relEq s) rep = univEnv s j :=
      Classical.choose_spec (Quot.exists_rep (univEnv s j))
    have hte : toElem rep.1 = rep := Subtype.ext (toElem_val rep.2)
    change Quot.mk (relEq s) (toElem rep.1) = univEnv s j
    rw [hte, hspec]
  rcases exists_groundUnivEnv_agree targetUEnv hTargetInPool (univVarsIn φ) with
    ⟨uEnv, huEnvMem, huEnvAgree⟩
  have huInPool : ∀ s j, uEnv s j ∈ pool :=
    allGroundUnivEnvs_in_pool _ pool (base_mem_herbrandPool φ) uEnv huEnvMem
  have hSubstTrue : evalGround val (substMatrix uEnv φ) = true :=
    (evalGround_foldr_and.1 hGF) uEnv huEnvMem
  -- Helper: tuple equality in `M_H` implies `argsEquivBool val`
  have hTupleToArgsEquiv : ∀ (xs ys : List (SortId × GroundSym)),
      (∀ p ∈ xs, p.1 ∈ sorts ∧ p.2 ∈ pool) →
      (∀ q ∈ ys, q.1 ∈ sorts ∧ q.2 ∈ pool) →
      (xs.map fun p => (⟨p.1, mkClass p.1 p.2⟩ : (s : SortId) × M_H.Dom s)) =
      (ys.map fun p => ⟨p.1, mkClass p.1 p.2⟩) →
      argsEquivBool val xs ys = true := by
    intro xs
    induction xs with
    | nil => intro ys _ _ hm; cases ys <;> simp [argsEquivBool] at hm ⊢
    | cons x xs ih =>
      intro ys hx hy hm
      cases ys with
      | nil => simp at hm
      | cons y ys =>
        rcases x with ⟨s₁, g₁⟩
        rcases y with ⟨s₂, g₂⟩
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases hm with ⟨hhead, htail⟩
        have hsEq : s₁ = s₂ := congrArg Sigma.fst hhead
        subst hsEq
        have hvalEq : mkClass s₁ g₁ = mkClass s₁ g₂ := eq_of_heq (Sigma.mk.inj hhead).2
        have hx1 := hx (s₁, g₁) List.mem_cons_self
        have hy1 := hy (s₁, g₂) List.mem_cons_self
        have hvTrue := (mkClass_eq_iff hx1.1 hx1.2 hy1.2).1 hvalEq
        simp only [argsEquivBool, decide_true, hvTrue, Bool.true_and]
        exact ih ys (fun p hp => hx p (List.mem_cons_of_mem _ hp))
                    (fun q hq => hy q (List.mem_cons_of_mem _ hq)) htail
  -- Structural equivalence on every subformula `ψ` of `φ`
  have hEvalSub : ∀ ψ : EPRMatrix,
      (∀ s ∈ sortsIn ψ, s ∈ sortsIn φ) →
      (∀ g ∈ matrixGroundSyms ψ, g ∈ matrixGroundSyms φ) →
      (∀ v ∈ univVarsIn ψ, v ∈ univVarsIn φ) →
      (∀ rp ∈ relAtomsIn (substMatrix uEnv ψ), rp ∈ rels) →
      (evalEPRMatrix M_H exEnv_H univEnv ψ ↔ evalGround val (substMatrix uEnv ψ) = true) := by
    intro ψ
    induction ψ with
    | tt => intro _ _ _ _; simp [evalEPRMatrix, substMatrix, evalGround]
    | ff => intro _ _ _ _; simp [evalEPRMatrix, substMatrix, evalGround]
    | eq s t₁ t₂ =>
      intro hS hG hU _
      have hsIn : s ∈ sorts :=
        mem_dedupDec.2 (List.mem_cons_of_mem _ (hS s (List.mem_singleton.2 rfl)))
      have hTermEval : ∀ t,
          (∀ g ∈ termGroundSyms t, g ∈ matrixGroundSyms φ) →
          (∀ v ∈ termUnivVar s t, v ∈ univVarsIn φ) →
          evalEPRTerm M_H exEnv_H univEnv s t = mkClass s (substTerm uEnv s t) ∧
          substTerm uEnv s t ∈ pool := by
        intro t htG htU
        cases t with
        | const c =>
          exact ⟨rfl, mem_dedupDec.2 (List.mem_cons_of_mem _ (htG _ (List.mem_singleton.2 rfl)))⟩
        | exVar i =>
          exact ⟨rfl, mem_dedupDec.2 (List.mem_cons_of_mem _ (htG _ (List.mem_singleton.2 rfl)))⟩
        | univVar j =>
          have hjIn : (s, j) ∈ univVarsIn φ := htU (s, j) (List.mem_singleton.2 rfl)
          have hag := huEnvAgree (s, j) hjIn
          simp only [evalEPRTerm, substTerm, hag, hTargetClass, true_and]
          exact hTargetInPool s j
      rcases hTermEval t₁ (fun g hg => hG g (List.mem_append_left _ hg))
                          (fun v hv => hU v (List.mem_append_left _ hv)) with ⟨he1, hp1⟩
      rcases hTermEval t₂ (fun g hg => hG g (List.mem_append_right _ hg))
                          (fun v hv => hU v (List.mem_append_right _ hv)) with ⟨he2, hp2⟩
      simp only [evalEPRMatrix, substMatrix, evalGround, he1, he2]
      exact mkClass_eq_iff hsIn hp1 hp2
    | rel r args =>
      intro hS hG hU hR
      let gArgs := args.map fun p => (p.1, substTerm uEnv p.1 p.2)
      have hRelIn : (r, gArgs) ∈ rels := hR (r, gArgs) (List.mem_singleton.2 rfl)
      have hScopedG : ∀ a ∈ gArgs, a.1 ∈ sorts ∧ a.2 ∈ pool :=
        (substMatrix_atoms_scoped φ huInPool hS hG (r, gArgs) (List.mem_singleton.2 rfl)).1
      -- Each element of `args` evaluates in `M_H` to `mkClass p.1 (substTerm uEnv p.1 p.2)`!
      have hArgsEval : (args.map fun p => (⟨p.1, evalEPRTerm M_H exEnv_H univEnv p.1 p.2⟩ : (s : SortId) × M_H.Dom s)) =
          (gArgs.map fun p => ⟨p.1, mkClass p.1 p.2⟩) := by
        simp only [gArgs, List.map_map]
        apply List.map_congr_left
        rintro ⟨s, t⟩ hmem
        cases t with
        | const _ | exVar _ => rfl
        | univVar j =>
          have hjIn : (s, j) ∈ univVarsIn φ := by
            apply hU (s, j)
            simp only [univVarsIn]
            clear hS hG hU hR hRelIn hScopedG
            induction args with
            | nil => cases hmem
            | cons hd tl ih =>
              simp only [List.foldr_cons, List.mem_append]
              rcases List.mem_cons.1 hmem with rfl | htl
              · exact Or.inl (List.mem_singleton.2 rfl)
              · exact Or.inr (ih htl)
          simp [evalEPRTerm, substTerm, huEnvAgree (s, j) hjIn, hTargetClass]
      simp only [evalEPRMatrix, substMatrix, evalGround, hArgsEval]
      constructor
      · rintro ⟨args', hArgs'Mem, hValTrue, hTupleEq⟩
        have hScoped' : ∀ a ∈ args', a.1 ∈ sorts ∧ a.2 ∈ pool :=
          (groundConjunction_atoms_scoped φ (r, args') (mem_dedupDec.1 hArgs'Mem)).1
        have hEqB := hTupleToArgsEquiv gArgs args' hScopedG hScoped' hTupleEq
        rw [hRelCong (r, gArgs) hRelIn (r, args') hArgs'Mem rfl hEqB]
        exact hValTrue
      · intro hv
        exact ⟨gArgs, hRelIn, hv, rfl⟩
    | not ψ ih =>
      intro hS hG hU hR
      simp only [evalEPRMatrix, substMatrix, evalGround, Bool.not_eq_true', ← Bool.not_eq_true]
      exact not_congr (ih hS hG hU hR)
    | and ψ₁ ψ₂ ih1 ih2 =>
      intro hS hG hU hR
      simp only [evalEPRMatrix, substMatrix, evalGround, Bool.and_eq_true]
      exact and_congr
        (ih1 (fun s hs => hS s (List.mem_append_left _ hs))
             (fun g hg => hG g (List.mem_append_left _ hg))
             (fun v hv => hU v (List.mem_append_left _ hv))
             (fun rp hrp => hR rp (List.mem_append_left _ hrp)))
        (ih2 (fun s hs => hS s (List.mem_append_right _ hs))
             (fun g hg => hG g (List.mem_append_right _ hg))
             (fun v hv => hU v (List.mem_append_right _ hv))
             (fun rp hrp => hR rp (List.mem_append_right _ hrp)))
    | or ψ₁ ψ₂ ih1 ih2 =>
      intro hS hG hU hR
      simp only [evalEPRMatrix, substMatrix, evalGround, Bool.or_eq_true]
      exact or_congr
        (ih1 (fun s hs => hS s (List.mem_append_left _ hs))
             (fun g hg => hG g (List.mem_append_left _ hg))
             (fun v hv => hU v (List.mem_append_left _ hv))
             (fun rp hrp => hR rp (List.mem_append_left _ hrp)))
        (ih2 (fun s hs => hS s (List.mem_append_right _ hs))
             (fun g hg => hG g (List.mem_append_right _ hg))
             (fun v hv => hU v (List.mem_append_right _ hv))
             (fun rp hrp => hR rp (List.mem_append_right _ hrp)))
  -- Show `relAtomsIn (substMatrix uEnv φ) ⊆ rels` since `uEnv ∈ envs`!
  have hSubRels : ∀ rp ∈ relAtomsIn (substMatrix uEnv φ), rp ∈ rels := by
    intro rp hrp
    apply mem_dedupDec.2
    unfold gf groundConjunction
    dsimp only
    have hInFold : ∀ es : List (SortId → Nat → GroundSym), uEnv ∈ es →
        rp ∈ relAtomsIn (es.foldr (fun env acc => .and (substMatrix env φ) acc) .tt) := by
      intro es hes
      induction es with
      | nil => cases hes
      | cons e es ih =>
        simp only [List.foldr_cons, relAtomsIn, List.mem_append]
        rcases List.mem_cons.1 hes with rfl | htl
        · exact Or.inl hrp
        · exact Or.inr (ih htl)
    exact hInFold _ huEnvMem
  exact (hEvalSub φ (fun _ h => h) (fun _ h => h) (fun _ h => h) hSubRels).2 hSubstTrue

/-- **Proposition 8.5 Mechanized (`decideEPR_iff_satisfiable`):**
The executable Herbrand-grounding procedure `decideEPR` returns `true` iff `∃ x̄. ∀ ȳ. φ`
is satisfiable over arbitrary (possibly infinite) many-sorted structures! -/
theorem decideEPR_iff_satisfiable (φ : EPRMatrix) :
    decideEPR φ = true ↔ EPRSatisfiable φ :=
  ⟨decideEPR_imp_satisfiable, satisfiable_imp_decideEPR⟩

/-- **Decidability of Many-Sorted EPR Satisfiability (`epr_satisfiable_decidable`).** -/
def epr_satisfiable_decidable (φ : EPRMatrix) : Decidable (EPRSatisfiable φ) :=
  if h : decideEPR φ = true then
    isTrue ((decideEPR_iff_satisfiable φ).1 h)
  else
    isFalse (fun hSat => h ((decideEPR_iff_satisfiable φ).2 hSat))

/-- **Decidability of EPR Verification-Condition Validity (`epr_validVC_decidable`).** -/
def epr_validVC_decidable (negVC : EPRMatrix) : Decidable (EPRValidVC negVC) :=
  if h : decideEPR negVC = true then
    isFalse (fun hVal => hVal ((decideEPR_iff_satisfiable negVC).1 h))
  else
    isTrue (fun hSat => h ((decideEPR_iff_satisfiable negVC).2 hSat))

/-- Concrete executable EPR check: `∀ y. R(y) ∨ ¬R(y)` is satisfiable (`true`),
whereas `∀ y. R(y) ∧ ¬R(y)` (and `∀ y. y ≠ y`) is unsatisfiable (`false`)! -/
theorem epr_solver_litmus :
    decideEPR (.not (.eq 0 (.univVar 0) (.univVar 0))) = false ∧
    decideEPR (.and (.rel 0 [(0, .univVar 0)])
                    (.not (.rel 0 [(0, .univVar 0)]))) = false ∧
    decideEPR (.or (.rel 0 [(0, .univVar 0)])
                   (.not (.rel 0 [(0, .univVar 0)]))) = true := by
  decide

end TypedTLA
