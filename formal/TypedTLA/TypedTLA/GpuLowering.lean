/-!
# Typed TLA: GPU Lowering Soundness (Slush & Boulanger Lowering Rules)

Mechanizes and adversarially audits the GPU lowering transformations in
`crates/spock_gpu/src/lower.rs`:

1. **Three-Valued Short-Circuit Boolean Folding (`foldBinSC_sound`,
   `pairPass_eval_eq`, `foldBinSC_or_right_true_counterexample`,
   `foldBinSC_and_right_false_counterexample`)**:
   - Proves all 6 rewrite rules in `fold_balanced_bin` preserve exact left-to-right
     short-circuit evaluation over `{error, false, true}`.
   - Proves sharpness counterexamples showing why `(Or, _, true)` and `(And, _, false)`
     are unsound when the left operand can error.
2. **Static `SetOf` Bitmask Unpacking & Constant `Subsets` (`unpackMask_mem_iff`,
   `powersetMasks_length`, `powersetMasks_complete`)**:
   - Proves unpacking a static bitmask over a finite domain preserves exact membership,
     and bitmask enumeration over `n` elements yields all `2^n` subsets with exact
     membership characterization.
3. **Constant-Set Minus Runtime Bitset (`constDiff_sound`,
   `constDiff_disjoint_drop_counterexample`)**:
   - Proves `(base_vals - r)` with strict `r` evaluation agrees with exact set difference
     on defined bitsets and propagates `r`'s runtime error even when `base_vals` is empty
     or disjoint from `r`'s domain.
   - Exhibits the counterexample showing that skipping `r` on disjoint/empty `base_vals`
     unsoundly swallows errors.
4. **Conditional Over Two Constant `Set<Int>`s (`ifConstSets_sound`)**:
   - Proves lowering `if cond { tv } else { ov }` into a `WideSet` over `dom = tv ∪ ov`
     preserves exact membership and `cond`'s errors (even when `tv = ov = []`).
5. **WideSet Bit Remapping Into Packed Target Domain (`packWideSet_preserves_eval_err`,
   `packWideSet_oob_triggers_range_viol`, `packWideSet_in_domain_exact`,
   `packWideSet_skip_zero_possible_counterexample`)**:
   - Proves `sym_to_expr_typed` on `Sym::WideSet` preserves exact bits for in-domain
     elements, triggers `RangeViol` iff a live out-of-domain element is set, and
     preserves chunk evaluation errors even when `possible = 0` via `(chunk & 0) | out`.
   - Exhibits the sharpness counterexample showing that omitting the `possible = 0`
     fallible-chunk guard silently swallows errors in `if (1/0 == 0) { {} } else { {} }`.
-/

namespace TypedTLA

/-! ### Part 1: Three-Valued Short-Circuit Boolean Folding (`fold_balanced_bin`) -/

/-- Three-valued boolean result: `none` denotes a runtime evaluation error,
    `some b` denotes a defined boolean `b`. -/
abbrev Val3 := Option Bool

/-- Left-to-right short-circuit disjunction over `Val3`. -/
def evalOr3 (a b : Val3) : Val3 :=
  match a with
  | none => none
  | some true => some true
  | some false => b

/-- Left-to-right short-circuit conjunction over `Val3`. -/
def evalAnd3 (a b : Val3) : Val3 :=
  match a with
  | none => none
  | some false => some false
  | some true => b

/-- Boolean binary operator used by `fold_balanced_bin`. -/
inductive BoolOp where
  | orOp
  | andOp
  deriving DecidableEq, Repr

/-- Semantics of `BoolOp` over `Val3`. -/
def evalBoolOp (op : BoolOp) (a b : Val3) : Val3 :=
  match op with
  | .orOp => evalOr3 a b
  | .andOp => evalAnd3 a b

/-- Minimal boolean expression AST for `fold_balanced_bin`. -/
inductive BExpr (ρ : Type) where
  | lit (b : Bool)
  | atom (f : ρ → Val3)
  | bin (op : BoolOp) (lhs rhs : BExpr ρ)

/-- Exact left-to-right short-circuit evaluation of `BExpr`. -/
def evalBExpr {ρ : Type} (env : ρ) : BExpr ρ → Val3
  | .lit b => some b
  | .atom f => f env
  | .bin op l r => evalBoolOp op (evalBExpr env l) (evalBExpr env r)

/-- Exact mirror of `fold_balanced_bin`'s 6 local folding rules in `crates/spock_gpu/src/lower.rs`. -/
def foldBinSC {ρ : Type} (op : BoolOp) (a b : BExpr ρ) : BExpr ρ :=
  match op, a, b with
  | .orOp, .lit true, _ => .lit true
  | .orOp, .lit false, _ => b
  | .orOp, _, .lit false => a
  | .andOp, .lit false, _ => .lit false
  | .andOp, .lit true, _ => b
  | .andOp, _, .lit true => a
  | _, _, _ => .bin op a b

private theorem evalOr3_false_right (x : Val3) : evalOr3 x (some false) = x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

private theorem evalAnd3_true_right (x : Val3) : evalAnd3 x (some true) = x := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

/-- Soundness of all 6 local rewrite rules in `fold_balanced_bin` over `Val3`. -/
theorem foldBinSC_sound {ρ : Type} (env : ρ) (op : BoolOp) (a b : BExpr ρ) :
    evalBExpr env (foldBinSC op a b) = evalBoolOp op (evalBExpr env a) (evalBExpr env b) := by
  cases op with
  | orOp =>
    cases a with
    | lit ba =>
      cases ba <;> rfl
    | atom fa =>
      cases b with
      | lit bb =>
        cases bb
        · exact (evalOr3_false_right (fa env)).symm
        · rfl
      | atom _ => rfl
      | bin _ _ _ => rfl
    | bin op1 l1 r1 =>
      cases b with
      | lit bb =>
        cases bb
        · exact (evalOr3_false_right (evalBExpr env (.bin op1 l1 r1))).symm
        · rfl
      | atom _ => rfl
      | bin _ _ _ => rfl
  | andOp =>
    cases a with
    | lit ba =>
      cases ba <;> rfl
    | atom fa =>
      cases b with
      | lit bb =>
        cases bb
        · rfl
        · exact (evalAnd3_true_right (fa env)).symm
      | atom _ => rfl
      | bin _ _ _ => rfl
    | bin op1 l1 r1 =>
      cases b with
      | lit bb =>
        cases bb
        · rfl
        · exact (evalAnd3_true_right (evalBExpr env (.bin op1 l1 r1))).symm
      | atom _ => rfl
      | bin _ _ _ => rfl

/-- Helper: single pass of pairwise combining with `comb`. -/
def pairPass {α : Type} (comb : α → α → α) : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => comb x y :: pairPass comb rest

/-- Pairwise pass preserves evaluation when `comb` preserves `evalBoolOp op`. -/
theorem pairPass_eval_eq {ρ : Type} (env : ρ) (op : BoolOp) (xs : List (BExpr ρ)) :
    (pairPass (foldBinSC op) xs).map (evalBExpr env) =
      (pairPass (BExpr.bin op) xs).map (evalBExpr env) := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [pairPass, List.map_cons, foldBinSC_sound, evalBExpr]
    rw [pairPass_eval_eq env op rest]

/-- The identity used for existential and universal Boolean reductions. -/
def BoolOp.identity : BoolOp → Bool
  | .orOp => false
  | .andOp => true

/-- Sequential semantics preserving the left-to-right order of failures. -/
def evalBoolChain {ρ : Type} (env : ρ) (op : BoolOp) : List (BExpr ρ) → Val3
  | [] => some op.identity
  | x :: xs => evalBoolOp op (evalBExpr env x) (evalBoolChain env op xs)

private theorem evalBoolOp_assoc (op : BoolOp) (a b c : Val3) :
    evalBoolOp op (evalBoolOp op a b) c = evalBoolOp op a (evalBoolOp op b c) := by
  cases op <;> cases a with
  | none => rfl
  | some a => cases a <;> rfl

private theorem evalBoolOp_right_id (op : BoolOp) (a : Val3) :
    evalBoolOp op a (some op.identity) = a := by
  cases op with
  | orOp => exact evalOr3_false_right a
  | andOp => exact evalAnd3_true_right a

private theorem pairPass_chain {ρ : Type} (env : ρ) (op : BoolOp) (xs : List (BExpr ρ)) :
    evalBoolChain env op (pairPass (foldBinSC op) xs) = evalBoolChain env op xs := by
  match xs with
  | [] | [_] => rfl
  | a :: b :: rest =>
    simp only [pairPass, evalBoolChain, foldBinSC_sound]
    rw [pairPass_chain env op rest, evalBoolOp_assoc]

private theorem pairPass_le {α : Type} (comb : α → α → α) (xs : List α) :
    (pairPass comb xs).length ≤ xs.length := by
  match xs with
  | [] | [_] => exact Nat.le_refl _
  | _ :: _ :: rest =>
    simp only [pairPass, List.length_cons]
    have := pairPass_le comb rest
    omega

private theorem pairPass_decreases {α : Type} (comb : α → α → α) (a b : α) (xs : List α) :
    (pairPass comb (a :: b :: xs)).length < (a :: b :: xs).length := by
  simp only [pairPass, List.length_cons]
  have := pairPass_le comb xs
  omega

/-- Iterate the Rust pairwise pass to one expression, using the quantifier identity on empty input. -/
def foldBalancedBin {ρ : Type} (op : BoolOp) : List (BExpr ρ) → BExpr ρ
  | [] => .lit op.identity
  | [x] => x
  | a :: b :: xs => foldBalancedBin op (pairPass (foldBinSC op) (a :: b :: xs))
termination_by xs => xs.length
decreasing_by exact pairPass_decreases _ _ _ _

/-- The complete balanced reduction, including an odd last item and empty input,
    agrees with sequential three-valued evaluation. -/
theorem foldBalancedBin_sound {ρ : Type} (env : ρ) (op : BoolOp) (xs : List (BExpr ρ)) :
    evalBExpr env (foldBalancedBin op xs) = evalBoolChain env op xs := by
  match xs with
  | [] => rw [foldBalancedBin]; rfl
  | [x] => rw [foldBalancedBin]; exact (evalBoolOp_right_id op (evalBExpr env x)).symm
  | a :: b :: rest =>
    rw [foldBalancedBin, foldBalancedBin_sound env op (pairPass (foldBinSC op) (a :: b :: rest)),
        pairPass_chain]
termination_by xs.length
decreasing_by exact pairPass_decreases _ _ _ _

/-- Sharpness counterexample 1: folding `(Or, a, lit true) → lit true` is UNSOUND
    when `a` can error (div-by-zero on left would be swallowed). -/
theorem foldBinSC_or_right_true_counterexample :
    evalOr3 none (some true) ≠ some true := by
  decide

/-- Sharpness counterexample 2: folding `(And, a, lit false) → lit false` is UNSOUND
    when `a` can error. -/
theorem foldBinSC_and_right_false_counterexample :
    evalAnd3 none (some false) ≠ some false := by
  decide

/-! ### Part 2: Static `SetOf` Bitmask Unpacking & Constant `Subsets` -/

/-- Unpack the elements of `dom` whose bit is set in `mask`. -/
def unpackMask {α : Type} (dom : List α) (mask : Nat) : List α :=
  (dom.zipIdx).filterMap fun p => if mask.testBit p.2 then some p.1 else none

/-- Exact membership characterization of static `SetOf` bitmask unpacking. -/
theorem unpackMask_mem_iff {α : Type} [DecidableEq α]
    (dom : List α) (mask : Nat) (x : α) :
    x ∈ unpackMask dom mask ↔
      ∃ i, ∃ h : i < dom.length, dom[i] = x ∧ mask.testBit i = true := by
  unfold unpackMask
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, i⟩, hmem, hsome⟩
    have hzi := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero] at hzi
    obtain ⟨_, hlt, hget⟩ := hzi
    dsimp only at hsome
    by_cases hbit : mask.testBit i = true
    · simp only [hbit, ↓reduceIte, Option.some.injEq] at hsome
      exact ⟨i, hlt, hget.symm.trans hsome, hbit⟩
    · simp only [hbit, ↓reduceIte, reduceCtorEq] at hsome
  · rintro ⟨i, hlt, hget, hbit⟩
    refine ⟨(x, i), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simp [hlt, hget]
    · simp [hbit]

/-- Bitmask powerset enumeration over `vals` (mirrors `Builtin::Subsets` in `lower.rs`). -/
def powersetMasks {α : Type} (vals : List α) : List (List α) :=
  (List.range (2 ^ vals.length)).map (unpackMask vals)

/-- Exact cardinality: `powersetMasks vals` produces `2 ^ vals.length` subsets. -/
theorem powersetMasks_length {α : Type} (vals : List α) :
    (powersetMasks vals).length = 2 ^ vals.length := by
  simp [powersetMasks]

/-- Encode a predicate `p : Nat → Bool` over indices `0..n-1` as an `n`-bit mask. -/
def encodeMask (n : Nat) (p : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => encodeMask k p ||| (if p k then 1 <<< k else 0)

theorem encodeMask_lt (n : Nat) (p : Nat → Bool) : encodeMask n p < 2 ^ n := by
  induction n with
  | zero => simp [encodeMask]
  | succ k ih =>
    simp only [encodeMask]
    have hpow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    by_cases hp : p k = true
    · simp only [hp, ↓reduceIte]
      have hshift : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
      rw [hshift]
      exact Nat.or_lt_two_pow (Nat.lt_trans ih hpow) hpow
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
      exact Nat.lt_trans ih hpow

theorem encodeMask_testBit (n : Nat) (p : Nat → Bool) (i : Nat) (hi : i < n) :
    (encodeMask n p).testBit i = p i := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [encodeMask, Nat.testBit_or]
    by_cases hik : i = k
    · subst hik
      have hlt : encodeMask i p < 2 ^ i := encodeMask_lt i p
      rw [Nat.testBit_lt_two_pow hlt, Bool.false_or]
      cases hpi : p i <;> simp [Nat.shiftLeft_eq]
    · have hik' : i < k := by omega
      rw [ih hik']
      cases hpk : p k
      · simp
      · simp [Nat.shiftLeft_eq, Ne.symm hik]

/-- Completeness of `powersetMasks`: every subset predicate `p` over `vals` is realized
    by a mask `m < 2 ^ vals.length` in `powersetMasks vals`. -/
theorem powersetMasks_complete {α : Type} [DecidableEq α] (vals : List α) (p : Nat → Bool) :
    unpackMask vals (encodeMask vals.length p) ∈ powersetMasks vals ∧
      ∀ i (_hi : i < vals.length), (encodeMask vals.length p).testBit i = p i := by
  constructor
  · unfold powersetMasks
    exact List.mem_map.mpr ⟨encodeMask vals.length p, List.mem_range.mpr (encodeMask_lt _ _), rfl⟩
  · intro i hi
    exact encodeMask_testBit vals.length p i hi

/-! ### Part 3: Constant-Set Minus Runtime Bitset (`BinOp::Diff` `Const - r`) -/

/-- Evaluates `base_vals - r` strictly (always evaluating `r` first, even if `base_vals`
    is empty or disjoint from `rdom`). -/
def evalConstDiffSpec {α : Type} [DecidableEq α]
    (base_vals : List α) (r : Option (List α)) : Option (List α) :=
  r.map fun rs => base_vals.filter (fun x => !(rs.contains x))

/-- GPU lowered representation of `base_vals - r`:
    strictly binds `r`'s bitmask `rmask` (propagating `none` if `r` errors), then computes
    the output mask over `base_vals` by testing membership in `rdom`. -/
def lowerConstDiff {α : Type} [DecidableEq α]
    (base_vals rdom : List α) (rmask : Option Nat) : Option Nat :=
  rmask.map fun m =>
    encodeMask base_vals.length fun bi =>
      if hbi : bi < base_vals.length then
        let bv := base_vals[bi]
        match rdom.idxOf? bv with
        | none => true
        | some rj => !(m.testBit rj)
      else
        false

private theorem idxOf?_some_getElem {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (x : α) (j : Nat),
      xs.idxOf? x = some j → ∃ h : j < xs.length, xs[j] = x := by
  intro xs x
  induction xs with
  | nil =>
    intro j h
    simp [List.idxOf?] at h
  | cons a tl ih =>
    intro j h
    simp only [List.idxOf?_cons] at h
    by_cases hax : a = x
    · subst hax
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.zero_lt_succ _, rfl⟩
    · have hne : (a == x) = false := beq_false_of_ne hax
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      cases htl : tl.idxOf? x with
      | none =>
        rw [htl] at h
        cases h
      | some j' =>
        rw [htl] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hlt', hget'⟩ := ih j' htl
        exact ⟨Nat.succ_lt_succ hlt', hget'⟩

private theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup →
      ∀ {i j : Nat} (hi : i < xs.length) (hj : j < xs.length),
        xs[i] = xs[j] → i = j := by
  intro xs hnd
  induction xs with
  | nil =>
    intro i _ hi
    cases hi
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hnotmem, hndtl⟩ := hnd
    intro i j hi hj heq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : a ∈ tl := heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
        exact absurd hmem hnotmem
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : a ∈ tl := heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
        exact absurd hmem hnotmem
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hndtl (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem mem_unpackMask_of_nodup_idxOf? {α : Type} [DecidableEq α]
    (rdom : List α) (hnodup : rdom.Nodup) (m : Nat) (x : α) :
    (unpackMask rdom m).contains x =
      match rdom.idxOf? x with
      | none => false
      | some rj => m.testBit rj := by
  cases hidx : rdom.idxOf? x with
  | none =>
    rw [Bool.eq_false_iff]
    intro hc
    rw [List.contains_iff_mem, unpackMask_mem_iff] at hc
    obtain ⟨j, hlt, hget, _⟩ := hc
    have hmem : x ∈ rdom := hget ▸ List.getElem_mem hlt
    exact (List.idxOf?_eq_none_iff.mp hidx) hmem
  | some rj =>
    obtain ⟨hlt, hget⟩ := idxOf?_some_getElem rdom x rj hidx
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem, unpackMask_mem_iff]
    constructor
    · rintro ⟨j', hlt', hget', hbit⟩
      have heq : j' = rj := nodup_getElem_inj hnodup hlt' hlt (hget'.trans hget.symm)
      subst heq
      exact hbit
    · intro hbit
      exact ⟨rj, hlt, hget, hbit⟩

/-- Soundness of `BinOp::Diff` (`Const - r`) with strict rhs binding:
    preserves exact set difference on every element AND preserves runtime errors in `r`,
    even when `base_vals` is empty or disjoint from `rdom`. -/
theorem constDiff_sound {α : Type} [DecidableEq α]
    (base_vals rdom : List α) (hrnodup : rdom.Nodup) (rmask : Option Nat) :
    match lowerConstDiff base_vals rdom rmask,
          evalConstDiffSpec base_vals (rmask.map (unpackMask rdom)) with
    | none, none => True
    | some outMask, some outSpec => ∀ x, x ∈ unpackMask base_vals outMask ↔ x ∈ outSpec
    | _, _ => False := by
  cases rmask with
  | none => trivial
  | some m =>
    simp only [lowerConstDiff, evalConstDiffSpec, Option.map_some]
    intro x
    rw [unpackMask_mem_iff, List.mem_filter]
    constructor
    · rintro ⟨bi, hbi, hget, hbit⟩
      rw [encodeMask_testBit base_vals.length _ bi hbi] at hbit
      simp only [hbi, ↓reduceDIte, hget] at hbit
      refine ⟨hget ▸ List.getElem_mem hbi, ?_⟩
      rw [mem_unpackMask_of_nodup_idxOf? rdom hrnodup m x]
      cases hidx : rdom.idxOf? x with
      | none => simp
      | some rj =>
        rw [hidx] at hbit
        exact hbit
    · rintro ⟨hmem, hnot⟩
      obtain ⟨bi, hbi, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨bi, hbi, hget, ?_⟩
      rw [encodeMask_testBit base_vals.length _ bi hbi]
      simp only [hbi, ↓reduceDIte, hget]
      rw [mem_unpackMask_of_nodup_idxOf? rdom hrnodup m x] at hnot
      cases hidx : rdom.idxOf? x with
      | none => rfl
      | some rj =>
        rw [hidx] at hnot
        exact hnot

/-- Sharpness counterexample: dropping a fallible rhs `rmask = none` when `base_vals = []`
    unsoundly produces `some []` instead of propagating `none`. -/
theorem constDiff_disjoint_drop_counterexample :
    evalConstDiffSpec ([] : List Nat) (none : Option (List Nat)) = none ∧
      (some ([] : List Nat)) ≠ evalConstDiffSpec ([] : List Nat) none := by
  simp [evalConstDiffSpec]

/-! ### Part 4: Conditional Over Two Constant Sets (`lower_if_sym` on `Type::Set`) -/

/-- Exact semantics of `if cond { tv } else { ov }`. -/
def evalIfConstSets {α : Type} (cond : Val3) (tv ov : List α) : Option (List α) :=
  match cond with
  | none => none
  | some true => some tv
  | some false => some ov

/-- GPU lowered `WideSet` chunk for `if cond { tv } else { ov }` over `dom`
    (assuming `tv ⊆ dom` and `ov ⊆ dom`):
    preserves `cond`'s error even when `tMask = oMask` (including `tv = ov = []`). -/
def lowerIfConstSets {α : Type} [DecidableEq α]
    (dom tv ov : List α) (cond : Val3) : Option Nat :=
  let tMask := encodeMask dom.length fun i => if h : i < dom.length then tv.contains dom[i] else false
  let oMask := encodeMask dom.length fun i => if h : i < dom.length then ov.contains dom[i] else false
  match cond with
  | none => none
  | some true => some tMask
  | some false => some oMask

/-- Soundness of `lower_if_sym` over two constant sets: preserves exact membership
    for all elements and preserves `cond`'s runtime error even when `tv = ov = []`. -/
theorem ifConstSets_sound {α : Type} [DecidableEq α]
    (dom tv ov : List α) (htv : ∀ x ∈ tv, x ∈ dom) (hov : ∀ x ∈ ov, x ∈ dom) (cond : Val3) :
    match lowerIfConstSets dom tv ov cond, evalIfConstSets cond tv ov with
    | none, none => True
    | some outMask, some outSpec => ∀ x, x ∈ unpackMask dom outMask ↔ x ∈ outSpec
    | _, _ => False := by
  cases cond with
  | none => trivial
  | some b =>
    cases b <;> simp only [lowerIfConstSets, evalIfConstSets] <;> intro x
    · rw [unpackMask_mem_iff]
      constructor
      · rintro ⟨i, hi, hget, hbit⟩
        rw [encodeMask_testBit dom.length _ i hi] at hbit
        simp only [hi, ↓reduceDIte, hget, List.contains_iff_mem] at hbit
        exact hbit
      · intro hx
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (hov x hx)
        refine ⟨i, hi, hget, ?_⟩
        rw [encodeMask_testBit dom.length _ i hi]
        simp only [hi, ↓reduceDIte, hget, List.contains_iff_mem]
        exact hx
    · rw [unpackMask_mem_iff]
      constructor
      · rintro ⟨i, hi, hget, hbit⟩
        rw [encodeMask_testBit dom.length _ i hi] at hbit
        simp only [hi, ↓reduceDIte, hget, List.contains_iff_mem] at hbit
        exact hbit
      · intro hx
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (htv x hx)
        refine ⟨i, hi, hget, ?_⟩
        rw [encodeMask_testBit dom.length _ i hi]
        simp only [hi, ↓reduceDIte, hget, List.contains_iff_mem]
        exact hx

/-! ### Part 5: Packing `Sym::WideSet` Into a Bounded Target Bitset (`sym_to_expr_typed`) -/

/-- Outcome of packing a `WideSet` into a finite `target_dom` bitset:
    - `evalErr`: the source chunk expression errored at runtime (e.g. div-by-zero)
    - `rangeViol`: a live bit in `WideSet` maps to an element outside `target_dom`
    - `ok mask`: exact packed bitmask over `target_dom`. -/
inductive PackResult where
  | evalErr
  | rangeViol
  | ok (mask : Nat)
  deriving DecidableEq, Repr

/-- Exact bit-remapping model of `sym_to_expr_typed` for `Sym::WideSet` in `lower.rs`,
    including the `(chunk & 0) | out` guard that forces evaluation of fallible chunks
    even when `possible == 0`. -/
def packWideSet {α : Type} [DecidableEq α]
    (srcDom targetDom : List α) (possible : Nat) (chunk : Option Nat) : PackResult :=
  match chunk with
  | none => .evalErr
  | some m =>
    let oobSet := (srcDom.zipIdx).any fun p =>
      possible.testBit p.2 && m.testBit p.2 && !(targetDom.contains p.1)
    if oobSet then
      .rangeViol
    else
      .ok (encodeMask targetDom.length fun ti =>
        if hti : ti < targetDom.length then
          let tv := targetDom[ti]
          (srcDom.zipIdx).any fun p =>
            possible.testBit p.2 && m.testBit p.2 && decide (p.1 = tv)
        else
          false)

/-- Soundness 1: Any runtime error in the `WideSet` chunk ALWAYS produces `evalErr`,
    even when `possible = 0` (models `if (1/0 == 0) { {} } else { {} }`). -/
theorem packWideSet_preserves_eval_err {α : Type} [DecidableEq α]
    (srcDom targetDom : List α) (possible : Nat) :
    packWideSet srcDom targetDom possible none = .evalErr := rfl

/-- Soundness 2: If any live element (`possible.testBit bi && m.testBit bi`) is outside
    `targetDom`, `packWideSet` MUST return `rangeViol` (never silently drops it). -/
theorem packWideSet_oob_triggers_range_viol {α : Type} [DecidableEq α]
    (srcDom targetDom : List α) (possible m bi : Nat)
    (hbi : bi < srcDom.length)
    (hposs : possible.testBit bi = true)
    (hset : m.testBit bi = true)
    (hoob : srcDom[bi] ∉ targetDom) :
    packWideSet srcDom targetDom possible (some m) = .rangeViol := by
  have hany :
      ((srcDom.zipIdx).any fun p =>
        possible.testBit p.2 && m.testBit p.2 && !targetDom.contains p.1) = true := by
    rw [List.any_eq_true]
    refine ⟨(srcDom[bi], bi), ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]
      simp [hbi]
    · simp [hposs, hset, hoob]
  unfold packWideSet
  dsimp only
  rw [hany]
  rfl

/-- Soundness 3: When every live element of `WideSet` is inside `targetDom`,
    `packWideSet` succeeds with `ok outMask` whose unpacked elements match the
    exact live elements of `(srcDom, m & possible)`. -/
theorem packWideSet_in_domain_exact {α : Type} [DecidableEq α]
    (srcDom targetDom : List α) (possible m : Nat)
    (hin : ∀ bi (hbi : bi < srcDom.length),
      possible.testBit bi = true → m.testBit bi = true → srcDom[bi] ∈ targetDom) :
    ∃ outMask,
      packWideSet srcDom targetDom possible (some m) = .ok outMask ∧
      ∀ x, x ∈ unpackMask targetDom outMask ↔
        ∃ bi, ∃ hbi : bi < srcDom.length,
          srcDom[bi] = x ∧ possible.testBit bi = true ∧ m.testBit bi = true := by
  have hno_oob :
      ((srcDom.zipIdx).any fun p =>
        possible.testBit p.2 && m.testBit p.2 && !targetDom.contains p.1) = false := by
    rw [List.any_eq_false]
    intro ⟨v, i⟩ hmem
    have hzi := List.mem_zipIdx hmem
    simp only [Nat.zero_add, Nat.sub_zero] at hzi
    obtain ⟨_, hlt, hget⟩ := hzi
    by_cases hp : possible.testBit i = true
    · by_cases hm : m.testBit i = true
      · have hmemt : v ∈ targetDom := hget.symm ▸ hin i hlt hp hm
        simp [hp, hm, hmemt]
      · simp [hm]
    · simp [hp]
  refine ⟨encodeMask targetDom.length (fun ti =>
      if hti : ti < targetDom.length then
        let tv := targetDom[ti]
        (srcDom.zipIdx).any fun p =>
          possible.testBit p.2 && m.testBit p.2 && decide (p.1 = tv)
      else
        false), ?_, ?_⟩
  · unfold packWideSet
    dsimp only
    rw [hno_oob]
    rfl
  · intro x
    rw [unpackMask_mem_iff]
    constructor
    · rintro ⟨ti, hti, hget, hbit⟩
      rw [encodeMask_testBit targetDom.length _ ti hti] at hbit
      simp only [hti, ↓reduceDIte, hget, List.any_eq_true] at hbit
      obtain ⟨⟨v, bi⟩, hmem, hcond⟩ := hbit
      have hzi := List.mem_zipIdx hmem
      simp only [Nat.zero_add, Nat.sub_zero] at hzi
      obtain ⟨_, hbi, hv⟩ := hzi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hp, hm⟩, hveq⟩ := hcond
      exact ⟨bi, hbi, hv.symm.trans hveq, hp, hm⟩
    · rintro ⟨bi, hbi, hget, hp, hm⟩
      have hx : x ∈ targetDom := hget ▸ hin bi hbi hp hm
      obtain ⟨ti, hti, htget⟩ := List.mem_iff_getElem.mp hx
      refine ⟨ti, hti, htget, ?_⟩
      rw [encodeMask_testBit targetDom.length _ ti hti]
      simp only [hti, ↓reduceDIte, htget, List.any_eq_true]
      refine ⟨(x, bi), ?_, ?_⟩
      · rw [List.mem_zipIdx_iff_getElem?]
        simp [hbi, hget]
      · simp [hp, hm]

/-- Buggy `packWideSet` that skips evaluating `chunk` when `possible = 0`. -/
def buggyPackWideSetSkipZero {α : Type} [DecidableEq α]
    (srcDom targetDom : List α) (possible : Nat) (chunk : Option Nat) : PackResult :=
  if possible == 0 then .ok 0 else packWideSet srcDom targetDom possible chunk

/-- Sharpness counterexample: skipping `chunk` when `possible = 0` turns a fallible
    empty-set `if` (`chunk = none`) into `ok 0` instead of `evalErr`! -/
theorem packWideSet_skip_zero_possible_counterexample :
    buggyPackWideSetSkipZero ([] : List Nat) [1, 2, 3] 0 none ≠
      packWideSet ([] : List Nat) [1, 2, 3] 0 none := by
  decide

end TypedTLA
