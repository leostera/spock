import TypedTLA.Order

/-!
# Typed TLA: Big-Step Partial Operational Semantics and Type Soundness

Defines the total big-step partial evaluator `eval : ValEnv → Expr → EvalRes`
with explicit evaluation error `EvalRes.err` (`⊥_eval`), exact left-to-right
short-circuiting for `&&`, `||`, `=>`, `if`, `forall`, `exists`, strict full-domain
comprehension filter evaluation, and canonical `Val.lt`-minimum deterministic `choose`.

Proves:
- `type_soundness` (Theorem 3.2): well-typed expressions under well-typed environments
  either return `EvalRes.err` or a value inhabiting `τ.widen`.
- `comprehension_filter_counterexample`: concrete witness that checking `wd` only on the
  queried element of a set comprehension is unsound under eager comprehension semantics.
-/

namespace TypedTLA

/-- Evaluation outcome: either a value or an explicit runtime error `⊥_eval`. -/
inductive EvalRes where
  | ok (v : Val) : EvalRes
  | err : EvalRes
  deriving Repr, DecidableEq

/-- Helper: sort a finite list of values canonically (insertion sort under `Val.le`)
so quantifier short-circuiting traverses in the canonical `Val.lt` order. -/
def insertSorted (x : Val) : List Val → List Val
  | [] => [x]
  | y :: ys => if Val.lt x y then x :: y :: ys else y :: insertSorted x ys

def sortVals : List Val → List Val
  | [] => []
  | x :: xs => insertSorted x (sortVals xs)

theorem mem_insertSorted {x y : Val} {xs : List Val} :
    y ∈ insertSorted x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    simp only [insertSorted]
    by_cases h : Val.lt x z
    · simp [h, List.mem_cons]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun h' => by rcases h' with rfl | rfl | hm <;> simp_all,
             fun h' => by rcases h' with rfl | rfl | hm <;> simp_all⟩

theorem mem_sortVals {x : Val} {xs : List Val} :
    x ∈ sortVals xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortVals]
  | cons y ys ih => simp [sortVals, mem_insertSorted, ih]

/-- Short-circuit universal evaluation over a list of domain elements (traversed in order). -/
def evalForallList (f : Val → EvalRes) : List Val → EvalRes
  | [] => .ok (.bool true)
  | x :: xs =>
      match f x with
      | .ok (.bool true) => evalForallList f xs
      | .ok (.bool false) => .ok (.bool false)
      | _ => .err

/-- Short-circuit existential evaluation over a list of domain elements (traversed in order). -/
def evalExistsList (f : Val → EvalRes) : List Val → EvalRes
  | [] => .ok (.bool false)
  | x :: xs =>
      match f x with
      | .ok (.bool false) => evalExistsList f xs
      | .ok (.bool true) => .ok (.bool true)
      | _ => .err

/-- Eager comprehension evaluation over all elements of a domain list:
evaluates the filter on every `x ∈ xs`, propagating `err` on any element even if
not selected, and evaluates the body whenever the filter is `true`. -/
def evalCompList (fPred fBody : Val → EvalRes) : List Val → Option (List Val)
  | [] => some []
  | x :: xs =>
      match fPred x with
      | .ok (.bool true) =>
          match fBody x, evalCompList fPred fBody xs with
          | .ok v, some rest => some (v :: rest)
          | _, _ => none
      | .ok (.bool false) => evalCompList fPred fBody xs
      | _ => none

/-- Deduplicate adjacent equal elements in a canonically sorted list. -/
def dedupSorted : List Val → List Val
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if x = y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

/-- Canonical set representation: sorted under `Val.le` and deduplicated. -/
def canonSet (xs : List Val) : List Val := dedupSorted (sortVals xs)

theorem mem_dedupSorted {x : Val} {xs : List Val} :
    x ∈ dedupSorted xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupSorted]
  | cons a rest ih =>
    cases rest with
    | nil => simp [dedupSorted]
    | cons b tail =>
      simp only [dedupSorted]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, ih, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h' <;> simp_all⟩
      · simp only [hab, ↓reduceIte, List.mem_cons, ih]

theorem mem_canonSet {x : Val} {xs : List Val} :
    x ∈ canonSet xs ↔ x ∈ xs := by
  simp [canonSet, mem_dedupSorted, mem_sortVals]

/-- Non-decreasing order under `Val.le` (`¬ Val.lt y x`). -/
def IsSorted : List Val → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, ¬ Val.lt y x) ∧ IsSorted xs

theorem IsSorted.filter {xs : List Val} (p : Val → Bool) (h : IsSorted xs) :
    IsSorted (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hle, htail⟩
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih htail
    · simp only [↓reduceIte, IsSorted]
      exact ⟨fun y hy => hle y (List.mem_filter.1 hy).1, ih htail⟩

theorem insertSorted_sorted {x : Val} {xs : List Val} (h : IsSorted xs) :
    IsSorted (insertSorted x xs) := by
  induction xs with
  | nil => simp [insertSorted, IsSorted]
  | cons y ys ih =>
    rcases h with ⟨hy, hys⟩
    simp only [insertSorted]
    by_cases hlt : Val.lt x y
    · simp only [hlt, ↓reduceIte, IsSorted]
      refine ⟨?_, hy, hys⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hzy
      · intro hlt'; exact Val.lt_irrefl x (Val.cmp_lt_trans hlt hlt')
      · intro hlt'
        exact hy z hzy (Val.cmp_lt_trans hlt' hlt)
    · simp only [hlt, ↓reduceIte, IsSorted]
      refine ⟨?_, ih hys⟩
      intro z hz
      rcases mem_insertSorted.1 hz with rfl | hzy
      · exact hlt
      · exact hy z hzy

theorem sortVals_sorted (xs : List Val) : IsSorted (sortVals xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insertSorted_sorted ih

private theorem dedupSorted_strict {xs : List Val} (hs : IsSorted xs) :
    (dedupSorted xs).Pairwise Val.lt := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => exact .cons (by simp) .nil
    | cons y ys =>
      have ht := ih hs.2
      simp only [dedupSorted]
      split
      · exact ht
      · next hxy =>
        have hlt : Val.lt x y := by
          rcases Val.lt_trichotomy x y with h | h | h
          · exact h
          · exact False.elim (hxy h)
          · exact False.elim (hs.1 _ List.mem_cons_self h)
        refine .cons ?_ ht
        intro z hz
        rcases List.mem_cons.1 (mem_dedupSorted.1 hz) with rfl | hm
        · exact hlt
        · rcases Val.lt_trichotomy y z with h | rfl | h
          · exact Val.lt_trans hlt h
          · exact hlt
          · exact False.elim (hs.2.1 _ hm h)

/-- Every canonical set is strictly increasing, hence duplicate-free. -/
theorem canonSet_strict (xs : List Val) : (canonSet xs).Pairwise Val.lt :=
  dedupSorted_strict (sortVals_sorted xs)

private theorem strictList_ext {xs ys : List Val}
    (hx : xs.Pairwise Val.lt) (hy : ys.Pairwise Val.lt)
    (hm : ∀ v, v ∈ xs ↔ v ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((hm y).2 List.mem_cons_self))
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil ((hm x).1 List.mem_cons_self))
    | cons y ys =>
      obtain ⟨hxt, hxs⟩ := List.pairwise_cons.1 hx
      obtain ⟨hyt, hys⟩ := List.pairwise_cons.1 hy
      have heq : x = y := by
        rcases List.mem_cons.1 ((hm x).1 List.mem_cons_self) with he | h₁
        · exact he
        rcases List.mem_cons.1 ((hm y).2 List.mem_cons_self) with he | h₂
        · exact he.symm
        exact False.elim (Val.lt_asymm (hxt y h₂) (hyt x h₁))
      subst y
      apply congrArg (List.cons x)
      apply ih hxs hys
      intro z
      by_cases he : z = x
      · subst z
        exact iff_of_false (fun h => Val.lt_irrefl x (hxt x h))
          (fun h => Val.lt_irrefl x (hyt x h))
      · simpa only [List.mem_cons, he, false_or] using hm z

/-- Structural equality of canonical sets is exactly equality of membership.
The elements themselves are compared using structural `Val` equality. -/
theorem canonSet_eq_iff {xs ys : List Val} :
    canonSet xs = canonSet ys ↔ ∀ v, v ∈ xs ↔ v ∈ ys := by
  constructor
  · intro h v
    rw [← mem_canonSet, h, mem_canonSet]
  · intro h
    apply strictList_ext (canonSet_strict xs) (canonSet_strict ys)
    intro v
    simpa only [mem_canonSet] using h v

/-- Short-circuit witness selection for `choose x ∈ xs. P(x)` traversed in canonical
`Val.lt` order (`sortVals`): returns `.ok x` at the first witness where `P(x)` is `true`,
without evaluating later elements. -/
def evalChooseSorted (fPred : Val → EvalRes) : List Val → EvalRes
  | [] => .err
  | x :: xs =>
      match fPred x with
      | .ok (.bool true) => .ok x
      | .ok (.bool false) => evalChooseSorted fPred xs
      | _ => .err

/-- Bounds check for mathematical integer `z` in fixed-width domain `(sign, width)`. -/
def inBvBounds (sign : Signedness) (width : IntWidth) (z : Int) : Bool :=
  decide (bvMin sign width ≤ z ∧ z ≤ bvMax sign width)

/-- Clamp mathematical integer `z` to `[bvMin sign width, bvMax sign width]`. -/
def clampBv (sign : Signedness) (width : IntWidth) (z : Int) : Int :=
  if z < bvMin sign width then bvMin sign width
  else if bvMax sign width < z then bvMax sign width
  else z

/-- Pure mathematical integer counterpart of `+`, `-`, `*`. -/
def mathArith : BvArithOp → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Fixed-width arithmetic kernel across `checked`, `wrapping`, and `saturating` modes. -/
def evalBvArithVal (mode : ArithMode) (op : BvArithOp) (s : Signedness) (w : IntWidth)
    (a b : BitVec w.bits) : Option (BitVec w.bits) :=
  let z := mathArith op (bvToIntVal s a) (bvToIntVal s b)
  match mode with
  | .checked => if inBvBounds s w z then some (BitVec.ofInt w.bits z) else none
  | .wrapping =>
      some (match op with | .add => a + b | .sub => a - b | .mul => a * b)
  | .saturating => some (BitVec.ofInt w.bits (clampBv s w z))

/-- Checked fixed-width truncating division and remainder (trapping on `/ 0` and `MIN / -1`). -/
def evalBvDivRemVal (isRem : Bool) (s : Signedness) (w : IntWidth)
    (a b : BitVec w.bits) : Option (BitVec w.bits) :=
  let za := bvToIntVal s a
  let zb := bvToIntVal s b
  if zb = 0 then none
  else
    let q := Int.tdiv za zb
    if inBvBounds s w q then
      some (BitVec.ofInt w.bits (if isRem then Int.tmod za zb else q))
    else none

/-- Fixed-width bitwise and shift kernel (`&`, `|`, `^`, checked `<<`/`>>`, wrapping shifts). -/
def evalBvBitwiseVal (op : BvBitOp) (s : Signedness) (w : IntWidth)
    (a b : BitVec w.bits) : Option (BitVec w.bits) :=
  match op with
  | .band => some (a &&& b)
  | .bor => some (a ||| b)
  | .bxor => some (a ^^^ b)
  | .shl => if b.toNat < w.bits then some (BitVec.shiftLeft a b.toNat) else none
  | .shr =>
      if b.toNat < w.bits then
        some (match s with
          | .unsigned => BitVec.ushiftRight a b.toNat
          | .signed => BitVec.sshiftRight a b.toNat)
      else none
  | .wrappingShl => some (BitVec.shiftLeft a (b.toNat % w.bits))
  | .wrappingShr =>
      some (match s with
        | .unsigned => BitVec.ushiftRight a (b.toNat % w.bits)
        | .signed => BitVec.sshiftRight a (b.toNat % w.bits))

/-- Signedness-aware comparison (`<` when `strict = true`, `≤` when `strict = false`). -/
def evalBvCmpVal (strict : Bool) (s : Signedness) {w : IntWidth}
    (a b : BitVec w.bits) : Bool :=
  if strict then decide (bvToIntVal s a < bvToIntVal s b)
  else decide (bvToIntVal s a ≤ bvToIntVal s b)

/-- Build a canonical finite integer interval set `[lo..hi]` (`[]` when `hi < lo`). -/
def makeRangeSet (lo hi : Int) : List Val :=
  if hi < lo then []
  else canonSet ((List.range (hi - lo + 1).toNat).map fun (i : Nat) => Val.int (lo + (i : Int)))

/-- Canonical map update: insert/replace `(k, v)`, sorted by key under `Val.lt`. -/
def insertSortedEntry (kv : Val × Val) : List (Val × Val) → List (Val × Val)
  | [] => [kv]
  | p :: ps => if Val.lt kv.1 p.1 then kv :: p :: ps else p :: insertSortedEntry kv ps

def sortEntries : List (Val × Val) → List (Val × Val)
  | [] => []
  | p :: ps => insertSortedEntry p (sortEntries ps)

def updateMapEntries (es : List (Val × Val)) (k v : Val) : List (Val × Val) :=
  sortEntries ((k, v) :: es.filter fun p => decide (p.1 ≠ k))

theorem mem_insertSortedEntry {kv q : Val × Val} {ps : List (Val × Val)} :
    q ∈ insertSortedEntry kv ps ↔ q = kv ∨ q ∈ ps := by
  induction ps with
  | nil => simp [insertSortedEntry]
  | cons p ps ih =>
    simp only [insertSortedEntry]
    by_cases h : Val.lt kv.1 p.1
    · simp [h, List.mem_cons]
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun h' => by rcases h' with rfl | rfl | hm <;> simp_all,
             fun h' => by rcases h' with rfl | rfl | hm <;> simp_all⟩

theorem mem_sortEntries {q : Val × Val} {ps : List (Val × Val)} :
    q ∈ sortEntries ps ↔ q ∈ ps := by
  induction ps with
  | nil => simp [sortEntries]
  | cons p ps ih => simp [sortEntries, mem_insertSortedEntry, ih]

theorem mem_updateMapEntries {q : Val × Val} {es : List (Val × Val)} {k v : Val} :
    q ∈ updateMapEntries es k v ↔ q = (k, v) ∨ (q ∈ es ∧ q.1 ≠ k) := by
  simp [updateMapEntries, mem_sortEntries, List.mem_filter]

/-- Lookup read-over-write law on `updateMapEntries` (`mapLookup (m.update(k, v)) k'`). -/
theorem mapLookup_updateMapEntries_same (es : List (Val × Val)) (k v : Val) :
    mapLookup (updateMapEntries es k v) k = some v := by
  suffices ∀ ps : List (Val × Val), (k, v) ∈ ps →
      (∀ p ∈ ps, p.1 = k → p.2 = v) → mapLookup ps k = some v by
    apply this
    · exact mem_updateMapEntries.2 (Or.inl rfl)
    · intro p hp hpk
      rcases mem_updateMapEntries.1 hp with rfl | ⟨_, hne⟩
      · rfl
      · exact False.elim (hne hpk)
  intro ps
  induction ps with
  | nil => intro h; cases h
  | cons p ps ih =>
    rintro hmem hall
    rcases p with ⟨pk, pv⟩
    simp only [mapLookup]
    by_cases hpk : pk = k
    · have hpv : pv = v := hall (pk, pv) List.mem_cons_self hpk
      subst hpk; subst hpv; simp
    · simp only [hpk, ↓reduceIte]
      rcases List.mem_cons.1 hmem with heq | htl
      · injection heq with hk _; exact False.elim (hpk hk.symm)
      · exact ih htl fun q hq => hall q (List.mem_cons_of_mem _ hq)

/-- Dispatch a homogeneous binary fixed-width operation on runtime `Val`s. -/
def evalBvBin (f : (s : Signedness) → (w : IntWidth) → BitVec w.bits → BitVec w.bits → EvalRes) :
    Val → Val → EvalRes
  | .bv s₁ w₁ a, .bv s₂ w₂ b =>
      if h : s₁ = s₂ ∧ w₁ = w₂ then f s₁ w₁ a (h.2 ▸ b) else .err
  | _, _ => .err

/-- Big-step partial operational semantics of Typed TLA expressions. -/
def eval (ρ : ValEnv) : Expr → EvalRes
  | .var x =>
      match ρ x with
      | some v => .ok v
      | none => .err
  | .boolLit b => .ok (.bool b)
  | .intLit n => .ok (.int n)
  | .bvLit s w v => .ok (.bv s w v)
  | .atomLit a => .ok (.atom a)
  | .not e =>
      match eval ρ e with
      | .ok (.bool b) => .ok (.bool (!b))
      | _ => .err
  | .and e₁ e₂ =>
      match eval ρ e₁ with
      | .ok (.bool false) => .ok (.bool false)
      | .ok (.bool true) =>
          match eval ρ e₂ with
          | .ok (.bool b) => .ok (.bool b)
          | _ => .err
      | _ => .err
  | .or e₁ e₂ =>
      match eval ρ e₁ with
      | .ok (.bool true) => .ok (.bool true)
      | .ok (.bool false) =>
          match eval ρ e₂ with
          | .ok (.bool b) => .ok (.bool b)
          | _ => .err
      | _ => .err
  | .imp e₁ e₂ =>
      match eval ρ e₁ with
      | .ok (.bool false) => .ok (.bool true)
      | .ok (.bool true) =>
          match eval ρ e₂ with
          | .ok (.bool b) => .ok (.bool b)
          | _ => .err
      | _ => .err
  | .ite c t e =>
      match eval ρ c with
      | .ok (.bool true) => eval ρ t
      | .ok (.bool false) => eval ρ e
      | _ => .err
  | .eq e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v₁, .ok v₂ => .ok (.bool (decide (v₁ = v₂)))
      | _, _ => .err
  | .add e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.int a), .ok (.int b) => .ok (.int (a + b))
      | _, _ => .err
  | .sub e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.int a), .ok (.int b) => .ok (.int (a - b))
      | _, _ => .err
  | .mul e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.int a), .ok (.int b) => .ok (.int (a * b))
      | _, _ => .err
  | .div e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.int a), .ok (.int b) =>
          if b = 0 then .err else .ok (.int (Int.tdiv a b))
      | _, _ => .err
  | .mod e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.int a), .ok (.int b) =>
          if b = 0 then .err else .ok (.int (Int.tmod a b))
      | _, _ => .err
  | .lt e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.int a), .ok (.int b) => .ok (.bool (decide (a < b)))
      | _, _ => .err
  | .le e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.int a), .ok (.int b) => .ok (.bool (decide (a ≤ b)))
      | _, _ => .err
  | .bvArith mode op e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v₁, .ok v₂ =>
          evalBvBin (fun s w a b =>
            match evalBvArithVal mode op s w a b with
            | some r => .ok (.bv s w r)
            | none => .err) v₁ v₂
      | _, _ => .err
  | .bvDivRem isRem e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v₁, .ok v₂ =>
          evalBvBin (fun s w a b =>
            match evalBvDivRemVal isRem s w a b with
            | some r => .ok (.bv s w r)
            | none => .err) v₁ v₂
      | _, _ => .err
  | .bvBitwise op e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v₁, .ok v₂ =>
          evalBvBin (fun s w a b =>
            match evalBvBitwiseVal op s w a b with
            | some r => .ok (.bv s w r)
            | none => .err) v₁ v₂
      | _, _ => .err
  | .bvNot e =>
      match eval ρ e with
      | .ok (.bv s w a) => .ok (.bv s w (~~~a))
      | _ => .err
  | .bvCmp strict e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v₁, .ok v₂ =>
          evalBvBin (fun s _ a b => .ok (.bool (evalBvCmpVal strict s a b))) v₁ v₂
      | _, _ => .err
  | .letIn x e₁ e₂ =>
      match eval ρ e₁ with
      | .ok v₁ => eval (ρ.extend x v₁) e₂
      | .err => .err
  | .pair e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v₁, .ok v₂ => .ok (.pair v₁ v₂)
      | _, _ => .err
  | .fst e =>
      match eval ρ e with
      | .ok (.pair v₁ _) => .ok v₁
      | _ => .err
  | .snd e =>
      match eval ρ e with
      | .ok (.pair _ v₂) => .ok v₂
      | _ => .err
  | .inl e =>
      match eval ρ e with
      | .ok v => .ok (.inl v)
      | .err => .err
  | .inr e =>
      match eval ρ e with
      | .ok v => .ok (.inr v)
      | .err => .err
  | .matchSum scrut x eL y eR =>
      match eval ρ scrut with
      | .ok (.inl v) => eval (ρ.extend x v) eL
      | .ok (.inr v) => eval (ρ.extend y v) eR
      | _ => .err
  | .setEmpty => .ok (.set [])
  | .setInsert e es =>
      match eval ρ e, eval ρ es with
      | .ok v, .ok (.set xs) => .ok (.set (canonSet (v :: xs)))
      | _, _ => .err
  | .rangeSet lo hi =>
      match eval ρ lo, eval ρ hi with
      | .ok (.int a), .ok (.int b) => .ok (.set (makeRangeSet a b))
      | _, _ => .err
  | .mem e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok v, .ok (.set xs) => .ok (.bool (decide (v ∈ xs)))
      | _, _ => .err
  | .setUnion e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.set xs), .ok (.set ys) => .ok (.set (canonSet (xs ++ ys)))
      | _, _ => .err
  | .setInter e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.set xs), .ok (.set ys) =>
          .ok (.set (canonSet (xs.filter fun x => decide (x ∈ ys))))
      | _, _ => .err
  | .setDiff e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.set xs), .ok (.set ys) =>
          .ok (.set (canonSet (xs.filter fun x => decide (x ∉ ys))))
      | _, _ => .err
  | .mapEmpty => .ok (.map [])
  | .mapIdx em ek =>
      match eval ρ em, eval ρ ek with
      | .ok (.map es), .ok k =>
          match mapLookup es k with
          | some v => .ok v
          | none => .err
      | _, _ => .err
  | .mapUpdate em ek ev =>
      match eval ρ em, eval ρ ek, eval ρ ev with
      | .ok (.map es), .ok k, .ok v => .ok (.map (updateMapEntries es k v))
      | _, _, _ => .err
  | .mapDom em =>
      match eval ρ em with
      | .ok (.map es) => .ok (.set (canonSet (mapDomain es)))
      | _ => .err
  | .seqEmpty => .ok (.seq [])
  | .head e =>
      match eval ρ e with
      | .ok (.seq (x :: _)) => .ok x
      | _ => .err
  | .tail e =>
      match eval ρ e with
      | .ok (.seq (_ :: xs)) => .ok (.seq xs)
      | _ => .err
  | .seqAppend e₁ e₂ =>
      match eval ρ e₁, eval ρ e₂ with
      | .ok (.seq xs), .ok (.seq ys) => .ok (.seq (xs ++ ys))
      | _, _ => .err
  | .seqLen e =>
      match eval ρ e with
      | .ok (.seq xs) => .ok (.int (xs.length : Int))
      | _ => .err
  | .seqIdx es ei =>
      match eval ρ es, eval ρ ei with
      | .ok (.seq xs), .ok (.int i) =>
          if h : 0 ≤ i ∧ i.toNat < xs.length then
            .ok (xs[i.toNat]'h.2)
          else .err
      | _, _ => .err
  | .forallIn x dom body =>
      match eval ρ dom with
      | .ok (.set xs) => evalForallList (fun v => eval (ρ.extend x v) body) (sortVals xs)
      | _ => .err
  | .existsIn x dom body =>
      match eval ρ dom with
      | .ok (.set xs) => evalExistsList (fun v => eval (ρ.extend x v) body) (sortVals xs)
      | _ => .err
  | .comp x dom pred body =>
      match eval ρ dom with
      | .ok (.set xs) =>
          match evalCompList (fun v => eval (ρ.extend x v) pred)
                             (fun v => eval (ρ.extend x v) body) xs with
          | some ys => .ok (.set (canonSet ys))
          | none => .err
      | _ => .err
  | .choose x dom pred =>
      match eval ρ dom with
      | .ok (.set xs) =>
          evalChooseSorted (fun v => eval (ρ.extend x v) pred) (sortVals xs)
      | _ => .err

-- Helper typing lemmas for list-level evaluators
private theorem evalForallList_bool {f : Val → EvalRes} {xs : List Val} {v : Val}
    (h : evalForallList f xs = .ok v) : ∃ b, v = .bool b := by
  induction xs with
  | nil => simp [evalForallList] at h; exact ⟨true, h.symm⟩
  | cons x xs ih =>
    simp only [evalForallList] at h
    cases hf : f x with
    | err => rw [hf] at h; cases h
    | ok r =>
      rw [hf] at h
      cases r with
      | bool b =>
        cases b
        · cases h; exact ⟨false, rfl⟩
        · exact ih h
      | _ => cases h

private theorem evalExistsList_bool {f : Val → EvalRes} {xs : List Val} {v : Val}
    (h : evalExistsList f xs = .ok v) : ∃ b, v = .bool b := by
  induction xs with
  | nil => simp [evalExistsList] at h; exact ⟨false, h.symm⟩
  | cons x xs ih =>
    simp only [evalExistsList] at h
    cases hf : f x with
    | err => rw [hf] at h; cases h
    | ok r =>
      rw [hf] at h
      cases r with
      | bool b =>
        cases b
        · exact ih h
        · cases h; exact ⟨true, rfl⟩
      | _ => cases h

private theorem evalCompList_mem {fPred fBody : Val → EvalRes} {xs ys : List Val}
    (h : evalCompList fPred fBody xs = some ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, fBody x = .ok y := by
  induction xs generalizing ys with
  | nil => simp [evalCompList] at h; subst h; simp
  | cons x xs ih =>
    simp only [evalCompList] at h
    cases hp : fPred x with
    | err => rw [hp] at h; cases h
    | ok pv =>
      rw [hp] at h
      cases pv with
      | bool b =>
        cases b
        · intro y hy
          rcases ih h y hy with ⟨x', hx', hfb⟩
          exact ⟨x', List.mem_cons_of_mem x hx', hfb⟩
        · cases hb : fBody x with
          | err => rw [hb] at h; cases h
          | ok bv =>
            rw [hb] at h
            cases hr : evalCompList fPred fBody xs with
            | none => rw [hr] at h; cases h
            | some rest =>
              rw [hr] at h
              cases h
              intro y hy
              rcases List.mem_cons.1 hy with rfl | hy'
              · exact ⟨x, List.mem_cons_self, hb⟩
              · rcases ih hr y hy' with ⟨x', hx', hfb⟩
                exact ⟨x', List.mem_cons_of_mem x hx', hfb⟩
      | _ => cases h

private theorem evalChooseSorted_mem {fPred : Val → EvalRes} {xs : List Val} {w : Val}
    (h : evalChooseSorted fPred xs = .ok w) : w ∈ xs := by
  induction xs with
  | nil => simp [evalChooseSorted] at h
  | cons x xs ih =>
    simp only [evalChooseSorted] at h
    cases hp : fPred x with
    | err => rw [hp] at h; cases h
    | ok pv =>
      rw [hp] at h
      cases pv with
      | bool b =>
        cases b
        · exact List.mem_cons_of_mem x (ih h)
        · cases h; exact List.mem_cons_self
      | _ => cases h

/-- **Theorem 3.2 (Static Type Soundness):**
If `Γ ⊢ e : τ`, `ρ ⊨ Γ`, and `eval ρ e = .ok v`, then `v ∈ ⟦τ.widen⟧`. -/
theorem type_soundness {Γ : TyEnv} {e : Expr} {τ : Ty} {ρ : ValEnv} {v : Val}
    (ht : HasType Γ e τ) (hEnv : EnvOk Γ ρ) (hev : eval ρ e = .ok v) :
    HasValType v τ.widen := by
  induction ht generalizing ρ v with
  | var hΓ =>
    simp only [eval] at hev
    rcases hEnv _ _ hΓ with ⟨v', hρ, hvt⟩
    rw [hρ] at hev
    cases hev
    exact hvt
  | sub _ hsub ih =>
    rw [← hsub.widen_eq]
    exact ih hEnv hev
  | boolLit => cases hev; trivial
  | intLit => cases hev; trivial
  | bvLit => cases hev; exact ⟨rfl, rfl⟩
  | atomLit => cases hev; trivial
  | not _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r <;> simp at hev
      subst hev; trivial
  | and _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r1 =>
      rw [h1] at hev
      cases r1 with
      | bool b1 =>
        cases b1
        · cases hev; trivial
        · cases h2 : eval ρ _ with
          | err => rw [h2] at hev; cases hev
          | ok r2 =>
            rw [h2] at hev
            cases r2 <;> simp at hev
            subst hev; trivial
      | _ => cases hev
  | or _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r1 =>
      rw [h1] at hev
      cases r1 with
      | bool b1 =>
        cases b1
        · cases h2 : eval ρ _ with
          | err => rw [h2] at hev; cases hev
          | ok r2 =>
            rw [h2] at hev
            cases r2 <;> simp at hev
            subst hev; trivial
        · cases hev; trivial
      | _ => cases hev
  | imp _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r1 =>
      rw [h1] at hev
      cases r1 with
      | bool b1 =>
        cases b1
        · cases hev; trivial
        · cases h2 : eval ρ _ with
          | err => rw [h2] at hev; cases hev
          | ok r2 =>
            rw [h2] at hev
            cases r2 <;> simp at hev
            subst hev; trivial
      | _ => cases hev
  | ite _ _ _ _ iht ihe =>
    simp only [eval] at hev
    cases hc : eval ρ _ with
    | err => rw [hc] at hev; cases hev
    | ok rc =>
      rw [hc] at hev
      cases rc with
      | bool b =>
        cases b
        · exact ihe hEnv hev
        · exact iht hEnv hev
      | _ => cases hev
  | eq _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ <;> cases h2 : eval ρ _ <;> rw [h1, h2] at hev
    · cases hev; trivial
    · cases hev
    · cases hev
    · cases hev
  | add _ _ _ _ | subOp _ _ _ _ | mul _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        subst hev; trivial
  | lt _ _ _ _ | le _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        subst hev; trivial
  | div _ _ _ _ | mod _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        split at hev
        · cases hev
        · cases hev; trivial
  | bvArith _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        have ht1 := ih1 hEnv h1
        have ht2 := ih2 hEnv h2
        cases v1 <;> try (exact False.elim ht1)
        cases v2 <;> try (exact False.elim ht2)
        rcases ht1 with ⟨rfl, rfl⟩
        rcases ht2 with ⟨hs, hw⟩; cases hs; cases hw
        simp only [evalBvBin, and_self, ↓reduceDIte] at hev
        cases hm : evalBvArithVal _ _ _ _ _ _ <;> rw [hm] at hev
        · cases hev
        · cases hev; exact ⟨rfl, rfl⟩
  | bvDivRem _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        have ht1 := ih1 hEnv h1
        have ht2 := ih2 hEnv h2
        cases v1 <;> try (exact False.elim ht1)
        cases v2 <;> try (exact False.elim ht2)
        rcases ht1 with ⟨rfl, rfl⟩
        rcases ht2 with ⟨hs, hw⟩; cases hs; cases hw
        simp only [evalBvBin, and_self, ↓reduceDIte] at hev
        cases hm : evalBvDivRemVal _ _ _ _ _ <;> rw [hm] at hev
        · cases hev
        · cases hev; exact ⟨rfl, rfl⟩
  | bvBitwise _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        have ht1 := ih1 hEnv h1
        have ht2 := ih2 hEnv h2
        cases v1 <;> try (exact False.elim ht1)
        cases v2 <;> try (exact False.elim ht2)
        rcases ht1 with ⟨rfl, rfl⟩
        rcases ht2 with ⟨hs, hw⟩; cases hs; cases hw
        simp only [evalBvBin, and_self, ↓reduceDIte] at hev
        cases hm : evalBvBitwiseVal _ _ _ _ _ <;> rw [hm] at hev
        · cases hev
        · cases hev; exact ⟨rfl, rfl⟩
  | bvNot _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      have ht1 := ih hEnv h1
      cases v1 <;> try (exact False.elim ht1)
      rcases ht1 with ⟨rfl, rfl⟩
      cases hev; exact ⟨rfl, rfl⟩
  | bvCmp _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        have ht1 := ih1 hEnv h1
        have ht2 := ih2 hEnv h2
        cases v1 <;> try (exact False.elim ht1)
        cases v2 <;> try (exact False.elim ht2)
        rcases ht1 with ⟨rfl, rfl⟩
        rcases ht2 with ⟨hs, hw⟩; cases hs; cases hw
        simp only [evalBvBin, and_self, ↓reduceDIte] at hev
        cases hev; trivial
  | letIn _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      exact ih2 (hEnv.extend (ih1 hEnv h1)) hev
  | pair _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ <;> cases h2 : eval ρ _ <;> rw [h1, h2] at hev
    · cases hev
      exact ⟨ih1 hEnv h1, ih2 hEnv h2⟩
    · cases hev
    · cases hev
    · cases hev
  | fst _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | pair v1 v2 =>
        cases hev
        exact (ih hEnv h1).1
      | _ => cases hev
  | snd _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | pair v1 v2 =>
        cases hev
        exact (ih hEnv h1).2
      | _ => cases hev
  | inl _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r => rw [h1] at hev; cases hev; exact ih hEnv h1
  | inr _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r => rw [h1] at hev; cases hev; exact ih hEnv h1
  | matchSum _ _ _ ihs ihl ihr =>
    simp only [eval] at hev
    cases hs : eval ρ _ with
    | err => rw [hs] at hev; cases hev
    | ok rs =>
      rw [hs] at hev
      have hts := ihs hEnv hs
      cases rs with
      | inl vl => exact ihl (hEnv.extend hts) hev
      | inr vr => exact ihr (hEnv.extend hts) hev
      | _ => exact False.elim hts
  | setEmpty =>
    cases hev; intro _ hx; cases hx
  | setInsert _ _ ihe ihs =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v2 with
        | set xs =>
          cases hev
          intro y hy
          rcases List.mem_cons.1 (mem_canonSet.1 hy) with rfl | htl
          · exact ihe hEnv h1
          · exact ihs hEnv h2 y htl
        | _ => cases hev
  | rangeSet _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 <;> cases v2 <;> simp at hev
        subst hev
        intro y hy
        simp only [makeRangeSet] at hy
        split at hy
        · cases hy
        · rcases List.mem_map.1 (mem_canonSet.1 hy) with ⟨_, _, rfl⟩
          trivial
  | mem _ _ _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ <;> cases h2 : eval ρ _ <;> rw [h1, h2] at hev
    · rename_i v1 v2
      cases v2 <;> simp at hev
      subst hev; trivial
    · cases hev
    · cases hev
    · cases hev
  | setUnion _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | set xs =>
          cases v2 with
          | set ys =>
            cases hev
            intro y hy
            rcases List.mem_append.1 (mem_canonSet.1 hy) with hx | hy'
            · exact ih1 hEnv h1 y hx
            · exact ih2 hEnv h2 y hy'
          | _ => cases hev
        | _ => cases hev
  | setInter _ _ ih1 _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | set xs =>
          cases v2 with
          | set ys =>
            cases hev
            intro y hy
            exact ih1 hEnv h1 y (List.mem_filter.1 (mem_canonSet.1 hy)).1
          | _ => cases hev
        | _ => cases hev
  | setDiff _ _ ih1 _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | set xs =>
          cases v2 with
          | set ys =>
            cases hev
            intro y hy
            exact ih1 hEnv h1 y (List.mem_filter.1 (mem_canonSet.1 hy)).1
          | _ => cases hev
        | _ => cases hev
  | mapEmpty =>
    cases hev; intro _ hp; cases hp
  | mapIdx _ _ ihm _ =>
    simp only [eval] at hev
    cases hm : eval ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases hk : eval ρ _ with
      | err => rw [hk] at hev; cases vm <;> cases hev
      | ok vk =>
        rw [hk] at hev
        cases vm with
        | map es =>
          simp only at hev
          cases hl : mapLookup es vk with
          | none => rw [hl] at hev; cases hev
          | some rv =>
            rw [hl] at hev
            cases hev
            have hmt := ihm hEnv hm
            exact (hmt (vk, _) (mapLookup_some_mem hl)).2
        | _ => cases hev
  | mapUpdate _ _ _ ihm ihk ihv =>
    simp only [eval] at hev
    cases hm : eval ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases hk : eval ρ _ with
      | err => rw [hk] at hev; cases vm <;> cases hev
      | ok vk =>
        rw [hk] at hev
        cases hv : eval ρ _ with
        | err => rw [hv] at hev; cases vm <;> cases hev
        | ok vv =>
          rw [hv] at hev
          cases vm with
          | map es =>
            cases hev
            intro p hp
            rcases mem_updateMapEntries.1 hp with rfl | ⟨hpes, _⟩
            · exact ⟨ihk hEnv hk, ihv hEnv hv⟩
            · exact ihm hEnv hm p hpes
          | _ => cases hev
  | mapDom _ ihm =>
    simp only [eval] at hev
    cases hm : eval ρ _ with
    | err => rw [hm] at hev; cases hev
    | ok vm =>
      rw [hm] at hev
      cases vm with
      | map es =>
        cases hev
        intro k hk
        rcases List.mem_map.1 (mem_canonSet.1 hk) with ⟨p, hp, rfl⟩
        exact (ihm hEnv hm p hp).1
      | _ => cases hev
  | seqEmpty =>
    cases hev; intro _ hx; cases hx
  | head _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | seq xs =>
        cases xs with
        | nil => cases hev
        | cons x xs' =>
          cases hev
          exact ih hEnv h1 _ List.mem_cons_self
      | _ => cases hev
  | tail _ ih =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok r =>
      rw [h1] at hev
      cases r with
      | seq xs =>
        cases xs with
        | nil => cases hev
        | cons x xs' =>
          cases hev
          intro y hy
          exact ih hEnv h1 y (List.mem_cons_of_mem _ hy)
      | _ => cases hev
  | seqAppend _ _ ih1 ih2 =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | seq xs =>
          cases v2 with
          | seq ys =>
            cases hev
            intro y hy
            rcases List.mem_append.1 hy with hx | hy'
            · exact ih1 hEnv h1 y hx
            · exact ih2 hEnv h2 y hy'
          | _ => cases hev
        | _ => cases hev
  | seqLen _ _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases v1 <;> simp at hev
      subst hev; trivial
  | seqIdx _ _ ihs _ =>
    simp only [eval] at hev
    cases h1 : eval ρ _ with
    | err => rw [h1] at hev; cases hev
    | ok v1 =>
      rw [h1] at hev
      cases h2 : eval ρ _ with
      | err => rw [h2] at hev; cases v1 <;> cases hev
      | ok v2 =>
        rw [h2] at hev
        cases v1 with
        | seq xs =>
          cases v2 with
          | int i =>
            simp only at hev
            split at hev
            · cases hev
              exact ihs hEnv h1 _ (List.getElem_mem _)
            · cases hev
          | _ => cases hev
        | _ => cases hev
  | forallIn _ _ _ _ =>
    simp only [eval] at hev
    cases hd : eval ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        rcases evalForallList_bool hev with ⟨b, rfl⟩
        trivial
      | _ => cases hev
  | existsIn _ _ _ _ =>
    simp only [eval] at hev
    cases hd : eval ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        rcases evalExistsList_bool hev with ⟨b, rfl⟩
        trivial
      | _ => cases hev
  | comp _ _ _ ihd _ ihb =>
    simp only [eval] at hev
    cases hd : eval ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        simp only at hev
        cases hc : evalCompList _ _ xs with
        | none => rw [hc] at hev; cases hev
        | some ys =>
          rw [hc] at hev
          cases hev
          have hxs := ihd hEnv hd
          intro y hy
          rcases evalCompList_mem hc y (mem_canonSet.1 hy) with ⟨x, hx, hbx⟩
          exact ihb (hEnv.extend (hxs x hx)) hbx
      | _ => cases hev
  | choose _ _ ihd _ =>
    simp only [eval] at hev
    cases hd : eval ρ _ with
    | err => rw [hd] at hev; cases hev
    | ok r =>
      rw [hd] at hev
      cases r with
      | set xs =>
        have hxs := ihd hEnv hd
        have hmem := mem_sortVals.1 (evalChooseSorted_mem hev)
        exact hxs _ hmem
      | _ => cases hev

/-- **Concrete Counterexample (Remark 4.1 — Comprehension Filter Soundness):**
Evaluating `1 ∈ { x ∈ {0, 1} | 10 / x = 10 }` fails with `EvalRes.err` even though
the filter `10 / x = 10` is completely well-defined at the queried element `x = 1`. -/
theorem comprehension_filter_counterexample :
    let dom := Expr.var "S"
    let ρ : ValEnv := fun s => if s = "S" then some (.set [.int 0, .int 1]) else none
    let filter := Expr.eq (.div (.intLit 10) (.var "x")) (.intLit 10)
    let comp := Expr.comp "x" dom filter (.var "x")
    eval ρ (.mem (.intLit 1) comp) = .err := by
  decide

/-- **Short-circuiting `choose` matches `spock`:**
`choose x in {0, 2} { 10 / (x + (-2)) == -5 }` short-circuits at `x = 0` without
evaluating `10 / 0` at `x = 2`. -/
theorem short_circuit_choose_example :
    let dom := Expr.var "S"
    let ρ : ValEnv := fun s => if s = "S" then some (.set [.int 2, .int 0]) else none
    let pred := Expr.eq (.div (.intLit 10) (.add (.var "x") (.intLit (-2)))) (.intLit (-5))
    eval ρ (.choose "x" dom pred) = .ok (.int 0) := by
  decide

/-- **Truncating integer division matches Rust / `spock` (RFD0001):** `(-7) / 2 = -3`. -/
theorem tdiv_neg_example :
    eval (fun _ => none) (.div (.intLit (-7)) (.intLit 2)) = .ok (.int (-3)) := by
  decide

end TypedTLA
