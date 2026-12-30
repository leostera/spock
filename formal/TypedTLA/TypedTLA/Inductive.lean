import TypedTLA.Eval

/-!
# Typed TLA: Well-Defined Inductive Proof Calculus (`wd`-INV)

Formalizes the deductive proof theory of Typed TLA:
- Exact short-circuit-preserving well-definedness predicate `wd : ValEnv → Expr → Prop`
  and classical total denotation `sem : ValEnv → Expr → Val`,
- **Lemma 4.1 (`wd_adequacy`):** full structural induction proving that `wd ρ e`
  guarantees error-free evaluation agreeing exactly with `sem ρ e`,
- **Theorem 4.2 (`wd_inv_sound`):** soundness of the six `wd`-INV proof obligations
  `(Init-WD, Init, Step-WD, Step, Inv-WD, Safe)` over all reachable states,
- **Theorem 4.3 (`two_stage_strengthening_sound`):** soundness of dropping `wd(Ind)(s)`
  in two-stage SMT discharge,
- **Theorem 4.4 (`total_map_interval_discharge_sound`):** soundness of inductive
  total-map domain inference combined with closed-interval key abstraction,
- **Theorem 4.6 (`math_int_refines_i64`):** one-directional refinement between
  overflow-free 64-bit executions (`M_I64`) and mathematical-integer executions (`M_Z`).
-/

namespace TypedTLA

/-- Extract a classical boolean from a totalized value (`true` iff `Val.bool true`). -/
def valAsBool : Val → Bool
  | .bool b => b
  | _ => false

/-- Classical total denotation `⟦ê⟧_ρ` (uses canonical default values on ill-defined
branches; Lemma `wd_adequacy` proves exact agreement with `eval ρ e` whenever `wd ρ e`). -/
noncomputable def sem (ρ : ValEnv) : Expr → Val
  | .var x =>
      match ρ x with
      | some v => v
      | none => .bool false
  | .boolLit b => .bool b
  | .intLit n => .int n
  | .bvLit s w v => .bv s w v
  | .atomLit a => .atom a
  | .not e => .bool (!valAsBool (sem ρ e))
  | .and e₁ e₂ => .bool (valAsBool (sem ρ e₁) && valAsBool (sem ρ e₂))
  | .or e₁ e₂ => .bool (valAsBool (sem ρ e₁) || valAsBool (sem ρ e₂))
  | .imp e₁ e₂ => .bool (!valAsBool (sem ρ e₁) || valAsBool (sem ρ e₂))
  | .ite c t e => if valAsBool (sem ρ c) then sem ρ t else sem ρ e
  | .eq e₁ e₂ => .bool (decide (sem ρ e₁ = sem ρ e₂))
  | .add e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .int a, .int b => .int (a + b)
      | _, _ => .int 0
  | .sub e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .int a, .int b => .int (a - b)
      | _, _ => .int 0
  | .mul e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .int a, .int b => .int (a * b)
      | _, _ => .int 0
  | .div e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .int a, .int b => if b = 0 then .int 0 else .int (Int.tdiv a b)
      | _, _ => .int 0
  | .mod e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .int a, .int b => if b = 0 then .int 0 else .int (Int.tmod a b)
      | _, _ => .int 0
  | .lt e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .int a, .int b => .bool (decide (a < b))
      | _, _ => .bool false
  | .le e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .int a, .int b => .bool (decide (a ≤ b))
      | _, _ => .bool false
  | .bvArith mode op e₁ e₂ =>
      match evalBvBin (fun s w a b =>
        match evalBvArithVal mode op s w a b with
        | some r => .ok (.bv s w r)
        | none => .err) (sem ρ e₁) (sem ρ e₂) with
      | .ok v => v
      | .err => .bool false
  | .bvDivRem isRem e₁ e₂ =>
      match evalBvBin (fun s w a b =>
        match evalBvDivRemVal isRem s w a b with
        | some r => .ok (.bv s w r)
        | none => .err) (sem ρ e₁) (sem ρ e₂) with
      | .ok v => v
      | .err => .bool false
  | .bvBitwise op e₁ e₂ =>
      match evalBvBin (fun s w a b =>
        match evalBvBitwiseVal op s w a b with
        | some r => .ok (.bv s w r)
        | none => .err) (sem ρ e₁) (sem ρ e₂) with
      | .ok v => v
      | .err => .bool false
  | .bvNot e =>
      match sem ρ e with
      | .bv s w a => .bv s w (~~~a)
      | _ => .bool false
  | .bvCmp strict e₁ e₂ =>
      match evalBvBin (fun s _ a b =>
        .ok (.bool (evalBvCmpVal strict s a b))) (sem ρ e₁) (sem ρ e₂) with
      | .ok v => v
      | .err => .bool false
  | .letIn x e₁ e₂ => sem (ρ.extend x (sem ρ e₁)) e₂
  | .pair e₁ e₂ => .pair (sem ρ e₁) (sem ρ e₂)
  | .fst e =>
      match sem ρ e with
      | .pair v₁ _ => v₁
      | _ => .bool false
  | .snd e =>
      match sem ρ e with
      | .pair _ v₂ => v₂
      | _ => .bool false
  | .inl e => .inl (sem ρ e)
  | .inr e => .inr (sem ρ e)
  | .matchSum scrut x eL y eR =>
      match sem ρ scrut with
      | .inl v => sem (ρ.extend x v) eL
      | .inr v => sem (ρ.extend y v) eR
      | _ => .bool false
  | .setEmpty => .set []
  | .setInsert e es =>
      match sem ρ es with
      | .set xs => .set (canonSet (sem ρ e :: xs))
      | _ => .set []
  | .rangeSet lo hi =>
      match sem ρ lo, sem ρ hi with
      | .int a, .int b => .set (makeRangeSet a b)
      | _, _ => .set []
  | .mem e₁ e₂ =>
      match sem ρ e₂ with
      | .set xs => .bool (decide (sem ρ e₁ ∈ xs))
      | _ => .bool false
  | .setUnion e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .set xs, .set ys => .set (canonSet (xs ++ ys))
      | _, _ => .set []
  | .setInter e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .set xs, .set ys => .set (canonSet (xs.filter fun x => decide (x ∈ ys)))
      | _, _ => .set []
  | .setDiff e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .set xs, .set ys => .set (canonSet (xs.filter fun x => decide (x ∉ ys)))
      | _, _ => .set []
  | .mapEmpty => .map []
  | .mapIdx em ek =>
      match sem ρ em with
      | .map es =>
          match mapLookup es (sem ρ ek) with
          | some v => v
          | none => .bool false
      | _ => .bool false
  | .mapUpdate em ek ev =>
      match sem ρ em with
      | .map es => .map (updateMapEntries es (sem ρ ek) (sem ρ ev))
      | _ => .map []
  | .mapDom em =>
      match sem ρ em with
      | .map es => .set (canonSet (mapDomain es))
      | _ => .set []
  | .seqEmpty => .seq []
  | .head e =>
      match sem ρ e with
      | .seq (x :: _) => x
      | _ => .bool false
  | .tail e =>
      match sem ρ e with
      | .seq (_ :: xs) => .seq xs
      | _ => .seq []
  | .seqAppend e₁ e₂ =>
      match sem ρ e₁, sem ρ e₂ with
      | .seq xs, .seq ys => .seq (xs ++ ys)
      | _, _ => .seq []
  | .seqLen e =>
      match sem ρ e with
      | .seq xs => .int (xs.length : Int)
      | _ => .int 0
  | .seqIdx es ei =>
      match sem ρ es, sem ρ ei with
      | .seq xs, .int i =>
          if h : 0 ≤ i ∧ i.toNat < xs.length then xs[i.toNat]'h.2
          else .bool false
      | _, _ => .bool false
  | .forallIn x dom body =>
      match sem ρ dom with
      | .set xs =>
          .bool (xs.all (fun v => valAsBool (sem (ρ.extend x v) body)))
      | _ => .bool false
  | .existsIn x dom body =>
      match sem ρ dom with
      | .set xs =>
          .bool (xs.any (fun v => valAsBool (sem (ρ.extend x v) body)))
      | _ => .bool false
  | .comp x dom pred body =>
      match sem ρ dom with
      | .set xs =>
          .set (canonSet ((xs.filter (fun v => valAsBool (sem (ρ.extend x v) pred))).map
                  (fun v => sem (ρ.extend x v) body)))
      | _ => .set []
  | .choose x dom pred =>
      match sem ρ dom with
      | .set xs =>
          let ws := xs.filter (fun v => valAsBool (sem (ρ.extend x v) pred))
          if h : ws = [] then .bool false else chooseMin ws h
      | _ => .bool false

/-- Exact short-circuit-preserving well-definedness predicate `wd(e)` (Definition 4.1). -/
def wd (ρ : ValEnv) : Expr → Prop
  | .var x => ∃ v, ρ x = some v
  | .boolLit _ => True
  | .intLit _ => True
  | .bvLit _ _ _ => True
  | .atomLit _ => True
  | .not e => wd ρ e
  | .and e₁ e₂ => wd ρ e₁ ∧ (valAsBool (sem ρ e₁) = true → wd ρ e₂)
  | .or e₁ e₂ => wd ρ e₁ ∧ (valAsBool (sem ρ e₁) = false → wd ρ e₂)
  | .imp e₁ e₂ => wd ρ e₁ ∧ (valAsBool (sem ρ e₁) = true → wd ρ e₂)
  | .ite c t e =>
      wd ρ c ∧
      (valAsBool (sem ρ c) = true → wd ρ t) ∧
      (valAsBool (sem ρ c) = false → wd ρ e)
  | .eq e₁ e₂ => wd ρ e₁ ∧ wd ρ e₂
  | .add e₁ e₂ | .sub e₁ e₂ | .mul e₁ e₂ | .lt e₁ e₂ | .le e₁ e₂ => wd ρ e₁ ∧ wd ρ e₂
  | .div e₁ e₂ | .mod e₁ e₂ => wd ρ e₁ ∧ wd ρ e₂ ∧ sem ρ e₂ ≠ .int 0
  | .bvArith mode op e₁ e₂ =>
      wd ρ e₁ ∧ wd ρ e₂ ∧
      match mode with
      | .wrapping | .saturating => True
      | .checked =>
          match sem ρ e₁, sem ρ e₂ with
          | .bv s₁ w₁ a, .bv s₂ w₂ b =>
              ∃ h : s₁ = s₂ ∧ w₁ = w₂,
                inBvBounds s₁ w₁ (mathArith op (bvToIntVal s₁ a) (bvToIntVal s₁ (h.2 ▸ b))) = true
          | _, _ => False
  | .bvDivRem isRem e₁ e₂ =>
      wd ρ e₁ ∧ wd ρ e₂ ∧
      match sem ρ e₁, sem ρ e₂ with
      | .bv s₁ w₁ a, .bv s₂ w₂ b =>
          ∃ h : s₁ = s₂ ∧ w₁ = w₂, (evalBvDivRemVal isRem s₁ w₁ a (h.2 ▸ b)).isSome = true
      | _, _ => False
  | .bvBitwise op e₁ e₂ =>
      wd ρ e₁ ∧ wd ρ e₂ ∧
      match op with
      | .band | .bor | .bxor | .wrappingShl | .wrappingShr => True
      | .shl | .shr =>
          match sem ρ e₁, sem ρ e₂ with
          | .bv s₁ w₁ _, .bv s₂ w₂ b =>
              ∃ h : s₁ = s₂ ∧ w₁ = w₂, (h.2 ▸ b).toNat < w₁.bits
          | _, _ => False
  | .bvNot e => wd ρ e
  | .bvCmp _ e₁ e₂ => wd ρ e₁ ∧ wd ρ e₂
  | .letIn x e₁ e₂ => wd ρ e₁ ∧ wd (ρ.extend x (sem ρ e₁)) e₂
  | .pair e₁ e₂ => wd ρ e₁ ∧ wd ρ e₂
  | .fst e => wd ρ e
  | .snd e => wd ρ e
  | .inl e | .inr e => wd ρ e
  | .matchSum scrut x eL y eR =>
      wd ρ scrut ∧
      (∀ v, sem ρ scrut = .inl v → wd (ρ.extend x v) eL) ∧
      (∀ v, sem ρ scrut = .inr v → wd (ρ.extend y v) eR)
  | .setEmpty | .mapEmpty | .seqEmpty => True
  | .setInsert e es => wd ρ e ∧ wd ρ es
  | .rangeSet lo hi => wd ρ lo ∧ wd ρ hi
  | .mem e₁ e₂ | .setUnion e₁ e₂ | .setInter e₁ e₂ | .setDiff e₁ e₂ => wd ρ e₁ ∧ wd ρ e₂
  | .mapIdx em ek =>
      wd ρ em ∧ wd ρ ek ∧
      match sem ρ em with
      | .map es => sem ρ ek ∈ mapDomain es
      | _ => False
  | .mapUpdate em ek ev => wd ρ em ∧ wd ρ ek ∧ wd ρ ev
  | .mapDom em => wd ρ em
  | .head e =>
      wd ρ e ∧ match sem ρ e with | .seq (_ :: _) => True | _ => False
  | .tail e =>
      wd ρ e ∧ match sem ρ e with | .seq (_ :: _) => True | _ => False
  | .seqAppend e₁ e₂ => wd ρ e₁ ∧ wd ρ e₂
  | .seqLen e => wd ρ e
  | .seqIdx es ei =>
      wd ρ es ∧ wd ρ ei ∧
      match sem ρ es, sem ρ ei with
      | .seq xs, .int i => 0 ≤ i ∧ i.toNat < xs.length
      | _, _ => False
  | .forallIn x dom body =>
      wd ρ dom ∧
      match sem ρ dom with
      | .set xs => ∀ v ∈ xs, wd (ρ.extend x v) body
      | _ => False
  | .existsIn x dom body =>
      wd ρ dom ∧
      match sem ρ dom with
      | .set xs => ∀ v ∈ xs, wd (ρ.extend x v) body
      | _ => False
  | .comp x dom pred body =>
      wd ρ dom ∧
      match sem ρ dom with
      | .set xs =>
          ∀ v ∈ xs, wd (ρ.extend x v) pred ∧
            (valAsBool (sem (ρ.extend x v) pred) = true → wd (ρ.extend x v) body)
      | _ => False
  | .choose x dom pred =>
      wd ρ dom ∧
      match sem ρ dom with
      | .set xs =>
          (∀ v ∈ xs, wd (ρ.extend x v) pred) ∧
          (∃ v ∈ xs, valAsBool (sem (ρ.extend x v) pred) = true)
      | _ => False

-- Helper lemmas relating list evaluators to classical `List.all`/`any`/`filter`
private theorem evalForallList_eq_all {f : Val → EvalRes} {g : Val → Bool} {xs : List Val}
    (h : ∀ v ∈ xs, f v = .ok (.bool (g v))) :
    evalForallList f xs = .ok (.bool (xs.all g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    simp only [evalForallList, hx, List.all_cons]
    cases hg : g x
    · simp
    · simp only [Bool.true_and]
      exact ih (fun v hv => h v (List.mem_cons_of_mem x hv))

private theorem evalExistsList_eq_any {f : Val → EvalRes} {g : Val → Bool} {xs : List Val}
    (h : ∀ v ∈ xs, f v = .ok (.bool (g v))) :
    evalExistsList f xs = .ok (.bool (xs.any g)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    simp only [evalExistsList, hx, List.any_cons]
    cases hg : g x
    · simp only [Bool.false_or]
      exact ih (fun v hv => h v (List.mem_cons_of_mem x hv))
    · simp

private theorem any_order_indep {xs ys : List Val} (P : Val → Bool)
    (heq : ∀ v, v ∈ xs ↔ v ∈ ys) :
    xs.any P = ys.any P := by
  cases h : xs.any P
  · cases hy : ys.any P
    · rfl
    · rcases List.any_eq_true.1 hy with ⟨v, hv, hp⟩
      have hxs : xs.any P = true := List.any_eq_true.2 ⟨v, (heq v).2 hv, hp⟩
      rw [hxs] at h; cases h
  · symm
    rcases List.any_eq_true.1 h with ⟨v, hv, hp⟩
    exact List.any_eq_true.2 ⟨v, (heq v).1 hv, hp⟩

private theorem evalCompList_eq_filter_map {fPred fBody : Val → EvalRes}
    {gPred : Val → Bool} {gBody : Val → Val} {xs : List Val}
    (hp : ∀ v ∈ xs, fPred v = .ok (.bool (gPred v)))
    (hb : ∀ v ∈ xs, gPred v = true → fBody v = .ok (gBody v)) :
    evalCompList fPred fBody xs = some ((xs.filter gPred).map gBody) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hpx := hp x List.mem_cons_self
    simp only [evalCompList, hpx, List.filter_cons]
    have ih' := ih (fun v hv => hp v (List.mem_cons_of_mem x hv))
                   (fun v hv hg => hb v (List.mem_cons_of_mem x hv) hg)
    cases hg : gPred x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
    · have hbx := hb x List.mem_cons_self hg
      simp only [hbx, ih', ↓reduceIte, List.map_cons]

private theorem chooseMin_of_sorted {w : Val} {rest : List Val}
    (hs : IsSorted (w :: rest)) :
    chooseMin (w :: rest) (List.cons_ne_nil w rest) = w := by
  induction rest generalizing w with
  | nil => rfl
  | cons y ys ih =>
    rcases hs with ⟨hle, htail⟩
    have hwy : ¬ Val.lt y w := hle y List.mem_cons_self
    have hm : chooseMin (y :: ys) (List.cons_ne_nil y ys) = y := ih htail
    simp only [chooseMin, hm]
    by_cases hlt : Val.lt w y
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      rcases Val.lt_trichotomy w y with h1 | h2 | h3
      · exact False.elim (hlt h1)
      · exact h2.symm
      · exact False.elim (hwy h3)

private theorem evalChooseSorted_eq_first {fPred : Val → EvalRes} {gPred : Val → Bool}
    {xs : List Val} {w : Val} {rest : List Val}
    (hp : ∀ v ∈ xs, fPred v = .ok (.bool (gPred v)))
    (hf : xs.filter gPred = w :: rest) :
    evalChooseSorted fPred xs = .ok w := by
  induction xs with
  | nil => simp at hf
  | cons x xs ih =>
    have hpx := hp x List.mem_cons_self
    simp only [evalChooseSorted, hpx]
    simp only [List.filter_cons] at hf
    cases hg : gPred x
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hf
      exact ih (fun v hv => hp v (List.mem_cons_of_mem x hv)) hf
    · simp only [hg, ↓reduceIte] at hf
      injection hf with hxw _
      rw [hxw]

-- Inversion helpers for `HasValType` on widened primitive/compound types
private theorem val_of_bool {v : Val} (h : HasValType v .bool) : ∃ b, v = .bool b := by
  cases v <;> try (exact False.elim h)
  exact ⟨_, rfl⟩

private theorem val_of_int {v : Val} (h : HasValType v .int) : ∃ n, v = .int n := by
  cases v <;> try (exact False.elim h)
  exact ⟨_, rfl⟩

private theorem val_of_bv {v : Val} {s : Signedness} {w : IntWidth}
    (h : HasValType v (.bv s w)) : ∃ a : BitVec w.bits, v = .bv s w a := by
  cases v <;> try (exact False.elim h)
  rcases h with ⟨rfl, rfl⟩
  exact ⟨_, rfl⟩

private theorem val_of_pair {v : Val} {a b : Ty} (h : HasValType v (.pair a b)) :
    ∃ v₁ v₂, v = .pair v₁ v₂ := by
  cases v <;> try (exact False.elim h)
  exact ⟨_, _, rfl⟩

private theorem val_of_sum {v : Val} {a b : Ty} (h : HasValType v (.sum a b)) :
    (∃ v₁, v = .inl v₁ ∧ HasValType v₁ a) ∨ (∃ v₂, v = .inr v₂ ∧ HasValType v₂ b) := by
  cases v <;> try (exact False.elim h)
  · exact Or.inl ⟨_, rfl, h⟩
  · exact Or.inr ⟨_, rfl, h⟩

private theorem val_of_set {v : Val} {t : Ty} (h : HasValType v (.set t)) :
    ∃ xs, v = .set xs := by
  cases v <;> try (exact False.elim h)
  exact ⟨_, rfl⟩

private theorem val_of_map {v : Val} {tk tv : Ty} (h : HasValType v (.map tk tv)) :
    ∃ es, v = .map es := by
  cases v <;> try (exact False.elim h)
  exact ⟨_, rfl⟩

private theorem val_of_seq {v : Val} {t : Ty} (h : HasValType v (.seq t)) :
    ∃ xs, v = .seq xs := by
  cases v <;> try (exact False.elim h)
  exact ⟨_, rfl⟩

/-- **Lemma 4.1 (Adequacy of `wd`):**
Under a well-typed environment `ρ ⊨ Γ`, if `Γ ⊢ e : τ` and `wd ρ e` holds, then
`eval ρ e` terminates without error (`⊥_eval`) and returns exactly `sem ρ e`. -/
theorem wd_adequacy {Γ : TyEnv} {e : Expr} {τ : Ty} {ρ : ValEnv}
    (ht : HasType Γ e τ) (hEnv : EnvOk Γ ρ) (hwd : wd ρ e) :
    eval ρ e = .ok (sem ρ e) := by
  induction ht generalizing ρ with
  | var hΓ =>
    rcases hEnv _ _ hΓ with ⟨v, hρ, _⟩
    simp [eval, sem, hρ]
  | sub _ _ ih => exact ih hEnv hwd
  | boolLit => rfl
  | intLit => rfl
  | bvLit => rfl
  | atomLit => rfl
  | not h1 ih =>
    have he1 := ih hEnv hwd
    have ht1 := type_soundness h1 hEnv he1
    rcases val_of_bool ht1 with ⟨b, hb⟩
    simp [eval, sem, he1, hb, valAsBool]
  | and h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have ht1 := type_soundness h1 hEnv he1
    rcases val_of_bool ht1 with ⟨b1, hb1⟩
    cases b1
    · simp [eval, sem, he1, hb1, valAsBool]
    · have he2 := ih2 hEnv (hwd2 (by simp [hb1, valAsBool]))
      have ht2 := type_soundness h2 hEnv he2
      rcases val_of_bool ht2 with ⟨b2, hb2⟩
      simp [eval, sem, he1, he2, hb1, hb2, valAsBool]
  | or h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have ht1 := type_soundness h1 hEnv he1
    rcases val_of_bool ht1 with ⟨b1, hb1⟩
    cases b1
    · have he2 := ih2 hEnv (hwd2 (by simp [hb1, valAsBool]))
      have ht2 := type_soundness h2 hEnv he2
      rcases val_of_bool ht2 with ⟨b2, hb2⟩
      simp [eval, sem, he1, he2, hb1, hb2, valAsBool]
    · simp [eval, sem, he1, hb1, valAsBool]
  | imp h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have ht1 := type_soundness h1 hEnv he1
    rcases val_of_bool ht1 with ⟨b1, hb1⟩
    cases b1
    · simp [eval, sem, he1, hb1, valAsBool]
    · have he2 := ih2 hEnv (hwd2 (by simp [hb1, valAsBool]))
      have ht2 := type_soundness h2 hEnv he2
      rcases val_of_bool ht2 with ⟨b2, hb2⟩
      simp [eval, sem, he1, he2, hb1, hb2, valAsBool]
  | ite hc ht' he' ihc iht ihe =>
    rcases hwd with ⟨hwdc, hwdt, hwde⟩
    have hec := ihc hEnv hwdc
    have htc := type_soundness hc hEnv hec
    rcases val_of_bool htc with ⟨bc, hbc⟩
    cases bc
    · have hee := ihe hEnv (hwde (by simp [hbc, valAsBool]))
      simp [eval, sem, hec, hbc, valAsBool, hee]
    · have het := iht hEnv (hwdt (by simp [hbc, valAsBool]))
      simp [eval, sem, hec, hbc, valAsBool, het]
  | eq h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    simp [eval, sem, ih1 hEnv hwd1, ih2 hEnv hwd2]
  | add h1 h2 ih1 ih2 | subOp h1 h2 ih1 ih2 | mul h1 h2 ih1 ih2
  | lt h1 h2 ih1 ih2 | le h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_int (type_soundness h1 hEnv he1) with ⟨a, ha⟩
    rcases val_of_int (type_soundness h2 hEnv he2) with ⟨b, hb⟩
    simp [eval, sem, he1, he2, ha, hb]
  | div h1 h2 ih1 ih2 | mod h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2, hnz⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_int (type_soundness h1 hEnv he1) with ⟨a, ha⟩
    rcases val_of_int (type_soundness h2 hEnv he2) with ⟨b, hb⟩
    have hb0 : b ≠ 0 := fun h0 => hnz (by rw [hb, h0])
    simp [eval, sem, he1, he2, ha, hb, hb0]
  | @bvArith _ mode op _ _ s w h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2, hok⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_bv (type_soundness h1 hEnv he1) with ⟨a, ha⟩
    rcases val_of_bv (type_soundness h2 hEnv he2) with ⟨b, hb⟩
    cases mode with
    | wrapping =>
      cases op <;> simp [eval, sem, he1, he2, ha, hb, evalBvBin, evalBvArithVal]
    | saturating =>
      simp [eval, sem, he1, he2, ha, hb, evalBvBin, evalBvArithVal]
    | checked =>
      simp only [ha, hb] at hok
      rcases hok with ⟨_, hbounds⟩
      simp [eval, sem, he1, he2, ha, hb, evalBvBin, evalBvArithVal, hbounds]
  | bvDivRem h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2, hok⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_bv (type_soundness h1 hEnv he1) with ⟨a, ha⟩
    rcases val_of_bv (type_soundness h2 hEnv he2) with ⟨b, hb⟩
    simp only [ha, hb] at hok
    rcases hok with ⟨_, hsome⟩
    cases hm : evalBvDivRemVal _ _ _ a b
    · rw [hm] at hsome; cases hsome
    · simp [eval, sem, he1, he2, ha, hb, evalBvBin, hm]
  | @bvBitwise _ op _ _ s w h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2, hok⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_bv (type_soundness h1 hEnv he1) with ⟨a, ha⟩
    rcases val_of_bv (type_soundness h2 hEnv he2) with ⟨b, hb⟩
    cases op with
    | band | bor | bxor | wrappingShl | wrappingShr =>
      simp [eval, sem, he1, he2, ha, hb, evalBvBin, evalBvBitwiseVal]
    | shl =>
      simp only [ha, hb] at hok
      rcases hok with ⟨_, hlt⟩
      simp [eval, sem, he1, he2, ha, hb, evalBvBin, evalBvBitwiseVal, hlt]
    | shr =>
      simp only [ha, hb] at hok
      rcases hok with ⟨_, hlt⟩
      simp [eval, sem, he1, he2, ha, hb, evalBvBin, evalBvBitwiseVal, hlt]
  | bvNot h1 ih =>
    have he1 := ih hEnv hwd
    rcases val_of_bv (type_soundness h1 hEnv he1) with ⟨a, ha⟩
    simp [eval, sem, he1, ha]
  | bvCmp h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_bv (type_soundness h1 hEnv he1) with ⟨a, ha⟩
    rcases val_of_bv (type_soundness h2 hEnv he2) with ⟨b, hb⟩
    simp [eval, sem, he1, he2, ha, hb, evalBvBin]
  | letIn h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have ht1 := type_soundness h1 hEnv he1
    have he2 := ih2 (hEnv.extend ht1) hwd2
    simp [eval, sem, he1, he2]
  | pair h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    simp [eval, sem, ih1 hEnv hwd1, ih2 hEnv hwd2]
  | fst h1 ih =>
    have he1 := ih hEnv hwd
    rcases val_of_pair (type_soundness h1 hEnv he1) with ⟨v1, v2, hp⟩
    simp [eval, sem, he1, hp]
  | snd h1 ih =>
    have he1 := ih hEnv hwd
    rcases val_of_pair (type_soundness h1 hEnv he1) with ⟨v1, v2, hp⟩
    simp [eval, sem, he1, hp]
  | inl _ ih =>
    simp [eval, sem, ih hEnv hwd]
  | inr _ ih =>
    simp [eval, sem, ih hEnv hwd]
  | matchSum hs _ _ ihs ihl ihr =>
    rcases hwd with ⟨hwds, hwdL, hwdR⟩
    have hes := ihs hEnv hwds
    rcases val_of_sum (type_soundness hs hEnv hes) with ⟨vl, hvl, htl⟩ | ⟨vr, hvr, htr⟩
    · have heL := ihl (hEnv.extend htl) (hwdL vl hvl)
      simp [eval, sem, hes, hvl, heL]
    · have heR := ihr (hEnv.extend htr) (hwdR vr hvr)
      simp [eval, sem, hes, hvr, heR]
  | setEmpty | mapEmpty | seqEmpty => rfl
  | setInsert _ h2 ihe ihs =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ihe hEnv hwd1
    have he2 := ihs hEnv hwd2
    rcases val_of_set (type_soundness h2 hEnv he2) with ⟨xs, hxs⟩
    simp [eval, sem, he1, he2, hxs]
  | rangeSet h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_int (type_soundness h1 hEnv he1) with ⟨a, ha⟩
    rcases val_of_int (type_soundness h2 hEnv he2) with ⟨b, hb⟩
    simp [eval, sem, he1, he2, ha, hb]
  | mem h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_set (type_soundness h2 hEnv he2) with ⟨xs, hxs⟩
    simp [eval, sem, he1, he2, hxs]
  | setUnion h1 h2 ih1 ih2 | setInter h1 h2 ih1 ih2 | setDiff h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_set (type_soundness h1 hEnv he1) with ⟨xs, hxs⟩
    rcases val_of_set (type_soundness h2 hEnv he2) with ⟨ys, hys⟩
    simp [eval, sem, he1, he2, hxs, hys]
  | mapIdx hm hk ihm ihk =>
    rcases hwd with ⟨hwdm, hwdk, hdom⟩
    have hem := ihm hEnv hwdm
    have hek := ihk hEnv hwdk
    rcases val_of_map (type_soundness hm hEnv hem) with ⟨es, hes⟩
    simp only [hes] at hdom
    rcases mem_mapDomain_iff.1 hdom with ⟨rv, hrv⟩
    simp [eval, sem, hem, hek, hes, hrv]
  | mapUpdate hm _ _ ihm ihk ihv =>
    rcases hwd with ⟨hwdm, hwdk, hwdv⟩
    have hem := ihm hEnv hwdm
    have hek := ihk hEnv hwdk
    have hev := ihv hEnv hwdv
    rcases val_of_map (type_soundness hm hEnv hem) with ⟨es, hes⟩
    simp [eval, sem, hem, hek, hev, hes]
  | mapDom hm ihm =>
    have hem := ihm hEnv hwd
    rcases val_of_map (type_soundness hm hEnv hem) with ⟨es, hes⟩
    simp [eval, sem, hem, hes]
  | head h1 ih =>
    rcases hwd with ⟨hwd1, hne⟩
    have he1 := ih hEnv hwd1
    rcases val_of_seq (type_soundness h1 hEnv he1) with ⟨xs, hxs⟩
    simp only [hxs] at hne
    cases xs with
    | nil => exact False.elim hne
    | cons x xs' => simp [eval, sem, he1, hxs]
  | tail h1 ih =>
    rcases hwd with ⟨hwd1, hne⟩
    have he1 := ih hEnv hwd1
    rcases val_of_seq (type_soundness h1 hEnv he1) with ⟨xs, hxs⟩
    simp only [hxs] at hne
    cases xs with
    | nil => exact False.elim hne
    | cons x xs' => simp [eval, sem, he1, hxs]
  | seqAppend h1 h2 ih1 ih2 =>
    rcases hwd with ⟨hwd1, hwd2⟩
    have he1 := ih1 hEnv hwd1
    have he2 := ih2 hEnv hwd2
    rcases val_of_seq (type_soundness h1 hEnv he1) with ⟨xs, hxs⟩
    rcases val_of_seq (type_soundness h2 hEnv he2) with ⟨ys, hys⟩
    simp [eval, sem, he1, he2, hxs, hys]
  | seqLen h1 ih =>
    have he1 := ih hEnv hwd
    rcases val_of_seq (type_soundness h1 hEnv he1) with ⟨xs, hxs⟩
    simp [eval, sem, he1, hxs]
  | seqIdx hs hi ihs ihi =>
    rcases hwd with ⟨hwds, hwdi, hbounds⟩
    have hes := ihs hEnv hwds
    have hei := ihi hEnv hwdi
    rcases val_of_seq (type_soundness hs hEnv hes) with ⟨xs, hxs⟩
    rcases val_of_int (type_soundness hi hEnv hei) with ⟨i, hiEq⟩
    simp only [hxs, hiEq] at hbounds
    simp [eval, sem, hes, hei, hxs, hiEq, hbounds]
  | @forallIn _ x _ body _ hd hb ihd ihb =>
    rcases hwd with ⟨hwdd, hdom⟩
    have hed := ihd hEnv hwdd
    have htd := type_soundness hd hEnv hed
    rcases val_of_set htd with ⟨xs, hxs⟩
    simp only [hxs] at hdom htd
    have hbody : ∀ v ∈ sortVals xs,
        eval (ρ.extend x v) body = .ok (.bool (valAsBool (sem (ρ.extend x v) body))) := by
      intro v hv
      have hv' : v ∈ xs := mem_sortVals.1 hv
      have htv : HasValType v _ := htd v hv'
      have heb := ihb (hEnv.extend htv) (hdom v hv')
      have htb := type_soundness hb (hEnv.extend htv) heb
      rcases val_of_bool htb with ⟨b, hbEq⟩
      rw [heb, hbEq]; rfl
    have hlist := evalForallList_eq_all hbody
    have hindep := forall_order_indep (xs := sortVals xs) (ys := xs)
      (fun v => valAsBool (sem (ρ.extend x v) body)) (fun _ => mem_sortVals)
    simp only [eval, sem, hed, hxs]
    rw [hlist, hindep]
  | @existsIn _ x _ body _ hd hb ihd ihb =>
    rcases hwd with ⟨hwdd, hdom⟩
    have hed := ihd hEnv hwdd
    have htd := type_soundness hd hEnv hed
    rcases val_of_set htd with ⟨xs, hxs⟩
    simp only [hxs] at hdom htd
    have hbody : ∀ v ∈ sortVals xs,
        eval (ρ.extend x v) body = .ok (.bool (valAsBool (sem (ρ.extend x v) body))) := by
      intro v hv
      have hv' : v ∈ xs := mem_sortVals.1 hv
      have htv : HasValType v _ := htd v hv'
      have heb := ihb (hEnv.extend htv) (hdom v hv')
      have htb := type_soundness hb (hEnv.extend htv) heb
      rcases val_of_bool htb with ⟨b, hbEq⟩
      rw [heb, hbEq]; rfl
    have hlist := evalExistsList_eq_any hbody
    have hindep := any_order_indep (xs := sortVals xs) (ys := xs)
      (fun v => valAsBool (sem (ρ.extend x v) body)) (fun _ => mem_sortVals)
    simp only [eval, sem, hed, hxs]
    rw [hlist, hindep]
  | @comp _ x _ pred body _ _ hd hp hb ihd ihp ihb =>
    rcases hwd with ⟨hwdd, hdom⟩
    have hed := ihd hEnv hwdd
    have htd := type_soundness hd hEnv hed
    rcases val_of_set htd with ⟨xs, hxs⟩
    simp only [hxs] at hdom htd
    have hpred : ∀ v ∈ xs,
        eval (ρ.extend x v) pred = .ok (.bool (valAsBool (sem (ρ.extend x v) pred))) := by
      intro v hv
      have htv := htd v hv
      have hep := ihp (hEnv.extend htv) (hdom v hv).1
      rcases val_of_bool (type_soundness hp (hEnv.extend htv) hep) with ⟨b, hbEq⟩
      rw [hep, hbEq]; rfl
    have hbody : ∀ v ∈ xs,
        valAsBool (sem (ρ.extend x v) pred) = true →
        eval (ρ.extend x v) body = .ok (sem (ρ.extend x v) body) := by
      intro v hv hpt
      exact ihb (hEnv.extend (htd v hv)) ((hdom v hv).2 hpt)
    have hlist := evalCompList_eq_filter_map hpred hbody
    simp only [eval, sem, hed, hxs]
    rw [hlist]
  | @choose _ x _ pred _ hd hp ihd ihp =>
    rcases hwd with ⟨hwdd, hdom⟩
    have hed := ihd hEnv hwdd
    have htd := type_soundness hd hEnv hed
    rcases val_of_set htd with ⟨xs, hxs⟩
    simp only [hxs] at hdom htd
    rcases hdom with ⟨hpredWd, ⟨w, hwMem, hwTrue⟩⟩
    have hpred : ∀ v ∈ sortVals xs,
        eval (ρ.extend x v) pred = .ok (.bool (valAsBool (sem (ρ.extend x v) pred))) := by
      intro v hv
      have hv' := mem_sortVals.1 hv
      have htv := htd v hv'
      have hep := ihp (hEnv.extend htv) (hpredWd v hv')
      rcases val_of_bool (type_soundness hp (hEnv.extend htv) hep) with ⟨b, hbEq⟩
      rw [hep, hbEq]; rfl
    let g := fun v => valAsBool (sem (ρ.extend x v) pred)
    have hne : xs.filter g ≠ [] := by
      intro hemp
      have hmem : w ∈ xs.filter g := List.mem_filter.2 ⟨hwMem, hwTrue⟩
      rw [hemp] at hmem
      cases hmem
    have hneS : (sortVals xs).filter g ≠ [] := by
      intro hemp
      have hmem : w ∈ (sortVals xs).filter g :=
        List.mem_filter.2 ⟨mem_sortVals.2 hwMem, hwTrue⟩
      rw [hemp] at hmem
      cases hmem
    cases hsf : (sortVals xs).filter g with
    | nil => exact False.elim (hneS hsf)
    | cons m rest =>
      have hevC : evalChooseSorted (fun v => eval (ρ.extend x v) pred) (sortVals xs) = .ok m :=
        evalChooseSorted_eq_first hpred hsf
      have hsorted : IsSorted (m :: rest) := by
        rw [← hsf]; exact (sortVals_sorted xs).filter g
      have hminS : chooseMin (m :: rest) (List.cons_ne_nil m rest) = m :=
        chooseMin_of_sorted hsorted
      have hext : chooseMin (m :: rest) (List.cons_ne_nil m rest) = chooseMin (xs.filter g) hne := by
        apply chooseMin_ext
        intro v
        rw [← hsf]
        simp [List.mem_filter, mem_sortVals]
      simp only [eval, sem, hed, hxs]
      rw [hevC, ← hminS, hext, dite_eq_right hne]

/-! ## `wd`-INV Inductive Proof Calculus & Soundness Theorems -/

/-- Reachability in a transition system with stuttering (`R ∪ Id`). -/
inductive Reachable {S : Type} (I : S → Prop) (R : S → S → Prop) : S → Prop where
  | init {s} : I s → Reachable I R s
  | step {s s'} : Reachable I R s → (R s s' ∨ s' = s) → Reachable I R s'

/-- The six `wd`-INV proof obligations (Equations 1--6 of the Typed TLA paper). -/
structure WdInvObligations {S : Type}
    (TypeOK : S → Prop) (I : S → Prop) (R : S → S → Prop)
    (Ind : S → Prop) (Inv : S → Prop)
    (wdInit : Prop) (wdNext : S → Prop) (wdInd : S → Prop) (wdInv : S → Prop) : Prop where
  initWd : wdInit ∧ ∀ s, I s → wdInd s
  init : ∀ s, I s → TypeOK s ∧ Ind s
  stepWd : ∀ s, TypeOK s ∧ Ind s ∧ wdInd s → wdNext s
  step : ∀ s s', TypeOK s ∧ Ind s ∧ R s s' → TypeOK s' ∧ Ind s' ∧ wdInd s'
  invWd : ∀ s, TypeOK s ∧ Ind s ∧ wdInd s → wdInv s
  safe : ∀ s, TypeOK s ∧ Ind s → Inv s

/-- The SMT encoder can prove successor well-definedness with the current
    well-definedness facts in scope. Ordinary consecution remains unguarded. -/
theorem reachable_wd_induction {S : Type}
    {TypeOK I Ind wdInd : S → Prop} {R : S → S → Prop}
    (init : ∀ s, I s → TypeOK s ∧ Ind s)
    (initWd : ∀ s, I s → wdInd s)
    (step : ∀ s t, TypeOK s ∧ Ind s ∧ R s t → TypeOK t ∧ Ind t)
    (stepIndWd : ∀ s t, TypeOK s ∧ Ind s ∧ wdInd s ∧ R s t → wdInd t) :
    ∀ s, Reachable I R s → TypeOK s ∧ Ind s ∧ wdInd s := by
  intro s hr
  induction hr with
  | init hi =>
    have h := init _ hi
    exact ⟨h.1, h.2, initWd _ hi⟩
  | step _ hstep ih =>
    rcases hstep with hr | rfl
    · have h := step _ _ ⟨ih.1, ih.2.1, hr⟩
      exact ⟨h.1, h.2, stepIndWd _ _ ⟨ih.1, ih.2.1, ih.2.2, hr⟩⟩
    · exact ih

/-- **Theorem 4.2 (Soundness of `wd`-INV):**
If the six `wd`-INV obligations hold, then every reachable state `s` (including under
stuttering steps) is well-defined (`wdInit`, `wdNext s`, `wdInd s`, `wdInv s`), satisfies
`TypeOK s`, and satisfies the safety invariant `Inv s`. -/
theorem wd_inv_sound {S : Type}
    {TypeOK I Ind Inv : S → Prop} {R : S → S → Prop}
    {wdInit : Prop} {wdNext wdInd wdInv : S → Prop}
    (ob : WdInvObligations TypeOK I R Ind Inv wdInit wdNext wdInd wdInv) :
    wdInit ∧
    ∀ s, Reachable I R s →
      TypeOK s ∧ Ind s ∧ wdNext s ∧ wdInd s ∧ wdInv s ∧ Inv s := by
  refine ⟨ob.initWd.1, fun s hr => ?_⟩
  have h := reachable_wd_induction (R := R) ob.init ob.initWd.2
    (fun u v hu => ⟨(ob.step u v hu).1, (ob.step u v hu).2.1⟩)
    (fun u v hu => (ob.step u v ⟨hu.1, hu.2.1, hu.2.2.2⟩).2.2) s hr
  exact ⟨h.1, h.2.1, ob.stepWd s h, h.2.2, ob.invWd s h, ob.safe s ⟨h.1, h.2.1⟩⟩

/-- **Theorem 4.3 (Soundness of Two-Stage Premise Strengthening):**
Discharging a verification condition without the `wd(Ind)(s)` premise implies
the full `wd(Ind)(s)`-guarded obligation. This is weakening of a premise and holds for any
three predicates. The proof uses no facts about `wd`. -/
theorem two_stage_strengthening_sound {S : Type}
    (TypeOK Ind wdInd : S → Prop) (ψ : S → S → Prop)
    (hStrong : ∀ s s', TypeOK s ∧ Ind s → ψ s s') :
    ∀ s s', TypeOK s ∧ Ind s ∧ wdInd s → ψ s s' :=
  fun s s' ⟨ht, hi, _⟩ => hStrong s s' ⟨ht, hi⟩

/-- **Theorem 4.4 (Soundness of Inductive Total-Map and Interval Discharge):**
If a map field `f` has inductive domain `[lo..hi]` and a key expression has sound closed
interval abstraction `[a..b] ⊆ [lo..hi]`, then `k ∈ dom(s.f)` holds on every reachable state. -/
theorem total_map_interval_discharge_sound {S : Type}
    {TypeOK I : S → Prop} {R : S → S → Prop}
    (domOf : S → Int → Prop) (lo hi a b : Int) (key : S → Int)
    (hType : ∀ s, Reachable I R s → TypeOK s)
    (hInitDom : ∀ s, I s → ∀ k, domOf s k ↔ lo ≤ k ∧ k ≤ hi)
    (hStepDom : ∀ s s', TypeOK s → (∀ k, domOf s k ↔ lo ≤ k ∧ k ≤ hi) → R s s' →
        ∀ k, domOf s' k ↔ lo ≤ k ∧ k ≤ hi)
    (hInterval : ∀ s, TypeOK s → a ≤ key s ∧ key s ≤ b)
    (hSub : lo ≤ a ∧ b ≤ hi) :
    ∀ s, Reachable I R s → domOf s (key s) := by
  have hDom : ∀ s, Reachable I R s → ∀ k, domOf s k ↔ lo ≤ k ∧ k ≤ hi := by
    intro s hr
    induction hr with
    | init hi' => exact hInitDom _ hi'
    | step hr' hstep ih =>
      rcases hstep with hR | rfl
      · exact hStepDom _ _ (hType _ hr') ih hR
      · exact ih
  intro s hr
  have hk := hInterval s (hType s hr)
  exact (hDom s hr (key s)).2 ⟨by omega, by omega⟩

/-- Signed 64-bit integer bounds `[-2^63, 2^63 - 1]`. -/
def inI64 (n : Int) : Prop := -(2 ^ 63 : Int) ≤ n ∧ n ≤ (2 ^ 63 : Int) - 1

/-- **Theorem 4.6 (Refinement of Overflow-Free `M_I64` by `M_Z`):**
Whenever an `I64` transition system coincides with `M_Z` on all overflow-free states
(`NoOverflow`), every overflow-free `I64` execution is reachable in `M_Z`; hence any
safety invariant proved over `M_Z` holds on every overflow-free `I64` execution.

This generic lemma takes arbitrary `I_64`, `R_64` and `NoOverflow`. The hypothesis
`hStepAgree` requires the i64 steps to agree with the `Int` steps where nothing overflows.
With `NoOverflow := fun _ => False` both agreement hypotheses
hold for any machine system, but the theorem can then certify no nonempty trace. -/
theorem math_int_refines_i64 {S : Type}
    {I_Z I_64 Inv NoOverflow : S → Prop} {R_Z R_64 : S → S → Prop}
    (hInitAgree : ∀ s, I_64 s → NoOverflow s → I_Z s)
    (hStepAgree : ∀ s s', R_64 s s' → NoOverflow s → NoOverflow s' → R_Z s s')
    (hSafeZ : ∀ s, Reachable I_Z R_Z s → Inv s) :
    ∀ (trace : List S) (hne : trace ≠ []),
      I_64 (trace.head hne) →
      (∀ s ∈ trace, NoOverflow s) →
      (∀ i (h : i + 1 < trace.length),
        R_64 (trace[i]) (trace[i + 1]) ∨ trace[i + 1] = trace[i]) →
      ∀ s ∈ trace, Inv s := by
  intro trace hne hInit hNoOv hSteps
  -- Prove every index in `trace` is reachable in `M_Z`.
  have hReachIdx : ∀ i (hi : i < trace.length), Reachable I_Z R_Z (trace[i]) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : trace[0] = trace.head hne := by
        cases trace with
        | nil => exact False.elim (hne rfl)
        | cons _ _ => rfl
      rw [h0]
      exact .init (hInitAgree _ hInit (hNoOv _ (List.head_mem hne)))
    | succ k ih =>
      intro hi
      have hk : k < trace.length := by omega
      have hprev := ih hk
      have hst := hSteps k hi
      have hno1 := hNoOv _ (List.getElem_mem hk)
      have hno2 := hNoOv _ (List.getElem_mem hi)
      exact .step hprev (match hst with
        | Or.inl hR => Or.inl (hStepAgree _ _ hR hno1 hno2)
        | Or.inr heq => Or.inr heq)
  intro s hs
  rcases List.getElem_of_mem hs with ⟨i, hi, rfl⟩
  exact hSafeZ _ (hReachIdx i hi)

/-- A machine can take a step to an unsafe state even though both agreement obligations
hold on an empty overflow-free region. The abstract system has the same initial state
and only stutters. The missing premise is coverage of the concrete trace. -/
theorem empty_overflow_region_counterexample :
    let init := fun s : Bool => s = false
    let machine := fun s t : Bool => s = false ∧ t = true
    let math := fun _ _ : Bool => False
    let safe := fun s : Bool => s = false
    let region := fun _ : Bool => False
    (∀ s, init s → region s → init s) ∧
    (∀ s t, machine s t → region s → region t → math s t) ∧
    (∀ s, Reachable init math s → safe s) ∧
    Reachable init machine true ∧ ¬ safe true := by
  intro init machine math safe region
  refine ⟨fun _ h _ => h, fun _ _ _ h _ => h, ?_,
    .step (.init (s := false) rfl) (.inl ⟨rfl, rfl⟩), by decide⟩
  intro s h
  induction h with
  | init h => exact h
  | step _ hs ih =>
      rcases hs with h | rfl
      · exact h.elim
      · exact ih

end TypedTLA
