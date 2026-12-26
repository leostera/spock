import TypedTLA.Eval

/-!
# Typed TLA: Named `struct` Records and Multi-Arm `enum` Variants Desugaring

The following lemmas concern core products and sums after resolving field and
constructor names to positions. They cover projection, rebuilding an evaluated
record, injection and dispatch on a valid injection. The match rule assumes
the internal variable `__sum` is fresh for the arms. The surface encodings below
illustrate the representation. There is no independent named evaluator or proof
of name resolution here.
-/

namespace TypedTLA

/-! ## Surface types and value encodings -/

/-- Surface types extending core `Bool`/`Int` with named n-ary records and multi-arm sums. -/
inductive SurfTy where
  | bool : SurfTy
  | int : SurfTy
  | record (fields : List (String × SurfTy)) : SurfTy
  | variant (cases : List (String × SurfTy)) : SurfTy

/-- Lower `SurfTy` into core `Ty` via right-nested binary products and sums. -/
def desugarTy : SurfTy → Ty
  | .bool => .bool
  | .int => .int
  | .record [] => .bool
  | .record ((_, t) :: rest) => .pair (desugarTy t) (desugarTy (.record rest))
  | .variant [] => .bool
  | .variant ((_, t) :: rest) => .sum (desugarTy t) (desugarTy (.variant rest))

/-- Direct surface values with named record fields and named variant tags. -/
inductive SurfVal where
  | bool (b : Bool) : SurfVal
  | int (n : Int) : SurfVal
  | record (fields : List (String × SurfVal)) : SurfVal
  | variant (allTags : List String) (tag : String) (payload : SurfVal) : SurfVal

/-- Encode a direct `SurfVal` into a core `Val` (`pair` / `inl` / `inr`). -/
def encodeVariantPos : List String → String → Val → Option Val
  | [], _, _ => none
  | c :: rest, tag, v =>
      if tag = c then some (.inl v)
      else match encodeVariantPos rest tag v with
           | some r => some (.inr r)
           | none => none

def encodeSurfVal : SurfVal → Option Val
  | .bool b => some (.bool b)
  | .int n => some (.int n)
  | .record [] => some (.bool false)
  | .record ((_, v) :: rest) =>
      match encodeSurfVal v, encodeSurfVal (.record rest) with
      | some ev, some er => some (.pair ev er)
      | _, _ => none
  | .variant tags tag payload =>
      match encodeSurfVal payload with
      | some ep => encodeVariantPos tags tag ep
      | none => none

/-! ## Tuple-of-Fields Record Projection, Update, and Multi-Arm Variant Lowering -/

/-- Project field `idx` (`0`-based) from a right-nested core `pair` expression `base`. -/
def projFieldExpr (base : Expr) : Nat → Expr
  | 0 => .fst base
  | k + 1 => projFieldExpr (.snd base) k

/-- Update field `idx` in a right-nested core `pair` of known length `len`, reading from
already-evaluated variable `recVar` and substituting `newVal` at `idx`. -/
def rebuildRecordAt (recVar : Var) (newVal : Expr) : Nat → Nat → Expr
  | 0, _ => .boolLit false
  | len + 1, 0 =>
      .pair newVal (rebuildTail (Expr.snd (.var recVar)) len)
  | len + 1, idx + 1 =>
      .pair (.fst (.var recVar)) (rebuildSub (.snd (.var recVar)) newVal len idx)
where
  rebuildTail (cur : Expr) : Nat → Expr
    | 0 => .boolLit false
    | _ + 1 => cur
  rebuildSub (cur newVal : Expr) : Nat → Nat → Expr
    | 0, _ => .boolLit false
    | len + 1, 0 => .pair newVal (rebuildTail (.snd cur) len)
    | len + 1, idx + 1 => .pair (.fst cur) (rebuildSub (.snd cur) newVal len idx)

/-- Wrap `e` in `idx` layers of `.inr` followed by `.inl` for variant constructor `idx`. -/
def injectVariantExpr (e : Expr) : Nat → Expr
  | 0 => .inl e
  | idx + 1 => .inr (injectVariantExpr e idx)

/-- Lower positional arms on a right-nested sum. The trailing Bool sentinel is
never selected by a valid injection. Give it a closed error expression at any
result type so the final arm can refer to its binder without scope extrusion. -/
def matchArmsExpr (scrut : Expr) : List (Var × Expr) → Expr
  | [] => .head .seqEmpty
  | (x, body) :: rest =>
      .matchSum scrut x body "__sum" (matchArmsExpr (.var "__sum") rest)

/-! ## Soundness Theorems on Core Lowering Primitives -/

/-- Build a right-nested core `Val` tuple from a list of core `Val`s. -/
def buildRecordVal : List Val → Val
  | [] => .bool false
  | v :: vs => .pair v (buildRecordVal vs)

/-- Build a right-nested core `Ty` tuple from a list of core `Ty`s. -/
def buildRecordTy : List Ty → Ty
  | [] => .bool
  | t :: ts => .pair t (buildRecordTy ts)

/-- Build a right-nested core `Ty` sum from a list of core `Ty`s. -/
def buildVariantTy : List Ty → Ty
  | [] => .bool
  | t :: ts => .sum t (buildVariantTy ts)

/-- Build a right-nested core `Val` injection at constructor index `idx < vs.length`. -/
def buildVariantVal (v : Val) : Nat → Val
  | 0 => .inl v
  | idx + 1 => .inr (buildVariantVal v idx)

/-- **Static Type Preservation of Named-Record Field Projection (`projFieldExpr_hasType`):** -/
theorem projFieldExpr_hasType {Γ : TyEnv} {base : Expr} {ts : List Ty}
    (hBase : HasType Γ base (buildRecordTy ts)) :
    ∀ (idx : Nat) (hIdx : idx < ts.length),
      HasType Γ (projFieldExpr base idx) (ts[idx]'hIdx) := by
  induction ts generalizing base with
  | nil => intro _ h; simp at h
  | cons t ts ih =>
    intro idx hIdx
    cases idx with
    | zero => exact .fst hBase
    | succ k =>
      exact ih (.snd hBase) k (by simp at hIdx; omega)

/-- **Operational Exactness of Named-Record Field Projection (`eval_projFieldExpr`):** -/
theorem eval_projFieldExpr {ρ : ValEnv} {base : Expr} {vs : List Val}
    (hBase : eval ρ base = .ok (buildRecordVal vs)) :
    ∀ (idx : Nat) (hIdx : idx < vs.length),
      eval ρ (projFieldExpr base idx) = .ok (vs[idx]'hIdx) := by
  induction vs generalizing base with
  | nil => intro _ h; simp at h
  | cons v vs ih =>
    intro idx hIdx
    cases idx with
    | zero => simp [projFieldExpr, eval, hBase, buildRecordVal]
    | succ k =>
      have hSnd : eval ρ (.snd base) = .ok (buildRecordVal vs) := by
        simp [eval, hBase, buildRecordVal]
      exact ih hSnd k (by simp at hIdx; omega)

/-- **Operational Exactness of Immutable Struct Update (`eval_rebuildSub`):**
Updating field `idx < vs.length` replaces `vs[idx]` with `w` while preserving all other fields! -/
theorem eval_rebuildSub {ρ : ValEnv} {cur newVal : Expr} {vs : List Val} {w : Val}
    (hCur : eval ρ cur = .ok (buildRecordVal vs))
    (hNew : eval ρ newVal = .ok w) :
    ∀ (idx : Nat) (_hIdx : idx < vs.length),
      eval ρ (rebuildRecordAt.rebuildSub cur newVal vs.length idx) =
        .ok (buildRecordVal (vs.set idx w)) := by
  induction vs generalizing cur with
  | nil => intro _ h; simp at h
  | cons v vs ih =>
    intro idx hIdx
    cases idx with
    | zero =>
      cases vs with
      | nil =>
        simp [rebuildRecordAt.rebuildSub, rebuildRecordAt.rebuildTail, eval, hNew, buildRecordVal]
      | cons v₂ vs' =>
        simp [rebuildRecordAt.rebuildSub, rebuildRecordAt.rebuildTail, eval, hCur, hNew, buildRecordVal]
    | succ k =>
      have hSnd : eval ρ (.snd cur) = .ok (buildRecordVal vs) := by simp [eval, hCur, buildRecordVal]
      have hk : k < vs.length := by simp at hIdx; omega
      have hSub := ih hSnd k hk
      simp [rebuildRecordAt.rebuildSub, eval, hCur, hSub, buildRecordVal]

/-- **Static Type Preservation of Multi-Arm Variant Injection (`injectVariantExpr_hasType`):** -/
theorem injectVariantExpr_hasType {Γ : TyEnv} {e : Expr} {ts : List Ty}
    (idx : Nat) (hIdx : idx < ts.length)
    (he : HasType Γ e (ts[idx]'hIdx)) :
    HasType Γ (injectVariantExpr e idx) (buildVariantTy ts) := by
  induction ts generalizing idx with
  | nil => simp at hIdx
  | cons t ts ih =>
    cases idx with
    | zero => exact .inl he
    | succ k =>
      exact .inr (ih k (by simp at hIdx; omega) he)

/-- **Operational Exactness of Multi-Arm Variant Injection (`eval_injectVariantExpr`):** -/
theorem eval_injectVariantExpr {ρ : ValEnv} {e : Expr} {v : Val}
    (he : eval ρ e = .ok v) (idx : Nat) :
    eval ρ (injectVariantExpr e idx) = .ok (buildVariantVal v idx) := by
  induction idx with
  | zero => simp [injectVariantExpr, eval, he, buildVariantVal]
  | succ k ih => simp [injectVariantExpr, eval, ih, buildVariantVal]

/-- One body of result type `τ` per payload type, in the environments used
when peeling off successive injections. No typing premise for the sentinel. -/
inductive ArmsTyped (τ : Ty) : TyEnv → List (Var × Expr) → List Ty → Prop where
  | nil {Γ} : ArmsTyped τ Γ [] []
  | cons {Γ x body t arms ts} :
      HasType (Γ.extend x t) body τ →
      ArmsTyped τ (Γ.extend "__sum" (buildVariantTy ts)) arms ts →
      ArmsTyped τ Γ ((x, body) :: arms) (t :: ts)

theorem matchArmsExpr_hasType {Γ : TyEnv} {scrut : Expr} {arms : List (Var × Expr)}
    {ts : List Ty} {τ : Ty} (hScrut : HasType Γ scrut (buildVariantTy ts))
    (hArms : ArmsTyped τ Γ arms ts) : HasType Γ (matchArmsExpr scrut arms) τ := by
  induction hArms generalizing scrut with
  | nil => exact .head .seqEmpty
  | cons hBody _ ih =>
      exact .matchSum hScrut hBody (ih (.var (by simp [TyEnv.extend])))

/-- **Operational Exactness of Multi-Arm Variant `match` (`eval_matchArmsExpr`):**
Matching `buildVariantVal v idx` (`idx < arms.length`, where arms do not read internal
scrutinee `"__sum"`) dispatches to `arms[idx]` with its binder bound to `v`, without
evaluating any non-selected arm! -/
theorem eval_matchArmsExpr {ρ : ValEnv} {scrut : Expr} {v : Val}
    (arms : List (Var × Expr))
    (hFresh : ∀ arm ∈ arms, ∀ ρ₁ ρ₂ : ValEnv,
      (∀ z, z ≠ "__sum" → ρ₁ z = ρ₂ z) → eval ρ₁ arm.2 = eval ρ₂ arm.2) :
    ∀ (idx : Nat) (hIdx : idx < arms.length),
      arms.length ≥ 2 ∨ idx = 0 →
      eval ρ scrut = .ok (buildVariantVal v idx) →
      (arms[idx]'hIdx).1 ≠ "__sum" →
      eval ρ (matchArmsExpr scrut arms) =
        eval (ρ.extend (arms[idx]'hIdx).1 v) (arms[idx]'hIdx).2 := by
  induction arms generalizing ρ scrut with
  | nil => intro _ h; simp at h
  | cons a₁ rest ih =>
    rcases a₁ with ⟨x₁, body₁⟩
    cases rest with
    | nil =>
      intro idx hIdx _ hScrut _
      have : idx = 0 := by simp at hIdx; omega
      subst this
      simp [matchArmsExpr, eval, hScrut, buildVariantVal]
    | cons a₂ tail =>
      intro idx hIdx _ hScrut hNeSum
      cases idx with
      | zero =>
        simp [matchArmsExpr, eval, hScrut, buildVariantVal]
      | succ k =>
        simp only [matchArmsExpr, eval, hScrut, buildVariantVal]
        have hk : k < (a₂ :: tail).length := by simp at hIdx ⊢; omega
        have hScrutNext : eval (ρ.extend "__sum" (buildVariantVal v k)) (.var "__sum") =
            .ok (buildVariantVal v k) := by
          simp [eval, ValEnv.extend]
        have hRec := ih (fun arm hm => hFresh arm (List.mem_cons_of_mem _ hm))
          k hk
          (by cases tail with | nil => exact Or.inr (by simp at hk; omega) | cons _ _ => simp)
          hScrutNext hNeSum
        refine hRec.trans ?_
        -- Since `(a₂ :: tail)[k].1 ≠ "__sum"`, extending `"__sum"` is invisible to the arm body!
        let chosen := (a₂ :: tail)[k]'hk
        apply hFresh chosen (List.mem_cons_of_mem _ (List.getElem_mem hk))
        intro z hz
        simp only [ValEnv.extend]
        by_cases hzc : z = (a₂ :: tail)[k].1
        · simp [hzc]
        · simp [hzc, hz]

end TypedTLA
