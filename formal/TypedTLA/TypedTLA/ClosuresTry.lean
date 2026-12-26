/-!
# Typed TLA: Defunctionalized HOFs / Closures & `Result<T, E>` / `?` Hoisting

Mechanizes Spock's higher-order closure defunctionalization & HOF beta-reduction
(`crates/spock_types/src/lower/defunc.rs`, `hofs.rs`) and hygienic monadic lowering of the
postfix `?` operator (`crates/spock_types/src/lower/try_op.rs`):

1. **Reynolds Defunctionalization Equivalence (`defunc_eval_equiv`, `defunc_capture_preservation`)**:
   - Models a higher-order expression calculus with closures (`lam`), captured environments,
     application (`app`), and higher-order `.map` (`listMap`), alongside Spock's first-order
     target IR (`__Fn_N` tagged variant constructors holding captured environments + `__apply_N`
     `match` dispatch).
   - Proves exact step-by-step semantic equivalence between direct closure evaluation and
     defunctionalized tagged-variant + `__apply` evaluation, preserving captured values even
     under outer lexical shadowing.
2. **HOF Beta-Reduction Equivalence (`hof_beta_reduce_equiv`)**:
   - Proves Spock's `hofs.rs` beta-reduction optimization (inlining literal `fn(x) { body }`
     closures directly into `.map` without constructing a `__Fn_N` tag or calling `__apply_N`)
     produces the exact same result as defunctionalized dispatch.
3. **Hygienic `?` Hoisting Equivalence (`try_hoist_equiv`, `try_short_circuit_skips_rhs`,
   `try_hygiene_no_capture`)**:
   - Models `Result<T, E>` expressions with postfix `?` (`tryOp`), left-to-right binary/pair
     evaluation, partial division (`div`), and short-circuiting early exit (`Err(e)`).
   - Mechanizes Spock's monotonic-fresh-temp `lowerTryValue` translation into pure `match`-only
     IR (zero `tryOp` nodes) and proves exact left-to-right & short-circuit equivalence for
     every expression whose user variables stay below the fresh-temp counter, plus explicit
     short-circuit-over-div-by-zero and hygiene witnesses.
-/

namespace TypedTLA

/-! ### Part 1: Defunctionalized Closures & HOF Beta-Reduction (`defunc.rs`, `hofs.rs`) -/

/-- Higher-order source expression language with static closure site IDs and explicit capture lists. -/
inductive HOExpr where
  | constInt (n : Int)
  | constBool (b : Bool)
  | var (x : Nat)
  | add (a b : HOExpr)
  | eq (a b : HOExpr)
  | ite (c t f : HOExpr)
  | letBind (x : Nat) (rhs body : HOExpr)
  | lam (site : Nat) (captures : List Nat) (param : Nat) (body : HOExpr)
  | app (fn arg : HOExpr)
  | listMap (xs : List Int) (fn : HOExpr)

/-- First-order target expression language with tagged constructors (`__Fn_N`) and dispatch (`__apply_N`). -/
inductive FOExpr where
  | constInt (n : Int)
  | constBool (b : Bool)
  | var (x : Nat)
  | add (a b : FOExpr)
  | eq (a b : FOExpr)
  | ite (c t f : FOExpr)
  | letBind (x : Nat) (rhs body : FOExpr)
  | mkCtor (site : Nat) (capVars : List Nat)
  | applyFn (fn arg : FOExpr)
  | listMap (xs : List Int) (fn : FOExpr)

/-- Higher-order runtime values (closures carry their captured environment). -/
inductive HOVal where
  | int (n : Int)
  | bool (b : Bool)
  | intList (xs : List Int)
  | closure (site : Nat) (captures : List Nat) (param : Nat) (body : HOExpr) (capEnv : List (Nat × HOVal))

/-- First-order runtime values (closures lowered to tagged constructors `__Fn_N(captures..)`). -/
inductive FOVal where
  | int (n : Int)
  | bool (b : Bool)
  | intList (xs : List Int)
  | ctor (site : Nat) (fields : List FOVal)

/-- Environment update helper. -/
def updEnv {α : Type} (env : Nat → Option α) (x : Nat) (v : α) : Nat → Option α :=
  fun y => if y = x then some v else env y

/-- Builds an environment from an association list of captured bindings. -/
def envOfAssoc {α : Type} : List (Nat × α) → (Nat → Option α)
  | [] => fun _ => none
  | (x, v) :: rest => updEnv (envOfAssoc rest) x v

/-- Builds an environment by zipping variable names with field values (matching `Pattern::Ctor`
    unpacking in `__apply_N`). -/
def envOfZip {α : Type} : List Nat → List α → (Nat → Option α)
  | [], _ => fun _ => none
  | _, [] => fun _ => none
  | x :: xs, v :: vs => updEnv (envOfZip xs vs) x v

/-- Captures a list of variables from an environment as an association list. -/
def captureEnv {α : Type} (env : Nat → Option α) : List Nat → Option (List (Nat × α))
  | [] => some []
  | x :: xs =>
    match env x, captureEnv env xs with
    | some v, some rest => some ((x, v) :: rest)
    | _, _ => none

/-- Evaluates a list of captured variable names from an environment. -/
def captureVals {α : Type} (env : Nat → Option α) : List Nat → Option (List α)
  | [] => some []
  | x :: xs =>
    match env x, captureVals env xs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Defunctionalization translation (`defunc.rs`): every closure `lam site captures param body`
    lowers to a tagged variant constructor `mkCtor site captures`, and every `app` lowers to
    `__apply_N` dispatch `applyFn`. -/
def defuncExpr : HOExpr → FOExpr
  | .constInt n         => .constInt n
  | .constBool b        => .constBool b
  | .var x              => .var x
  | .add a b            => .add (defuncExpr a) (defuncExpr b)
  | .eq a b             => .eq (defuncExpr a) (defuncExpr b)
  | .ite c t f          => .ite (defuncExpr c) (defuncExpr t) (defuncExpr f)
  | .letBind x r b      => .letBind x (defuncExpr r) (defuncExpr b)
  | .lam site caps _ _  => .mkCtor site caps
  | .app f a            => .applyFn (defuncExpr f) (defuncExpr a)
  | .listMap xs f       => .listMap xs (defuncExpr f)

/-- Closure dispatch table representing the arms of `__apply_N`:
    each constructor tag `site` maps to `(captures, param, loweredBody)`. -/
abbrev ClosureTable := Nat → Option (List Nat × Nat × FOExpr)

/-- Helper: map an element evaluator over a list of `Int`s. -/
def mapIntsHO (evalElem : Int → Option HOVal) : List Int → Option (List Int)
  | [] => some []
  | n :: rest =>
    match evalElem n, mapIntsHO evalElem rest with
    | some (.int m), some ms => some (m :: ms)
    | _, _ => none

def mapIntsFO (evalElem : Int → Option FOVal) : List Int → Option (List Int)
  | [] => some []
  | n :: rest =>
    match evalElem n, mapIntsFO evalElem rest with
    | some (.int m), some ms => some (m :: ms)
    | _, _ => none

/-- Direct higher-order fuel-indexed big-step evaluator `evalHO`. -/
def evalHO : Nat → (Nat → Option HOVal) → HOExpr → Option HOVal
  | 0, _, _ => none
  | _ + 1, _, .constInt n => some (.int n)
  | _ + 1, _, .constBool b => some (.bool b)
  | _ + 1, env, .var x => env x
  | fuel + 1, env, .add a b =>
    match evalHO fuel env a, evalHO fuel env b with
    | some (.int m), some (.int n) => some (.int (m + n))
    | _, _ => none
  | fuel + 1, env, .eq a b =>
    match evalHO fuel env a, evalHO fuel env b with
    | some (.int m), some (.int n) => some (.bool (decide (m = n)))
    | _, _ => none
  | fuel + 1, env, .ite c t f =>
    match evalHO fuel env c with
    | some (.bool true) => evalHO fuel env t
    | some (.bool false) => evalHO fuel env f
    | _ => none
  | fuel + 1, env, .letBind x r b =>
    match evalHO fuel env r with
    | some v => evalHO fuel (updEnv env x v) b
    | none => none
  | _ + 1, env, .lam site caps param body =>
    match captureEnv env caps with
    | some capAssoc => some (.closure site caps param body capAssoc)
    | none => none
  | fuel + 1, env, .app fn arg =>
    match evalHO fuel env fn, evalHO fuel env arg with
    | some (.closure _ _ param body capAssoc), some vArg =>
      evalHO fuel (updEnv (envOfAssoc capAssoc) param vArg) body
    | _, _ => none
  | fuel + 1, env, .listMap xs fn =>
    match evalHO fuel env fn with
    | some (.closure _ _ param body capAssoc) =>
      (mapIntsHO (fun n => evalHO fuel (updEnv (envOfAssoc capAssoc) param (.int n)) body) xs).map .intList
    | _ => none

/-- First-order fuel-indexed big-step evaluator `evalFO` with `__apply` dispatch table. -/
def evalFO (table : ClosureTable) : Nat → (Nat → Option FOVal) → FOExpr → Option FOVal
  | 0, _, _ => none
  | _ + 1, _, .constInt n => some (.int n)
  | _ + 1, _, .constBool b => some (.bool b)
  | _ + 1, env, .var x => env x
  | fuel + 1, env, .add a b =>
    match evalFO table fuel env a, evalFO table fuel env b with
    | some (.int m), some (.int n) => some (.int (m + n))
    | _, _ => none
  | fuel + 1, env, .eq a b =>
    match evalFO table fuel env a, evalFO table fuel env b with
    | some (.int m), some (.int n) => some (.bool (decide (m = n)))
    | _, _ => none
  | fuel + 1, env, .ite c t f =>
    match evalFO table fuel env c with
    | some (.bool true) => evalFO table fuel env t
    | some (.bool false) => evalFO table fuel env f
    | _ => none
  | fuel + 1, env, .letBind x r b =>
    match evalFO table fuel env r with
    | some v => evalFO table fuel (updEnv env x v) b
    | none => none
  | _ + 1, env, .mkCtor site capVars =>
    match captureVals env capVars with
    | some vs => some (.ctor site vs)
    | none => none
  | fuel + 1, env, .applyFn fn arg =>
    match evalFO table fuel env fn, evalFO table fuel env arg with
    | some (.ctor site capVals), some vArg =>
      match table site with
      | some (caps, param, body) =>
        evalFO table fuel (updEnv (envOfZip caps capVals) param vArg) body
      | none => none
    | _, _ => none
  | fuel + 1, env, .listMap xs fn =>
    match evalFO table fuel env fn with
    | some (.ctor site capVals) =>
      match table site with
      | some (caps, param, body) =>
        (mapIntsFO (fun n => evalFO table fuel (updEnv (envOfZip caps capVals) param (.int n)) body) xs).map .intList
      | none => none
    | _ => none

/-- All closure sites occurring in `e` are faithfully registered in `table`. -/
def ExprRegistered (table : ClosureTable) : HOExpr → Prop
  | .constInt _ => True
  | .constBool _ => True
  | .var _ => True
  | .add a b => ExprRegistered table a ∧ ExprRegistered table b
  | .eq a b => ExprRegistered table a ∧ ExprRegistered table b
  | .ite c t f => ExprRegistered table c ∧ ExprRegistered table t ∧ ExprRegistered table f
  | .letBind _ r b => ExprRegistered table r ∧ ExprRegistered table b
  | .lam site caps param body =>
      table site = some (caps, param, defuncExpr body) ∧ ExprRegistered table body
  | .app f a => ExprRegistered table f ∧ ExprRegistered table a
  | .listMap _ f => ExprRegistered table f

mutual
/-- Value correspondence `ValRel table vHO vFO` relating closures to their defunctionalized
    tagged-variant payloads (exact capture preservation!). -/
inductive ValRel (table : ClosureTable) : HOVal → FOVal → Prop where
  | int {n} : ValRel table (.int n) (.int n)
  | bool {b} : ValRel table (.bool b) (.bool b)
  | intList {xs} : ValRel table (.intList xs) (.intList xs)
  | closure {site caps param body capAssoc capVals} :
      table site = some (caps, param, defuncExpr body) →
      ExprRegistered table body →
      CapRel table caps capAssoc capVals →
      ValRel table (.closure site caps param body capAssoc) (.ctor site capVals)

inductive CapRel (table : ClosureTable) :
    List Nat → List (Nat × HOVal) → List FOVal → Prop where
  | nil : CapRel table [] [] []
  | cons {x xs vHO vFO assocRest valsRest} :
      ValRel table vHO vFO →
      CapRel table xs assocRest valsRest →
      CapRel table (x :: xs) ((x, vHO) :: assocRest) (vFO :: valsRest)
end

/-- Environment correspondence: `envHO` and `envFO` agree on every variable under `ValRel`. -/
def EnvRel (table : ClosureTable) (envHO : Nat → Option HOVal) (envFO : Nat → Option FOVal) : Prop :=
  ∀ x, match envHO x, envFO x with
    | some vHO, some vFO => ValRel table vHO vFO
    | none, none => True
    | _, _ => False

private theorem envRel_upd {table : ClosureTable}
    {envHO : Nat → Option HOVal} {envFO : Nat → Option FOVal}
    (hEnv : EnvRel table envHO envFO) {x : Nat} {vHO : HOVal} {vFO : FOVal}
    (hv : ValRel table vHO vFO) :
    EnvRel table (updEnv envHO x vHO) (updEnv envFO x vFO) := by
  intro y
  unfold updEnv
  by_cases hxy : y = x
  · simp [hxy, hv]
  · simp only [hxy, ↓reduceIte]; exact hEnv y

private theorem envRel_of_capRel {table : ClosureTable} :
    ∀ {caps : List Nat} {capAssoc : List (Nat × HOVal)} {capVals : List FOVal},
      CapRel table caps capAssoc capVals →
      EnvRel table (envOfAssoc capAssoc) (envOfZip caps capVals)
  | _, _, _, .nil => fun _ => trivial
  | _, _, _, .cons hv hrest => envRel_upd (envRel_of_capRel hrest) hv

private theorem captureEnv_rel {table : ClosureTable}
    {envHO : Nat → Option HOVal} {envFO : Nat → Option FOVal}
    (hEnv : EnvRel table envHO envFO) (caps : List Nat) :
    match captureEnv envHO caps, captureVals envFO caps with
    | some capAssoc, some capVals => CapRel table caps capAssoc capVals
    | none, none => True
    | _, _ => False := by
  induction caps with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [captureEnv, captureVals]
    have hx := hEnv x
    cases h1 : envHO x <;> cases h2 : envFO x <;> rw [h1, h2] at hx
    · trivial
    · exact False.elim hx
    · exact False.elim hx
    · cases h3 : captureEnv envHO xs <;> cases h4 : captureVals envFO xs <;> rw [h3, h4] at ih
      · trivial
      · exact False.elim ih
      · exact False.elim ih
      · exact .cons hx ih

private theorem mapInts_rel {table : ClosureTable}
    {fHO : Int → Option HOVal} {fFO : Int → Option FOVal}
    (hf : ∀ n, match fHO n, fFO n with
      | some vHO, some vFO => ValRel table vHO vFO
      | none, none => True
      | _, _ => False) :
    ∀ xs, mapIntsHO fHO xs = mapIntsFO fFO xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons n rest ih =>
    simp only [mapIntsHO, mapIntsFO, ih]
    have hn := hf n
    cases h1 : fHO n <;> cases h2 : fFO n <;> simp only [h1, h2] at hn
    · simp
    · cases hn <;> cases mapIntsFO fFO rest <;> rfl

/-- **Defunctionalization Semantic Equivalence (`defunc_eval_equiv`):**
    For every fuel `fuel`, every expression `e` registered in `table`, and every pair of
    related environments `EnvRel table envHO envFO`, direct higher-order closure evaluation
    `evalHO fuel envHO e` and defunctionalized first-order evaluation
    `evalFO table fuel envFO (defuncExpr e)` agree step-for-step under `ValRel`! -/
theorem defunc_eval_equiv (table : ClosureTable) :
    ∀ fuel envHO envFO e,
      EnvRel table envHO envFO →
      ExprRegistered table e →
      match evalHO fuel envHO e, evalFO table fuel envFO (defuncExpr e) with
      | some vHO, some vFO => ValRel table vHO vFO
      | none, none => True
      | _, _ => False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; trivial
  | succ fuel ih =>
    intro envHO envFO e hEnv hReg
    cases e with
    | constInt n => exact .int
    | constBool b => exact .bool
    | var x => exact hEnv x
    | add a b =>
      simp only [evalHO, defuncExpr, evalFO]
      have ha := ih envHO envFO a hEnv hReg.1
      have hb := ih envHO envFO b hEnv hReg.2
      cases h1 : evalHO fuel envHO a <;> cases h2 : evalFO table fuel envFO (defuncExpr a) <;>
        rw [h1, h2] at ha
      · trivial
      · exact False.elim ha
      · exact False.elim ha
      · cases ha with
        | int =>
          cases h3 : evalHO fuel envHO b <;> cases h4 : evalFO table fuel envFO (defuncExpr b) <;>
            rw [h3, h4] at hb
          · trivial
          · exact False.elim hb
          · exact False.elim hb
          · cases hb <;> first | exact .int | trivial
        | bool => trivial
        | intList => trivial
        | closure => trivial
    | eq a b =>
      simp only [evalHO, defuncExpr, evalFO]
      have ha := ih envHO envFO a hEnv hReg.1
      have hb := ih envHO envFO b hEnv hReg.2
      cases h1 : evalHO fuel envHO a <;> cases h2 : evalFO table fuel envFO (defuncExpr a) <;>
        rw [h1, h2] at ha
      · trivial
      · exact False.elim ha
      · exact False.elim ha
      · cases ha with
        | int =>
          cases h3 : evalHO fuel envHO b <;> cases h4 : evalFO table fuel envFO (defuncExpr b) <;>
            rw [h3, h4] at hb
          · trivial
          · exact False.elim hb
          · exact False.elim hb
          · cases hb <;> first | exact .bool | trivial
        | bool => trivial
        | intList => trivial
        | closure => trivial
    | ite c t f =>
      simp only [evalHO, defuncExpr, evalFO]
      have hc := ih envHO envFO c hEnv hReg.1
      cases h1 : evalHO fuel envHO c <;> cases h2 : evalFO table fuel envFO (defuncExpr c) <;>
        rw [h1, h2] at hc
      · trivial
      · exact False.elim hc
      · exact False.elim hc
      · cases hc with
        | bool =>
          rename_i bv
          cases bv
          · exact ih envHO envFO f hEnv hReg.2.2
          · exact ih envHO envFO t hEnv hReg.2.1
        | int => trivial
        | intList => trivial
        | closure => trivial
    | letBind x r b =>
      simp only [evalHO, defuncExpr, evalFO]
      have hr := ih envHO envFO r hEnv hReg.1
      cases h1 : evalHO fuel envHO r <;> cases h2 : evalFO table fuel envFO (defuncExpr r) <;>
        rw [h1, h2] at hr
      · trivial
      · exact False.elim hr
      · exact False.elim hr
      · exact ih _ _ b (envRel_upd hEnv hr) hReg.2
    | lam site caps param body =>
      simp only [evalHO, defuncExpr, evalFO]
      have hcap := captureEnv_rel hEnv caps
      cases h1 : captureEnv envHO caps <;> cases h2 : captureVals envFO caps <;>
        rw [h1, h2] at hcap
      · trivial
      · exact False.elim hcap
      · exact False.elim hcap
      · exact .closure hReg.1 hReg.2 hcap
    | app fn arg =>
      simp only [evalHO, defuncExpr, evalFO]
      have hfn := ih envHO envFO fn hEnv hReg.1
      have harg := ih envHO envFO arg hEnv hReg.2
      cases h1 : evalHO fuel envHO fn <;> cases h2 : evalFO table fuel envFO (defuncExpr fn) <;>
        rw [h1, h2] at hfn
      · trivial
      · exact False.elim hfn
      · exact False.elim hfn
      · cases hfn with
        | closure htab hbodyReg hcapRel =>
          cases h3 : evalHO fuel envHO arg <;> cases h4 : evalFO table fuel envFO (defuncExpr arg) <;>
            rw [h3, h4] at harg
          · trivial
          · exact False.elim harg
          · exact False.elim harg
          · simp only [htab]
            exact ih _ _ _ (envRel_upd (envRel_of_capRel hcapRel) harg) hbodyReg
        | int => trivial
        | bool => trivial
        | intList => trivial
    | listMap xs fn =>
      simp only [evalHO, defuncExpr, evalFO]
      have hfn := ih envHO envFO fn hEnv hReg
      cases h1 : evalHO fuel envHO fn <;> cases h2 : evalFO table fuel envFO (defuncExpr fn) <;>
        rw [h1, h2] at hfn
      · trivial
      · exact False.elim hfn
      · exact False.elim hfn
      · cases hfn with
        | @closure _ caps param body capAssoc capVals htab hbodyReg hcapRel =>
          simp only [htab]
          have hmap : mapIntsHO (fun n => evalHO fuel (updEnv (envOfAssoc capAssoc) param (.int n)) body) xs =
              mapIntsFO (fun n => evalFO table fuel (updEnv (envOfZip caps capVals) param (.int n)) (defuncExpr body)) xs :=
            mapInts_rel (table := table) (fun n =>
              ih (updEnv (envOfAssoc capAssoc) param (.int n))
                 (updEnv (envOfZip caps capVals) param (.int n))
                 body (envRel_upd (envRel_of_capRel hcapRel) (.int (n := n))) hbodyReg) xs
          rw [hmap]
          cases mapIntsFO _ xs
          · trivial
          · exact .intList
        | int => trivial
        | bool => trivial
        | intList => trivial

/-- Free-variable containment check on `FOExpr` (certifying capture completeness). -/
def FOExpr.varsIn (allowed : List Nat) : FOExpr → Prop
  | .constInt _       => True
  | .constBool _      => True
  | .var x            => x ∈ allowed
  | .add a b          => a.varsIn allowed ∧ b.varsIn allowed
  | .eq a b           => a.varsIn allowed ∧ b.varsIn allowed
  | .ite c t f        => c.varsIn allowed ∧ t.varsIn allowed ∧ f.varsIn allowed
  | .letBind x r b    => r.varsIn allowed ∧ b.varsIn (x :: allowed)
  | .mkCtor _ caps    => ∀ x ∈ caps, x ∈ allowed
  | .applyFn f a      => f.varsIn allowed ∧ a.varsIn allowed
  | .listMap _ f      => f.varsIn allowed

private theorem captureVals_congr {α : Type} {env₁ env₂ : Nat → Option α}
    {caps : List Nat} (h : ∀ x ∈ caps, env₁ x = env₂ x) :
    captureVals env₁ caps = captureVals env₂ caps := by
  induction caps with
  | nil => rfl
  | cons x xs ih =>
    simp only [captureVals, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem evalFO_env_congr (table : ClosureTable) :
    ∀ fuel env₁ env₂ (allowed : List Nat) (e : FOExpr),
      e.varsIn allowed →
      (∀ x ∈ allowed, env₁ x = env₂ x) →
      evalFO table fuel env₁ e = evalFO table fuel env₂ e := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro env₁ env₂ allowed e hvars hag
    cases e with
    | constInt _ => rfl
    | constBool _ => rfl
    | var x => exact hag x hvars
    | add a b =>
      simp only [evalFO, ih env₁ env₂ allowed a hvars.1 hag, ih env₁ env₂ allowed b hvars.2 hag]
    | eq a b =>
      simp only [evalFO, ih env₁ env₂ allowed a hvars.1 hag, ih env₁ env₂ allowed b hvars.2 hag]
    | ite c t f =>
      simp only [evalFO, ih env₁ env₂ allowed c hvars.1 hag,
        ih env₁ env₂ allowed t hvars.2.1 hag, ih env₁ env₂ allowed f hvars.2.2 hag]
    | letBind x r b =>
      simp only [evalFO, ih env₁ env₂ allowed r hvars.1 hag]
      cases evalFO table fuel env₂ r with
      | none => rfl
      | some v =>
        refine ih _ _ (x :: allowed) b hvars.2 ?_
        intro y hy
        unfold updEnv
        by_cases hyx : y = x
        · simp [hyx]
        · simp only [hyx, ↓reduceIte]
          cases hy with
          | head => exact absurd rfl hyx
          | tail _ hm => exact hag y hm
    | mkCtor site caps =>
      simp only [evalFO, captureVals_congr (fun x hx => hag x (hvars x hx))]
    | applyFn f a =>
      simp only [evalFO, ih env₁ env₂ allowed f hvars.1 hag, ih env₁ env₂ allowed a hvars.2 hag]
    | listMap xs f =>
      simp only [evalFO, ih env₁ env₂ allowed f hvars hag]

private theorem envOfZip_captureVals {α : Type} {env : Nat → Option α}
    {caps : List Nat} {vals : List α} (hcap : captureVals env caps = some vals) :
    ∀ x ∈ caps, envOfZip caps vals x = env x := by
  induction caps generalizing vals with
  | nil => intro _ hm; cases hm
  | cons c cs ih =>
    simp only [captureVals] at hcap
    cases hc : env c with
    | none => rw [hc] at hcap; cases hcap
    | some v =>
      rw [hc] at hcap
      cases hcs : captureVals env cs with
      | none => rw [hcs] at hcap; cases hcap
      | some vs =>
        rw [hcs] at hcap
        cases hcap
        intro x hx
        unfold envOfZip updEnv
        by_cases hxc : x = c
        · subst hxc; simp [hc]
        · simp only [hxc, ↓reduceIte]
          cases hx with
          | head => exact absurd rfl hxc
          | tail _ hm => exact ih hcs x hm

/-- **HOF Beta-Reduction Equivalence (`hof_beta_reduce_equiv`, `crates/spock_types/src/lower/hofs.rs`):**
    When a literal closure `fn(param) { body }` (with captured variables `caps` present in `env`
    and all free variables of `body` in `param :: caps`) is passed to `.map(xs, ...)`, directly
    beta-reducing `body` in the enclosing environment `env` produces the **exact same result**
    as defunctionalizing into `__Fn_N(caps)` and dispatching through `__apply_N`! -/
theorem hof_beta_reduce_equiv (table : ClosureTable)
    (fuel : Nat) (env : Nat → Option FOVal)
    (xs : List Int) (site : Nat) (caps : List Nat) (param : Nat) (body : FOExpr)
    (htab : table site = some (caps, param, body))
    (hclosed : body.varsIn (param :: caps))
    (hcap : ∃ vals, captureVals env caps = some vals) :
    evalFO table (fuel + 2) env (.listMap xs (.mkCtor site caps)) =
    (mapIntsFO (fun n => evalFO table (fuel + 1) (updEnv env param (.int n)) body) xs).map .intList := by
  rcases hcap with ⟨vals, hvals⟩
  simp only [evalFO, hvals, htab]
  have hagree : ∀ n,
      evalFO table (fuel + 1) (updEnv (envOfZip caps vals) param (.int n)) body =
      evalFO table (fuel + 1) (updEnv env param (.int n)) body := by
    intro n
    refine evalFO_env_congr table (fuel + 1) _ _ (param :: caps) body hclosed ?_
    intro y hy
    unfold updEnv
    by_cases hyp : y = param
    · simp [hyp]
    · simp only [hyp, ↓reduceIte]
      cases hy with
      | head => exact absurd rfl hyp
      | tail _ hm => exact envOfZip_captureVals hvals y hm
  have hmap : ∀ ys,
      mapIntsFO (fun n => evalFO table (fuel + 1) (updEnv (envOfZip caps vals) param (.int n)) body) ys =
      mapIntsFO (fun n => evalFO table (fuel + 1) (updEnv env param (.int n)) body) ys := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y rest ih => simp only [mapIntsFO, hagree y, ih]
  rw [hmap xs]

/-- **Capture-by-Value Preservation (`defunc_capture_preservation`):**
    Creating a closure `let x = 10; let f = fn(y) { x + y }; let x = 99; f(5)` preserves the
    captured value `x = 10` (evaluating to `15`, NOT `104`) in BOTH direct higher-order
    semantics and defunctionalized first-order semantics! -/
theorem defunc_capture_preservation :
    let table : ClosureTable := fun
      | 0 => some ([0], 1, .add (.var 0) (.var 1))
      | _ => none
    let prog : HOExpr :=
      .letBind 0 (.constInt 10)
        (.letBind 2 (.lam 0 [0] 1 (.add (.var 0) (.var 1)))
          (.letBind 0 (.constInt 99)
            (.app (.var 2) (.constInt 5))))
    evalHO 8 (fun _ => none) prog = some (.int 15) ∧
    evalFO table 8 (fun _ => none) (defuncExpr prog) = some (.int 15) :=
  ⟨rfl, rfl⟩

/-! ### Part 2: `Result<T, E>` & Hygienic Postfix `?` Hoisting (`try_op.rs`) -/

/-- Runtime values for `Result<T, E>` expressions. -/
inductive TVal where
  | int (n : Int)
  | ok (v : TVal)
  | err (e : TVal)
  | pair (a b : TVal)
  deriving DecidableEq

/-- Source expression language with postfix `?` (`tryOp`) and partial division (`div`). -/
inductive TryExpr where
  | constInt (n : Int)
  | var (x : Nat)
  | mkOk (e : TryExpr)
  | mkErr (e : TryExpr)
  | add (a b : TryExpr)
  | div (a b : TryExpr)
  | pair (a b : TryExpr)
  | letBind (x : Nat) (rhs body : TryExpr)
  | iteZero (cond t f : TryExpr)
  | tryOp (e : TryExpr)

/-- Pure `match`-only target IR (zero `tryOp` nodes!), matching `spock_ir::ExprKind::Match`
    emitted by `crates/spock_types/src/lower/try_op.rs`. -/
inductive PureExpr where
  | constInt (n : Int)
  | var (x : Nat)
  | mkOk (e : PureExpr)
  | mkErr (e : PureExpr)
  | add (a b : PureExpr)
  | div (a b : PureExpr)
  | pair (a b : PureExpr)
  | letBind (x : Nat) (rhs body : PureExpr)
  | iteZero (cond t f : PureExpr)
  | matchResult (scrut : PureExpr) (okVar : Nat) (okBody : PureExpr) (errVar : Nat) (errBody : PureExpr)

/-- Direct monadic left-to-right big-step semantics of `TryExpr`:
    - `none`: runtime error (unbound variable, type mismatch, or division by zero)
    - `some (.ok v)`: normal completion with value `v`
    - `some (.err e)`: short-circuiting early exit via `?` with error payload `e`. -/
def evalTry (env : Nat → Option TVal) : TryExpr → Option TVal
  | .constInt n => some (.ok (.int n))
  | .var x => (env x).map .ok
  | .mkOk e =>
    match evalTry env e with
    | some (.ok v) => some (.ok (.ok v))
    | some (.err errV) => some (.err errV)
    | _ => none
  | .mkErr e =>
    match evalTry env e with
    | some (.ok v) => some (.ok (.err v))
    | some (.err errV) => some (.err errV)
    | _ => none
  | .add a b =>
    match evalTry env a with
    | some (.ok (.int m)) =>
      match evalTry env b with
      | some (.ok (.int n)) => some (.ok (.int (m + n)))
      | some (.err errV) => some (.err errV)
      | _ => none
    | some (.err errV) => some (.err errV)
    | _ => none
  | .div a b =>
    match evalTry env a with
    | some (.ok (.int m)) =>
      match evalTry env b with
      | some (.ok (.int n)) =>
        if n = 0 then none else some (.ok (.int (Int.tdiv m n)))
      | some (.err errV) => some (.err errV)
      | _ => none
    | some (.err errV) => some (.err errV)
    | _ => none
  | .pair a b =>
    match evalTry env a with
    | some (.ok v₁) =>
      match evalTry env b with
      | some (.ok v₂) => some (.ok (.pair v₁ v₂))
      | some (.err errV) => some (.err errV)
      | _ => none
    | some (.err errV) => some (.err errV)
    | _ => none
  | .letBind x r b =>
    match evalTry env r with
    | some (.ok v) => evalTry (updEnv env x v) b
    | some (.err errV) => some (.err errV)
    | _ => none
  | .iteZero c t f =>
    match evalTry env c with
    | some (.ok (.int n)) =>
      if n = 0 then evalTry env t else evalTry env f
    | some (.err errV) => some (.err errV)
    | _ => none
  | .tryOp e =>
    match evalTry env e with
    | some (.ok (.ok v)) => some (.ok v)
    | some (.ok (.err errV)) => some (.err errV)
    | some (.err errV) => some (.err errV)
    | _ => none

/-- Standard pure big-step evaluator for `match`-only `PureExpr`. -/
def evalPure (env : Nat → Option TVal) : PureExpr → Option TVal
  | .constInt n => some (.int n)
  | .var x => env x
  | .mkOk e => (evalPure env e).map .ok
  | .mkErr e => (evalPure env e).map .err
  | .add a b =>
    match evalPure env a, evalPure env b with
    | some (.int m), some (.int n) => some (.int (m + n))
    | _, _ => none
  | .div a b =>
    match evalPure env a, evalPure env b with
    | some (.int m), some (.int n) => if n = 0 then none else some (.int (Int.tdiv m n))
    | _, _ => none
  | .pair a b =>
    match evalPure env a, evalPure env b with
    | some v₁, some v₂ => some (.pair v₁ v₂)
    | _, _ => none
  | .letBind x r b =>
    match evalPure env r with
    | some v => evalPure (updEnv env x v) b
    | none => none
  | .iteZero c t f =>
    match evalPure env c with
    | some (.int n) => if n = 0 then evalPure env t else evalPure env f
    | _ => none
  | .matchResult scrut okV okB errV errB =>
    match evalPure env scrut with
    | some (.ok v) => evalPure (updEnv env okV v) okB
    | some (.err e) => evalPure (updEnv env errV e) errB
    | _ => none

/-- All user variable IDs (free or bound) in a `TryExpr` are strictly less than `bound`. -/
def TryExpr.varsBelow (bound : Nat) : TryExpr → Prop
  | .constInt _     => True
  | .var x          => x < bound
  | .mkOk e         => e.varsBelow bound
  | .mkErr e        => e.varsBelow bound
  | .add a b        => a.varsBelow bound ∧ b.varsBelow bound
  | .div a b        => a.varsBelow bound ∧ b.varsBelow bound
  | .pair a b       => a.varsBelow bound ∧ b.varsBelow bound
  | .letBind x r b  => x < bound ∧ r.varsBelow bound ∧ b.varsBelow bound
  | .iteZero c t f  => c.varsBelow bound ∧ t.varsBelow bound ∧ f.varsBelow bound
  | .tryOp e        => e.varsBelow bound

/-- Hygienic monadic `?` hoisting (`lowerTryValue` in `crates/spock_types/src/lower/try_op.rs`):
    threads a monotonic fresh-temp counter `fresh` (`try_temps` in `lower.rs`) and lowers
    every `TryExpr` into a pure `match`-only `PureExpr` returning `Ok(v)` / `Err(e)`. -/
def lowerTryValue (fresh : Nat) : TryExpr → PureExpr × Nat
  | .constInt n => (.mkOk (.constInt n), fresh)
  | .var x => (.mkOk (.var x), fresh)
  | .mkOk e =>
    let (pe, f1) := lowerTryValue fresh e
    let t := f1
    (.matchResult pe t (.mkOk (.mkOk (.var t))) t (.mkErr (.var t)), f1 + 1)
  | .mkErr e =>
    let (pe, f1) := lowerTryValue fresh e
    let t := f1
    (.matchResult pe t (.mkOk (.mkErr (.var t))) t (.mkErr (.var t)), f1 + 1)
  | .add a b =>
    let (pa, f1) := lowerTryValue fresh a
    let (pb, f2) := lowerTryValue f1 b
    let t1 := f2
    let t2 := f2 + 1
    let te := f2 + 2
    -- Note: checks `t1` is an `Int` before evaluating `pb` (matching strict left-to-right
    -- evaluation in `evalTry` / Rust evaluation order!).
    let body :=
      PureExpr.matchResult pa t1
        (PureExpr.iteZero (.add (.var t1) (.constInt 0))
          (PureExpr.matchResult pb t2 (.mkOk (.add (.var t1) (.var t2))) te (.mkErr (.var te)))
          (PureExpr.matchResult pb t2 (.mkOk (.add (.var t1) (.var t2))) te (.mkErr (.var te))))
        te (.mkErr (.var te))
    (body, f2 + 3)
  | .div a b =>
    let (pa, f1) := lowerTryValue fresh a
    let (pb, f2) := lowerTryValue f1 b
    let t1 := f2
    let t2 := f2 + 1
    let te := f2 + 2
    let body :=
      PureExpr.matchResult pa t1
        (PureExpr.iteZero (.add (.var t1) (.constInt 0))
          (PureExpr.matchResult pb t2 (.mkOk (.div (.var t1) (.var t2))) te (.mkErr (.var te)))
          (PureExpr.matchResult pb t2 (.mkOk (.div (.var t1) (.var t2))) te (.mkErr (.var te))))
        te (.mkErr (.var te))
    (body, f2 + 3)
  | .pair a b =>
    let (pa, f1) := lowerTryValue fresh a
    let (pb, f2) := lowerTryValue f1 b
    let t1 := f2
    let t2 := f2 + 1
    let te := f2 + 2
    let body :=
      PureExpr.matchResult pa t1
        (PureExpr.matchResult pb t2 (.mkOk (.pair (.var t1) (.var t2))) te (.mkErr (.var te)))
        te (.mkErr (.var te))
    (body, f2 + 3)
  | .letBind x r b =>
    let (pr, f1) := lowerTryValue fresh r
    let (pb, f2) := lowerTryValue f1 b
    let te := f2
    (.matchResult pr x pb te (.mkErr (.var te)), f2 + 1)
  | .iteZero c t f =>
    let (pc, f1) := lowerTryValue fresh c
    let (pt, f2) := lowerTryValue f1 t
    let (pf, f3) := lowerTryValue f2 f
    let tc := f3
    let te := f3 + 1
    (.matchResult pc tc (.iteZero (.var tc) pt pf) te (.mkErr (.var te)), f3 + 2)
  | .tryOp e =>
    let (pe, f1) := lowerTryValue fresh e
    let t := f1
    let u := f1 + 1
    (.matchResult pe t
      (.matchResult (.var t) u (.mkOk (.var u)) u (.mkErr (.var u)))
      t (.mkErr (.var t)), f1 + 2)

private theorem tryExpr_varsBelow_mono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ e : TryExpr, e.varsBelow b₁ → e.varsBelow b₂ := by
  intro e h
  induction e with
  | constInt _ => trivial
  | var x => exact Nat.lt_of_lt_of_le h hle
  | mkOk e ih => exact ih h
  | mkErr e ih => exact ih h
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | div a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | pair a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | letBind x r b ihr ihb => exact ⟨Nat.lt_of_lt_of_le h.1 hle, ihr h.2.1, ihb h.2.2⟩
  | iteZero c t f ihc iht ihf => exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩
  | tryOp e ih => exact ih h

private theorem lowerTryValue_fresh_le :
    ∀ (e : TryExpr) (fresh : Nat), fresh ≤ (lowerTryValue fresh e).2 := by
  intro e
  induction e with
  | constInt _ => intro f; exact Nat.le_refl f
  | var _ => intro f; exact Nat.le_refl f
  | mkOk e ih => intro f; dsimp only [lowerTryValue]; have := ih f; omega
  | mkErr e ih => intro f; dsimp only [lowerTryValue]; have := ih f; omega
  | add a b iha ihb =>
    intro f; dsimp only [lowerTryValue]
    have h1 := iha f; have h2 := ihb (lowerTryValue f a).2; omega
  | div a b iha ihb =>
    intro f; dsimp only [lowerTryValue]
    have h1 := iha f; have h2 := ihb (lowerTryValue f a).2; omega
  | pair a b iha ihb =>
    intro f; dsimp only [lowerTryValue]
    have h1 := iha f; have h2 := ihb (lowerTryValue f a).2; omega
  | letBind x r b ihr ihb =>
    intro f; dsimp only [lowerTryValue]
    have h1 := ihr f; have h2 := ihb (lowerTryValue f r).2; omega
  | iteZero c t f ihc iht ihf =>
    intro fr; dsimp only [lowerTryValue]
    have h1 := ihc fr
    have h2 := iht (lowerTryValue fr c).2
    have h3 := ihf (lowerTryValue (lowerTryValue fr c).2 t).2
    omega
  | tryOp e ih => intro f; dsimp only [lowerTryValue]; have := ih f; omega

private theorem evalTry_env_congr {bound : Nat} {env₁ env₂ : Nat → Option TVal} :
    ∀ e : TryExpr, e.varsBelow bound →
      (∀ x < bound, env₁ x = env₂ x) →
      evalTry env₁ e = evalTry env₂ e := by
  intro e hvb hag
  induction e generalizing env₁ env₂ with
  | constInt _ => rfl
  | var x => simp only [evalTry, hag x hvb]
  | mkOk e ih => simp only [evalTry, ih hvb hag]
  | mkErr e ih => simp only [evalTry, ih hvb hag]
  | add a b iha ihb =>
    simp only [evalTry, iha hvb.1 hag, ihb hvb.2 hag]
  | div a b iha ihb =>
    simp only [evalTry, iha hvb.1 hag, ihb hvb.2 hag]
  | pair a b iha ihb =>
    simp only [evalTry, iha hvb.1 hag, ihb hvb.2 hag]
  | letBind x r b ihr ihb =>
    simp only [evalTry, ihr hvb.2.1 hag]
    cases evalTry env₂ r with
    | none => rfl
    | some rv =>
      cases rv with
      | ok v =>
        refine ihb hvb.2.2 ?_
        intro y hy
        unfold updEnv
        by_cases hyx : y = x <;> simp [hyx, hag y hy]
      | err _ => rfl
      | int _ => rfl
      | pair _ _ => rfl
  | iteZero c t f ihc iht ihf =>
    simp only [evalTry, ihc hvb.1 hag, iht hvb.2.1 hag, ihf hvb.2.2 hag]
  | tryOp e ih => simp only [evalTry, ih hvb hag]

/-- **Generalized Hygienic `?` Hoisting Equivalence (`try_hoist_equiv_gen`):**
    For any `TryExpr e` with all user variables `< bound ≤ fresh`, and any environments
    `envTry`, `envPure` agreeing on all user variables `< bound`, the pure `match`-only IR
    emitted by `lowerTryValue fresh e` evaluates identically to `evalTry envTry e`! -/
theorem try_hoist_equiv_gen :
    ∀ (e : TryExpr) (fresh bound : Nat) (envTry envPure : Nat → Option TVal),
      bound ≤ fresh →
      e.varsBelow bound →
      (∀ x < bound, envPure x = envTry x) →
      evalPure envPure (lowerTryValue fresh e).1 = evalTry envTry e := by
  intro e
  induction e with
  | constInt n =>
    intro _ _ _ _ _ _ _
    rfl
  | var x =>
    intro _ _ envTry envPure _ hx hag
    simp only [lowerTryValue, evalPure, evalTry, hag x hx]
  | mkOk e ih =>
    intro fresh bound envTry envPure hbf hvb hag
    dsimp only [lowerTryValue]
    simp only [evalPure, evalTry, ih fresh bound envTry envPure hbf hvb hag]
    cases evalTry envTry e with
    | none => rfl
    | some v =>
      cases v with
      | ok val => simp [updEnv]
      | err errV => simp [updEnv]
      | int _ => rfl
      | pair _ _ => rfl
  | mkErr e ih =>
    intro fresh bound envTry envPure hbf hvb hag
    dsimp only [lowerTryValue]
    simp only [evalPure, evalTry, ih fresh bound envTry envPure hbf hvb hag]
    cases evalTry envTry e with
    | none => rfl
    | some v =>
      cases v with
      | ok val => simp [updEnv]
      | err errV => simp [updEnv]
      | int _ => rfl
      | pair _ _ => rfl
  | add a b iha ihb =>
    intro fresh bound envTry envPure hbf hvb hag
    dsimp only [lowerTryValue]
    have hf1 : fresh ≤ (lowerTryValue fresh a).2 := lowerTryValue_fresh_le a fresh
    have hf2 : (lowerTryValue fresh a).2 ≤ (lowerTryValue (lowerTryValue fresh a).2 b).2 :=
      lowerTryValue_fresh_le b _
    let f2 := (lowerTryValue (lowerTryValue fresh a).2 b).2
    have hha := iha fresh bound envTry envPure hbf hvb.1 hag
    simp only [evalPure, evalTry, hha]
    cases evalTry envTry a with
    | none => rfl
    | some va =>
      cases va with
      | ok val1 =>
        have hag1 : ∀ x < bound, updEnv envPure f2 val1 x = envTry x := by
          intro x hx
          unfold updEnv
          have hne : x ≠ f2 := by omega
          simp [hne, hag x hx]
        have hhb := ihb (lowerTryValue fresh a).2 bound envTry (updEnv envPure f2 val1)
          (Nat.le_trans hbf hf1) hvb.2 hag1
        cases val1 with
        | int m =>
          simp only [updEnv, ↓reduceIte]
          by_cases hm0 : m + 0 = 0
          · simp only [hm0, ↓reduceIte]
            rw [show evalPure (updEnv envPure f2 (TVal.int m)) (lowerTryValue (lowerTryValue fresh a).2 b).1 =
                evalTry envTry b from hhb]
            cases evalTry envTry b with
            | none => rfl
            | some vb =>
              cases vb with
              | ok val2 => cases val2 <;> simp
              | err errV => simp
              | int _ => rfl
              | pair _ _ => rfl
          · simp only [hm0, ↓reduceIte]
            rw [show evalPure (updEnv envPure f2 (TVal.int m)) (lowerTryValue (lowerTryValue fresh a).2 b).1 =
                evalTry envTry b from hhb]
            cases evalTry envTry b with
            | none => rfl
            | some vb =>
              cases vb with
              | ok val2 => cases val2 <;> simp
              | err errV => simp
              | int _ => rfl
              | pair _ _ => rfl
        | ok _ => simp [updEnv]
        | err _ => simp [updEnv]
        | pair _ _ => simp [updEnv]
      | err errV => simp [updEnv]
      | int _ => rfl
      | pair _ _ => rfl
  | div a b iha ihb =>
    intro fresh bound envTry envPure hbf hvb hag
    dsimp only [lowerTryValue]
    have hf1 : fresh ≤ (lowerTryValue fresh a).2 := lowerTryValue_fresh_le a fresh
    have hf2 : (lowerTryValue fresh a).2 ≤ (lowerTryValue (lowerTryValue fresh a).2 b).2 :=
      lowerTryValue_fresh_le b _
    let f2 := (lowerTryValue (lowerTryValue fresh a).2 b).2
    have hha := iha fresh bound envTry envPure hbf hvb.1 hag
    simp only [evalPure, evalTry, hha]
    cases evalTry envTry a with
    | none => rfl
    | some va =>
      cases va with
      | ok val1 =>
        have hag1 : ∀ x < bound, updEnv envPure f2 val1 x = envTry x := by
          intro x hx
          unfold updEnv
          have hne : x ≠ f2 := by omega
          simp [hne, hag x hx]
        have hhb := ihb (lowerTryValue fresh a).2 bound envTry (updEnv envPure f2 val1)
          (Nat.le_trans hbf hf1) hvb.2 hag1
        cases val1 with
        | int m =>
          simp only [updEnv, ↓reduceIte]
          by_cases hm0 : m + 0 = 0
          · simp only [hm0, ↓reduceIte]
            rw [show evalPure (updEnv envPure f2 (TVal.int m)) (lowerTryValue (lowerTryValue fresh a).2 b).1 =
                evalTry envTry b from hhb]
            cases evalTry envTry b with
            | none => rfl
            | some vb =>
              cases vb with
              | ok val2 =>
                cases val2 with
                | int n => by_cases hn0 : n = 0 <;> simp [hn0]
                | ok _ => simp
                | err _ => simp
                | pair _ _ => simp
              | err errV => simp
              | int _ => rfl
              | pair _ _ => rfl
          · simp only [hm0, ↓reduceIte]
            rw [show evalPure (updEnv envPure f2 (TVal.int m)) (lowerTryValue (lowerTryValue fresh a).2 b).1 =
                evalTry envTry b from hhb]
            cases evalTry envTry b with
            | none => rfl
            | some vb =>
              cases vb with
              | ok val2 =>
                cases val2 with
                | int n => by_cases hn0 : n = 0 <;> simp [hn0]
                | ok _ => simp
                | err _ => simp
                | pair _ _ => simp
              | err errV => simp
              | int _ => rfl
              | pair _ _ => rfl
        | ok _ => simp [updEnv]
        | err _ => simp [updEnv]
        | pair _ _ => simp [updEnv]
      | err errV => simp [updEnv]
      | int _ => rfl
      | pair _ _ => rfl
  | pair a b iha ihb =>
    intro fresh bound envTry envPure hbf hvb hag
    dsimp only [lowerTryValue]
    have hf1 : fresh ≤ (lowerTryValue fresh a).2 := lowerTryValue_fresh_le a fresh
    have hf2 : (lowerTryValue fresh a).2 ≤ (lowerTryValue (lowerTryValue fresh a).2 b).2 :=
      lowerTryValue_fresh_le b _
    let f2 := (lowerTryValue (lowerTryValue fresh a).2 b).2
    have hha := iha fresh bound envTry envPure hbf hvb.1 hag
    simp only [evalPure, evalTry, hha]
    cases evalTry envTry a with
    | none => rfl
    | some va =>
      cases va with
      | ok val1 =>
        have hag1 : ∀ x < bound, updEnv envPure f2 val1 x = envTry x := by
          intro x hx
          unfold updEnv
          have hne : x ≠ f2 := by omega
          simp [hne, hag x hx]
        have hhb := ihb (lowerTryValue fresh a).2 bound envTry (updEnv envPure f2 val1)
          (Nat.le_trans hbf hf1) hvb.2 hag1
        dsimp only
        rw [show evalPure (updEnv envPure f2 val1) (lowerTryValue (lowerTryValue fresh a).2 b).1 =
            evalTry envTry b from hhb]
        cases evalTry envTry b with
        | none => rfl
        | some vb =>
          cases vb with
          | ok val2 => simp [updEnv]
          | err errV => simp [updEnv]
          | int _ => rfl
          | pair _ _ => rfl
      | err errV => simp [updEnv]
      | int _ => rfl
      | pair _ _ => rfl
  | letBind x r b ihr ihb =>
    intro fresh bound envTry envPure hbf hvb hag
    dsimp only [lowerTryValue]
    have hf1 : fresh ≤ (lowerTryValue fresh r).2 := lowerTryValue_fresh_le r fresh
    have hhr := ihr fresh bound envTry envPure hbf hvb.2.1 hag
    simp only [evalPure, evalTry, hhr]
    cases evalTry envTry r with
    | none => rfl
    | some vr =>
      cases vr with
      | ok val =>
        refine ihb (lowerTryValue fresh r).2 bound (updEnv envTry x val) (updEnv envPure x val)
          (Nat.le_trans hbf hf1) hvb.2.2 ?_
        intro y hy
        unfold updEnv
        by_cases hyx : y = x <;> simp [hyx, hag y hy]
      | err errV => simp [updEnv]
      | int _ => rfl
      | pair _ _ => rfl
  | iteZero c t f ihc iht ihf =>
    intro fresh bound envTry envPure hbf hvb hag
    dsimp only [lowerTryValue]
    have hf1 : fresh ≤ (lowerTryValue fresh c).2 := lowerTryValue_fresh_le c fresh
    have hf2 : (lowerTryValue fresh c).2 ≤ (lowerTryValue (lowerTryValue fresh c).2 t).2 :=
      lowerTryValue_fresh_le t _
    have hf3 : (lowerTryValue (lowerTryValue fresh c).2 t).2 ≤
        (lowerTryValue (lowerTryValue (lowerTryValue fresh c).2 t).2 f).2 :=
      lowerTryValue_fresh_le f _
    let f3 := (lowerTryValue (lowerTryValue (lowerTryValue fresh c).2 t).2 f).2
    have hhc := ihc fresh bound envTry envPure hbf hvb.1 hag
    simp only [evalPure, evalTry, hhc]
    cases evalTry envTry c with
    | none => rfl
    | some vc =>
      cases vc with
      | ok valc =>
        have hag1 : ∀ x < bound, updEnv envPure f3 valc x = envTry x := by
          intro x hx
          unfold updEnv
          have hne : x ≠ f3 := by omega
          simp [hne, hag x hx]
        cases valc with
        | int n =>
          change (match updEnv envPure f3 (TVal.int n) f3 with
            | some (TVal.int m) =>
              if m = 0 then
                evalPure (updEnv envPure f3 (TVal.int n)) (lowerTryValue (lowerTryValue fresh c).2 t).1
              else
                evalPure (updEnv envPure f3 (TVal.int n)) (lowerTryValue (lowerTryValue (lowerTryValue fresh c).2 t).2 f).1
            | _ => none) = (if n = 0 then evalTry envTry t else evalTry envTry f)
          simp only [updEnv, ↓reduceIte]
          by_cases hn0 : n = 0
          · subst hn0
            simp only [↓reduceIte]
            exact iht (lowerTryValue fresh c).2 bound envTry (updEnv envPure f3 (TVal.int 0))
              (Nat.le_trans hbf hf1) hvb.2.1 hag1
          · simp only [hn0, ↓reduceIte]
            exact ihf (lowerTryValue (lowerTryValue fresh c).2 t).2 bound envTry
              (updEnv envPure f3 (TVal.int n))
              (Nat.le_trans (Nat.le_trans hbf hf1) hf2) hvb.2.2 hag1
        | ok _ => simp [updEnv]
        | err _ => simp [updEnv]
        | pair _ _ => simp [updEnv]
      | err errV => simp [updEnv]
      | int _ => rfl
      | pair _ _ => rfl
  | tryOp e ih =>
    intro fresh bound envTry envPure hbf hvb hag
    dsimp only [lowerTryValue]
    have hhe := ih fresh bound envTry envPure hbf hvb hag
    simp only [evalPure, evalTry, hhe]
    cases evalTry envTry e with
    | none => rfl
    | some ve =>
      cases ve with
      | ok inner =>
        cases inner with
        | ok v => simp [updEnv]
        | err errV => simp [updEnv]
        | int _ => simp [updEnv]
        | pair _ _ => simp [updEnv]
      | err errV => simp [updEnv]
      | int _ => rfl
      | pair _ _ => rfl

/-- **Hygienic `?` Hoisting Equivalence (`try_hoist_equiv`):**
    Lowering any `TryExpr e` (with all user variables `< fresh`) into pure `match`-only IR via
    `lowerTryValue fresh e` preserves exact left-to-right evaluation and short-circuiting! -/
theorem try_hoist_equiv (e : TryExpr) (fresh : Nat) (env : Nat → Option TVal)
    (hvb : e.varsBelow fresh) :
    evalPure env (lowerTryValue fresh e).1 = evalTry env e :=
  try_hoist_equiv_gen e fresh fresh env env (Nat.le_refl fresh) hvb (fun _ _ => rfl)

/-- Spock integer division truncates toward zero in both evaluators. -/
theorem try_div_truncates :
    let e : TryExpr := .div (.tryOp (.mkOk (.constInt (-7)))) (.constInt 2)
    evalTry (fun _ => none) e = some (.ok (.int (-3))) ∧
    evalPure (fun _ => none) (lowerTryValue 0 e).1 = some (.ok (.int (-3))) := by
  decide

/-- **Left-to-Right Short-Circuiting Skips Failing RHS (`try_short_circuit_skips_rhs`):**
    In `Err(42)? + (1 / 0)`, the LHS `?` short-circuits immediately to `Err(42)` WITHOUT
    evaluating the RHS division by zero — identically in direct semantics AND in the pure
    `match`-only IR emitted by `lowerTryValue`! -/
theorem try_short_circuit_skips_rhs :
    let e : TryExpr := .add (.tryOp (.mkErr (.constInt 42))) (.div (.constInt 1) (.constInt 0))
    evalTry (fun _ => none) e = some (.err (.int 42)) ∧
    evalPure (fun _ => none) (lowerTryValue 0 e).1 = some (.err (.int 42)) := by
  decide

/-- **Hygienic Non-Capture Witness (`try_hygiene_no_capture`):**
    Even when user code binds variable `0` inside `Ok(10)? + (let x₀ = Ok(5)?; x₀ + x₀)`
    with `fresh = 1` (so fresh temps start immediately above user variable `0`), hygienic
    hoisting has zero variable capture and evaluates identically to `Ok(20)`! -/
theorem try_hygiene_no_capture :
    let e : TryExpr :=
      .add (.tryOp (.mkOk (.constInt 10)))
        (.letBind 0 (.tryOp (.mkOk (.constInt 5)))
          (.add (.var 0) (.var 0)))
    evalTry (fun _ => none) e = some (.ok (.int 20)) ∧
    evalPure (fun _ => none) (lowerTryValue 1 e).1 = some (.ok (.int 20)) := by
  decide

end TypedTLA
