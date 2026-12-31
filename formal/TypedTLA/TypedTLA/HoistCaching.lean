import TypedTLA.Actions

/-!
# Typed TLA: Soundness of Hoisting, Lazy Caching, Conjunction Splitting, and Invariant-Guard Loop Break

Mechanizes the operational equivalence of the engine optimizations in
`crates/spock_engine/src/hoist.rs` and `crates/spock_engine/src/compile.rs` as modeled by
`evalAction` / `eval`, together with sharp counterexamples proving every precondition is
strictly necessary.

Scope of the error model: `evalAction` returns `List Val × Bool` (`Actions.lean`), so these
theorems preserve the ordered successor list and **whether** an error occurs, not which error
is reported or its precedence. Exact error-order claims for the compiler rest on Rust tests
(and the separate `Except ε` model in `LazyDomains.lean` for subset guards), not on these
proofs.

1. **Conjunction Splitting (`req_and_split_equiv`, `req_and_short_circuit_witness`)**:
   - `require (a && b); rest` ≡ `require a; require b; rest`, preserving short-circuiting and
     whether an error occurs unconditionally.
2. **In-Place Lazy `Cached` vs Eager Loop-Hoisting (`lazy_cached_equiv_exact`,
   `eager_hoist_unsound_on_fallible_empty_counterexample`)**:
   - Models `Inst::Cached` inside a guarded loop `any x in dom { require g; let y = e; body }`
     where `e` is loop-invariant (even when `e` may fail!), proving exact equality of the
     modeled `(List Val × Bool)` result with uncached evaluation on empty, guard-filtered,
     succeeding, and failing loops.
   - Exhibits the concrete empty-loop counterexample where eager hoisting turns `([], false)`
     into `([], true)`.
3. **Pure `let` Sinking Past Guards (`pure_step_let_sink_equiv`,
   `pure_expr_let_sink_ite_then_equiv`, `pure_expr_let_sink_ite_else_equiv`,
   `pure_expr_let_sink_and_equiv`, `pure_expr_let_sink_or_equiv`,
   `pure_expr_let_sink_imp_equiv`, `fallible_let_sink_counterexample`)**:
   - Proves sinking an infallible `Step::Let` past an independent `require` and sinking an
     infallible `ExprKind::Let` past `if`/`&&`/`||`/`==>` preserves the modeled results and
     error bits.
   - Exhibits the concrete counterexample showing why `!can_fail` is strictly required.
4. **Invariant-Guard Loop Break (`invariant_guard_break_equiv`,
   `nested_invariant_guard_break_equiv`, `fallible_prefix_break_counterexample`,
   `any_branch_break_counterexample`)**:
   - Models an arbitrary straight-line `let`/`require` prefix before a loop-invariant `require`
     and proves that jumping directly to the loop's `done` label on `false` produces the exact
     same modeled `(List Val × Bool)` whenever every prefix step is infallible on the loop
     domain, including across nested loops / inlined action calls and even when the invariant
     guard itself can fail.
   - The theorem's `hnoErr` hypothesis requires an infallible prefix. The Rust compiler also
     breaks with fallible prefixes by raising the break floor (`compile.rs` `break_floor`),
     which is sound but not modeled or proved here.
   - Exhibits concrete counterexamples proving both the infallible-prefix (`break_floor`) and
     straight-line (non-`any`) preconditions are strictly necessary.
5. **Infallibility (`can_fail`) Soundness (`mapUpdate_infallible`, `matchSum_infallible`,
   `vm_memo_sound`)**:
   - Proves well-typed `Map::update` (`mapUpdate`) and exhaustive `Match` (`matchSum`) introduce
     no runtime errors beyond their sub-expressions, and proves VM-lifetime flag-guarded
     memoization (`flag = true` written only after success) preserves the modeled value result
     and error bit.
   - `vm_memo_sound` takes the 0-arg function body as a fixed `EvalRes`, i.e. it assumes the
     memoized function is pure/deterministic. The Rust side additionally restricts memoization
     to closed 0-arg non-recursive functions; the translation to that Rust code is not proved.
-/

namespace TypedTLA

/-! ### Part 1: `require (a && b)` Conjunction Splitting (`hoist.rs`) -/

/-- Exact operational equivalence of splitting `require (a && b); rest` into
    `require a; require b; rest`: identical successor list and error bit for every
    valuation, including short-circuiting on `a = false` and error propagation. -/
theorem req_and_split_equiv (ρ : ValEnv) (a b : Expr) (rest : Action) :
    evalAction ρ (.req (.and a b) rest) = evalAction ρ (.req a (.req b rest)) := by
  simp only [evalAction, eval]
  cases ha : eval ρ a with
  | err => rfl
  | ok va =>
    cases va with
    | bool ba =>
      cases ba with
      | false => rfl
      | true =>
        cases hb : eval ρ b with
        | err => rfl
        | ok vb =>
          cases vb with
          | bool bb => cases bb <;> rfl
          | _ => rfl
    | _ => rfl

/-- Short-circuit witness: `require (false && 10 / 0); ret 1` and
    `require false; require 10 / 0; ret 1` both evaluate cleanly to `([], false)`. -/
theorem req_and_short_circuit_witness :
    let bad := Expr.div (.intLit 10) (.intLit 0)
    evalAction (fun _ => none) (.req (.and (.boolLit false) bad) (.ret (.intLit 1))) = ([], false) ∧
    evalAction (fun _ => none) (.req (.boolLit false) (.req bad (.ret (.intLit 1)))) = ([], false) := by
  refine ⟨by simp [evalAction, eval], by simp [evalAction, eval]⟩

/-! ### Part 2: In-Place Lazy `Inst::Cached` vs Eager Loop-Hoisting (`hoist.rs`, `compile.rs`) -/

/-- Operational model of in-place lazy `Inst::Cached` inside a guarded loop
    `any x in xs { require g; let y = e; body }`, threading an explicit epoch-scoped
    cache `cache : Option Val` that starts at `none` when the loop begins and populates
    only upon the first iteration where `g` holds and `e` succeeds. -/
def evalOneOfGuardedCached (ρ : ValEnv) (x y : Var) (g e : Expr) (body : Action) :
    Option Val → List Val → List Val × Bool
  | _, [] => ([], false)
  | cache, v :: vs =>
      let ρx := ρ.extend x v
      match eval ρx g with
      | .ok (.bool false) =>
          evalOneOfGuardedCached ρ x y g e body cache vs
      | .ok (.bool true) =>
          match cache with
          | some cv =>
              let r₁ := evalAction (ρx.extend y cv) body
              let r₂ := evalOneOfGuardedCached ρ x y g e body (some cv) vs
              (r₁.1 ++ r₂.1, r₁.2 || r₂.2)
          | none =>
              match eval ρx e with
              | .ok cv =>
                  let r₁ := evalAction (ρx.extend y cv) body
                  let r₂ := evalOneOfGuardedCached ρ x y g e body (some cv) vs
                  (r₁.1 ++ r₂.1, r₁.2 || r₂.2)
              | .err =>
                  let r₂ := evalOneOfGuardedCached ρ x y g e body none vs
                  (r₂.1, true || r₂.2)
      | _ =>
          let r₂ := evalOneOfGuardedCached ρ x y g e body cache vs
          (r₂.1, true || r₂.2)

private theorem evalOneOfGuardedCached_some_eq
    (ρ : ValEnv) (x y : Var) (g e : Expr) (body : Action) (cv : Val)
    (he : ∀ v, eval (ρ.extend x v) e = .ok cv) (xs : List Val) :
    evalOneOfGuardedCached ρ x y g e body (some cv) xs =
      evalAction.evalOneOfList
        (fun v => evalAction (ρ.extend x v) (.req g (.letAct y e body))) xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [evalOneOfGuardedCached, evalAction.evalOneOfList]
    rw [ih]
    have hstep : evalAction (ρ.extend x v) (.req g (.letAct y e body)) =
        match eval (ρ.extend x v) g with
        | .ok (.bool true) => evalAction ((ρ.extend x v).extend y cv) body
        | .ok (.bool false) => ([], false)
        | _ => ([], true) := by
      simp only [evalAction, he v]
      cases eval (ρ.extend x v) g <;> rfl
    rw [hstep]
    cases eval (ρ.extend x v) g with
    | err => simp
    | ok vg =>
      cases vg with
      | bool bg => cases bg <;> simp
      | _ => simp

private theorem evalOneOfGuardedCached_none_eq
    (ρ : ValEnv) (x y : Var) (g e : Expr) (body : Action)
    (hinv : ∀ v, eval (ρ.extend x v) e = eval ρ e) (xs : List Val) :
    evalOneOfGuardedCached ρ x y g e body none xs =
      evalAction.evalOneOfList
        (fun v => evalAction (ρ.extend x v) (.req g (.letAct y e body))) xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [evalOneOfGuardedCached, evalAction.evalOneOfList]
    have hstep : evalAction (ρ.extend x v) (.req g (.letAct y e body)) =
        match eval (ρ.extend x v) g with
        | .ok (.bool true) =>
            match eval ρ e with
            | .ok cv => evalAction ((ρ.extend x v).extend y cv) body
            | .err => ([], true)
        | .ok (.bool false) => ([], false)
        | _ => ([], true) := by
      simp only [evalAction, hinv v]
      cases eval (ρ.extend x v) g <;> rfl
    rw [hstep]
    cases eval (ρ.extend x v) g with
    | err => rw [ih]; simp
    | ok vg =>
      cases vg with
      | bool bg =>
        cases bg with
        | false => rw [ih]; simp
        | true =>
          simp only [hinv v]
          cases he : eval ρ e with
          | err => rw [ih]; simp
          | ok cv =>
            have hall : ∀ u, eval (ρ.extend x u) e = .ok cv := fun u => by rw [hinv u, he]
            dsimp only
            rw [evalOneOfGuardedCached_some_eq ρ x y g e body cv hall vs]
      | _ => rw [ih]; simp

/-- **Lazy In-Place `Inst::Cached` Exact Equivalence (`lazy_cached_equiv_exact`):**
    For any loop-invariant expression `e` (even if `e` can fail!), starting `Inst::Cached`
    with an empty epoch cache inside `oneOf x dom (req g (letAct y e body))` yields the
    exact same ordered successor list and error bit as evaluating `e` fresh on every
    iteration — while evaluating `e` 0 times on empty/filtered loops and at most once
    when reached. -/
theorem lazy_cached_equiv_exact (ρ : ValEnv) (x y : Var) (dom g e : Expr) (body : Action)
    (hinv : ∀ v, eval (ρ.extend x v) e = eval ρ e) :
    (match eval ρ dom with
      | .ok (.set xs) => evalOneOfGuardedCached ρ x y g e body none (sortVals xs)
      | _ => ([], true)) =
    evalAction ρ (.oneOf x dom (.req g (.letAct y e body))) := by
  unfold evalAction
  cases eval ρ dom with
  | err => rfl
  | ok vd =>
    cases vd with
    | set xs => exact evalOneOfGuardedCached_none_eq ρ x y g e body hinv (sortVals xs)
    | _ => rfl

/-- Sharpness counterexample: eagerly hoisting a fallible `let y = 10 / 0` out of an
    empty loop `one_of {}` turns `([], false)` into `([], true)`, whereas keeping it
    in place with lazy `Inst::Cached` preserves `([], false)`. -/
theorem eager_hoist_unsound_on_fallible_empty_counterexample :
    let bad := Expr.div (.intLit 10) (.intLit 0)
    let orig := Action.oneOf "m" .setEmpty (.letAct "c" bad (.ret (.var "c")))
    let hoisted := Action.letAct "c" bad (.oneOf "m" .setEmpty (.ret (.var "c")))
    evalAction (fun _ => none) orig = ([], false) ∧
    evalAction (fun _ => none) hoisted = ([], true) := by
  refine ⟨?_, ?_⟩ <;> simp [evalAction, eval, sortVals, evalAction.evalOneOfList]

/-! ### Part 3: Pure `Step::Let` and `ExprKind::Let` Sinking Past Guards (`hoist.rs`, `compile.rs`) -/

/-- **Pure `Step::Let` Sinking (`pure_step_let_sink_equiv`):**
    If `e` is infallible (`eval ρ e = .ok v`) and `cond` does not depend on `y`, sinking
    `let y = e` past `require cond` produces the exact same `(List Val × Bool)` on all
    paths, including when `cond` evaluates to `false` or raises an error. -/
theorem pure_step_let_sink_equiv (ρ : ValEnv) (y : Var) (e cond : Expr) (a : Action) (v : Val)
    (he : eval ρ e = .ok v)
    (hcond : eval (ρ.extend y v) cond = eval ρ cond) :
    evalAction ρ (.letAct y e (.req cond a)) = evalAction ρ (.req cond (.letAct y e a)) := by
  simp only [evalAction, he, hcond]

/-- Sharpness counterexample: sinking a fallible `let y = 10 / 0` past `require false`
    is unsound (`([], true)` becomes `([], false)`). -/
theorem fallible_let_sink_counterexample :
    let bad := Expr.div (.intLit 10) (.intLit 0)
    evalAction (fun _ => none) (.letAct "y" bad (.req (.boolLit false) (.ret (.var "y")))) = ([], true) ∧
    evalAction (fun _ => none) (.req (.boolLit false) (.letAct "y" bad (.ret (.var "y")))) = ([], false) := by
  refine ⟨by simp [evalAction, eval], by simp [evalAction, eval]⟩

/-- Pure `ExprKind::Let` sinking into the `then` arm of `if/else` when neither `cond` nor
    `else` mentions `y`. -/
theorem pure_expr_let_sink_ite_then_equiv (ρ : ValEnv) (y : Var) (e cond t f : Expr) (v : Val)
    (he : eval ρ e = .ok v)
    (hcond : eval (ρ.extend y v) cond = eval ρ cond)
    (hf : eval (ρ.extend y v) f = eval ρ f) :
    eval ρ (.letIn y e (.ite cond t f)) = eval ρ (.ite cond (.letIn y e t) f) := by
  simp only [eval, he, hcond]
  cases eval ρ cond with
  | err => rfl
  | ok vc =>
    cases vc with
    | bool bc =>
      cases bc with
      | false => exact hf
      | true => rfl
    | _ => rfl

/-- Pure `ExprKind::Let` sinking into the `else` arm of `if/else` when neither `cond` nor
    `then` mentions `y`. -/
theorem pure_expr_let_sink_ite_else_equiv (ρ : ValEnv) (y : Var) (e cond t f : Expr) (v : Val)
    (he : eval ρ e = .ok v)
    (hcond : eval (ρ.extend y v) cond = eval ρ cond)
    (ht : eval (ρ.extend y v) t = eval ρ t) :
    eval ρ (.letIn y e (.ite cond t f)) = eval ρ (.ite cond t (.letIn y e f)) := by
  simp only [eval, he, hcond]
  cases eval ρ cond with
  | err => rfl
  | ok vc =>
    cases vc with
    | bool bc =>
      cases bc with
      | false => rfl
      | true => exact ht
    | _ => rfl

/-- Pure `ExprKind::Let` sinking past the left operand of short-circuit `&&`. -/
theorem pure_expr_let_sink_and_equiv (ρ : ValEnv) (y : Var) (e lhs rhs : Expr) (v : Val)
    (he : eval ρ e = .ok v)
    (hlhs : eval (ρ.extend y v) lhs = eval ρ lhs) :
    eval ρ (.letIn y e (.and lhs rhs)) = eval ρ (.and lhs (.letIn y e rhs)) := by
  simp only [eval, he, hlhs]

/-- Pure `ExprKind::Let` sinking past the left operand of short-circuit `||`. -/
theorem pure_expr_let_sink_or_equiv (ρ : ValEnv) (y : Var) (e lhs rhs : Expr) (v : Val)
    (he : eval ρ e = .ok v)
    (hlhs : eval (ρ.extend y v) lhs = eval ρ lhs) :
    eval ρ (.letIn y e (.or lhs rhs)) = eval ρ (.or lhs (.letIn y e rhs)) := by
  simp only [eval, he, hlhs]

/-- Pure `ExprKind::Let` sinking past the left operand of short-circuit `==>`. -/
theorem pure_expr_let_sink_imp_equiv (ρ : ValEnv) (y : Var) (e lhs rhs : Expr) (v : Val)
    (he : eval ρ e = .ok v)
    (hlhs : eval (ρ.extend y v) lhs = eval ρ lhs) :
    eval ρ (.letIn y e (.imp lhs rhs)) = eval ρ (.imp lhs (.letIn y e rhs)) := by
  simp only [eval, he, hlhs]

/-! ### Part 4: Invariant-Guard Loop Break Across Inlined Calls (`compile.rs`, R8) -/

/-- A straight-line prefix of `let` and `require` steps between a loop header and an
    invariant `require` guard (modeling both direct loop bodies and tail-inlined callees). -/
inductive PrefixStep where
  | letS (y : Var) (e : Expr) : PrefixStep
  | reqS (cond : Expr) : PrefixStep
  deriving Repr

/-- Wraps `tail` behind a straight-line prefix of `let`/`require` steps. -/
def wrapPrefix : List PrefixStep → Action → Action
  | [], tail => tail
  | .letS y e :: ps, tail => .letAct y e (wrapPrefix ps tail)
  | .reqS c :: ps, tail => .req c (wrapPrefix ps tail)

/-- Outcome of executing a straight-line prefix in environment `ρ`. -/
inductive PrefixRes where
  | cont (ρ' : ValEnv) : PrefixRes
  | stop : PrefixRes
  | err : PrefixRes

def evalPrefix (ρ : ValEnv) : List PrefixStep → PrefixRes
  | [] => .cont ρ
  | .letS y e :: ps =>
      match eval ρ e with
      | .ok v => evalPrefix (ρ.extend y v) ps
      | .err => .err
  | .reqS c :: ps =>
      match eval ρ c with
      | .ok (.bool true) => evalPrefix ρ ps
      | .ok (.bool false) => .stop
      | _ => .err

private theorem evalAction_wrapPrefix (ρ : ValEnv) (ps : List PrefixStep) (tail : Action) :
    evalAction ρ (wrapPrefix ps tail) =
      match evalPrefix ρ ps with
      | .cont ρ' => evalAction ρ' tail
      | .stop => ([], false)
      | .err => ([], true) := by
  induction ps generalizing ρ with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | letS y e =>
      simp only [wrapPrefix, evalAction, evalPrefix]
      cases he : eval ρ e with
      | err => rfl
      | ok v => exact ih (ρ.extend y v)
    | reqS c =>
      simp only [wrapPrefix, evalAction, evalPrefix]
      cases hc : eval ρ c with
      | err => rfl
      | ok vc =>
        cases vc with
        | bool bc =>
          cases bc with
          | false => rfl
          | true => exact ih ρ
        | _ => rfl

/-- Loop evaluation with R8 invariant-guard break: as soon as an iteration passes `ps`
    and sees `invar` evaluate to `.ok (.bool false)`, the loop exits immediately (`([], false)`)
    instead of scanning the remaining elements `vs`. -/
def evalOneOfBreak (ρ : ValEnv) (x : Var) (ps : List PrefixStep) (invar : Expr) (rest : Action) :
    List Val → List Val × Bool
  | [] => ([], false)
  | v :: vs =>
      match evalPrefix (ρ.extend x v) ps with
      | .stop => evalOneOfBreak ρ x ps invar rest vs
      | .err =>
          let r₂ := evalOneOfBreak ρ x ps invar rest vs
          (r₂.1, true || r₂.2)
      | .cont ρ' =>
          match eval ρ' invar with
          | .ok (.bool false) => ([], false)
          | .ok (.bool true) =>
              let r₁ := evalAction ρ' rest
              let r₂ := evalOneOfBreak ρ x ps invar rest vs
              (r₁.1 ++ r₂.1, r₁.2 || r₂.2)
          | _ =>
              let r₂ := evalOneOfBreak ρ x ps invar rest vs
              (r₂.1, true || r₂.2)

private theorem evalOneOfList_all_false
    (ρ : ValEnv) (x : Var) (ps : List PrefixStep) (invar : Expr) (rest : Action) (vs : List Val)
    (hnoErr : ∀ u ∈ vs, evalPrefix (ρ.extend x u) ps ≠ .err)
    (hinv : ∀ u ∈ vs, ∀ ρ', evalPrefix (ρ.extend x u) ps = .cont ρ' → eval ρ' invar = eval ρ invar)
    (hfalse : eval ρ invar = .ok (.bool false)) :
    evalAction.evalOneOfList
      (fun u => evalAction (ρ.extend x u) (wrapPrefix ps (.req invar rest))) vs = ([], false) := by
  induction vs with
  | nil => rfl
  | cons u us ih =>
    simp only [evalAction.evalOneOfList]
    rw [evalAction_wrapPrefix]
    have huErr := hnoErr u List.mem_cons_self
    cases hp : evalPrefix (ρ.extend x u) ps with
    | err => exact False.elim (huErr hp)
    | stop =>
      simp only [List.nil_append, Bool.false_or]
      exact ih (fun w hw => hnoErr w (List.mem_cons_of_mem u hw))
        (fun w hw => hinv w (List.mem_cons_of_mem u hw))
    | cont ρ' =>
      have hin := hinv u List.mem_cons_self ρ' hp
      simp only [evalAction, hin, hfalse, List.nil_append, Bool.false_or]
      exact ih (fun w hw => hnoErr w (List.mem_cons_of_mem u hw))
        (fun w hw => hinv w (List.mem_cons_of_mem u hw))

/-- **Invariant-Guard Loop Break Equivalence (`invariant_guard_break_equiv`):**
    If every prefix step in `ps` is infallible on all elements of `xs` (`hnoErr`), and
    `invar` is invariant of the loop binder `x` and `ps`'s locals, then breaking immediately
    out of the loop when `invar` evaluates to `false` produces the **exact same** ordered
    successor list and error flag (`List Val × Bool`) as running all remaining iterations —
    even when `invar` itself can fail. Scope: `hnoErr` assumes an infallible prefix; Rust's
    fallible-prefix floor raising is sound but unproven here. -/
theorem invariant_guard_break_equiv
    (ρ : ValEnv) (x : Var) (ps : List PrefixStep) (invar : Expr) (rest : Action) (xs : List Val)
    (hnoErr : ∀ v ∈ xs, evalPrefix (ρ.extend x v) ps ≠ .err)
    (hinv : ∀ v ∈ xs, ∀ ρ', evalPrefix (ρ.extend x v) ps = .cont ρ' → eval ρ' invar = eval ρ invar) :
    evalOneOfBreak ρ x ps invar rest xs =
      evalAction.evalOneOfList
        (fun v => evalAction (ρ.extend x v) (wrapPrefix ps (.req invar rest))) xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    have hnoErr_tail : ∀ u ∈ vs, evalPrefix (ρ.extend x u) ps ≠ .err :=
      fun u hu => hnoErr u (List.mem_cons_of_mem v hu)
    have hinv_tail : ∀ u ∈ vs, ∀ ρ', evalPrefix (ρ.extend x u) ps = .cont ρ' →
        eval ρ' invar = eval ρ invar :=
      fun u hu => hinv u (List.mem_cons_of_mem v hu)
    simp only [evalOneOfBreak, evalAction.evalOneOfList]
    rw [evalAction_wrapPrefix]
    cases hp : evalPrefix (ρ.extend x v) ps with
    | err => exact False.elim (hnoErr v List.mem_cons_self hp)
    | stop =>
      simp only [List.nil_append, Bool.false_or]
      exact ih hnoErr_tail hinv_tail
    | cont ρ' =>
      have hin : eval ρ' invar = eval ρ invar := hinv v List.mem_cons_self ρ' hp
      simp only [evalAction, hin]
      cases hi : eval ρ invar with
      | err =>
        simp only [List.nil_append, ih hnoErr_tail hinv_tail]
      | ok vi =>
        cases vi with
        | bool bi =>
          cases bi with
          | false =>
            simp only [List.nil_append, Bool.false_or]
            exact (evalOneOfList_all_false ρ x ps invar rest vs hnoErr_tail hinv_tail hi).symm
          | true =>
            rw [ih hnoErr_tail hinv_tail]
        | _ =>
          simp only [List.nil_append, ih hnoErr_tail hinv_tail]

/-- **Nested Invariant-Guard Loop Break (`nested_invariant_guard_break_equiv`):**
    Models R8 across an outer loop `p ∈ domP` and an inner loop `m ∈ domM` calling an inlined
    action whose leading guard `invar` depends on `p` (not `m`) and may itself fail (e.g.
    `self.pc[p] == 1`). Breaking out of the inner `m` loop on `false` preserves the exact
    modeled `(List Val × Bool)` (successors and error occurrence, not error identity) of the
    entire nested action, under the infallible-prefix hypothesis `hnoErr`. -/
theorem nested_invariant_guard_break_equiv
    (ρ : ValEnv) (p m : Var) (domP domM : Expr)
    (ps : List PrefixStep) (invar : Expr) (rest : Action)
    (hnoErr : ∀ vp, ∀ vm, evalPrefix ((ρ.extend p vp).extend m vm) ps ≠ .err)
    (hinv : ∀ vp vm ρ', evalPrefix ((ρ.extend p vp).extend m vm) ps = .cont ρ' →
        eval ρ' invar = eval (ρ.extend p vp) invar) :
    (match eval ρ domP with
      | .ok (.set psVals) =>
          evalAction.evalOneOfList (fun vp =>
            let ρp := ρ.extend p vp
            match eval ρp domM with
            | .ok (.set msVals) => evalOneOfBreak ρp m ps invar rest (sortVals msVals)
            | _ => ([], true)) (sortVals psVals)
      | _ => ([], true)) =
    evalAction ρ (.oneOf p domP (.oneOf m domM (wrapPrefix ps (.req invar rest)))) := by
  simp only [evalAction]
  cases hp : eval ρ domP with
  | err => rfl
  | ok vp_dom =>
    cases vp_dom with
    | set psVals =>
      suffices ∀ xs,
          evalAction.evalOneOfList (fun vp =>
            let ρp := ρ.extend p vp
            match eval ρp domM with
            | .ok (.set msVals) => evalOneOfBreak ρp m ps invar rest (sortVals msVals)
            | _ => ([], true)) xs =
          evalAction.evalOneOfList (fun vp =>
            let ρp := ρ.extend p vp
            match eval ρp domM with
            | .ok (.set msVals) =>
                evalAction.evalOneOfList
                  (fun vm => evalAction (ρp.extend m vm) (wrapPrefix ps (.req invar rest)))
                  (sortVals msVals)
            | _ => ([], true)) xs from this (sortVals psVals)
      intro xs
      induction xs with
      | nil => rfl
      | cons vp vps ih =>
        simp only [evalAction.evalOneOfList]
        cases hm : eval (ρ.extend p vp) domM with
        | err => simp [ih]
        | ok vm_dom =>
          cases vm_dom with
          | set msVals =>
            simp [invariant_guard_break_equiv (ρ.extend p vp) m ps invar rest (sortVals msVals)
                (fun vm _ => hnoErr vp vm) (fun vm _ ρ' h => hinv vp vm ρ' h), ih]
          | _ => simp [ih]
    | _ => rfl

/-- Sharpness counterexample 1 (`break_floor` precondition): if a prefix guard before an
    invariant `require false` can fail (`10 / m == 10`), breaking on `m = 1` hides the
    division-by-zero error on `m = 0`, returning `([], false)` instead of `([], true)`. -/
theorem fallible_prefix_break_counterexample :
    let ρ₀ : ValEnv := fun _ => none
    let ps := [PrefixStep.reqS (.eq (.div (.intLit 10) (.var "m")) (.intLit 10))]
    let xs := [Val.int 1, Val.int 0]
    let invar := Expr.boolLit false
    let rest := Action.ret (.var "m")
    evalOneOfBreak ρ₀ "m" ps invar rest xs = ([], false) ∧
    evalAction.evalOneOfList
      (fun v => evalAction (ρ₀.extend "m" v) (wrapPrefix ps (.req invar rest))) xs
      = ([], true) := by
  refine ⟨?_, ?_⟩ <;> simp [evalOneOfBreak, evalAction.evalOneOfList, evalAction,
    wrapPrefix, evalPrefix, eval, ValEnv.extend]

/-- Sharpness counterexample 2 (non-branching precondition): inside `any { ret m, req false; ret 99 }`
    over `[0, 1]`, breaking out of the enclosing loop from the second `any` arm on `m = 0`
    would drop `1` yielded by the first arm on `m = 1` (`[0]` vs `[0, 1]`). -/
theorem any_branch_break_counterexample :
    let ρ₀ : ValEnv := fun _ => none
    let body := Action.any [.ret (.var "m"), .req (.boolLit false) (.ret (.intLit 99))]
    let xs := [Val.int 0, Val.int 1]
    let broken_on_first := evalAction (ρ₀.extend "m" (.int 0)) body
    let full := evalAction.evalOneOfList
      (fun v => evalAction (ρ₀.extend "m" v) body) xs
    broken_on_first = ([Val.int 0], false) ∧ full = ([Val.int 0, Val.int 1], false) := by
  refine ⟨?_, ?_⟩ <;> simp [evalAction, evalAction.evalOneOfList, eval, ValEnv.extend]

/-! ### Part 5: `can_fail` Soundness & VM-Lifetime Flag Memoization (`hoist.rs`, `compile.rs`) -/

/-- Well-typed `Map::update` (`mapUpdate`) introduces no runtime error beyond its
    sub-expressions (`hoist.rs` `ExprKind::Update` final-step `Type::Map` rule). -/
theorem mapUpdate_infallible (ρ : ValEnv) (em ek ev : Expr)
    (es : List (Val × Val)) (k v : Val)
    (hm : eval ρ em = .ok (.map es))
    (hk : eval ρ ek = .ok k)
    (hv : eval ρ ev = .ok v) :
    eval ρ (.mapUpdate em ek ev) = .ok (.map (updateMapEntries es k v)) := by
  simp [eval, hm, hk, hv]

/-- Exhaustive `Match` (`matchSum`) on a well-typed sum introduces no runtime error beyond
    its scrutinee and arm bodies (`hoist.rs` `ExprKind::Match` rule). -/
theorem matchSum_infallible (ρ : ValEnv) (scrut eL eR : Expr) (x y : Var)
    (t₁ t₂ : Ty) (vs : Val)
    (hs : eval ρ scrut = .ok vs)
    (hty : HasValType vs (.sum t₁ t₂))
    (hL : ∀ v, HasValType v t₁ → ∃ r, eval (ρ.extend x v) eL = .ok r)
    (hR : ∀ v, HasValType v t₂ → ∃ r, eval (ρ.extend y v) eR = .ok r) :
    ∃ r, eval ρ (.matchSum scrut x eL y eR) = .ok r := by
  cases vs with
  | inl v =>
    simp only [eval, hs]
    exact hL v hty
  | inr v =>
    simp only [eval, hs]
    exact hR v hty
  | _ => exact False.elim hty

/-- Model of VM-lifetime 0-arg memoization (R11): a pair `(val, flag)` starts at `(v₀, false)`,
    computes `body` on miss, writes `(v, true)` ONLY when `body` returns `.ok v`, and returns
    `.err` leaving `flag = false` when `body` fails. -/
def evalVmMemo (body : EvalRes) (state : Val × Bool) : EvalRes × (Val × Bool) :=
  if state.2 then
    (.ok state.1, state)
  else
    match body with
    | .ok v => (.ok v, (v, true))
    | .err => (.err, state)

/-- Invariant of VM-lifetime memoization: whenever `flag = true` implies `body = .ok val`,
    calling `evalVmMemo` returns the exact result `body` AND preserves the invariant
    across arbitrarily many calls (including when `body = .err`). Assumes `body` is a fixed
    `EvalRes`, i.e. the memoized 0-arg function is pure/deterministic; covers the value result
    and whether an error occurs, not error identity. -/
theorem vm_memo_sound (body : EvalRes) (st : Val × Bool)
    (hinv : st.2 = true → body = .ok st.1) :
    (evalVmMemo body st).1 = body ∧
    ((evalVmMemo body st).2.2 = true → body = .ok (evalVmMemo body st).2.1) := by
  cases hfl : st.2 with
  | true =>
    have hb := hinv hfl
    simp [evalVmMemo, hfl, hb]
  | false =>
    cases body with
    | ok v => simp [evalVmMemo, hfl]
    | err => simp [evalVmMemo, hfl]

end TypedTLA
