# RFD0027 - Temporal Quantification (`\EE`, `\AA`) and While-Plus (`-+->` / `guarantees`)

- Feature Name: `temporal-exists-and-guarantees`
- Status: Draft
- Target Version: v0.20.0
- Start Date: 2026-12-22
- Updated: 2026-12-26

## Summary

Spock adds TLA+'s two remaining behavioral temporal combinators over finite typed domains:

1. **While-plus (`guarantees(F, G)`, TLA+'s `F -+-> G`)**: Abadi and Lamport's
   safety-closure assume-guarantee operator — `G` must hold at least one step longer than
   `F` along every finite prefix, enabling sound compositional verification without
   circularity.
2. **Temporal quantification (`exists_var x: T { F }` and `forall_var x: T { F }`, TLA+'s
   `\EE x : F` and `\AA x : F`)**: behavioral quantification over infinite traces of a
   finite typed hidden variable `x: T` (modulo stuttering), together with first-class
   refinement sugar `refines = [abs::main via State::as_abs hiding x: T]`.

The design targets exact checking over finite domains. For `guarantees`, exactness
requires deciding whether a prefix has a typed continuation for each operand.
The two phases below describe the intended reductions.

- **Phase 1 (safety + universal liveness, CPU + VM + SMT):**
  - Safety `guarantees(F, G)` compiles to a **1-bit deterministic `env_ok` monitor** in
    safety BFS (at most 2× product states, no synthetic stutter edges) and a 1-Boolean-per-step
    encoding in `spock_smt` BMC and k-induction.
  - Safety `exists_var x: T { F }` runs exact on-the-fly **belief-set `BitSet<T>` subset
    tracking** closed under hidden-only steps during BFS (sound and complete by König's
    Lemma for finite `T`). It automatically discharges **history**, **finite-domain
    prophecy**, and **stuttering** variable refinements without modifying the concrete
    `State` struct.
  - `forall_var x: T { F }` expands to an exact **`S × T` product graph** (including
    hidden changes during visible stutters) checked with the existing safety and `live.rs`
    Büchi liveness engine for both safety and arbitrary LTL properties.
- **Phase 2 (general LTL):**
  - Arbitrary LTL `guarantees(F, G)` via safety-closure pruning of GPVW Büchi automata
    and NFA→DFA powerset determinization.
  - Liveness inside `exists_var x: T { F }` via NBA projection and weak/general Büchi
    complementation.

[TemporalOps.lean](../../formal/TypedTLA/TypedTLA/TemporalOps.lean) proves the semantic
reductions under explicit assumptions on the recognizers and their domains. The
[proof scope](../../formal/TypedTLA/PROOF_SCOPE.md) describes the remaining implementation
obligations. [Audit.lean](../../formal/TypedTLA/Audit.lean) checks declaration dependencies.

## Motivation

Two long-standing gaps separate practical TLA+ model checking from TLA+'s full
compositional theory:

1. **Compositional assume-guarantee reasoning (`-+->`):** Ordinary temporal implication
   `E ==> M` is too weak to compose mutually dependent components: `(E ==> M) && (M ==> E)`
   holds vacuously when both components violate their contracts on the very first step.
   Abadi and Lamport (*Conjoining Specifications*, TOPLAS 1995) introduced `E -+-> M`
   ("`M` holds at least one step longer than `E`") specifically so circular composition is
   sound: `(E -+-> M) && (M -+-> E) ==> C(E) && C(M)`. Without `guarantees`, users cannot
   state or verify open-system contracts between interacting Spock specs or actors
   (RFD0026).
2. **Hiding and auxiliary variables (`\EE` / `\AA`):** RFD0005 checks refinement
   `refines = [abs::main via f]` when a state function `f : State -> abs::State` suffices.
   As RFD0005's *Unresolved questions* notes, when a refinement requires a **history**
   variable (recording past choices), a **stuttering** variable (taking multiple abstract
   steps per concrete step, as in Peterson's `LockHS`), or a **prophecy** variable
   (guessing a future nondeterministic choice, Abadi & Lamport 1991), users must manually
   pollute the concrete `State` struct with auxiliary fields — and TLC cannot model-check
   prophecy variables at all without manually engineering a prophecy-augmented spec.
   Behavioral existential quantification `exists_var x: T { F }` lets Spock hide `x`
   directly and verify refinement automatically over any finite typed domain `T`.

Spock's existing `exists x: T { F }` and `all x: T { F }` in temporal formulas are
**rigid** quantifiers (TLA+'s `\E x \in T : F` and `\A x \in T : F`): `x` picks a single
time-invariant constant across the entire behavior. They cannot express a variable whose
value evolves from state to state.

## Exact TLA+ Semantics and Formal Contract

All definitions and theorems below are mechanized in
[`TemporalOps.lean`](../../formal/TypedTLA/TypedTLA/TemporalOps.lean) over infinite
behaviors `σ : Behavior S := Nat → S` and finite typed domains `[Fintype T]`.

### Finite prefixes, safety closure, and `guarantees` (`-+->`)

Let `PrefixAgree σ τ n` hold when `∀ i < n, σ i = τ i` (so `n = 0` is the empty prefix
`⟨⟩`, `n = 1` is the initial-state prefix `⟨σ 0⟩`, and `n = k + 1` is `⟨σ 0, ..., σ k⟩`).
For any behavior property `P : Behavior S → Prop`:

- **Finite-prefix extensibility:**
  `PrefExt P σ n  ≜  ∃ τ : Behavior S, PrefixAgree σ τ n ∧ P τ`.
- **Safety closure `C(P)`:**
  `SafetyClosure P σ  ≜  ∀ n : Nat, PrefExt P σ n`.
  `P` is a **safety property** (`IsSafety P`) iff `∀ σ, SafetyClosure P σ → P σ`.
- **While-plus (`F -+-> G`):**
  ```text
  Guarantees F G σ  ≜  ∀ n : Nat, PrefExt F σ n → PrefExt G σ (n + 1)
  ```

The observed prefix and its extensions have different constraints. The observed
`σ` must be a model behavior satisfying the declared fairness clauses. Suppose an
acknowledgement stays enabled after the system parks, but no step can ever take it.
Under weak fairness for that action, a violation reachable only through parking
cannot occur on any fair behavior. The monitor can skip the parked state. It
must still check a violation on another branch that admits a fair continuation.

The `τ` in each `PrefExt` ranges over **all typed behaviors**. It may leave the
model immediately after the shared prefix. Restricting these witnesses to the
reachable graph would incorrectly rule out an otherwise legal extension.

The following properties are proved in `TemporalOps.lean`.

| Theorem | Statement |
|---|---|
| `fair_prefix_iff` | Under shift-invariant fairness, a legal nonempty prefix from the start state belongs to a fair behavior iff its last state admits a fair continuation |
| `guarantees_on_fair_paths_iff` | Checking these prefixes suffices for `guarantees` on every fair model behavior, including the first test with an empty environment prefix |
| `safetyClosure_idempotent` | `C(C(P)) ≡ C(P)` |
| `guarantees_isSafety` | `IsSafety (Guarantees F G)` — `F -+-> G` is **always** a safety property, even when `F` or `G` contains liveness |
| `guarantees_eq_closures` | `F -+-> G ≡ C(F) -+-> C(G)` — depends solely on the safety closures |
| `guarantees_implies_closure_imp` | `(F -+-> G) → (C(F) → C(G))` |
| `guarantees_composition` | **Abadi–Lamport Composition Theorem:** if `F` and `G` are satisfiable, `(F -+-> G) ∧ (G -+-> F) → C(F) ∧ C(G)` |
| `guarantees_stutter_invariant` | If `F` and `G` are stuttering-invariant, `F -+-> G` is stuttering-invariant |
| `guarantees_strict_vs_imp_witness` | Separating witness where `F ⇒ G` holds vacuously (simultaneous violation on step `0 → 1`) while `F -+-> G` is violated |

Note on liveness assume-guarantee: because `F -+-> G` constrains only safety closures,
a full assume-guarantee contract with liveness in TLA+ is written
`guarantees(F, G) && (F ==> G)` (Abadi & Lamport 1995, Theorem 1). Spock evaluates the
first conjunct with the `guarantees` checker and the second conjunct with the existing
`live.rs` checker.

### Temporal quantification (`\EE x: T . F` and `\AA x: T . F`)

In TLA+ (*Specifying Systems* §16.2.4), behavioral quantification is closed under
stuttering equivalence `StutterEquiv σ σ'` (proved equivalent to equality of canonical
stutter-free behaviors `canon σ = canon σ'` in `stutterEquiv_iff_canon_eq`):

```text
existsVar F σ  ≜  ∃ σ' : Behavior S, StutterEquiv σ σ' ∧ ∃ χ : Behavior T, F (fun i => (σ' i, χ i))
forallVar F σ  ≜  ∀ σ' : Behavior S, StutterEquiv σ σ' → ∀ χ : Behavior T, F (fun i => (σ' i, χ i))
```

Why stuttering closure matters: if a concrete spec moves `v: 0 → 2` in one step while an
abstract spec with hidden variable `x` requires two steps `(v=0, x=0) → (v=0, x=1) →
(v=2, x=1)`, inserting one visible stuttering step `(0, 0, 2, ...)` lets `χ = (0, 1, 1, ...)`
witness `F`. Stuttering closure yields:

- Unconditional stuttering invariance (`existsVar_stutter_invariant`,
  `forallVar_stutter_invariant`).
- Exact De Morgan duality: `forallVar F σ ↔ ¬ existsVar (¬ F) σ`
  (`forallVar_iff_neg_existsVar_neg`).
- Unified handling of **history**, **finite-domain prophecy**, and **stuttering**
  auxiliary variables (`prophecy_existsVar_witness`).

## Guide-level Explanation and Surface Syntax

Spock adds **zero new reserved keywords** to `crates/spock_syntax/src/lexer.rs`. All new
constructs follow the established contextual-identifier conventions of `within(k) { .. }`
(RFD0012), `leads_to(p, q)` (RFD0001), `once`/`historically`/`since` (RFD0012), and `via`
in `refines` (RFD0005).

### `guarantees(F, G)`

`guarantees(F, G)` is a temporal combinator taking two `Temporal` formulas, mirroring
`leads_to(p, q)`:

```rust
fn env_contract() -> Temporal {
    (|s: State| s.req == false)
        && always(|s: State, next: State| !s.ack ==> next.req == s.req)
}

fn sys_contract() -> Temporal {
    (|s: State| s.ack == false)
        && always(|s: State, next: State| next.ack ==> s.req)
}

fn handshake_ag() -> Temporal {
    guarantees(env_contract(), sys_contract())
}
```

Why `guarantees(F, G)` rather than an infix `-+->` operator?
- Keeps `crates/spock_syntax/src/lexer.rs` free of a four-character punctuation token.
- Avoids precedence ambiguity with `==>`, `&&`, and `||`.
- Matches `leads_to(p, q)` (instead of `~>`), `since(p, q)`, and `within(k)`.
- Parses as an ordinary `ExprKind::Call` and formats automatically with existing
  `crates/spock_syntax/src/formatter/` rules.

### `exists_var` and `forall_var`

Temporal variable quantifiers bind one or more finite-domain variables in a temporal
formula, mirroring `all` / `exists` binder syntax:

```rust
fn prophecy_refines() -> Temporal {
    exists_var guess: Bool {
        (|s: State| s.out == None)
            && always(|s: State, next: State| {
                (s.out == None && next.out == Some(guess) && after(guess) == guess)
                    || (next.out == s.out && after(guess) == guess)
            })
    }
}

fn robust_against_faults() -> Temporal {
    forall_var fault: FaultMode {
        always(|s: State| s.safe)
            ==> always(|s: State, next: State| fault_step(s, next, fault, after(fault)))
    }
}
```

Referencing bound temporal variables:
- **`x`** evaluates to the hidden variable's value at the **current** state `χ(i)`, usable
  in both state predicates (`|s: State| ...`) and step predicates (`|s: State, next: State| ...`).
- **`after(x)`** is a contextual intrinsic evaluating to the hidden variable's value at the
  **next** state `χ(i + 1)`. It is valid **only** inside a step predicate (under `always`,
  `eventually`, or `leads_to`) and **only** on a variable bound by `exists_var` or
  `forall_var`. Using `after(x)` in a state predicate or on a rigid variable is a
  compile-time level error.
- Multiple binders are comma-separated (`exists_var h: History, g: Bool { F }`), matching
  `all p: Proc, v: Value { ... }`. Each binder accepts either a finite type (`x: T`) or a
  constant finite set expression (`x in SET`), matching `Domain` in `spock_ir`.

### Refinement hiding sugar: `refines = [s via f hiding ...]`

For the common TLA+ refinement pattern `Spec => \EE h : Abs!Spec`, `refines` accepts an
optional contextual `hiding` clause (just as `via` is contextual in
`crates/spock_syntax/src/parser.rs:548`):

```rust
use abstract_choice { type Val = Val; }

impl State {
    // Maps concrete state + hidden prophecy variable into abstract_choice::State.
    fn as_abs(self, guess: Val) -> abstract_choice::State {
        abstract_choice::State { out: self.out, prophecy: guess }
    }
}

model two_vals {
    type Val = {v1, v2};
    init = State::init;
    next = State::next;
    refines = [abstract_choice::main via State::as_abs hiding guess: Val];
}
```

Multiple hidden variables use parentheses:
`refines = [abs::main via State::as_abs hiding (h1: T1, h2: T2)]`.

Desugaring in `crates/spock_types/src/lower/refine.rs`:
- `State::as_abs` must have signature `fn(self: State, h1: T1, ..., hk: Tk) -> abs::State`.
- The refinement lowers directly to a single temporal property wrapped in `exists_var`:
  ```rust
  exists_var h1: T1, ..., hk: Tk {
      (|s: State| enabled(abs::init_to(s.as_abs(h1, ..., hk))))
      && always(|s: State, next: State| {
          let a = s.as_abs(h1, ..., hk);
          let b = next.as_abs(after(h1), ..., after(hk));
          a == b || enabled(a.next_to(b))
      })
      // + abs fairness conjuncts (Phase 2 when non-empty)
  }
  ```
- Notice how this reuses RFD0005's existing `init_to` / `next_to` generated actions verbatim.
  When `abs::main` has no fairness (pure safety refinement), Phase 1's belief-set checker
  discharges it directly; when `abs::main` has fairness, Phase 1 reports a clear diagnostic
  (or checks safety while flagging fairness as requiring Phase 2).

### Grammar and Formatter Compatibility

```text
Refinement = Path "via" Path [ "hiding" HiddenBinders ]
HiddenBinders = Binder | "(" Binder { "," Binder } [ "," ] ")"
TemporalQuant = ("exists_var" | "forall_var") Binder { "," Binder } "{" Expr "}"
```

Parser disambiguation (`crates/spock_syntax/src/parser.rs`):
- In expression prefix position, `Tok::Ident("exists_var" | "forall_var")` commits to
  `TemporalQuant` only when lookahead matches `<ident> (":" | "in")` (mirroring
  `within(k) { .. }` at `parser.rs:1521` and `is_send_stmt()` at `parser.rs:1731`). Thus
  `exists_var`, `forall_var`, `guarantees`, `after`, and `hiding` remain valid ordinary
  identifiers everywhere else.
- `crates/spock_syntax/src/formatter/` formats `TemporalQuant` with the exact layout helper
  already used for `all` / `exists` (`Quant`), and formats `Refinement` with `hiding`
  appended after `via <path>`.

## `spock_ir` Contract Extensions

Per `AGENTS.md`, any `spock_ir` change is announced to the engine session before merging.
Three variants are added to `Temporal` in `crates/spock_ir/src/lib.rs`:

```rust
pub enum Temporal {
    // ... existing variants ...

    /// Abadi–Lamport while-plus `F -+-> G`: `rhs` holds at least one step longer than
    /// `lhs` along every finite prefix.
    Guarantees(Box<Temporal>, Box<Temporal>),

    /// TLA+ `\EE x : T . F` (stuttering-closed behavioral existential).
    /// `pre` holds `x` at the current state; `post` holds `x'` at the next state
    /// (permitted only inside `Temporal::Step` arguments).
    ExistsVar {
        pre: LocalId,
        post: LocalId,
        domain: Domain,
        body: Box<Temporal>,
    },

    /// TLA+ `\AA x : T . F` (stuttering-closed behavioral universal).
    ForallVar {
        pre: LocalId,
        post: LocalId,
        domain: Domain,
        body: Box<Temporal>,
    },
}
```

Design rationale for `(pre: LocalId, post: LocalId)`:
- `Temporal::State(FnId, Vec<Expr>)` and `Temporal::Step(FnId, Vec<Expr>)` need **zero**
  changes, and `ExprKind` needs **zero** new variants!
- Inside `exists_var x: T { ... }`, lowering allocates two locals in `Property::locals`
  with identical finite type `T`: `pre` (for `x`) and `post` (for `after(x)`).
- Every predicate closure capturing `x` and/or `after(x)` passes `ExprKind::Local(pre)`
  and `ExprKind::Local(post)` in `args`, identical to rigid `Temporal::All` / `Temporal::Any`.

### Validation Rules (`crates/spock_ir/src/validate.rs`)

1. **Binder well-formedness:** For `ExistsVar { pre, post, domain, body }` and
   `ForallVar { pre, post, domain, body }`:
   - `pre != post`, both exist in `property.locals` and have the same type `T`.
   - `domain` is a constant finite domain (`self.domain(domain, ...)` must not reference any
     state or temporal-variable local, and its type `T` must be finite/enumerable).
   - Neither `pre` nor `post` shadows an already-in-scope local.
2. **Temporal level discipline:**
   - `post` may appear **only** in arguments of `Temporal::Step`. Appearing in
     `Temporal::State`, in a rigid quantifier's `Domain`, or in an enclosing binder's
     `Domain` is rejected by `Program::validate`.
   - `Temporal::Step` referencing `pre`/`post` still requires `timed == true` (enclosed by
     `always`, `eventually`, or `leads_to`), enforcing stuttering invariance.
3. **Nesting & `timed` reset for `Guarantees`:**
   - `Guarantees(lhs, rhs)` validates `lhs` and `rhs` with `timed = false` (each operand is
     a complete temporal specification starting at index 0, e.g., `Init && always(Step)`).
   - Enforce recursion/nesting depth limits (`32` on `wasm32`, `128` on native), consistent
     with `PastFormula::check_depth` and `BranchFormula::check_depth`.
4. **Fragment exclusions (Phase 1):**
   - `Branch`, `Probability`, and `Past` are rejected inside `Guarantees`, `ExistsVar`, and
     `ForallVar` (preserving `validate.rs:865–874`).
   - Symmetry (`symmetry = ..`) and state views (`view = ..`) are refused for models
     containing `Guarantees`, `ExistsVar`, or `ForallVar` (same soundness policy as
     RFD0006/RFD0012, since quotienting states can merge distinct monitor or belief states).
5. **IR maintenance touchpoints:**
   - `Temporal::subformulas()` and iterative `Drop` (`crates/spock_ir/src/lib.rs:1872`).
   - `crates/spock_ir/src/bitvec/ir.rs` (scan `Guarantees`, `ExistsVar`, `ForallVar` domains
     and bodies for bitvec usage).

## Phase 1 Implementation Design (Fast, Exact, CPU + VM + SMT)

### 1. Safety `guarantees(F, G)`

#### Safety-spec decomposition (`crates/spock_engine/src/properties.rs`)

A `Temporal::Guarantees(lhs, rhs)` property enters the Phase 1 fast path when both `lhs`
and `rhs` decompose into canonical safety specifications `SafetySpec(Init, Step)`:

- Flatten top-level `And` (and constant-domain `All`, as `properties.rs` already does).
- Classify each conjunct:
  - **Initial predicate** `P(s)` (state formula outside `always`): conjoins into `Init`.
  - **State invariant** `always(Inv(s))`: by `safetySpec_with_inv_iff` in `TemporalOps.lean`,
    folds into BOTH `Init(s) := Init(s) && Inv(s)` and `Step(s, s') := Step(s, s') && Inv(s')`!
  - **Step relation** `always(Step(s, s'))`: conjoins into `Step(s, s')`.
- Missing conjuncts default to `true`.
- If either `lhs` or `rhs` contains `eventually`, `leads_to`, negated `always`, or nested
  `guarantees`/`exists_var`, Phase 1 reports it as requiring Phase 2 (general LTL).

#### 1-bit deterministic `env_ok` monitor in safety BFS (`crates/spock_engine/src/`)

Backed by `safety_guarantees_iff_monitor` and `envOk_stutter_step` in `TemporalOps.lean`:

1. **Environment initial satisfiability check (`∃ s, InitE(s)`):**
   - Remember `PrefExt E σ 0 ↔ ∃ s₀, InitE s₀` (over the state type, or over reachable
     initial states when `InitE` is syntactically satisfiable).
   - If `InitE` simplifies to `false` (unsatisfiable), `false -+-> G` holds vacuously for
     every behavior; skip monitoring.
   - Otherwise, check whether at least one state satisfies `InitE` (if `InitE` holds on any
     initial state of the model, it is immediately witnessed satisfiable; if no model
     initial state satisfies `InitE`, run a 1-step check / note `InitE` satisfiability
     before enforcing `InitM(s₀)`).
2. **Product-state representation:**
   - Pack `k` active safety `guarantees` monitors into a `u64` bitmask (or `MonitorBits`
     reusing `crates/spock_engine/src/past.rs`'s layout) appended to the packed user state
     in the seen set. User `State` itself is never mutated.
   - Because `envOk_stutter_step` proves that a stutter `s → s` never alters `env_ok` and
     always satisfies `[StepM]_s`, BFS requires **no synthetic stutter edges** (unlike
     `previously` in RFD0012).
3. **BFS transitions:**
   - With model fairness, compute the [fair continuation set](RFD0012-branching-and-bounded-properties.md#can-the-run-continue-fairly-after-it-reaches-the-target)
     once on the visible graph. Skip initial states and step destinations outside this
     set before testing the monitor. In a hidden-variable product, use the visible
     state for this test. Apply the same filter to Phase 2.
   - **Initial state `s₀`:**
     - If `InitE` is satisfiable and `!InitM(s₀)`, immediately report `TemporalViolated`
       with 1-state trace `[s₀]`.
     - Compute `env_ok_0 = InitE(s₀)` and insert `(s₀, env_ok_0)` into the seen set.
   - **Step `s → s'` (with `s' != s`) from `(s, env_ok)`:**
     - If `env_ok` is set and `!StepM(s, s')`, immediately report `TemporalViolated` with
       the shortest BFS trace `s₀ → ... → s → s'`.
     - Compute `env_ok' = env_ok && StepE(s, s')`.
     - Insert `(s', env_ok')`.
4. **Dominance optimization (single-monitor / bitwise subsumption):**
   - For any monitor bit `b`, `env_ok = false` is an absorbing sink that can never trigger a
     violation of that monitor. Thus `(s, mask₁)` dominates `(s, mask₂)` whenever
     `mask₂ ⊆ mask₁` (bitwise `mask₂ & !mask₁ == 0`).
   - Maintaining the seen set with bitwise dominance keeps overhead near **1.0×** on valid
     models (where `env_ok` stays `true`) and strictly bounded by `2^k` in the worst case.
5. **Backends & workers:**
   - Both `InitE`, `StepE`, `InitM`, `StepM` are compiled to ordinary predicates via
     `compile.rs`, so the JIT native backend, `SPOCK_VM=1` VM backend (wasm), and
     multi-worker BFS all execute the exact same monitor loop.

#### BMC and k-induction in `spock_smt` (`crates/spock_smt/src/symbolic.rs`, `prove.rs`)

For each safety `guarantees(E, M)` property:

- **Environment satisfiability pre-check:** emit a lightweight `(check-sat)` query
  `InitE(s_tmp)` (with type constraints on `s_tmp`). If `unsat`, the property holds
  vacuously; if `sat`, proceed.
- **Unrolled monitor bits (`symbolic.rs`):** allocate one Boolean constant `env_ok_t` per
  depth `t = 0..=depth`:
  ```smt2
  (assert (= env_ok_0 (InitE s_0)))
  (assert (= env_ok_{t+1} (and env_ok_t (or (= s_{t+1} s_t) (StepE s_t s_{t+1})))))
  ```
- **Depth-0 violation check:** `Init_model(s_0) ∧ ¬InitM(s_0)`.
- **Depth-`k` (`k ≥ 1`) violation check:**
  `Path(s_0..s_k) ∧ env_ok_{k-1} ∧ (s_k ≠ s_{k-1}) ∧ ¬StepM(s_{k-1}, s_k)`.
  Any SAT model yields an exact **shortest** violating trace `s_0, ..., s_k`.
- **k-induction (`prove.rs`):**
  - Base case checks depths `0..=k-1` with the BMC encoding above.
  - Inductive step leaves `env_ok_0 : Bool` unconstrained alongside symbolic `s_0`, assumes
    the `env_ok` recurrence and `env_ok_t ⇒ (s_{t+1} = s_t ∨ StepM(s_t, s_{t+1}))` for
    `t = 0..k-1`, and checks UNSAT of `env_ok_k ∧ (s_{k+1} ≠ s_k) ∧ ¬StepM(s_k, s_{k+1})`.

### 2. Safety `exists_var x: T { F }`

#### Safety-spec decomposition & domain indexing

When `exists_var x_1: T_1, ..., x_m: T_m { F }` wraps a safety specification
`SafetySpec(Init(s, x), Step(s, x, s', x'))` (folding any `always(Inv(s, x))` via
`safetySpec_with_inv_iff`):

- Collapse nested `exists_var` binders into a single finite product domain
  `T = T_1 × ... × T_m` of cardinality `K = |T|`.
- Enumerate `T` deterministically in canonical order `0..K` using Spock's existing
  finite-domain enumeration (`types.rs` / dense mixed-radix indexing from `TypeDirectedOpts.lean`).
- Cap `K` at a safe default (e.g., `K ≤ 4096`, overridable via `--max-belief-domain`) so
  accidental Cartesian explosions produce an explicit error rather than OOM.

#### Exact on-the-fly belief-set `BitSet<T>` tracking (`crates/spock_engine/src/`)

Backed by `safety_existsVar_iff_belief_nonempty`, `konig_lemma`, and
`beliefStep_stutter_idempotent` in `TemporalOps.lean`:

1. **Compact belief representation:**
   - Represent `B ⊆ T` as `BeliefSet`: inline `u64` for `K ≤ 64`, inline `[u64; 2]` for
     `K ≤ 128`, or `Box<[u64]>` (`ceil(K / 64)` words) for larger `K`.
2. **Hidden-step closure `close(s, B₀)` (`StutterReach`):**
   - To honor full TLA+ stuttering-closed `\EE` (automatically supporting stuttering
     variables alongside history and prophecy variables), close any raw belief set `B₀`
     under internal hidden-only steps `(s, x) → (s, x')` at fixed `s`:
     ```rust
     fn close(s: StateRef, mut b: BeliefSet) -> BeliefSet {
         let mut frontier = b.clone();
         while !frontier.is_empty() {
             let mut next = BeliefSet::empty(K);
             for x in frontier.iter_ones() {
                 for x_next in 0..K {
                     if !b.contains(x_next) && eval_step(s, x, s, x_next) {
                         next.insert(x_next);
                     }
                 }
             }
             b.union_with(&next);
             frontier = next;
         }
         b
     }
     ```
   - **Static fast path:** when `Step` syntactically requires `s' != s` (or when `eval_step`
     never enables hidden-only moves at `s`), `close` terminates in one pass or is elided
     completely (`safety_existsVarSync_iff_beliefSync_nonempty`).
   - **Stutter idempotence:** by `beliefStep_stutter_idempotent`, once `B` is closed at `s`,
     a visible stutter `s → s` maps `B` to `B` itself — **no synthetic stutter edges** are
     needed in BFS!
3. **BFS over `(user_state, B: BeliefSet)`:**
   - **Initial state `s₀`:**
     - `B₀_raw = { x ∈ 0..K | eval_init(s₀, x) }`
     - `B₀ = close(s₀, B₀_raw)`
     - If `B₀.is_empty()`, report `TemporalViolated` with 1-state trace `[s₀]`.
     - Enqueue `(s₀, B₀)`.
   - **Non-stuttering step `s → s'` from `(s, B)`:**
     - `B'_raw = { x' ∈ 0..K | ∃ x ∈ B, eval_step(s, x, s', x') }`
     - `B' = close(s', B'_raw)`
     - If `B'.is_empty()`, report `TemporalViolated` with the shortest concrete trace
       `s₀ → ... → s → s'`, attaching the last nonempty belief set `B` at `s` as diagnostic
       metadata so users see exactly which hidden values were still alive before the
       failing step.
     - Enqueue `(s', B')` unless already visited (or subsumed).
4. **Antichain subsumption optimization (exact):**
   - `beliefStep` is monotone in `B`: if `B₁ ⊆ B₂`, then `beliefStep(s, s', B₁) ⊆
     beliefStep(s, s', B₂)`.
   - Therefore, if `(s', B_prev)` was already visited at BFS depth `d_prev ≤ d_cur` with
     `B_prev ⊆ B'`, then `(s', B')` can never reach an empty belief set strictly faster than
     `(s', B_prev)` and can be pruned without losing soundness, completeness, or shortest
     counterexample depth!
   - Guardrail: cap total `(s, B)` product states (default `1_000_000`, matching RFD0012's
     past-product limit, overridable via `--max-distinct`); hitting the cap returns an error,
     never a false pass. User-state counts in the summary report still count distinct `s`.

#### Quantifier-free SMT BMC & k-induction for small-domain `exists_var` (`spock_smt`)

Checking `∀ σ ∈ M, ∃ χ, F(σ, χ)` directly in SMT would introduce quantifier alternation
(`∀∃`). Using the exact belief-set reduction over finite `T` (`|T| = K`, enabled when
`K ≤ 32` by default), `spock_smt` eliminates the existential quantifier completely:

- Introduce `K` Boolean variables `b_{t,0}, ..., b_{t,K-1}` at each step `t = 0..=depth`.
- Encode `b_{0,x}` as `Init(s_0, x)` (plus up to `K - 1` rounds of bounded transitive
  closure if hidden-only steps are possible; 0 rounds on the synchronous fast path).
- Encode `b_{t+1,x'} <=> OR_{x ∈ 0..K} (b_{t,x} ∧ Step(s_t, x, s_{t+1}, x'))` (plus closure).
- Violation at depth `k`: `Path(s_0..s_k) ∧ AND_{x ∈ 0..K} (¬b_{k,x})`.

This stays inside the **quantifier-free** theory (`QF_BV`/`QF_LIA`/`QF_UF`) and works for
both BMC (`spock check --symbolic`) and k-induction (`spock prove`, leaving `b_{0,x}`
constrained only to be nonempty `OR_x b_{0,x}` in the inductive step!).

### 3. Universal `forall_var x: T { F }` (Safety AND Liveness in Phase 1)

Backed by `forallVar_iff_product` in `TemporalOps.lean`:

- Checking `∀ σ ∈ (M, Fair), \AA x: T . F(σ, x)` is **exact** on the product system
  `M_prod` with state space `S × T`:
  - `Init_prod(s, x) := M.init(s)` for all `x ∈ T`.
  - `Next_prod((s, x), (s', x')) := (M.next(s, s') || s' == s)` for all `x' ∈ T`.
    - Crucially, explicit transitions `(s, x) → (s, x')` (`x' ≠ x`) are emitted so `x` can
      change during visible stuttering of `s`.
  - Every declared model fairness `weakly_fair(a)` / `strongly_fair(a)` lifts to `M_prod`
    with its change view restricted to the visible state `s` (or the user's original
    `changes` view on `s`), matching `hFairStut : StutterInv Fair` in `forallVar_iff_product`.
- Both safety properties (`always(P)`) and arbitrary LTL liveness properties (`eventually`,
  `leads_to`, `always(eventually(..))`) inside `forall_var x: T { F }` run directly on
  `M_prod` using the existing safety search and `crates/spock_engine/src/live.rs` GPVW Büchi
  engine!
- **Counterexample presentation:** traces and lassos on `M_prod` display both the visible
  `State` and the adversarial hidden-variable assignment `x = <val>` at each step.
- **SMT (`spock_smt`):** for safety `forall_var x: T { F }`, Skolemizing the outer universal
  quantifier simply adds a free SMT variable `x_t : T` at each BMC step `t` — zero
  bitvector blowup, supporting arbitrary finite `T` directly in BMC and k-induction!

## Phase 2 Implementation Design (General LTL)

### 1. Arbitrary LTL `guarantees(F, G)`

By `guarantees_eq_closures` in `TemporalOps.lean`, `F -+-> G ≡ C(F) -+-> C(G)` for **all**
LTL formulas `F` and `G` (including `eventually`, `leads_to`, nested `always`, and step
predicates). The following construction needs exact finite-prefix automata for
`C(F)` and `C(G)`.

For step predicates, two individually realizable edges need a common intermediate
valuation. For example, a step ending at `x = 1` cannot be followed by one that
requires `x = 0` at its start. Retain that endpoint, including hidden variables,
when computing live states. This is the product used in
`StepNBA.withValuation_prefix_iff`. The same obligation applies to the first step
after a nonempty prefix.

The [explicit checker](../../crates/spock_engine/src/temporal_ext/guarantees.rs)
uses truth tables over small finite domains. A potentially partial scalar
predicate earns a table only if evaluation succeeds on every required row.
Step tables skip identical endpoint pairs, which use the stutter rule.
The checker bounds the dense product at 2²² potential edges.

For state-only guards, all literals on one letter must agree on a single
valuation. Signed interval constraints handle integer comparisons, Boolean
fields, exclusions and orders between fields. Isolated remainder comparisons
with a positive literal divisor can use the attainable signed residues.

For steps on larger scalar domains, partition each field using the cuts from
both endpoints. Keep two representatives of every nonsingleton interval so
that a field can change without leaving its interval. Unread fields that can
vary contribute a single joint change bit. The construction requires that
step truth depends only on these intervals and which fields changed. For
example, it supports `x' != x`, while an arbitrary `x' > x` needs more
information. The observed prefix still runs on concrete valuations.

If a continuation remains unresolved, relaxed control liveness supplies
only an upper bound. An accepting suffix that stutters at the last observed
valuation can supply a lower bound using already evaluated predicates.
A pass requires every possible F prefix to have a witnessed G extension.
A failure requires a witnessed F prefix with no possible G extension.
Search continues past unresolved prefixes to find a decisive violation.
If a verdict still depends on one of them, the checker reports
`guarantees` as inconclusive and leaves the property unchecked.
The exact construction below applies when the bounds coincide.

1. **GPVW Büchi construction:** build generalized Büchi automata `A_F` and `A_G` for `F`
   and `G` using `crates/spock_engine/src/live/`'s existing tableau builder.
2. **Safety-closure pruning:**
   - Run Tarjan SCCs on `A_F` (and `A_G`) to find all accepting SCCs (SCCs containing a
     cycle that meets every acceptance set).
   - Compute backward reachability from accepting SCCs to identify the **live states**
     (states from which at least one accepting infinite run exists).
   - Delete all dead states and make every remaining state accepting. The resulting
     finite-word NFAs `N_F` and `N_G` accept **exactly** `Pref(F)` and `Pref(G)` — every
     finite word reaching a live state has an infinite accepting extension, and no dead
     state has one.
3. **NFA → DFA powerset determinization:**
   - Determinize `N_F → D_F` and `N_G → D_G` via on-the-fly subset construction (with
     optional offline Hopcroft minimization when the NFA has few states).
   - Accepting states of `D_F` / `D_G` are all **nonempty** subsets of live NFA states.
4. **On-the-fly safety monitor in BFS:**
   - Explore `(s, q_F ∈ D_F, q_G ∈ D_G)`:
     - Initial violation: `D_F` has a nonempty initial subset (`PrefExt F σ 0`) and
       `q_G(s₀) = ∅` (`¬PrefExt G σ 1`).
     - Step violation on `s → s'`: `q_F != ∅` before the step and `q_G' = ∅` after the step.
   - Note that Phase 1's 1-bit `env_ok` monitor is the exact specialization where `D_F` and
     `D_G` have two states (`{ok, ∅}`).
   - Complexity guardrails: cap powerset DFA states (e.g., `65_536` states) with an explicit
     diagnostic if an adversarial LTL formula triggers exponential subset blowup.

### 2. Liveness inside `exists_var x: T { F }`

Checking `M ⊨ \EE x: T . F` for arbitrary LTL `F` (e.g., an abstract refinement spec with
`weakly_fair` / `strongly_fair` conjuncts) reduces to checking language emptiness of:

```text
L(M, Fair_M)  ∩  compl( π_S( L(A_F) ) )  =  ∅
```

1. **NBA construction and stuttering-closed projection (`π_S`):**
   - Build a Büchi automaton `A_F` for `F` over `(S × T)` using `live.rs`'s tableau
     construction (converting generalized Büchi to standard NBA via a counter over
     acceptance sets).
   - Project out `T` by moving `x ∈ T` into the automaton control state `(q, x)` and
     saturating hidden-only transitions `(s, x) → (s, x')` (closing ε-paths while tracking
     whether an accepting state was visited along the hidden path!).
   - This yields an NBA `B_proj` over visible states `S` accepting **precisely**
     `{ σ | existsVar F σ }`.
2. **Büchi complementation (`compl(B_proj)`):**
   - **Weak/obligation fast path:** detect when every SCC of `B_proj` is either wholly
     accepting or wholly rejecting (true for safety, guarantee, persistence, and recurrence
     properties common in refinements). Complement via **Miyano–Hayashi breakpoint
     construction** `(S_all, S_wait)` (`O(3^n)` states, deterministic on safety).
   - **General NBA complementation:** for non-weak `B_proj` (such as abstract fairness
     `□◇P` inside `\EE`), complement via **Schewe's tight rank-based construction** (with
     odd-rank pruning and simulation-based subsumption) or **Safra–Piterman determinization
     to a Parity automaton** followed by shifting parity priorities by `+1`.
3. **Fair-cycle emptiness in `live.rs`:**
   - Intersect `M` (with `Fair_M`) with `compl(B_proj)` and run `live.rs`'s existing
     Tarjan + Emerson–Lei fair-cycle search. Any accepting fair lasso is a concrete
     counterexample behavior of `M` for which **no** hidden trace `χ : Nat → T` satisfies
     `F`!
   - Guardrails: enforce an explicit state budget on `compl(B_proj)` (returning an error,
     never an unsound pass, if exceeded).

## `spock_migrate` Import and Export

### TLA+ Import (`crates/spock_migrate/src/`)

1. **`ast.rs`:**
   - Add `InfixOp::Guarantees` (for `-+->`).
   - Add `ExprKind::TemporalQuant { kind: QuantKind, vars: Vec<String>, body: Box<Expr> }`
     so `\EE` / `\AA` are never conflated with first-order `UnboundedQuant`.
2. **`parse.rs`:**
   - In `"bound_infix_op"` (`parse.rs:2041`), map tree-sitter-tlaplus's `"plus_arrow"`
     (`-+->`) to `InfixOp::Guarantees` instead of falling through to
     `sanitize_custom_op_name`.
   - In `"unbounded_quantification"` (`parse.rs:2177`), dispatch `"temporal_exists"` and
     `"temporal_forall"` to `ExprKind::TemporalQuant` rather than `UnboundedQuant`.
3. **`infer.rs`:**
   - Infer each temporally-quantified variable's finite Spock type `T` from type conjuncts
     inside `body` (e.g., `x \in S`, `TypeOK`), `ASSUME`, and `.cfg` constants. If no finite
     domain can be inferred, emit a clear migration warning with a placeholder type comment.
   - Track temporal variables in scope so primed occurrences `x'` inside action predicates
     lower to `after(x)` rather than `next.x`.
4. **`emit.rs`:**
   - Emit `InfixOp::Guarantees(f, g)` as `guarantees(f, g)`.
   - Emit `TemporalQuant { Exists, .. }` as `exists_var x: T { .. }` and
     `TemporalQuant { Forall, .. }` as `forall_var x: T { .. }`.
   - Recognize the common refinement pattern `\EE h : H!Spec` where `H` is an `INSTANCE`
     and emit `refines = [h::main via State::as_h hiding h: T]` when `H`'s visible fields
     have a direct substitution.

### TLA+ Export (`crates/spock_migrate/src/export/tla.rs`)

- `guarantees(F, G)` exports to `(F) -+-> (G)`.
- `exists_var x: T { F }` exports to `\EE x : (x \in T /\ [](x' \in T) /\ F)` (preserving
  Spock's finite type constraint in untyped TLA+).
- `forall_var x: T { F }` exports to `\AA x : (x \in T /\ [](x' \in T) => F)`.
- `refines = [abs::main via f hiding x: T]` exports to an `INSTANCE abs WITH ...` property
  wrapped in `\EE x : (x \in T /\ [](x' \in T) /\ abs!Spec)`.

## Drawbacks and Trade-offs

- **Worst-case powerset blowup for `exists_var`:** tracking `BitSet<T>` over `(s, B)` has
  worst-case `|S| · 2^{|T|}` product states (inherent to nondeterministic-to-deterministic
  subset construction). In practice, history and prophecy variables usually collapse to
  singleton or small belief sets rapidly, and antichain subsumption prunes dominated
  beliefs; explicit domain and product-state caps prevent runaway memory usage.
- **No direct TLC oracle for `-+->` or `\EE`/`\AA`:** TLC does not implement either
  operator, so conformance relies on Lean 4 mechanization, augmented-state refinement
  cross-checks against TLC, and brute-force finite-model differential fuzzing.
- **Phase 2 Büchi complementation cost:** general LTL liveness inside `exists_var` can be
  exponential in the automaton size; isolating Phase 1 (fast safety + universal liveness)
  ensures the 95% case pays zero complementation cost.

## Rationale and Alternatives

- **Manual auxiliary fields in `State` (status quo):** Works for history variables (RFD0005),
  but pollutes concrete specs, breaks separation of concerns, and cannot check prophecy
  variables without manual rewriting.
- **Synchronous-only `\EE` (without `StutterReach` closure):** Simpler belief step, but
  violates TLA+'s stuttering-invariance principle and fails on stuttering-variable
  refinements like `LockHS`. Closing under `StutterReach` is cheap (O(1) fast path when
  no hidden-only step exists) and proved exact in `safety_existsVar_iff_belief_nonempty`.
- **Quantified SMT (`∀∃`) for `exists_var`:** Z3/cvc5 quantifier instantiation is fragile
  and often returns `unknown` on inductive steps. Bitvector belief-set unrolling stays
  quantifier-free and gives exact shortest counterexamples for small finite `T`.
- **Infix `-+->` token in Spock source:** Adds lexer/precedence complexity and diverges
  from Spock's existing `leads_to(p, q)` / `since(p, q)` functional style.

## Verification and Testing Plan

### 1. Lean 4 Formalization (Complete)

[`formal/TypedTLA/TypedTLA/TemporalOps.lean`](../../formal/TypedTLA/TypedTLA/TemporalOps.lean)
mechanizes and verifies (zero `sorry`, standard axioms only):

- `stutterEquiv_iff_canon_eq`: canonical stutter-free characterization (`♮σ`) and
  equivalence-relation laws for `StutterEquiv`.
- `safetyClosure_extensive`, `safetyClosure_idempotent`, `guarantees_isSafety`,
  `guarantees_eq_closures`, `guarantees_implies_closure_imp`, `guarantees_composition`,
  `guarantees_stutter_invariant`.
- `safetySpec_with_inv_iff`, `safetySpec_isSafety`, `envOk_stutter_step`,
  `safety_guarantees_iff_monitor`, `safety_guarantees_iff_monitor_nonempty`,
  `guarantees_strict_vs_imp_witness`.
- `existsVar_stutter_invariant`, `forallVar_stutter_invariant`,
  `forallVar_iff_neg_existsVar_neg`.
- `konig_lemma`, `safety_existsVarSync_iff_beliefSync_nonempty`,
  `beliefStep_stutter_idempotent`, `beliefAt_stutterRefines`,
  `safety_existsVar_iff_belief_nonempty`, `prophecy_existsVar_witness`.
- `forallVar_iff_product`, `forallVarSync_iff_product`.

### 2. Frontend & IR Tests (`spock_syntax`, `spock_types`, `spock_ir`)

- Parser & formatter idempotence tests for `guarantees(F, G)`, `exists_var x: T { F }`,
  `forall_var x: T { F }`, `after(x)`, and `refines = [s via f hiding x: T]`.
- Contextual-identifier regression tests verifying `guarantees`, `exists_var`,
  `forall_var`, `after`, and `hiding` still parse as ordinary variable/function names.
- Typechecking & `Program::validate` negative tests: infinite/untyped `exists_var` domain,
  `after(x)` in a state predicate, `after(c)` on a rigid binder, untimed step predicate,
  forbidden nesting with `Branch`/`Probability`/`Past`, symmetry/view refusal.

### 3. Engine & Backend Differential Tests (`spock_engine`)

Run all tests on both native machine code and `SPOCK_VM=1`, with 1 and 4 workers, plus
`tests/backends.rs` and `redteam/engine/{backend_diff,workers_diff,trace_roundtrip}.py`:

- **`guarantees` suite:**
  - Passes when `M` survives one step past `E`'s failure (even if `M` fails on the next step).
  - Fails on simultaneous `E` and `M` violation (`guarantees_strict_vs_imp_witness` litmus).
  - Fails at depth 0 when `InitE` is satisfiable and `InitM(s₀)` fails even though `InitE(s₀)` is false.
  - Passes vacuously when `InitE` is unsatisfiable (`false -+-> G`).
  - Mutual assume-guarantee composition pair (`E -+-> M` and `M -+-> E`).
  - Stuttering invariance (explicit self-loops do not alter verdict or trace).
- **`exists_var` suite:**
  - History-variable refinement (e.g., `LockHS` / consensus witness without modifying `State`).
  - Finite-domain prophecy refinement (`prophecy_existsVar_witness` spec where no state-only
    refinement mapping exists).
  - Stuttering-variable refinement (abstract takes 2 hidden steps per concrete step,
    exercising `StutterReach` closure).
  - Shortest violation depth and belief-set diagnostic reporting when belief becomes empty.
  - Multi-binder hiding (`exists_var a: Bool, b: 0..=2 { .. }` and `refines .. hiding (..)`).
  - Exactness check comparing naive `(s, B)` BFS against antichain-pruned BFS.
- **`forall_var` suite:**
  - Safety and liveness (`eventually`, `leads_to`) under weak and strong fairness of `M`.
  - Adversarial hidden change during visible stutter (`(s, x) → (s, x')` catching bugs missed
    by synchronous-only product).
  - Exact duality check against `exists_var` on small finite safety models.

### 4. SMT & Migration Tests (`spock_smt`, `spock_migrate`, `spock_oracle`)

- `spock_smt`: compare `spock check --symbolic` and `spock prove` against `spock check` on
  `guarantees`, small-domain `exists_var`, and `forall_var` models (`spock_oracle --smt`
  verifying soundness and exact shortest counterexample depth on both `z3` and `cvc5`).
- `spock_migrate`: TLA+ parse → Spock emit → TLA+ export roundtrip tests for `-+->`, `\EE`,
  and `\AA`, including specs from `tlaplus/Examples` that use `\EE` for variable hiding.
- **Reference oracle fuzzing (`redteam/`):**
  - Augmented-state TLC parity: for history/stuttering specs, confirm `spock check` on
    `refines .. hiding` matches TLC's verdict on the manually-augmented TLA+ spec.
  - Brute-force finite-model fuzzer: generate random small transition systems (`|S| ≤ 6`,
    `|T| ≤ 4`), evaluate `MonitorHolds`, `beliefAt`, and `forallVar` directly against the
    mathematical definitions, and diff against `spock check` and `SPOCK_VM=1`.
  - Baseline non-regression: run `spock_oracle --baseline ~/.cache/spock/spock-<sha>` to
    confirm zero answer changes on existing `specs/pairs.json` models.

## References

- M. Abadi and L. Lamport, *The Existence of Refinement Mappings*, Theoretical Computer
  Science 82(2):253–284, 1991.
- M. Abadi and L. Lamport, *Conjoining Specifications*, ACM TOPLAS 17(3):507–535, 1995.
- L. Lamport, *Specifying Systems*, Chapter 10 & §16.2.4, Addison-Wesley, 2002.
- S. Miyano and T. Hayashi, *Alternating Finite Automata on ω-Words*, Theoretical Computer
  Science 32(3):321–330, 1984.
- S. Schewe, *Büchi Complementation Revisited*, STACS 2009.
- RFD0005 (`refinement`), RFD0006 (`liveness`), RFD0009 (`contracts-and-proofs`),
  RFD0012 (`branching-properties`).
