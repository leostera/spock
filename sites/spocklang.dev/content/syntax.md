# Spock Syntax Reference

> **`spock skill`** prints the full coding-agent guide (`skills/spock/SKILL.md`). This document is the exhaustive `.spock` language and syntax reference for Spock **0.22.0**.
>
> Related guides: [Install](install.md) · [Migrating from TLA+](migrate_from_tla.md) · [Migrating from Quint](migrate_from_quint.md) · [Version Migration](migration.md) · [Semantic Diff](diff.md)

## Table of Contents

1. [Program Shape & Rooted Imports (`use`)](#1-program-shape--rooted-imports-use)
2. [Declarations & Types](#2-declarations--types)
   - [Primitive & Numeric Types](#primitive--numeric-types)
   - [Collection, Tuple, Option & Result Types](#collection-tuple-option--result-types)
   - [Atoms, Variants, Aliases & Structs](#atoms-variants-aliases--structs)
   - [Ghost Fields (`#field`)](#ghost-fields-field)
   - [Constants (`const`)](#constants-const)
   - [Generics (`<T>`)](#generics-t)
   - [Traits & Opaque `any Trait` Fields](#traits--opaque-any-trait-fields)
   - [Actors & Configurable Mailboxes](#actors--configurable-mailboxes)
3. [Functions, Actions & Contracts](#3-functions-actions--contracts)
   - [Pure Functions (`fn`) & Closures](#pure-functions-fn--closures)
   - [Actions (`action`) & Step Statements](#actions-action--step-statements)
   - [Type Refinements (`where`) & Contracts (`requires` / `ensures`)](#type-refinements-where--contracts-requires--ensures)
4. [Expressions & Operators](#4-expressions--operators)
   - [Precedence & Associativity](#precedence--associativity)
   - [Arithmetic, Bitwise & Comparisons](#arithmetic-bitwise--comparisons)
   - [Boolean Logic & Quantifiers](#boolean-logic--quantifiers)
   - [Sets, Maps, Sequences & Relations](#sets-maps-sequences--relations)
   - [Tuples, Structs, Options, Results & Control Flow](#tuples-structs-options-results--control-flow)
   - [Evaluation Errors & Value Ordering](#evaluation-errors--value-ordering)
5. [Properties, Temporal Logics & Fairness](#5-properties-temporal-logics--fairness)
   - [Invariants & Step Properties](#invariants--step-properties)
   - [LTL Temporal Properties](#ltl-temporal-properties)
   - [Assume–Guarantee & Temporal Hiding](#assumeguarantee--temporal-hiding)
   - [Branching Time & Step-Bounded Properties](#branching-time--step-bounded-properties)
   - [Past-Time History Properties](#past-time-history-properties)
   - [Qualitative MDP Probability](#qualitative-mdp-probability)
   - [Fairness, Symmetry & Views](#fairness-symmetry--views)
6. [Models, `spec`, Refinement & `expect`](#6-models-spec-refinement--expect)
   - [Model Settings](#model-settings)
   - [`expect` Grammar](#expect-grammar)
   - [Bounds, Checking Modes & Exit Codes](#bounds-checking-modes--exit-codes)
7. [Implementation Testing (`test name { .. }`)](#7-implementation-testing-test-name---)
8. [Formatting, Configuration, Editors, Lint & MCP](#8-formatting-configuration-editors-lint--mcp)
9. [Mistakes to Avoid](#9-mistakes-to-avoid)

---

## 1. Program Shape & Rooted Imports (`use`)

A `.spock` file is a sequence of top-level items in any order: `use`, `const`, `type`, `struct`, `trait`, `impl`, `actor`, `fn`, `spec fn`, `action`, `spec`, `model`, and `test`.

- **Comments:** `// line comment` and `/* block comment */`.
- **Keywords (25 reserved):** `action`, `all`, `any`, `as`, `choose`, `const`, `else`, `exists`, `false`, `fn`, `for`, `if`, `impl`, `in`, `let`, `match`, `model`, `require`, `self`, `spec`, `struct`, `trait`, `true`, `type`, `use`.
- **Contextual keywords:** `actor`, `test`, `where`, `requires`, `ensures`, `via`, `hiding`, `random`, `exists_var`, `forall_var`, `within` are recognized only in their syntactic positions and remain ordinary identifiers elsewhere.

### Rooted module imports (`use`)

`use` resolves module paths from **one fixed source root**, never relative to the importing file (RFD0020):

- **Default root:** the nearest enclosing directory named `spec`, otherwise the entry file's directory.
- **Override:** `--root DIR` on `check`, `prove`, `test`, `trace`, and `lint` (when no paths are given to a suite command, `--root DIR` also selects `DIR`).
- **Path syntax:** `::`-separated identifiers with an implicit `.spock` suffix. Leading `::`, `/`, `.`, `..`, escaping symlinks, and import cycles are rejected. Diamond imports of parameter-free modules are shared.

```spock
// Module import: items are referenced as `counter::State`, `counter::State::init`
use lib::counter;

// Module import with alias: `c::State`
use lib::counter as c;

// Parameterized module import (instantiates abstract types/consts of the imported file)
use lib::channel as chan {
    type Data = Msg;
    const CAPACITY = 4;
}

// Selective item imports (activates only the named structs' trait impls for model expansion)
use base::net::Rpc;
use base::net::{Rpc, GoodRpc as G};

// Glob import
use base::net::*;
```

---

## 2. Declarations & Types

Every declaration writes explicit types: struct fields, constants, and the parameters and return type of every `fn` and `action`. `let` infers its type from its initializer; empty `{}`, `[]`, and `None` require type context (an annotation, field, parameter, return type, or the other branch of an `if`).

### Primitive & Numeric Types

| Type | Values & Semantics |
| --- | --- |
| `Bool` | `true`, `false` |
| `Int` | 64-bit signed integer in `spock check` (overflow is an error); unbounded integer in `spock prove` and `--symbolic` |
| `Nat` | Nonnegative integer `0, 1, 2, …`; unbounded in SMT, checked `i64` on CPU (negative values are errors, never clamped or wrapped). Packed GPU lowering declines `Nat` and falls back to CPU |
| `lo..hi`, `lo..=hi` | Integer range with constant bounds (`lo..hi` excludes `hi`; `lo..=hi` includes `hi`). Checked on every reachable state like TLA+ `TypeOK` |
| `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64` | Nominal fixed-width integers with explicit suffixes: `255u8`, `-128i8`, `18446744073709551615u64`. Checked arithmetic by default; explicit `.to_u8()`, `.to_int()`, etc. CPU & SMT supported; packed GPU falls back to CPU |
| `f8`, `f16`, `f32`, `f64` | IEEE-754 sized floating-point numbers (`1.5f32`, `1e-3f64`, `0f8`) |
| `Rational` | Exact rational numbers (`Rational::new(1, 3)`, `n.to_rational()`, decimal literals when typed `Rational`, linear SMT `LIRA`) |
| `Char` | Unicode scalar literal (`'a'`, `'🖖'`, `'\u{1F596}'`) |
| `String` | UTF-8 string literal (`"hello 🖖"`) |

`Nat` arithmetic rules: `+`, `*`, `/`, and `%` on two `Nat` values return `Nat`; `-` and unary `-` return `Int`. Crossing `Int` into `Nat` (including `.to_nat()`) checks nonnegativity and errors on negative values. `.len()` always returns `Int`. Do not enumerate all of `Nat` or a full fixed-width type in a binder; bind over a finite range or set.

### Collection, Tuple, Option & Result Types

| Type | Values & Notes |
| --- | --- |
| `Set<T>` | Finite set of `T` |
| `Map<K, V>` | Finite partial map from `K` to `V` |
| `Seq<T>` | Finite sequence of `T`, **indexed from 0** |
| `(A, B, ...)` | Fixed-length tuple; unit is `()` |
| `Option<T>` | Built-in `None` or `Some(x)` |
| `Result<T, E>` | Built-in `Ok(x)` or `Err(e)` (supports `?` propagation) |
| `fn(A, B) -> R` | First-class pure function type |

### Atoms, Variants, Aliases & Structs

```spock
// Open atom type (each model supplies a finite set of atoms, or leaves it abstract for `prove`)
type Worker;

// Type alias (including range types and refined aliases)
type Job = 0..JOBS;
type Balance = Int where self >= 0;

// Tagged sum / enum (unit, positional payload, or named-field payload)
type Status =
    | Idle
    | Busy(Job)
    | Wait { since: Int }

// Struct (the model's state type is the struct returned by `init`)
struct State {
    todo: Set<Job>,
    status: Map<Worker, Status>,
    done: Set<Job>,
}
```

- **Atoms** compare only for equality (`==`, `!=`) and have a fixed declaration order within a model. A spec cannot directly name a model's atoms (e.g., `w1`), though a model can assign an atom to a `const`.
- **Variant constructors** may be written bare (`Idle`, `Busy(j)`) when unique in the file or determined by the expected type, and qualified (`Status::Idle`) otherwise.
- **Range checks on fields:** Any state field whose type includes a range (directly or nested inside collections/structs/variants) is checked on every reachable state; a violation reports `State.field: lo..hi`.

### Ghost Fields (`#field`)

Prefix a `State` field with `#` to mark it as **ghost state** for proof/invariant bookkeeping:

```spock
struct State {
    balance: Int,
    #total_deposited: Int,
}
```

Ghost fields are statically checked for non-interference (actions cannot branch or guard on ghost fields to alter non-ghost state), evolve automatically during `spock trace` without needing to appear in logged observations, and are erased by Cone-of-Influence (COI) when no invariant reads them.

### Constants (`const`)

```spock
const N: Nat;                  // abstract: bound per model (or left abstract for `spock prove`)
const LAST: Int = N - 1;       // derived: may call pure functions
```

### Generics (`<T>`)

`type` (aliases and variants), `struct`, `trait`, `impl`, `any Trait<..>`, and `fn` accept explicit type parameters:

```spock
type Res<T, E> =
    | Ok(T)
    | Err(E)

struct Pair<A, B> {
    first: A,
    second: B,
}

fn identity<T>(x: T) -> T {
    x
}
```

- Type/struct/trait generics monomorphize explicitly — supply turbofish arguments when constructing associated items (`Res::<Int, Err>::Ok(1)`, `Net::<Node, Msg>::init()`) or annotate the binding (`let net: any Net<Node, Msg> = Net::init();`).
- Generic `fn` calls support bidirectional type inference.
- Pin generic traits in a model with `type Net<Node, Msg> = GoodNet<Node, Msg>;` (or short `type Net<Node, Msg> = GoodNet;`).

### Traits & Opaque `any Trait` Fields

```spock
trait Net {
    action init() -> Self;
    fn pending(&self) -> Int;
    spec fn in_flight(&self) -> Set<Msg>;
    action send(self, m: Msg) -> (Self, Ack);
}

impl Net for GoodNet {
    // ...
}

struct State {
    net: any Net,
}
```

- Actions on `State` may call only methods declared on the trait (`spec fn` is callable only in invariants/properties, not actions).
- `self` consumes the opaque handle **linearly** (the returned handle must be placed back into `State`, and `require` is forbidden after consuming `self`), while `&self` borrows read-only.
- If a model leaves `Net` unpinned, Spock expands the model automatically across every `impl Net` in scope (`m[Net=GoodNet]`, `m[Net=LossyNet]`), or pin one with `type Net = GoodNet;`.

### Actors & Configurable Mailboxes

Contextual `actor` declarations (RFD0026) desugar to standard structs and actions before type checking:

```spock
actor ResourceManager(RMState) {
    init() { RMState { phase: Working } }
    done(self) { self.phase == RMCommitted || self.phase == RMAborted }
    loop(self) {
        if self.phase == Working {
            send(tm, Prepared(&self));
            RMState { phase: Prepared }
        } else {
            receive {
                Commit => RMState { phase: RMCommitted },
                Abort => RMState { phase: RMAborted },
            }
        }
    }
}

struct TwoPhase {
    tm: TM,
    rms: Map<RM, ResourceManager>,
}
```

- `self` is local actor state; `&self` is the actor's address/PID in a `Map<Id, Actor>` pool; `send(self, msg)` self-sends; `send(target, Msg(..))` and `send_all(Id, Msg(..))` are structurally checked against the receiver's `receive` arms.
- Composing actors in a struct `S` synthesizes `S::init`, `S::next`, and `S::done` (auto-wired to `terminal` when any actor defines `done(self)`).
- Configure per-model transport with `mailbox = [...]` (default `[Ordered, RepeatsAllowed, Ephemeral]`):
  - Ordering: `Ordered` (FIFO), `Selective` (oldest-matching), `Unordered`
  - Multiplicity: `RepeatsAllowed`, `Deduplicated`
  - Durability: `Ephemeral`, `Durable`
  - Capacity (optional): `Cap(N)`
- Inject network/node faults per model with `faults = [drop, duplicate, reorder, crash]` (automatically marked `hidden` for `spock trace`).

---

## 3. Functions, Actions & Contracts

Methods live inside `impl State { ... }` and are referenced as `State::name`. A method's first parameter is `self` (or `&self` on traits).

### Pure Functions (`fn`) & Closures

```spock
fn sum(s: Seq<Int>) -> Int {
    if s.len() == 0 { 0 } else { s.head() + sum(s.tail()) }
}
```

- Pure `fn`s may be recursive (runtime recursion limit: 100,000 calls) and cannot call actions except inside `enabled(..)` and `steps_to(..)`.
- **Closures** use `fn(...) { ... }` syntax (the sole closure syntax since 0.17.0; legacy `|...|` closures are rejected):

```spock
fn(s: State) { s.done.len() == JOBS }
fn(s: State, next: State) { next.x >= s.x }
xs.map(fn(x) { let y = x + 1; y * 2 })
fn() { default_val() }
```

### Actions (`action`) & Step Statements

```spock
impl State {
    action init() -> State {
        State { todo: 0..JOBS, status: { w -> Idle for w: Worker }, done: {} }
    }

    action take(self, w: Worker) -> State {
        require self.status[w] == Idle;
        let j = one_of(self.todo);
        Self { ..self, todo: self.todo - {j}, status: self.status.update(w, Busy(j)) }
    }

    action finish(self, w: Worker) -> State {
        require let Busy(j) = self.status[w];
        Self { ..self, status: self.status.update(w, Idle), done: self.done | {j} }
    }

    action next(self) -> State {
        any w: Worker { self.take(w), self.finish(w) }
    }
}
```

- **Initial vs step vs helper actions:** `init` takes no `self` and returns `State`. `next` takes `self` and returns `State`. Helper actions may return any type (e.g., `action coin_flip() -> Bool`, `action send(self, m: Msg) -> (Self, Ack)`) and bind via `let pat = act(..);`. Actions cannot be recursive.
- **`require cond;`** disables the branch when `cond` is false (no successor produced).
- **`require let Pat = expr;`** disables the branch if `expr` does not match `Pat`; otherwise binds `Pat`'s variables. Irrefutable patterns are rejected (use `let`).
- **`let x = one_of(set);`** nondeterministically branches once per element of `set` (empty set = no successor).
- **`let s = self.sub_action(..);`** branches once for each successor of `sub_action`.
- **`any` step choice:**
  - `any { self.a(), self.b() }` — union of successors from either arm.
  - `any p: Proc { self.a(p) }` — union over every `p: Proc`.
  - `any p: Proc { self.a(p), self.b(p) }` — multi-arm binder: every arm, for every binding, evaluated from the same state (statements inside one arm stay local to that arm).
  - `any` is **only for steps**. For Boolean existential quantification, write `exists`.
- **Control flow in actions:** `if cond { step1 } else if cond2 { step2 } else { step3 }` and `match expr { Pat => step, ... }` may contain step statements in each branch.
- **Step naming:** A step is named after the **innermost action** reached in tail position on `self` (including `let s = self.helper(x); s`). To preserve a public action name while sharing state updates, place shared updates in a pure `fn(self, ...) -> State` and call it from the public `action`.

### Type Refinements (`where`) & Contracts (`requires` / `ensures`)

Spock checks type refinements and contracts during explicit search, `--symbolic`, and `spock prove` (RFD0009):

```spock
type Balance = Int where self >= 0;

struct Account {
    balance: Int where balance >= 0,
    limit: Int,
} where self.balance <= self.limit

fn debit(balance: Balance, amount: Int) -> Balance
    requires amount >= 0
    requires amount <= balance
    ensures result == balance - amount
{
    balance - amount
}

impl State {
    action pay(self, amount: Int) -> State
        requires amount > 0
        ensures result.balance < self.balance
    {
        require self.balance >= amount;
        Self { ..self, balance: debit(self.balance, amount) }
    }
}
```

- **Refinement invariants:** `type Balance = Int where self >= 0;`, field `where`, and struct `where` automatically generate checked invariants (e.g., `where State.balance`, `where State.limit (Balance)`, `where State`).
- **Preconditions (`requires`) vs guards (`require`):** `requires` is a strict contract checked on entry — violating it is a contract failure (raw exit `12`, matchable with `expect = contract(State::pay)`). `require` inside an action body is a step guard that simply disables the step without failing.
- **Postconditions (`ensures`):** Bind the returned value as `result` while keeping `self` and parameters bound to the original inputs. Disabled action branches do not run postconditions.
- Models with contracts fall back from GPU to CPU so diagnostics are preserved.

---

## 4. Expressions & Operators

### Precedence & Associativity

From lowest precedence (1) to highest (12):

| Level | Operators | Associativity | Category |
| --- | --- | --- | --- |
| 1 | `==>` | Right | Logical implication |
| 2 | `\|\|` | Left | Short-circuit logical OR |
| 3 | `&&` | Left | Short-circuit logical AND |
| 4 | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in` | None (no chaining) | Equality, order, subset, membership |
| 5 | `\|` | Left | Set union / bitwise OR |
| 6 | `^` | Left | Bitwise XOR |
| 7 | `&` | Left | Set intersection / bitwise AND |
| 8 | `..`, `..=` | None (no chaining) | Integer ranges |
| 9 | `<<`, `>>` | Left | Bit shifts (adjacent tokens only) |
| 10 | `+`, `-`, `++` | Left | Add, subtract / set difference, seq concat |
| 11 | `*`, `/`, `%` | Left | Multiply, divide, remainder |
| 12 | `!`, `-` | Prefix | Logical/bitwise NOT, unary negation |
| Postfix | `.field`, `.0`, `.method(..)`, `[i]`, `(args)`, `?` | Left | Field/tuple access, call, index, try |

Comparisons (`a < b < c`) and ranges do not chain; add parentheses.

### Arithmetic, Bitwise & Comparisons

- **`Int` / `Nat`:** `+`, `-`, `*`, `/`, `%`. Division truncates toward zero. Overflow in `spock check` is an evaluation error; `/` and `%` fail on division by `0` and on signed `i64::MIN / -1` or `i64::MIN % -1`.
- **Fixed-width (`u8`..`u64`, `i8`..`i64`):** Operands must have the same width and signedness. Default `+`, `-`, `*` check overflow; `.wrapping_add`, `.wrapping_sub`, `.wrapping_mul`, `.wrapping_shl`, `.wrapping_shr` wrap modulo 2^n; `.saturating_add`, `.saturating_sub`, `.saturating_mul` clamp to bounds. Bitwise `!`, `&`, `|`, `^`, `<<`, `>>` preserve width (shifts check shift count; signed `>>` sign-extends). Convert explicitly with `.to_u8()`, `.to_i16()`, `.to_int()`, etc.
- **`Rational`:** `Rational::new(num, den)`, `n.to_rational()`, exact `+`, `-`, `*`, `/`, comparisons.
- **Comparisons:** `==` and `!=` work on any type. `<`, `<=`, `>`, `>=` compare numbers; on sets, `<=` is subset.

### Boolean Logic & Quantifiers

- `a && b`, `a || b`, `a ==> b` short-circuit (so `i < s.len() && s[i] == x` never indexes out of bounds).
- `!a` is Boolean negation.
- **Quantifiers:**
  - `all x in s { p }` / `all x: T { p }` — universal quantification (`Bool`).
  - `exists x in s { p }` / `exists x: T { p }` — existential quantification (`Bool`).
  - Multiple binders and tuple destructuring: `all (k, v) in pairs, w: Worker { p }`.
- **Deterministic choice:** `choose x in s { p }` / `choose x: T { p }` returns the **least** `x` (in Spock's value ordering) satisfying `p`; fails with an evaluation error if no element satisfies `p`.

### Sets, Maps, Sequences & Relations

| Category | Syntax & Methods |
| --- | --- |
| **Sets** | `{a, b}`, `{}`, `0..N`, `1..=N`, comprehension `{ f(x) for x in s if p(x) }`, `x in s`, `s \| t` (union), `s & t` (intersection), `s - t` (difference), `s <= t` (subset), `s.len()`, `s.is_empty()`, `s.subsets()`, `s.min()`, `s.max()` (**integers only**) |
| **Maps** | `{a -> 1, b -> 2}`, `{ k -> v for k in s }`, `{ (a, b) -> 0 for a: A, b: B }`, `maps(s, t)` (all total maps from set `s` to set `t`), `m[k]` (errors if missing), `m.keys()`, `m.len()`, `m.is_empty()`, `m.update(k, v)` (insert or replace), `m.remove(k)` (no-op if absent) |
| **Sequences** | `[a, b]`, `[]`, `s[i]` (**0-based**; errors if out of bounds), `s ++ t`, `s.push(x)`, `s.head()`, `s.tail()`, `s.slice(i, j)` (`0 <= i <= j <= s.len()`), `s.update(i, v)` (in-bounds replace), `s.len()`, `s.is_empty()`. **No sequence comprehension.** |
| **Relations** (`Set<(A, B)>` / `Set<(A, A)>`) | `r.domain()`, `r.range()`, `r.transpose()`, `r.join(r2)`, `r.closure()`, `r.rclosure()`, `r.reachable(start)` |
| **HOF combinators** | `.map(f)`, `.filter(p)`, `.fold(init, f)`, `.flat_map(f)`, `.find(p)`, `.any(p)`, `.all(p)`, `.count(p)`, `.map_values(f)` (maps), `.and_then(f)`, `.map_err(f)` (`Option`/`Result`) |
| **Action inspection** (in `fn`s) | `enabled(self.a(x))` (true iff `a(x)` has a successor), `steps_to(self.a(x), next)` (true iff `next` is a successor of `a(x)`) |

Notes on binders and maps:
- A binder over a type `exists m: Map<K, V>` ranges over maps with *any* subset of keys; use `maps(S, T)` for total maps with exact domain `S`.
- A later binder's domain cannot reference names bound by an earlier binder in the same binder list.
- Empty `lo..hi` (`hi <= lo`) and `lo..=hi` (`hi < lo`) evaluate to `{}`.

### Tuples, Structs, Options, Results & Control Flow

- **Tuples:** `(a, b)`, indexed with `t.0`, `t.1`, or destructured with `let (a, b) = t;`.
- **Struct construction & update:**
  ```spock
  State { x: 0, y: 1 }
  Self { ..self, x: self.x + 1, y }    // `..base` comes first; shorthand `y` means `y: y`
  let State { x, #ghost, .. } = self;  // struct destructuring
  ```
  Nested update is an update inside an update: `self.n.update(k, N { ..self.n[k], f: 2 })`.
- **Option & Result:** `Some(v)` / `None`, `Ok(v)` / `Err(e)`, `?` propagates `Err(e)` out of a `fn` returning `Result<_, E>`.
- **Conditionals:** `if cond { a } else if cond2 { b } else { c }`.
- **Pattern matching:** `match` must be exhaustive and supports guards (`Pat if cond => expr`):
  ```spock
  match self.status[w] {
      Idle => 0,
      Busy(j) if j > 0 => j,
      Busy(_) => 1,
      Wait { since } => since,
  }
  ```
  - Braces after `=>` start a block, so wrap set or map literals in parentheses: `None => ({})`.
  - Wrap a struct literal used as the condition of `if` or scrutinee of `match` in parentheses.
- **Underscore `_`:** `_` is a wildcard in patterns and bindings (`Busy(_)`, `let (_, b) = t;`). As a *value*, `_` is valid **only in text traces** (meaning an unobserved/unknown value), never in `.spock` expressions.

### Evaluation Errors & Value Ordering

Runtime evaluation errors stop checking immediately (raw exit `150`) with source locations:
- Integer overflow (`Int` / checked fixed-width ops), negative `Int` converted to `Nat`
- Division or remainder by zero, or `i64::MIN / -1` and `i64::MIN % -1`
- Missing map key (`m[k]`), duplicate key in a map literal
- Out-of-bounds sequence index (`s[i]`, `s.update(i, v)`, `s.slice(i, j)`), `head()`/`tail()` on empty sequence
- `min()`/`max()` on empty set; `choose` with no matching witness
- Recursion depth exceeding 100,000 calls

**Total value ordering** (fixes `choose`, printed set order, and tie-breaking): `false < true`; integers numerically; atoms and enum constructors by declaration order (then payloads in field order); structs/tuples field-by-field; sets, maps, and sequences shorter-first, then lexicographically.

---

## 5. Properties, Temporal Logics & Fairness

### Invariants & Step Properties

Invariants are ordinary `fn(self) -> Bool` methods (there is no `invariant` keyword), listed in a model's `invariants = [...]` (and optionally `inductive = [...]` for `spock prove`). Step properties are `fn(self, next: State) -> Bool` methods listed in `step_properties = [...]` (TLA+ `[][P]_vars`):

```spock
impl State {
    fn no_job_lost(self) -> Bool {
        all j: Job {
            j in self.todo || j in self.done || exists w: Worker { self.status[w] == Busy(j) }
        }
    }

    fn done_stays_done(self, next: State) -> Bool {
        self.done <= next.done
    }
}
```

### LTL Temporal Properties

Temporal properties are `fn name() -> Temporal` listed in `properties = [...]`:

```spock
fn progress() -> Temporal {
    all p: Proc {
        leads_to(fn(s: State) { s.pc[p] == Wait }, fn(s: State) { s.pc[p] == Critical })
    }
}

fn keeps_ticking() -> Temporal {
    always(eventually(fn(s: State, next: State) { next.hr != s.hr }))
}

fn stabilizes() -> Temporal {
    eventually(always(fn(s: State) { s.stable }))
}
```

- Operators: `always(F)`, `eventually(F)`, `leads_to(P, Q)`, `!F`, `F && G`, `F || G`, `F ==> G`, plus `all`/`exists` over constant domains.
- State predicates take `fn(s: State) { ... }` (or a 0-arg method reference `State::done`).
- Step predicates take `fn(s: State, next: State) { ... }` and must appear under `always` (`[P]_state`, satisfied by stutters) or `eventually` (`<<P>>_state`, not satisfied by stutters).

### Assume–Guarantee & Temporal Hiding

Behavioral operators over finite typed domains (RFD0027):

- **`guarantees(F, G)`** (TLA+ `F -+-> G`): `G` holds at least one step longer than `F` along every finite prefix, enabling sound circular assume–guarantee composition.
- **`exists_var x: T { F }` / `forall_var x: T { F }`** (TLA+ `\EE x : F`, `\AA x : F`): behavioral quantification over infinite traces of a hidden finite-typed variable `x: T` modulo stuttering.
- **Refinement hiding sugar:** `refines = [abs::main via State::as_abs hiding x: T];` (or `hiding (h1: T1, h2: T2)`).

### Branching Time & Step-Bounded Properties

Checked at **every initial state** on the complete state graph (RFD0012):

| Operator | Meaning |
| --- | --- |
| `possibly(P)` | Some path reaches `P` (`EF P`); successful top-level queries emit a shortest prefix in `witnesses` |
| `possibly_fair(P)` | Some path reaches `P` and can continue fairly |
| `inevitably(P)` | Every progressing path reaches `P` (`AF P`); a deadlock outside `P` fails |
| `always(possibly(P))` | Recovery to `P` remains possible from every reachable state (`AG EF P`) |
| `possibly_next(P)` | One non-stuttering state change can reach `P` |
| `within(k) { ... }` | Bounds the enclosed branching operator to at most `k` **state changes** (not stutters or wall time) |

### Past-Time History Properties

Assert path history without adding manual ghost variables to `State`:

- `once(P)` — `P` held at some earlier state (or now) on this path (e.g., `always(State::shipped ==> once(State::signed))`)
- `since(P, Q)` — `Q` held and `P` has held ever since
- `previously(P)` — `P` held at the immediately preceding state (initially false; counts stutters)
- `prev_distinct(P)` — `P` held in the immediately preceding distinct state

### Qualitative MDP Probability

Write `random x in SET { STATE_EXPR }` in a direct arm of `next` for a finite uniform random draw (the scheduler chooses `any` arms, never random outcomes):

- `almost_surely(eventually(P))` — reaches `P` with probability 1 under every scheduler
- `positively_all(eventually(P))` — positive probability under every scheduler
- `positively_exists(eventually(P))` — positive probability under some scheduler

### Fairness, Symmetry & Views

```spock
model finishes {
    type Worker = {w1, w2};
    const JOBS = 3;
    init = State::init;
    next = State::next;
    properties = [State::all_done];
    fairness = [
        weakly_fair(State::next),
        all w: Worker { strongly_fair(fn(s: State) { s.finish(w) }) },
        // Optional `changes` view (TLA+ WF_v(A)):
        weakly_fair(fn(s: State) { s.tick() }, changes: fn(s: State) { s.clock }),
    ];
    deadlock = false;
}
```

- **`weakly_fair(a)`** (TLA+ `WF`): if `a` remains continuously enabled, it eventually executes a non-stuttering step.
- **`strongly_fair(a)`** (TLA+ `SF`): if `a` is enabled infinitely often, it eventually executes a non-stuttering step.
- **`symmetry = [Worker];`** reduces states equivalent under permutation of the listed atom types. Cannot be combined with temporal/liveness properties; avoid `choose` over a symmetric type.
- **`view = State::my_view;`** projects each state through a pure function for deduplication during explicit-state safety/deadlock checking (CPU only; RFD0007).

---

## 6. Models, `spec`, Refinement & `expect`

A `.spock` file may declare multiple `model` blocks (and reusable `spec` blocks).

### Model Settings

```spock
spec main {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
}

model small {
    type Worker = {w1, w2};
    const JOBS = 3;
    spec = main;
    assumptions = [enough_jobs];
    invariants = [State::no_job_lost];
    inductive = [State::inv_1, State::inv_2];
    step_properties = [State::done_stays_done];
    properties = [State::all_done];
    constraints = [State::bounded];
    step_constraints = [State::fair_step];
    refines = [abstract::main via State::as_abstract];
    terminal = State::is_done;
    hidden = [State::lose];
    expect = ok;
}

model bug {
    ..small;
    const JOBS = 0;
    expect = assumption(enough_jobs);
}
```

| Setting | Meaning |
| --- | --- |
| `..base;` | First item in a model: inherit `base`'s types, constants, and settings, overriding anything redeclared |
| `type T = {a, b};` | Bind atoms of open type `type T;` (omit to leave abstract for `spock prove`) |
| `type Trait = Impl;` | Pin an opaque trait (or `type Trait<A, B> = Impl;`); omit to auto-expand over all impls in scope |
| `const C = expr;` | Bind a constant declared without a value (omit to leave abstract for `spock prove`) |
| `init = State::init;` / `next = State::next;` | Initial-state and transition actions |
| `spec = main;` | Reuse a named `spec { init; next; fairness; }` block |
| `refines = [m::s via State::map];` | Stuttering refinement check (supports optional `hiding x: T` / `hiding (x: T, y: U)`) |
| `assumptions = [f];` | `fn() -> Bool` over constants, checked first |
| `invariants = [State::safe];` | State predicates checked on every reachable state |
| `inductive = [State::inv1, ..];` | Stronger inductive invariant for `spock prove` |
| `step_properties = [State::mono];` | Step predicates checked on every non-stuttering step |
| `properties = [State::live];` | Temporal, branching, past, probabilistic, or assume–guarantee properties |
| `fairness = [...];` | `weakly_fair` / `strongly_fair` formulas (optionally quantified with `all`) |
| `constraints = [State::bounded];` | States failing a constraint are still checked, then not explored further |
| `step_constraints = [State::ok_step];` | Successors of failing steps are checked, then not explored further |
| `symmetry = [Worker];` | Atom types treated symmetrically during explicit safety checking |
| `view = State::proj;` | State projection for deduplication (explicit safety/deadlock on CPU) |
| `deadlock = false;` | Disable deadlock detection (default is `true`) |
| `terminal = State::is_done;` | Valid stopping states when `deadlock = true` |
| `hidden = [State::internal];` | Unlogged actions allowed between lines of `spock trace` |
| `check = false;` | Opt out of checking (`true` by default) |
| `mailbox = [...];` / `faults = [...];` | Actor mailbox semantics and fault injection (for actor models) |
| `expect = ...;` | Expected outcome graded by `spock check` / `spock prove` (default `ok`) |

An assumptions-only model (no `init`/`next`) checks only `assumptions` and has no states.

### `expect` Grammar

Exact accepted values for `expect` in a `model` block:

- `expect = ok;` (default)
- `expect = deadlock;`
- `expect = assumption;` or `expect = assumption(fn_name);`
- `expect = invariant;` or `expect = invariant(State::inv_name);`
- `expect = contract;` or `expect = contract(State::fn_or_action);`
- `expect = step_property;` or `expect = step_property(State::prop_name);`
- `expect = property;` or `expect = property(State::prop_name);`

`ok` and `deadlock` take no argument. Unknown, unchecked, empty proof scope, and evaluation errors never pass expectation grading.

### Bounds, Checking Modes & Exit Codes

```sh
spock                                          # bare `spock` == `spock check` recursively on ./spec
spock check FILE --model NAME --exact          # disable COI + POR for exact 1:1 TLC counts
spock check FILE --gpu                         # Metal / CUDA bit-packed exact check (auto CPU fallback)
spock check FILE --no-gpu                      # force CPU even when spock.toml sets gpu = true
spock check FILE --max-distinct 1000000 --max-memory 8G --max-seconds 60
spock check FILE --symbolic --depth 10         # bounded SMT checking (--solver native|z3|cvc5 --timeout 30)
spock prove FILE --model all_sizes             # unbounded inductive proof via built-in EPR/SMT
spock check FILE --ignore-expect               # raw engine exits (for scripts and oracle comparisons)
```

- **Auto-dispatch for abstract models:** `spock check` automatically hands models with unbound types or constants to `spock prove` (requiring `deadlock = false;` and no unchecked liveness properties to pass `expect = ok`).
- **Exit codes (default graded mode):** `0` all expectations matched completely; `1` unexpected semantic answer; `15` unknown/incomplete scope; `150` source/checker/infrastructure error; `2` invalid CLI usage.
- **Exit codes (`--ignore-expect` raw mode):** `0` ok; `10` false assumption; `11` deadlock; `12` invariant, contract, or inductive obligation failure; `13` step or temporal property failure; `15` unknown; `150` error.

---

## 7. Implementation Testing (`test name { .. }`)

Declare `test name { .. }` blocks alongside models and run them with `spock test [PATHS]` (defaults to `./spec`; `--list --json` lists discovered blocks).

```spock
test wal_wasi_dst {
    model = wal_durable;
    mode = dst;
    runtime = wasm;
    entry = "build/wal.wasm";
    seeds = 50;
    steps = 30;
    faults = { crash: 20, drop: 15 };
    coverage = strict;
    expect = ok;
}

test wal_bug_no_fsync {
    ..wal_wasi_dst;
    args = ["--bug-no-fsync"];
    expect = diverges;
}

test ledger_drive {
    model = conserved;
    mode = drive;
    runtime = bun;
    entry = "driver/ledger.ts";
    args = ["--flag"];
    strategy = coverage;
    seeds = 50;
    steps = 30;
    faults = { drop: 10, reorder: 20 };
    shrink = true;
    disabled_every = 4;
    coverage = strict;
    expect = ok;
}
```

| Setting | Required | Values & Default |
| --- | --- | --- |
| `..base;` | No | First item: inherit settings from another `test` block in the same file (cycles rejected) |
| `model` | **Yes** | Name of a `model` in the same file |
| `runtime` | **Yes** | Identifier or string, e.g. `wasm`, `rust`, `go`, `bun`, `node`, `js`, `python`, `ruby`, `beam`, `exec`, `bunkerd` |
| `entry` | **Yes** | Path/target string relative to project root |
| `driver` | No | Optional separate driver script string (e.g. for `runtime = bunkerd`) |
| `args` | No | List of string arguments, e.g. `["--flag"]` (default `[]`) |
| `mode` | No | `dst` (default: deterministic simulation / WASI host) or `drive` (model-driven stdio + `ddmin` shrinking) |
| `strategy` | No | `coverage` (default) or `random` (for `mode = drive`) |
| `shrink` | No | `true` (default) or `false` (`ddmin` counterexample shrinking in `mode = drive`) |
| `disabled_every` | No | Non-negative integer (`0` disables; `>= 1` probes strictly-disabled inputs every N steps in `mode = drive`) |
| `seeds` | No | Positive integer (default `100`) |
| `steps` | No | Positive integer (default `100`) |
| `faults` | No | Map of fault percentages `0..=100`: `drop`, `reorder`, `duplicate`, `crash`, `partition`, `do_crash`, `do_evict`, `r2_err`, `kv_stale`, `cache_drop` |
| `coverage` | No | `strict` (default: all reachable leaf actions and non-ghost `State` fields) or `partial` |
| `expect` | No | `ok` (default), `diverges`, `refused_enabled`, `coverage`, `invariant` / `invariant(Name)`, `property` / `property(Name)` |

`spock test` exits `0` when all selected test expectations match, `1` on failure or coverage miss, and `150` on spec/config error.

---

## 8. Formatting, Configuration, Editors, Lint & MCP

### Formatting (`spock fmt`)

```sh
spock fmt                  # recursively format ./spec (including helper libraries)
spock fmt --check spec/    # check only; exit 1 if any file differs, 150 on syntax/I/O error
spock fmt -                # format stdin to stdout without loading imports or checking models
```

- Uses 4-space indentation, 100-column target, LF endings, vertical variants, and multiline model property lists/record updates.
- Preserves comments, literal spellings, parentheses, and item order (canonicalizes redundant nested `any p: P { any { a(p), b(p) } }` to flat arms when safe).
- Never writes if any selected file has invalid syntax; write mode refuses changed read-only files and file symlinks.

### Project setup (`spock init` & `spock.toml`)

```sh
spock init [DIR]           # creates starter spock.toml without overwriting an existing file
```

```toml
[check]
# max_distinct = 1_000_000
gpu = false
```

- Bare `spock` and `spock check` discover the nearest `spock.toml` up to the Git root.
- Only `[check].max_distinct` (non-negative integer) and `[check].gpu` (`false` by default; opt in to GPU checking with automatic CPU fallback) are valid keys — unknown keys exit `150`.
- CLI flags override config fields (`--no-gpu` forces CPU, `--config FILE` selects one manifest, `--no-config` ignores config). `--symbolic` never inherits GPU. Other subcommands do not read `spock.toml`, and it does not relocate `./spec` or import roots.

### Editors (`spock lsp` & Tree-sitter)

- `spock lsp` serves LSP over stdio: compiler diagnostics, hover, inlay types, formatting, document symbols, and go-to-definition (including unsaved imported buffers). It never runs model checking or proofs.
- Neovim + Tree-sitter packaging lives in `editors/spock.nvim` (syntax highlighting works without the `spock` binary).

### Static & Coverage Linting (`spock lint`)

```sh
spock lint [PATHS...] [--model NAME] [--filter SUBSTR] [--root DIR] [--measure N] [--max-distinct N] [--quiet] [--json]
```

Checks for modeling bugs and state-space bloat across 9 diagnostic codes:
- `vacuous-invariant`, `constant-branch`, `invariant-without-control`
- `dead-action`, `dead-arm`, `redundant-guard`
- `symmetry-choose`, `symmetry-undeclared`, `symmetry-inert` (`--measure N` benchmarks suggested symmetries up to `N` distinct states)

### Model Context Protocol (`spock mcp`)

```sh
spock mcp [--root DIR] [--socket PATH] [--allow-any-path]
```

Serves **23 tools** and **3 resources** over stdio:
- **Resources:** `spock://skill`, `spock://daemon/status`, `spock://violations`.
- **Tools:**
  - Checking, proving & maintenance: `spock_check`, `spock_prove`, `spock_lint`, `spock_fmt`, `spock_diff`, `spock_migrate`, `spock_violations`
  - Daemon & watch: `spock_daemon_status`, `spock_watch`
  - Traces & tests: `spock_trace_check`, `spock_trace_gen`, `spock_test_list`, `spock_test_run`
  - Interactive model REPL sessions: `spock_session_open`, `spock_session_list`, `spock_session_steps`, `spock_session_choose`, `spock_session_push`, `spock_session_state`, `spock_session_step`, `spock_session_rewind`, `spock_session_eval`, `spock_session_finish`

---

## 9. Mistakes to Avoid

- **Unbounded state spaces:** An `Int` or `Nat` field that grows without bound hits the host memory safety reserve (`Out of available memory`). Give the field a range, add `constraints`, or pass `--max-distinct` / `--max-memory`.
- **Forgetting `terminal` or `deadlock = false;`:** Deadlock is checked by default. Use `terminal = State::is_done;` so valid final states may stop while unexpected deadlocks still fail, or `deadlock = false;` if any state may stop.
- **`eventually` without `fairness`:** Without fairness, a behavior may stutter forever from any state, violating `eventually(...)`.
- **`symmetry` with temporal properties:** Spock refuses to check liveness under symmetry. Keep temporal properties in a model without `symmetry`.
- **`choose` over a symmetric type:** `choose` picks the least atom, which renaming changes; explicit checking may miss states (as in TLC).
- **Untyped empty values:** `{}`, `[]`, and `None` need type context — write `let e: Set<Int> = {};` or place them in a typed field, argument, or return position.
- **Braces around one expression make a set:** `let x = { s.x > 0 };` is a `Set<Bool>` of one element (outside `fn(...) { ... }`, `if`, `match`, `all`/`exists`, and `any` blocks). Group expressions with parentheses, and parenthesize sets/maps in `match` arms: `None => ({})`.
- **0-based sequences & no sequence comprehension:** Sequences index from `0`, and there is no `[f(x) for x in s]` syntax (use `.map(fn(x) { ... })` or recursion). Set subset is `<=`.
- **Atoms belong to models:** A spec cannot directly name a model's atoms (`w1`); pass them via `const`. `min()` and `max()` accept only integer sets.
- **`_` is a value only in traces:** In `.spock` source, `_` is only a pattern wildcard, never an expression value.
- **Views (`view = ...`):** Apply only to explicit-state safety/deadlock checks on CPU; states with equal views must agree on invariants and future behavior.
