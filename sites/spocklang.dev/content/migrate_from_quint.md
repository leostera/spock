# Migrating from Quint to Spock

Spock includes a bidirectional Quint migrator (`spock migrate`) that imports statically typed Quint (`.qnt`) modules — including local `from "..."` imports, parameterized instances, algebraic sum types, records, actions, invariants, and temporal properties — into idiomatic `.spock` files, and exports `.spock` models back to Quint (`.qnt`).

Related guides: [Syntax Reference](syntax.md) · [Migrating from TLA+](migrate_from_tla.md) · [Version Migration](migration.md)

## Quickstart

When the input file ends in `.qnt`, `spock migrate` automatically selects the Quint importer. Output goes to **stdout** by default (diagnostics and any typecheck errors go to **stderr**); pass `-o FILE` to write directly to disk.

```sh
# Import a Quint spec (resolves local `from "..."` imports automatically)
spock migrate two_phase.qnt -o two_phase.spock

# Select a specific Quint module when a file defines several (e.g. an instance module)
spock migrate two_phase.qnt --model two_phase_3 -o two_phase.spock

# Format after any manual edits (migrator already formats valid output)
spock fmt two_phase.spock

# Exhaustively model-check on CPU/GPU (or `--exact --ignore-expect` for unreduced counts)
spock check two_phase.spock --exact --ignore-expect

# Prove safety inductively for arbitrary sizes
spock prove two_phase.spock --model two_phase_3
```

### Exporting Spock back to Quint (`--to quint`)

Pass `--to quint` (or `-o FILE.qnt`, which infers `--to quint` automatically):

```sh
spock migrate spec.spock --to quint -o out.qnt --model small
quint typecheck out.qnt
quint run out.qnt --invariant=inv
```

The Quint exporter emits a self-contained `module <stem>` with `const`/`var` declarations, types, pure defs, actions, individual invariants plus a combined `val inv = ...` alias for `quint run --invariant=inv`, and `temporal` properties. It prints `warnings` on stderr (or in `--json`) for Spock-only features without a direct Quint equivalent (such as unbound abstract types exported as `const T_SET`, model `fairness` clauses that must be attached manually with `.weakFair`/`.strongFair` in Quint temporal properties, non-tail action chaining, fixed-width bitvecs/floats/rationals, contracts, `guarantees`, `exists_var`/`forall_var`, and extended temporal operators).

### CLI Flags (`spock migrate`)

| Flag | Meaning |
| --- | --- |
| `<INPUT>` | Input `.qnt` (import) or `.spock` (export) |
| `-o, --output FILE` | Write output to `FILE` instead of stdout (`.qnt` output infers `--to quint` on `.spock` input) |
| `--to <spock\|tla\|quint>` | Explicitly choose target format |
| `--model NAME` | Target Quint module / generated Spock `model` name (import), or selected Spock `model` (export) |
| `--json` | Machine-readable JSON output (`code`, `formatted`, `typecheck_errors`, `diagnostics`, `optimizations`) |

---

## Supported Quint Constructs & Mapping Table

### Modules, Imports, Exports & Instances

- `module Name { ... }` — if a `.qnt` file contains multiple modules, `--model NAME` selects the target module (or sets the generated `model` name); otherwise Spock uses heuristic selection preferring concrete instance modules (e.g., `two_phase_3` instantiating `two_phase`).
- `import M.*`, `import M.item`, `import M`, `import M as Alias`, and `export` declarations are flattened into the target module.
- Parameterized instances `import M(c = e).*` and `import M(c = e) as Alias` bind `const` declarations in the generated Spock `model`.
- External file imports (`from "./spells/basicSpells"`) are loaded relative to the `.qnt` file's directory, and **unused external library helpers are tree-shaken** automatically.

### Declarations & Types

| Quint | Spock | Notes |
| --- | --- | --- |
| `var x: T` | `struct State { x: T, ... }` | `camelCase` names convert to `snake_case` fields |
| `const N: T` | `const N: T;` + `model` binding | Populated from `import M(N = e)`; otherwise emits `// TODO` + diagnostic |
| `type T` (abstract) | `type T;` | Open atom type |
| `type Alias[a] = T` | `type Alias<a> = T;` | Generic type aliases preserved |
| `type S = A \| B(T)` | `type S = \| A \| B(T)` | `type Option[a] = Some(a) \| None` maps directly to built-in `Option<T>` |
| `type R = { f: T, g: U }` | `struct R { f: T, g: U }` | Anonymous record types synthesize named `struct`s |
| `int`, `bool`, `str`, `()` | `Int`, `Bool`, `String`, `()` | 64-bit `Int` in `spock check`; unbounded in `spock prove` |
| `Set[T]`, `List[T]` | `Set<T>`, `Seq<T>` | Both Quint `List` and Spock `Seq` are **0-based** |
| `K -> V` | `Map<K, V>` | Finite partial map |
| `(A, B)` | `(A, B)` | Tuples (`t._1`, `t._2` → `t.0`, `t.1`) |
| `(A, B) => R` | `fn(A, B) -> R` | Higher-order function type |
| `pure val c = e` / `val c = e` | `const C: T = e;` (pure) or `fn c(self) -> T` (state) | `val vars = (...)` and REPL `val state = { ... }` are skipped |
| `pure def f(x) = e` / `def f(x) = e` | `fn f(x: T) -> R` or `fn f(self, x: T) -> R` | State-reading defs become methods in `impl State` |
| `assume name = e` | `fn name() -> Bool` + `assumptions = [name]` | Unnamed `assume _ = e` becomes `assume_1`, etc. |
| `action init = ...` / `action step = ...` | `action init() -> State`, `action next(self) -> State` | Wired into generated `model` |
| `invariant inv = ...` | `fn inv(self) -> Bool` + `invariants = [State::inv]` | Added to `model` `invariants` automatically |
| `temporal prop = ...` | `fn prop() -> Temporal` + `properties = [State::prop]` | Added to `model` `properties` automatically |
| `observation obs = ...` | `fn obs(self) -> Bool` | Emitted in `impl State` with comment (not added to `invariants`) |
| `run test = ...` | *(skipped)* | Emits diagnostic noting skipped imperative `run` scenarios |

### Actions, Expressions & Built-in Operators

| Quint | Spock | Notes |
| --- | --- | --- |
| `all { g, x' = e, y' = y }` | `require g; Self { ..self, x: e }` | No-op `y' = y` elided in non-`init` actions |
| `any { a1, a2 }` | `any { self.a1(), self.a2() }` | Nondeterministic branch choice |
| `nondet x = oneOf(S); body` | `let x = one_of(S); ...` | Also handles `S.oneOf()` UFCS style |
| `assert(cond)` / `require(cond)` | `require cond;` | Unwrapped into action guards (`and { ... }` split into multiple `require`s) |
| `val (a, b) = t; ...` / `val { f, g } = r; ...` | `let (a, b) = t;` / field bindings | Local `val`/`def` bindings supported in expressions and actions |
| `and { a, b }`, `or { a, b }` | `a && b`, `a \|\| b` | Also `not(a)` → `!a`, `implies` → `==>`, `iff` → `==` |
| `if (c) a else b` | `if c { a } else { b }` | Supported in both expressions and action steps |
| `match e { \| A(x) => ..., \| _ => ... }` | `match e { A(x) => ..., _ => ... }` | Supported in both expressions and action steps |
| `(x) => e`, `((a, b)) => e` | `fn(x) { e }`, binder destructuring | Lambdas lowered to Spock `fn(...) { ... }` or comprehensions |
| `Set(a, b)`, `List(a, b)`, `Map(k -> v)`, `Tup(a, b)` | `{a, b}`, `[a, b]`, `{k -> v}`, `(a, b)` | Empty literals get type annotations where needed |
| `a.to(b)`, `range(a, b)` | `a..=b`, `quint_range(a, b)` | `quint_range` helper emitted when `range` is used |
| `union`, `intersect`, `exclude`, `subseteq`, `in`, `contains` | `\|`, `&`, `-`, `<=`, `in` | Both prefix and UFCS dot-call forms supported |
| `forall`, `exists`, `filter`, `map`, `mapBy`, `fold`, `foldl` | `all`, `exists`, comprehensions, `.fold` / recursive set-fold helper | `setOfMaps` → `maps(s, t)`; `setToMap` lowered via comprehension + `choose` |
| `powerset`, `flatten`, `tuples`, `chooseSome`, `size`, `isFinite` | `.subsets()`, comprehension, comprehension, `choose`, `.len()`, `true` | `isFinite` lowers to `true` (all Spock sets are finite) |
| `get`, `keys`, `values`, `put`, `set`, `setBy` | `m[k]`, `m.keys()`, comprehension, `m.update(k, v)` | `setBy(k, v => e)` binds `m[k]` and updates `k` |
| `append`, `concat`, `head`, `tail`, `nth`, `indices`, `replaceAt`, `slice`, `select` | `.push`, `++`, `.head()`, `.tail()`, `s[i]`, `0..s.len()`, `.update`, `.slice`, filter | 0-based indexing preserved directly |
| `{ ...r, f: v }` / `r.with("f", v)` | `Rec { ..r, f: v }` | `fieldNames` also supported |
| `a ^ b` / `ipow(a, b)` | `quint_pow(a, b)` | Helper emitted automatically when used |
| `always(P)`, `eventually(P)`, `P ~> Q` | `always(...)`, `eventually(...)`, `leads_to(..., ...)` | Supports quantified `S.forall(i => ...)` temporal formulas |
| `a.weakFair(vars)`, `a.strongFair(vars)` | `weakly_fair(...)`, `strongly_fair(...)` | Translated inside temporal expressions; move to `model` `fairness` if needed |

---

## Key Differences from TLA+ Migration

1. **Already statically typed:** Unlike TLA+ (where the migrator infers types from `TypeOK`, synthesizes unit enums from string sets, and collapses sentinel `CHOOSE` values), Quint specs already declare types, sum types, records, and `Option[a]`, so Spock maps them directly without heuristics or `--no-opt` / `--keep-typeok` switches.
2. **0-based lists:** Quint `List[T]` is 0-based just like Spock `Seq<T>`, avoiding TLA+'s 1-based index shifting.
3. **Explicit `nondet` and `all`/`any`:** `nondet x = oneOf(S)` translates directly to `let x = one_of(S);`, and `all { ... }` / `any { ... }` map cleanly to Spock step blocks without relational formula unwrapping.
4. **No `.cfg` file:** TLA+ separates models into `.cfg` files; Quint parameterizes modules via `import M(c = e).*`. If a Quint `const` is never instantiated by an instance module, Spock emits a `// TODO` comment in `model` and reports a diagnostic.
5. **Multi-module `.qnt` files:** Quint files frequently declare a generic protocol module plus concrete instance modules in one file (or via `from "..."`). Use `--model NAME` to pick which module to migrate.

---

## Verification & Parity Workflow

1. **Check the migrated Spock spec:**
   ```sh
   spock check migrated.spock --exact --ignore-expect
   ```
   Compare the verdict, invariant results, and exact state counts against Quint's verifier (`quint verify` / Apalache or TLC backend) or simulator (`quint run --invariant=...`).
2. **Use `spock check` vs. `--ignore-expect`:** By default `spock check` grades each model's `expect` (default `ok`). Pass `--ignore-expect` in parity scripts so exit codes reflect raw outcomes (`0` ok, `10` assumption, `11` deadlock, `12` invariant, `13` property, `150` error).
3. **Cross-check exported Quint:** When exporting `.spock` → `.qnt`, run `quint typecheck out.qnt` to confirm the generated Quint typechecks cleanly before running `quint run` or `quint verify`.

---

## Common Diagnostics & Manual Follow-Up

- **Unbound `const` (`unbound Quint const X`):** Supply concrete values in the generated `model` block (or migrate the concrete instance module with `--model <instance_mod>`), or leave them unbound on purpose and run `spock prove`.
- **Skipped `run` scenarios (`skipped N Quint run test scenario(s)`):** Quint `run` definitions are imperative simulation traces and are not model-checked. Convert them into `spock trace` logs or `test name { .. }` blocks (see [Syntax Reference §7](syntax.md#7-implementation-testing-test-name---)).
- **Skipped `orKeep` / `mustChange` temporal formulas:** Temporal properties that use Quint's `orKeep` or `mustChange` step wrappers are skipped with a diagnostic. Rewrite them as Spock `step_properties` or `always(fn(s: State, next: State) { ... })` / `eventually(fn(s: State, next: State) { ... })` formulas.
- **Fairness placement:** Quint often embeds `weakFair`/`strongFair` inside a `temporal` formula (`fairness implies liveness`). In Spock, move fairness assumptions into the `model`'s `fairness = [weakly_fair(...), strongly_fair(...)];` list and keep the liveness goal in `properties = [...]`.
- **Missing `init` variable assignment:** If Quint `init` does not assign a `var`, the migrator emits a placeholder value and reports a diagnostic (`init did not explicitly assign var ...`). Fill in the intended initial value or `one_of(...)` choice.
- **Deadlock checking:** Spock checks deadlocks by default (`deadlock = true`). If your Quint protocol has valid terminal states, add `terminal = State::is_done;` or `deadlock = false;` to the generated `model`.
- **64-bit integer clamping:** Integer literals or constant `^` powers exceeding `i64::MAX` are clamped with a diagnostic. Adjust bounds or use `spock prove` (unbounded integers) / `Rational` where appropriate.
- **Missing external `from "..."` modules:** Ensure imported `.qnt` files are reachable relative to the input `.qnt` file; missing files or modules are reported in `diagnostics`.
- **Upgrading existing `.spock` files:** For upgrading already-migrated `.spock` specs across Spock versions, see [Version Migration](migration.md).
