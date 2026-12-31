# Migrating from TLA+ to Spock

Spock is directly descended from Leslie Lamport's Temporal Logic of Actions and includes a bidirectional migrator (`spock migrate`) that converts TLA+ (`.tla` + `.cfg`) specifications into statically typed `.spock` files — and exports `.spock` models back to TLA+ + TLC `.cfg`.

Related guides: [Syntax Reference](syntax.md) · [Migrating from Quint](migrate_from_quint.md) · [Version Migration](migration.md)

## Quickstart

By default `spock migrate` writes the generated `.spock` source to **stdout** and prints optimizations, diagnostics, and any typecheck errors to **stderr**. Pass `-o FILE` to write directly to disk. If you omit the `.cfg` argument, Spock automatically loads `<stem>.cfg` from the same directory when present.

```sh
# Convert TLA+ + TLC config to statically typed Spock (auto-formats & self-typechecks)
spock migrate TwoPhase.tla TwoPhase.cfg -o two_phase.spock

# Format (migrator already formats valid output; run after manual edits)
spock fmt two_phase.spock

# Compare exact unreduced BFS counts and depth 1:1 against TLC
spock check two_phase.spock --exact --ignore-expect

# Prove unbounded safety (after adding `inductive = [...]` and leaving types/consts abstract)
spock prove two_phase.spock --model all_rms
```

### CLI Flags (`spock migrate`)

| Flag | Meaning |
| --- | --- |
| `<INPUT> [CFG]` | Input `.tla` (or `.spock` for export) and optional `.cfg` (auto-discovers `<input>.cfg` if omitted) |
| `-o, --output FILE` | Write output to `FILE` instead of stdout (with `--to tla`, also writes `<stem>.cfg`) |
| `--to <spock\|tla\|quint>` | Target format; inferred from input / `-o` extension when omitted |
| `--cfg-output FILE` | Override the `.cfg` path when exporting `.spock` → TLA+ |
| `--model NAME` | Generated `model` name (import) or selected `model` to export (export) |
| `--no-opt` | Disable Spock-specific optimizations and keep a closer 1:1 translation |
| `--keep-typeok` | Keep `TypeOK` in `invariants = [...]` even when statically enforced by `State` field types |
| `--json` | Emit machine-readable JSON report (`code`, `formatted`, `typecheck_errors`, `diagnostics`, `optimizations`) |

`spock migrate` self-checks the emitted `.spock` with `spock_types`; it exits non-zero if any `typecheck_errors` or unsupported-construct errors remain.

### Exporting Spock back to TLA+ (`--to tla`)

```sh
# Writes Out.tla and Out.cfg (or prints the .cfg to stderr if -o is omitted)
spock migrate spec.spock --to tla -o Out.tla --model small
tlc -config Out.cfg Out.tla
```

When exporting `.spock` → TLA+, Spock synthesizes a `TypeOK` invariant from `State` field types (preserving range checks in TLC), wraps `step_properties` as `[][P]_vars`, emits `Symmetry == Permutations(...)` when `symmetry` is set, and reports structured `warnings` for Spock-only constructs (for example, fixed-width bitvectors approximated as TLA+ integers, contracts that TLC cannot enforce, or extended temporal operators).

---

## What the Migrator Does

### Static Type Inference & Automatic Layout Retries

The migrator parses TLA+ with `tree-sitter-tlaplus` and infers concrete Spock types by combining constraints from `.cfg` `CONSTANTS`, `ASSUME`, `TypeOK`/`TypeInvariant`, `Init`, action bodies, and operator uses:

- **Model-value sets** (`RM = {r1, r2}`) → open atom types `type RM;` with `type RM = {r1, r2};` in the `model`.
- **Closed string sets** (`{"working", "prepared", "committed"}`) → compact unit enums (`type RMState = | Working | Prepared | Committed`). If a shared operator or record field mixes string enums with arbitrary strings and fails self-typechecking, the migrator automatically retries with plain `String`.
- **Sentinels** (`CHOOSE v : v \notin T` or singleton model value `None`) → `Option<T>`.
- **Tagged record-set unions** (`[type: {"1a"}, bal: Ballot] \cup [type: {"1b"}, ...]`) → tagged variant enums (`type Message = | M1a { bal: Ballot } | ...`).
- **Plain record sets** → `struct Rec { ... }`.
- **Integer ranges & range unions** → tight `lo..hi` / `lo..=hi` range types, including contiguous range extensions such as `1..N \cup {0}` or `0..N-1 \cup {N}` folded into a single range type (`0..=N`).
- **Sequences vs. Maps vs. Tuples** → disambiguated from usage (`Append`/`Head`/`Tail`/`1..Len(s)` vs. `[D -> R]`), with an automatic integer-sequence layout retry if initial typechecking fails.

### Semantics-Preserving Optimizations

Enabled by default (disable with `--no-opt`):

1. **Tag-set splitting:** splits `Set<TaggedEnum>` state variables (such as `msgs`) into per-tag state fields (for example `msgs_1a`, `msgs_1b`), reducing tuple/variant overhead.
2. **String-set enum synthesis:** lowers finite string-tag sets to compact unit enums (recording `string-set labels` in optimization metadata so trace tools can map back to original literals).
3. **Sentinel collapse:** lowers TLA+ `None` sentinel values to `Option<T>`.
4. **`TypeOK` elision:** omits `TypeOK` / `TypeInvariant` from `invariants = [...]` when every conjunct is already enforced statically by `State` field types and ranges. Pass `--keep-typeok` to retain it explicitly.
5. **Dead-operator elimination:** when `.cfg` roots (`SPECIFICATION`, `INIT`/`NEXT`, or `ASSUME`) are present, drops unused operators, `vars == <<...>>`, `ALIAS`, and unused `MC*` wrappers.

### `.cfg` Handling & Validation

Supported TLC `.cfg` directives:

- `CONSTANT` / `CONSTANTS`: value assignments (`N = 3`, `RM = {r1, r2}`, `TRUE`/`FALSE`, strings, nested sets), bare model values (`CONSTANTS a1 a2`), and operator/constant overrides (`Op <- Target`, including module-scoped `Op <- [Mod] Target` and infix operator overrides). Chained or recursive overrides and mismatched arities are rejected with an error.
- `SPECIFICATION` (cannot be combined with `INIT` or `NEXT`; supports inline `Init` conjuncts and `[][Next]_vars` + `WF`/`SF` fairness clauses) or `INIT` + `NEXT`.
- `INVARIANT` / `INVARIANTS`, `PROPERTY` / `PROPERTIES`, `CONSTRAINT` / `CONSTRAINTS`, `ACTION_CONSTRAINT` / `ACTION_CONSTRAINTS`.
- `SYMMETRY` (validated to depend on no state variables and to permute only model values; may be omitted if a fallback shared carrier would also permute fixed sentinels, emitting a diagnostic), `VIEW`, `CHECK_DEADLOCK TRUE|FALSE`.
- `ALIAS` is parsed and skipped.
- `POSTCONDITION` is explicitly rejected (`unsupported TLC POSTCONDITION`).

**Predicates used as both `INIT` and `INVARIANT`:** When an operator is configured as `INIT` *and* listed in `INVARIANT`, the migrator keeps it as a state predicate method in `impl State` (in addition to `State::init`) unless it is a recognized type invariant fully covered by `State` types and `--keep-typeok` is not set.

**TLC level checks:** The migrator validates configured `PROPERTY` operands before emitting — rejecting action formulas directly under `[]` without `[A]_v` or under `<>` without `<<A>>_v`, and requiring `THEOREM` properties to have the form `Spec => P` under `SPECIFICATION Spec`.

### Modules, `EXTENDS`, and `INSTANCE`

- **23 recognized standard modules** are treated as built-ins without loading from disk: `Naturals`, `Integers`, `Reals`, `Sequences`, `FiniteSets`, `Bags`, `TLC`, `TLCExt`, `DyadicRationals`, `TLAPS`, `Randomization`, `Json`, `IOUtils`, `CSV`, `SequencesExt`, `FiniteSetsExt`, `Functions`, `Folds`, `Relation`, `Graphs`, `UndirectedGraphs`, `Bitwise`, `Apalache`.
- **Local `EXTENDS`** modules are loaded recursively from the same directory as the entry `.tla` file and merged into one unit.
- **Aliased and parameterized `INSTANCE`** declarations (`V == INSTANCE Voting`, `Chan == INSTANCE Channel WITH Data <- Message, chan <- in`) are expanded by loading the target `.tla` module, substituting parameters, and prefixing internal definitions. Cyclic `INSTANCE` chains fail with an error.

### Actions, `UNCHANGED`, `ENABLED`, Temporal Formulas & Fairness

- Relational next-state predicates (`/\` guards, `\/` disjunctions, `\E` existential choices, primed assignments `x' = ...`, `x' \in S`) are normalized into functional Spock `action` methods using `require`, `let x = one_of(S);`, `any`, and `Self { ..self, ... }`.
- `UNCHANGED <<x, y>>` disappears because `Self { ..self, ... }` automatically preserves every unmentioned field.
- `ENABLED A` is compiled via an existential witness search (`crates/spock_migrate/src/emit/enabled.rs`) into nested `exists` checks (bounded against recursive or exponential expansion).
- Temporal formulas lower `[]` → `always`, `<>` → `eventually`, `~>` → `leads_to`, `-+->` → `guarantees`, `\EE`/`\AA` → `exists_var`/`forall_var`.
- `WF_vars(A)` and `SF_vars(A)` (including quantified `\A p \in P : WF_vars(A(p))`) lower into the model's `fairness = [weakly_fair(...), strongly_fair(...)]`.

---

## TLA+ → Spock Mapping Table

| TLA+ | Spock | Notes |
| --- | --- | --- |
| `VARIABLES x, pc` | `struct State { x: Int, pc: Map<Proc, Pc> }` | `camelCase` vars convert to `snake_case` fields |
| `CONSTANT Proc` + `.cfg` `Proc = {a, b}` | `type Proc;` + model `type Proc = {a, b};` | Atoms compare only for `==`/`!=` |
| `CONSTANT N` + `.cfg` `N = 3` | `const N: Int;` + model `const N = 3;` | Derived constants become `const K: T = expr;` |
| `TypeOK` | Declared field/range types & `where` | Elided by default when fully covered (`--keep-typeok` keeps it) |
| `Init`, `Next` | `action init() -> State`, `action next(self) -> State` | Inside `impl State { ... }` |
| `Op(x, y) == expr` | `fn op(x: T, y: U) -> R { expr }` | State-reading ops become methods `fn op(self, ...) -> R` |
| `/\`, `\/`, `~`, `=>`, `<=>` | `&&`, `\|\|`, `!`, `==>`, `==` | Short-circuiting `&&`, `\|\|`, `==>` |
| Action guard `cond /\ ...` | `require cond;` | Disables step when false |
| `x' = e /\ UNCHANGED y` | `Self { ..self, x: e }` | Unmentioned fields stay unchanged |
| `A \/ B` (actions) | `any { self.a(), self.b() }` | Union of successors |
| `\E p \in P : A(p)` (action) | `any p: P { self.a(p) }` or `let p = one_of(P);` | `any` is for steps only |
| `\E p \in P : Pred(p)` (Bool) | `exists p: P { self.pred(p) }` | Always `exists` for Boolean existential |
| `\A p \in P : Pred(p)` | `all p: P { self.pred(p) }` | Universal quantifier |
| `CHOOSE x \in S : P(x)` | `choose x in S { P(x) }` | Least `x` in Spock's value order; errors if none |
| `{a, b}`, `{}`, `a..b` | `{a, b}`, `{}`, `a..=b` | Note TLA+ `a..b` is **inclusive** (`a..=b` in Spock) |
| `\in`, `\notin`, `\cup`, `\cap`, `\`, `\subseteq` | `in`, `!(x in s)`, `\|`, `&`, `-`, `<=` | Subset is `<=` |
| `SUBSET S`, `Cardinality(S)` | `S.subsets()`, `S.len()` | `UNION S` becomes set comprehension |
| `[x \in S \|-> e]`, `DOMAIN f`, `[S -> T]` | `{ x -> e for x in S }`, `f.keys()`, `maps(S, T)` | Tuple-keyed: `{ (a, b) -> e for a: A, b: B }` |
| `[f EXCEPT ![k] = v]` | `f.update(k, v)` | `@` (previous value) lowers to `f[k]` |
| `(k :> v) @@ m` | `m.update(k, v)` | Map override |
| `[a \|-> 1, b \|-> 2]`, `[r EXCEPT !.a = 2]` | `Rec { a: 1, b: 2 }`, `Rec { ..r, a: 2 }` | Named struct synthesized from record set/literals |
| `<<a, b>>` (tuple vs. sequence) | `(a, b)` (tuple) or `[a, b]` (sequence) | Tuples index `.0`, `.1`; sequences index `s[0]` (**0-based**) |
| `Append(s, x)`, `s \o t`, `Head(s)`, `Tail(s)`, `Len(s)`, `SubSeq(s, i, j)` | `s.push(x)`, `s ++ t`, `s.head()`, `s.tail()`, `s.len()`, `s.slice(i - 1, j)` | TLA+ 1-based indices shift to Spock 0-based indices |
| `IF c THEN a ELSE b` | `if c { a } else { b }` | Both branches must have the same type |
| `CASE p1 -> e1 [] p2 -> e2 [] OTHER -> e3` | `if p1 { e1 } else if p2 { e2 } else { e3 }` | Without `OTHER`, missing arm traps if reached |
| `LET x == e1 IN e2` | `{ let x = e1; e2 }` | Local defs inlined or bound with `let` |
| `ENABLED A` | `enabled(self.a())` or existential expansion | Handled automatically in expressions and fairness |
| `[]P`, `<>P`, `P ~> Q`, `[][A]_vars` | `always(..)`, `eventually(..)`, `leads_to(..)`, `step_properties` | Predicates wrap in `fn(s: State) { ... }` |
| `F -+-> G`, `\EE x : F`, `\AA x : F` | `guarantees(F, G)`, `exists_var x: T { F }`, `forall_var x: T { F }` | Checked natively in Spock (RFD0027) |
| `WF_vars(A)`, `SF_vars(A)` | `weakly_fair(State::a)`, `strongly_fair(State::a)` | In `model` `fairness = [...]` |
| `INSTANCE M WITH N <- N` | Expanded inline during migration (or manual `use m { const N = N; }`) | Prefer rooted `use` after migration |
| `ASSUME`, `INVARIANT`, `PROPERTY`, `CONSTRAINT`, `ACTION_CONSTRAINT`, `SYMMETRY`, `VIEW` | `assumptions`, `invariants`, `properties`, `constraints`, `step_constraints`, `symmetry`, `view` | Model block entries |

---

## Verification & Parity Workflow

Always verify that a migrated spec matches TLC's actual verdicts and exact state-space counts before relying on it:

1. **Exact state-space parity:** Pass `--exact --ignore-expect` so automatic COI/POR reductions and `expect` grading don't mask differences from TLC:
   ```sh
   spock check two_phase.spock --exact --ignore-expect
   ```
   Compare `distinct states`, `depth`, and raw exit code (`0` ok, `10` assumption, `11` deadlock, `12` invariant, `13` property) against `tlc -config TwoPhase.cfg TwoPhase.tla`.
2. **Expectation grading vs. raw outcomes:** In normal suite runs (`spock check`), models with `expect = invariant(State::bad);` exit `0` when the expected bug triggers. Use `--ignore-expect` whenever comparing raw outcomes against TLC.
3. **Corpus & regression parity tools in this repo:**
   - `target/release/spock_oracle --examples <tlaplus/Examples>` checks `specs/pairs.json` ports against TLC and `everystate` by RFD0003's parity rule (automatically using `--ignore-expect`).
   - `python3 redteam/engine/fuzztla.py --suite <fuzztla/regression-tests> --spock target/release/spock --out target/redteam/fuzztla` migrates and cross-checks FuzzTLA cases against recorded TLC exits (supports `--no-opt` to compare with and without migration optimizations).
4. **Re-importing after migrator updates:** When updating a migrated spec after a migrator fix, re-run `spock migrate` (comparing with and without `--no-opt`) and re-verify `--exact --ignore-expect` parity before porting any custom edits (such as `inductive` invariants or `test` blocks).

---

## Common Pitfalls & Manual Follow-Up

- **Unresolved types (`/* TODO: ... */`):** If an expression lacks type constraints (for instance, an unused operator or unconstrained constant), the migrator emits `Int /* TODO: ... */` and reports typecheck errors. Supply the intended type annotation manually and rerun `spock check`.
- **Unsupported constructs:** `POSTCONDITION`, recursive higher-order operators, overly large/recursive `ENABLED` expansions, and some unported `INSTANCE` refinement properties produce diagnostics or `typecheck_errors` and require manual translation (for refinement, use Spock's native `spec` + `refines = [other::main via State::as_other];`).
- **`TypeOK` elision vs. subtle invariants:** If `TypeOK` contains relational constraints beyond field types (or you want explicit parity with TLC's invariant list), pass `--keep-typeok`.
- **`Nat` vs. `Int` and 64-bit bounds:** TLA+ `Nat` and `Int` are unbounded mathematical integers. In Spock explicit checking (`spock check`), `Int` and `Nat` use checked 64-bit signed arithmetic (overflow and negative-to-`Nat` conversions are errors); in `spock prove` and `--symbolic`, both are unbounded. Prefer `Nat` or explicit ranges (`0..=MAX`) for nonnegative bounded fields.
- **1-based vs. 0-based sequences:** The migrator shifts TLA+ sequence indices (`1..Len(s)`) to Spock's 0-based indexing (`0..s.len()`), but inspect hand-written index arithmetic or `SubSeq` expressions if a migrated spec reports an out-of-bounds error.
- **Multi-file modules (`--root` and `use`):** `spock migrate` merges local `EXTENDS` and expands `INSTANCE` into a single standalone `.spock` file. If you later split shared libraries into multiple `.spock` files under `./spec`, import them via rooted `use lib::foo;` paths (resolved from `./spec` or `--root DIR`; see [Syntax Reference §1](syntax.md#1-program-shape--rooted-imports-use)).
- **Formatting & version upgrades:** Always finish manual edits with `spock fmt FILE`. For upgrading existing `.spock` specs across Spock releases (such as `0.13` → `0.14` or `0.16` → `0.17`), see [Version Migration](migration.md).
