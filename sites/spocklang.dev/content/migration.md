> **Spock documentation hub:** This file keeps version-to-version upgrade notes for `.spock`
> specifications and CLI behavior. For the progressive-disclosure guides, start with:
> [install.md](install.md) (install & quick start) ·
> [syntax.md](syntax.md) (exhaustive syntax reference) ·
> [migrate_from_tla.md](migrate_from_tla.md) (migrating from TLA+) ·
> [migrate_from_quint.md](migrate_from_quint.md) (migrating from Quint) ·
> [daemon.md](daemon.md) (daemon upkeep) ·
> [bug_hunting.md](bug_hunting.md) (spec-driven bug hunting) ·
> [diff.md](diff.md) (comparing specs with `spock diff`).

# Moving from 0.16.0 to 0.17.0

This section covers upgrading `.spock` specifications from **0.16.0** to **0.17.0**.

## Breaking change: `|...|` closures replaced by `fn(...) { ... }`

Spock 0.17.0 removes `|x| expr` and `|| expr` pipe-closure syntax everywhere (temporal properties,
fairness, `changes(...)`, and higher-order calls). **`fn(...) { ... }` is now the sole closure
syntax.**

### Automatic migration (recommended for humans and agents)

Run `spock fmt` across your specs before running `spock check`:

```sh
spock fmt spec/ examples/
spock fmt --check spec/ examples/
spock check spec/
```

`spock fmt` parses legacy `|...|` and `||` closures and rewrites them in place:

| 0.16 syntax (rejected by `spock check`) | 0.17 syntax (written by `spock fmt`) |
| --- | --- |
| `eventually(\|s: State\| s.done)` | `eventually(fn(s: State) { s.done })` |
| `weakly_fair(\|s: State\| s.step(p))` | `weakly_fair(fn(s: State) { s.step(p) })` |
| `always(\|s: State, t: State\| t.x >= s.x)` | `always(fn(s: State, t: State) { t.x >= s.x })` |
| `\|\| default_val()` | `fn() { default_val() }` |
| `xs.map(\|x\| { let y = x + 1; y * 2 })` | `xs.map(fn(x) { let y = x + 1; y * 2 })` |

If any file still contains a legacy pipe closure, `spock check` rejects it with:

```text
`|...|` closure syntax was replaced by `fn(...) { ... }`; run `spock fmt` to migrate automatically
```

## New language features in 0.17.0

- **Higher-order functions & generic `fn`s**: `fn(A) -> B` function values, `fn foo<A, B>(...)` with bidirectional inference, and collection/Option/Result combinators (`.map`, `.filter`, `.fold`, `.flat_map`, `.find`, `.any`, `.all`, `.count`, `.map_values`, `.and_then`, `.map_err`).
- **Relational & transitive-closure ops** on `Set<(A, B)>` / `Set<(A, A)>`: `.domain()`, `.range()`, `.transpose()`, `.join(r)`, `.closure()`, `.rclosure()`, `.reachable(start)`.
- **`#field` ghost fields**: non-interfering proof state on `State` (e.g. `#total_deposited`, `#history`) with static non-interference checking, automatic evolution in `spock trace`, and COI erasure when unread by invariants.
- **Ergonomics**: built-in `Result<T, E>` (`Ok`/`Err`) & `?`, `match` guards (`Pat if cond => expr`), and struct destructuring (`let State { x, #ghost, .. } = self;`).
- **Numbers & text**: exact `Rational` (`Rational::new(1, 3)`, `n.to_rational()`, decimal literals, linear SMT `LIRA`), sized floats (`f8`, `f16`, `f32`, `f64`), and Unicode `Char` / UTF-8 `String`.

---

# Moving from 0.13.0 to 0.14.0

This guide targets **0.14.0**. Use the 0.14.0 CLI and `v0.14.0` examples together;
the hosted playground has its own build. To reproduce 0.13.0 examples, use the
`v0.13.0` checkout and CLI.

## Check a project, not one model at a time

`spock check` and `spock prove` share recursive discovery under `./spec`, explicit
files/directories, exact `--model NAME` and substring `--filter SUBSTR`. An explicit file
may contain several models; all selected models run. Libraries discovered inside a
directory are skipped as cases, but an explicitly selected model-less file is an error.
Missing directories and empty selections are errors, not passing empty suites.

```sh
spock check spec/ --workers 2
spock check spec/ --quiet
spock prove spec/ --model bounded
spock fmt --check spec/
```

`--workers N` is one total search/solver budget across the suite, not N workers per model.
Without it, `SPOCK_WORKERS` supplies the budget, otherwise the available core count does.
An explicit flag wins; an invalid environment value is an error. Quiet changes presentation
only: dots/E, unexpected details, then a summary. Full output includes expected failing
traces. Proof progress goes to stderr with real phases and obligation counts, never invented
state counts; quiet and JSON suppress it.

## Share checker defaults in `spock.toml`

`spock init [DIR]` creates a commented starter without replacing existing files.
The starter preserves built-in behavior. Set `[check].max_distinct` to cap explicit
state exploration; GPU checking is opt-in with `[check].gpu = true` (CPU fallback).

Bare `spock` and `spock check` discover the nearest manifest from the current
directory, stopping at the Git root. CLI flags override its fields independently;
`--no-gpu` overrides a configured GPU preference. `--config FILE` selects exactly
one file, and `--no-config` opts out. Unknown keys, malformed TOML and unreadable
files exit 150 before checking; configuration cannot turn a limit into a proof.

No config means the old defaults. Configuration does not relocate `./spec`, change
imports, or affect other commands. `--symbolic` does not inherit GPU use. See
[RFD0024](https://github.com/leostera/spock/blob/main/docs/rfds/RFD0024-project-configuration.md).

## Run suites with `spock check`, not `spock test`

`spock test` is removed. Run `spock check` with the same arguments: every path and option
of `spock test` means the same to `spock check`. Bare `spock` now runs `spock check`, so
`spock`, `spock spec/` and `spock --filter foo` keep working, with check's output and
exits. `spock test ...` is a usage error (exit 2) that names the replacement; it is never
read as a path named `test`.

```sh
0.13.0: spock test spec/ --filter bank --json
0.14.0: spock check spec/ --filter bank --json
```

Two things change for scripts. `--json` prints check's JSON lines, one actual report per
model with `expected`, `expectation_matched` and `passed`, instead of the version-1
aggregate document (`passed`, `failed`, `results`): count the rows whose `passed` is true.
Exits follow check's policy below instead of test's 0/1: a model that doesn't load or
errors exits 150, not 1, and unknown or unchecked work exits 15.

## Separate regression success from the actual answer

Both suite commands grade each model's `expect`. A model with
`expect = invariant(State::below_two);` passes its regression test when that invariant
really fails. Its actual report still says `invariant` and retains the counterexample.
A suite pass is **not** a claim that every selected model is safe.

| Interface | Exit policy |
| --- | --- |
| Default `check` / `prove` | 0: all expectations match; 1: unexpected semantic answer; 15: incomplete/unknown; 150: source/checker/infrastructure error |
| `check --ignore-expect` / `prove --ignore-expect` | Actual outcome exits, including 10/assumption, 11/deadlock (check), 12/invariant or proof obligation, 13/property, 15/unknown and 150/error |

Use `--ignore-expect` in scripts that inspect raw verdicts or require the old exit codes:

```sh
spock check spec/main.spock --model bug --ignore-expect --json
```

Check/prove JSON is **JSON lines**, one actual report per selected case, with additive
`expected`, `expectation_matched` and `passed`. Do not parse several lines as one JSON
object. `spock trace` does not use `expect` to turn a bad observation into a match; its
exit policy is unchanged.

Unknown, unchecked requirements, errors and empty proof scope do not pass expectation
grading. An induction counterexample (CTI) is not necessarily reachable. Bounded triage
can exhibit a reachable witness; not finding one within a depth is not an unreachability
proof. Current proof grading recognizes matching initiation failures as reachable violations;
consecution CTIs remain incomplete for an expected violation even if separate triage reaches
the pre-state. The report retains both the failed obligation and the triage evidence. Raw mode preserves actual exits, not a stronger completeness guarantee.

## Use `exists` for Booleans, `any` for steps

Replace Boolean existential `any` with `exists`; `all` and `choose` keep their meanings:

```text
0.13.0: any p: Proc { self.ready[p] }
0.14.0: exists p: Proc { self.ready[p] }
```

Nondeterministic actions still use `any`. Bound alternatives may be flat:

```text
any p: Proc { self.send(p), self.retry(p) }
```

Every arm starts from the same state. A `require` or `let` inside one arm stays in that
arm; do not hoist it to an enclosing block. `spock fmt` can flatten the redundant spelling
`any p: Proc { any { a(p), b(p) } }` when scope and comments permit. It does **not** infer
which old Boolean `any` expressions should become `exists`; migrate those deliberately.

## Format specs without checking models

`spock fmt` recursively formats `./spec`, including helper libraries; explicit paths
and stdin (`spock fmt -`) are supported. Use `spock fmt --check` in CI: exit 1 means
formatting differs. Comments are preserved and invalid syntax prevents batch writes.
Variants use one constructor per line, small `if` expressions stay compact, and record
updates with fields and multi-element model property lists are multiline. Formatting
does not migrate old Boolean `any` or check models.

## Use `Nat` for nonnegative values

`Nat` includes zero. Rename an existing user-defined alias called `Nat` before adopting
the new built-in. `Nat + Nat`, multiplication, division and remainder preserve Nat;
subtraction and negation return Int. Crossing from Int into Nat is checked, including
nested supported values and explicit `.to_nat()`: negative values are errors, not clamps
or wrapping conversions. `len()` remains Int.

SMT uses unbounded naturals. CPU checks use the existing signed i64 representation and
report overflow; enumerating all of Nat is unsupported. Use finite ranges or sets for
binders. Packed GPU lowering declines Nat and the CLI reports its CPU fallback. A generated
TypeScript `number` declaration is not a proof of nonnegativity or exact large integers.
See [RFD0018](https://github.com/leostera/spock/blob/main/docs/rfds/RFD0018-natural-numbers.md) for boundary/conversion restrictions.

## Resolve imports from one root

`use lib::counter as counter;` names `lib/counter.spock` under one fixed source root, not
relative to each importing file. The default is the nearest containing directory named
`spec`, otherwise the entry file's directory. `--root DIR` overrides module resolution;
for suite commands without paths it also selects DIR. Module paths are `::`-separated
identifiers with an implicit `.spock` suffix, not arbitrary filesystem paths. Absolute
module paths, `..`, escaping links and cycles are refused; shared dependencies are allowed.

A complete project using the new syntax:

```rust
// spec/lib/counter.spock
struct State { count: Nat }
impl State {
    action init() -> State { State { count: 0 } }
    action advance(self) -> State {
        require self.count < 2;
        Self { count: self.count + 1 }
    }
    action next(self) -> State { any { self.advance(), self } }
    fn represented(self) -> Bool { exists n: 0..=2 { n == self.count } }
    fn below_two(self) -> Bool { self.count < 2 }
}
```

```rust
// spec/main.spock
use lib::counter as counter;
model bounded {
    init = counter::State::init;
    next = counter::State::next;
    invariants = [counter::State::represented];
    deadlock = false;
}
model bug {
    ..bounded;
    invariants = [counter::State::below_two];
    expect = invariant(counter::State::below_two);
}
```

From that project's root, the four commands above check both expectations, run the quiet
suite, prove only `bounded`, and check formatting without writing. A formatter check may
exit 1 until you run `spock fmt spec/`; formatting is not a model check.

Library integrations can use `spock_types::Entry` / `load_entry` with an explicit
`SourceRoot` and `Files` reader. Existing published loader signatures remain thin adapters
to the same graph loader. `Files::read` is unchanged; `identity` defaults to lexical identity
for logical in-memory readers. Alias/link-aware readers must override it with resolved
identities and typed `FileIdentityError`s to enforce their root contract. Root inference
uses `SourceRootError`, preserving the underlying I/O cause. See
[RFD0020](https://github.com/leostera/spock/blob/main/docs/rfds/RFD0020-rooted-modules.md) for API and filesystem limitations.

## Create project defaults and connect your editor

`spock init [DIR]` creates a commented `spock.toml` without replacing existing files.
The starter keeps the built-in defaults (CPU checking); uncomment or edit to opt in:

```toml
[check]
max_distinct = 1000000
gpu = false
```

Bare `spock` and `spock check` load the nearest config up to the Git root. CLI flags
override each field; `--no-gpu` forces CPU, `--config FILE` selects one file and
`--no-config` ignores configuration. GPU still falls back to CPU for unsupported models.
Unknown keys are errors. Other commands do not read this config, and it does not change
where `./spec` or imports resolve. See [RFD0024](https://github.com/leostera/spock/blob/main/docs/rfds/RFD0024-project-configuration.md).

`spock lsp` is a stdio authoring server, not a model checker or prover. It supplies
compiler diagnostics, hover, inlay types, formatting, symbols and definitions. The
[editor integrations](https://github.com/leostera/spock/blob/main/editors/README.md) start it when the CLI is available;
highlighting works without it. Neovim installation lives in
[`editors/spock.nvim/README.md`](https://github.com/leostera/spock/blob/main/editors/spock.nvim/README.md). VS Code support lives in the repository,
not a published Marketplace package.

## Keep implementation observations independent

Use `spock trace gen FILE` or `spock test` (`mode = dst` / `mode = drive`) to exercise
real implementations against a model, and pass independently observed post-states to
`spock trace`. Never log model predictions as implementation observations. A finite replay
match does not prove all executions, liveness or complete capture. The
[ecosystem plugins](https://github.com/leostera/spock/blob/main/plugins/README.md) cover Go, pytest, Jest, Vitest, Ruby, Elixir,
Erlang, Gleam, Kotlin, C# and Swift. See [trace validation](https://github.com/leostera/spock/blob/main/docs/rfds/RFD0008-trace-validation.md).

## Spock 0.14.0 at a glance

Summary of the features and compatibility boundaries shipped in **0.14.0** (keep the CLI
and specs at the same release):

- **`exists` and `any`.** `exists x: T { .. }` is the Boolean "there is" quantifier. `any`
  only chooses steps in actions; 0.14.0 rejects it in a `Bool` expression. One binder can
  list several arms: `any p: Proc { self.a(p), self.b(p) }` takes either step for each `p`,
  from the same state. 0.13.0 has no `exists` and writes the Boolean question with `any`.
- **`Nat`.** `0, 1, 2, …`, including zero. `+`, `*`, `/` and `%` of two naturals give a
  `Nat`; subtraction and negation give an `Int`. An `Int` crossing into a `Nat` (or
  `.to_nat()`) is checked: a negative value is an error, never clamped or wrapped.
  `spock check` keeps a `Nat` in a checked signed 64-bit integer, so overflow is an error;
  `spock prove` and `--symbolic` treat it as unbounded. Enumerate a finite range or set,
  not all of `Nat`. `spock check --gpu` declines specs that use `Nat`, which then need the
  CPU check.
- **Rooted `use`.** Rooted imports resolve under one source root for the whole check,
  whichever file the `use` is in: `--root DIR` if given, else the entry file's nearest
  ancestor directory named `spec`, else the entry file's own directory. Items take the last
  segment's prefix, `ledger::Account`, or an alias. Absolute paths, `..`, symlinks that
  escape the root and import cycles are errors; shared dependencies are fine. In 0.13.0,
  `use name;` reads `name.spock` next to the importing file.
- **One suite for `check` and `prove`.** Each takes files or directories (by default
  `./spec`, recursively), an exact `--model NAME` across files, a substring `--filter`, and
  one total `--workers N` budget (else `SPOCK_WORKERS`, else one per core). Bare `spock` is
  `spock check` with the same arguments; in 0.14.0 `spock test` was removed in favor of
  `spock check`. Each model is graded against its `expect`, `ok` by default: exit 0 means
  every model matched, 1 that one gave an unexpected answer, 15 unknown or incomplete solver
  work and 150 errors or an empty selection. Unknown and unchecked results, errors, and
  proofs with no obligations never match. Full output prints every report, including
  counterexamples a model expects; `--quiet` prints `.` or `E` per model, then the
  unexpected details and a summary. `--ignore-expect` gives raw actual-outcome exits (12 for
  a violated invariant, and so on), for debugging and oracle comparisons. `spock check --json`
  and `spock prove --json` print one report per model as JSON lines, with `expected`,
  `expectation_matched` and `passed`. In 0.13.0, `check` and `prove` exit with the raw
  outcome codes and bare `spock` tests the current directory.
- **Proof progress.** `spock prove` shows each model's phase and elapsed time on stderr and,
  once its obligations are planned, how many have finished. It counts obligations, never
  states; `--quiet` and `--json` turn it off. A counterexample to induction may start in an
  unreachable state. A consecution CTI never matches `expect = invariant(..)`, even when
  triage reaches its pre-state (`spock prove` exits 15). A matching initiation failure is a
  reachable violation; a finite `spock check` can also exhibit one.
- **`spock fmt`.** Formats specs and helper libraries (by default `./spec`);
  `spock fmt --check` exits 1 if any would change. `spock fmt -` formats stdin. Comments are
  preserved; variants are vertical, small `if` expressions stay compact, record updates with
  fields and multi-element model property lists are multiline. Invalid syntax prevents batch
  writes; formatting is not a model check.
- **`spock init` and project defaults.** `spock init [DIR]` creates a commented `spock.toml`
  without overwriting. Set `[check].max_distinct` to cap exploration and `[check].gpu = true`
  to try GPU with CPU fallback. Bare `spock` and `spock check` load the nearest config up to
  the Git root. Explicit flags override each field; `--config FILE` selects one file and
  `--no-config` opts out. Unknown keys are errors. Other commands do not load this config,
  and it does not relocate `./spec` or imports.
- **Authoring tools.** `spock lsp` supplies compiler diagnostics, hover, inlay types,
  formatting, symbols and definitions without model checking or proving. The Neovim plugin
  lives in [`editors/spock.nvim`](https://github.com/leostera/spock/tree/main/editors/spock.nvim). Tree-sitter and regex highlighting
  work without the CLI. The repository's VS Code extension is not on the Marketplace.
- **Ten test-runner demos.** In 0.14.0, the integration examples covered Go, pytest, Jest,
  Ruby, Elixir, Erlang, Gleam, Kotlin, C# and Swift as unpublished examples, not new
  integration packages; each checks independently observed implementation state with
  `spock trace`.
