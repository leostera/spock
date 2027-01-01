---
name: spock
description: Write, check, prove and debug `.spock` specs with spock, a modern, statically typed, natively compiled model checking and proof language, and check a system's runs against its spec. Use when designing, reviewing or debugging a concurrent, distributed or stateful algorithm or protocol; when a task mentions spock, TLA+, TLC, PlusCal, TLAPS, model checking, proofs, invariants, deadlocks, liveness or fairness; or when code should be checked against a spec.
---

# spock 🖖

spock is a modern, statically typed, natively compiled model checking and proof language.
A spec says what state a system has and which steps it may take. `spock check` tries every
behavior of a model of the spec, and reports the shortest one that breaks an invariant or a
property. `spock prove` proves invariants by induction across unbounded types and constants.
`spock` (bare, the same as `spock check`) runs a directory of models in parallel against
each model's `expect` (including bug models and unbounded proofs). `spock trace` checks a log of a real
run against the spec and its invariants. A separate parity oracle compares actual answers
with TLC on the translated corpus; historical runs do not validate a newer build by themselves.

## Install

```console
$ npm install -g spock-cli
$ cargo install --locked spock-cli
```

Install from npm first (prebuilt binaries for macOS, Linux and Windows):
`npm install -g spock-cli`, or `bun add -D spock-cli` and then `bun run spock`.
`cargo install --locked spock-cli` builds from source when you prefer Cargo.

This skill targets Spock 0.22.0. Keep the CLI and specs at that release; do not mix the
`Nat`, `exists` or rooted-import examples below with a 0.13.0 binary.

The command is `spock`. Bare `spock` runs `spock check` recursively under `./spec`.
In 0.14.0, `spock check` and `spock prove` share recursive file/directory
selection, exact `--model`, substring `--filter`, one total `--workers` budget and grading
against `expect`. Full output includes expected failing traces; `--quiet` prints dots/E,
then unexpected details and a summary. Check/prove `--json` emits actual reports as JSON
lines with `expected`, `expectation_matched` and `passed`. `spock test` discovers and runs
`test name { .. }` blocks against real implementations (`mode = dst` or `mode = drive` with
automatic `ddmin` counterexample shrinking); use `spock check` to model-check specs.
Use `--ignore-expect` for raw actual-outcome exits in debugging and oracle comparisons.
Unknown, unchecked, empty proof scope and errors do not pass expectation grading.
Proof progress reports phases, elapsed time and real obligation counts on stderr, never
states explored; quiet/JSON suppress it. An induction CTI may be unreachable, not a bug.
These suite changes, `Nat`, `exists` and rooted imports are new in 0.14.0.
`spock skill` prints this file. `spock check --help`, `spock prove --help`,
`spock test --help`, `spock trace --help`, `spock lint --help`, `spock diff --help`,
`spock migrate --help`, `spock daemon --help`, `spock mcp --help` and `spock fmt --help` list
every option.
For setup instructions and basic commands, see [install.md](https://spocklang.dev/install.md); for
the exhaustive syntax reference, see [syntax.md](https://spocklang.dev/syntax.md).
[Moving from 0.13.0 to 0.14.0](https://spocklang.dev/migration.md) explains the syntax, import and
exit-code migration.

## Work in this order

1. **Write the state and the steps.** The state is a struct. Each step is an action that
   returns the next state.
2. **Say what must hold.** An invariant is a function from a state to `Bool`. Add a temporal
   property only for "eventually", with the fairness it needs.
3. **Check a small model:** two or three processes, and the smallest constants that can show
   a problem. Small models find most bugs, in a fraction of a second.
4. **Read the behavior.** A violation prints the shortest behavior that reaches it. Decide
   whether the design or the spec is wrong, fix it, and check again.
5. **Make sure the check can fail.** Break the design on purpose, for example by removing a
   `require`, and see spock report it. An invariant that can't fail checks nothing.
6. **Grow the model** while checks stay fast. Add `symmetry` for interchangeable processes.
7. **Check the code.** Log the real system's steps and run `spock trace` on the log, or check
   them in a Rust test with the `spock_trace` crate.

## An example

Workers take jobs from a pool and finish them. Save this as `jobs.spock`:

```rust
// Workers take jobs from a pool and finish them.

type Worker;

const JOBS: Nat;
type Job = 0..JOBS;

type Status = | Idle | Busy(Job)

struct State {
    todo: Set<Job>,
    status: Map<Worker, Status>,
    done: Set<Job>,
}

impl State {
    action init() -> State {
        State {
            todo: 0..JOBS,
            status: { w -> Idle for w: Worker },
            done: {},
        }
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

    // Every job is to do, being done, or done.
    fn no_job_lost(self) -> Bool {
        all j: Job {
            j in self.todo || j in self.done || exists w: Worker { self.status[w] == Busy(j) }
        }
    }

    // Jobs done stay done.
    fn done_stays_done(self, next: State) -> Bool {
        self.done <= next.done
    }

    fn all_done() -> Temporal {
        eventually(fn(s: State) { s.done.len() == JOBS })
    }
}

model three_workers {
    type Worker = {w1, w2, w3};
    const JOBS = 4;
    init = State::init;
    next = State::next;
    invariants = [State::no_job_lost];
    step_properties = [State::done_stays_done];
    symmetry = [Worker];
    deadlock = false;
}

model finishes {
    type Worker = {w1, w2};
    const JOBS = 3;
    init = State::init;
    next = State::next;
    properties = [State::all_done];
    fairness = [weakly_fair(fn(s: State) { s.next() })];
    deadlock = false;
}
```

These transcripts use `--ignore-expect` to show raw engine answers and exit codes.
Normal suite commands grade `expect` while retaining the same actual counterexamples.

```console
$ spock check jobs.spock --model three_workers --ignore-expect
three_workers: ok, 80 distinct states, depth 9 (321 generated in 0.04 s) 🖖
$ spock check jobs.spock --model finishes --ignore-expect
finishes: ok, 44 distinct states, depth 7 (97 generated in 0.06 s) 🖖
```

Without `require self.status[w] == Idle;`, a busy worker can take a second job and drop the
first. With that line removed, in `jobs_bug.spock`:

```console
$ spock check jobs_bug.spock --model three_workers --ignore-expect
error: invariant State::no_job_lost is violated
  --> jobs_bug.spock:40:8
   |
40 |     fn no_job_lost(self) -> Bool {
   |        ^^^^^^^^^^^
a shortest behavior to a state that violates it, 3 states:
  1  State::init
       todo = {0, 1, 2, 3}
       status = {w1 -> Idle, w2 -> Idle, w3 -> Idle}
       done = {}
  2  State::take(w1)
       todo = {1, 2, 3}
       status[w1] = Busy(0)
  3  State::take(w1)
       todo = {2, 3}
       status[w1] = Busy(1)
three_workers: 6 distinct states, depth 3 (14 generated in 0.03 s)
🖖 "Once you have eliminated the impossible, whatever remains, however improbable, must be the truth." — Spock
```

Each state is under the action and the arguments of the step that reached it. The first
state is printed whole. Each later one shows only what its step changed.

Without its `fairness`, `finishes` fails: nothing forces a step, so a behavior may stop at
the start and stay there forever. That is what "then stutters forever" means:

```console
$ spock check jobs_unfair.spock --model finishes --ignore-expect
error: temporal property State::all_done is violated
  --> jobs_unfair.spock:73:19
   |
73 |     properties = [State::all_done];
   |                   ^^^^^^^^^^^^^^^
a behavior that violates it, 1 state, then stutters forever:
  1  State::init
       todo = {0, 1, 2}
       status = {w1 -> Idle, w2 -> Idle}
       done = {}
finishes: 44 distinct states, depth 7 (97 generated in 0.02 s)
🖖 "The needs of the many outweigh the needs of the few." — Spock
```

## The language

### Declarations

- `type Worker;` is a set of atoms, which each model lists: `type Worker = {w1, w2};`.
  Atoms only compare for equality. Use `Map<Worker, V>` (or `Map<0..N, V>`) for per-entity
  or per-shard state rather than duplicating fields like `w1_state`, `w2_state`.
- `type Status = | Idle | Busy(Job) | Wait { since: Int }` is an enum/variant with optional
  positional or named payloads (matchable with `match` and `require let`). A constructor is
  written bare (`Idle`) when its name is unique in the file or the type expected where it
  stands says which, as in `self.status[w] == Idle`, and as `Status::Idle` otherwise.
- `struct State { .. }` is a struct. A model's state type is the struct its `init` returns.
- `const N: Int;` is given by each model. `const LAST: Int = N - 1;` is derived, and may
  call functions.
- `type Job = 0..N;` is a range, 0 to N - 1, and `0..=N` includes N.
- `use lib::other { type T = T; const N = N; }` uses `lib/other.spock` under one fixed
  source root, not relative to each importer. Its names take the last segment's prefix,
  as in `other::State`, or an alias: `use lib::other as o { .. }`. You can also import items
  directly (`use base::net::Rpc;`, `use base::net::{Rpc, GoodRpc as G};`, `use base::net::*;`);
  selective imports activate only the named structs' trait implementations for model expansion,
  and diamond `use`s share parameter-free modules. The default root is the containing `spec`
  directory, otherwise the entry's directory; `--root DIR` overrides it. `::`-separated
  identifiers have an implicit `.spock` suffix; leading `::` or `/`, `..`, escaping symlinks
  and import cycles are rejected.

Every declaration writes its type: struct fields, constants, and the parameters and result
of every function and action. A `let` takes the type of its value. An empty `{}`, `[]` or
`None` needs a place that gives its type, such as a field, a parameter, a result or the
other branch of an `if`.

### Types

| Type | Values |
|---|---|
| `Bool` | `true`, `false` |
| `Int` | 64-bit integers; overflow is an error in `spock check` (`spock prove` and `--symbolic` use unbounded integers, RFD0009) |
| `Nat` | 0, 1, 2, …; unbounded in SMT, checked i64 representation on CPU; never negative |
| `lo..hi`, `lo..=hi` | integers in a range, with constant bounds |
| `u8`…`u64`, `i8`…`i64` | nominal fixed-width integers: `255u8`, `-128i8`, `18446744073709551615u64` |
| `Set<T>`, `Map<K, V>`, `Seq<T>` | finite sets, maps and sequences; sequences index from 0 |
| `(A, B)`, `Option<T>` | tuples, and `None` or `Some(x)` |

`Nat` includes zero. `+`, `*`, `/` and `%` of two naturals return `Nat`; subtraction
and negation return `Int`. An `Int` crossing into `Nat` is checked (also `.to_nat()`):
negative values are errors, never clamped or wrapped. `len()` stays `Int`. Enumerate a
finite range or set rather than all of `Nat`; packed GPU lowering explicitly declines it.

A state's field whose type has a range in it is checked on every state reached, as TLC
checks `TypeOK`. A state where `x: 0..=2` holds 3 violates the invariant `State.x: 0..=2`.

For wrapping rather than checked addition, write `n.wrapping_add(1u8)` on a `u8`;
`n.saturating_add(1u8)` clamps at 255. Cast explicitly with `.to_u8()` or `.to_int()`.
Fixed-width operations, bitwise operators and shifts preserve their type; enumerate
an explicit set, not the full type. CPU (VM & machine code) and SMT (`spock prove` /
`--symbolic`) paths are supported; packed GPU lowering is not. JSON uses `{"type":"u8","value":"255"}` rather
than a number. Try `spock check specs/packet_sequence.spock`.

### Functions and actions

Functions and actions usually go in `impl State { .. }`, which names them `State::name`.
A method's first parameter is `self`.

```rust
fn sum(s: Seq<Int>) -> Int {                // pure, and may be recursive
    if s.len() == 0 { 0 } else { s.head() + sum(s.tail()) }
}

action init() -> State { .. }               // no `self`: the initial states

action receive(self, p: Proc) -> State {
    require self.pc[p] == Wait;             // a guard: no step where it is false
    require let Some(m) = self.inbox[p];    // a guard that a pattern matches
    let v = one_of(self.values);            // a branch for each element
    let s = self.deliver(p, m);             // a branch for each step of `deliver`
    Self { ..s, inbox: s.inbox.update(p, None), got: s.got | {v} }
}
```

- An action's body is statements and then a step. A model's `init` and `next` return the
  state struct; helper actions may return any type (e.g., `action coin_flip() -> Bool`,
  `action send(self, m: Msg) -> (Self, Ack)`) and bind via `let pat = act(..);`.
- **Traits, opaque `any Trait` fields, and linearity:** Declare an opaque interface with
  `trait Net { action init() -> Self; fn pending(&self) -> Int; spec fn in_flight(&self) -> Set<Msg>; action send(self, m: Msg) -> (Self, Ack); }`,
  implement it with `impl Net for GoodNet { .. }`, and hold it in state as `net: any Net`.
  Actions can only call methods declared on the trait (`spec fn` is invariant/property-only);
  `self` consumes the handle linearly (requiring the returned handle back in `State` and
  forbidding `require` after the call), while `&self` borrows read-only. Models that leave
  `Net` unpinned expand automatically across every `impl Net` in scope (`m[Net=GoodNet]`,
  `m[Net=ShittyNet]`), or pin one with `type Net = GoodNet;`. Wrapper structs compose over
  concrete impls (`struct Flaky { inner: Mem }`).
- **Generics (`<T>`):** `type` (variants and aliases), `struct`, `trait`, `impl`, and
  `any Trait<..>` accept explicit type parameters (`type Res<T, E> = | Ok(T) | Err(E)`,
  `trait Net<N, M> { .. }`, `struct GoodNet<N, M> { .. }`,
  `impl<N, M> Net<N, M> for GoodNet<N, M> { .. }`, `net: any Net<Node, Msg>`). Everything
  monomorphizes with no type inference; pass explicit turbofish args when constructing
  associated items (`Net::<Node, Msg>::init()`, `Bag::<K, V>::empty()`, `Res::<Int, Err>::Ok(1)`)
  or annotate `let net: any Net<Node, Msg> = Net::init();`. Pin generic traits in a model with
  `type Net<Node, Msg> = GoodNet<Node, Msg>;` (or short `type Net<Node, Msg> = GoodNet;`).
  Use `use m { type T = ..; const N = ..; }` when parameterizing a whole spec by constants.
- `Self { ..self, x: 1, m: self.m.update(k, v) }` is `self` with `x` and `m` replaced.
  Everything it doesn't name stays the same, so there is no `UNCHANGED`. `..base` comes
  first, `Self` is the type of the `impl`, and `Self { ..self, x }` is short for `x: x`.
- `m.update(k, v)` adds `k` to the map `m` or replaces its value, and `s.update(i, v)`
  replaces the element at index `i` of the sequence `s`, which must have one. A part of a
  part is an update in an update: `self.n.update(k, N { ..self.n[k], f: 2 })`.
- `any { self.a(), self.b() }` takes either step, `any p: Proc { self.a(p) }` takes a
  step for each process, and `any p: Proc { self.a(p), self.b(p) }` takes either for each
  process, all from the same state. The successors are all of theirs. `any` only chooses
  steps: for "there is", a `Bool`, write `exists p: Proc { .. }`.
- A step is named by the innermost action it reaches through calls on `self` in tail
  position — including `let s = self.helper(x); s`, which still names `helper(x)` rather
  than the outer wrapper. Reports, JSON witnesses, and traces use that innermost name and
  its arguments. To keep a stable public action boundary (with the external request's
  name and arguments) while sharing state-update logic across actions, put the shared
  update in a pure `fn` that returns `State` and call it from the public `action` (e.g.
  `fn with_value(self, n: Int) -> State { Self { ..self, value: n } }` called by
  `action publish(self, req: Int) -> State { self.with_value(req + 1) }`).
- A `fn` can't call an action, except inside `enabled(..)` and `steps_to(..)`, and actions
  can't be recursive. `one_of`, `require` and `any` around steps appear only in actions.

### Expressions

| spock | Meaning |
|---|---|
| `a && b`, `a \|\| b`, `!a`, `a ==> b` | logic |
| `a == b`, `a != b`, `<`, `<=`, `+`, `-`, `*`, `/`, `%` | comparison and arithmetic |
| `x in s`, `s \| t`, `s & t`, `s - t`, `s <= t` | membership, union, intersection, difference, subset |
| `{a, b}`, `{}`, `0..N`, `1..=N`, `{ f(x) for x in s if p(x) }` | sets |
| `{ k -> v for k in s }`, `{ (a, b) -> 0 for a: A, b: B }`, `m[k]`, `m.keys()` | maps |
| `[a, b]`, `s ++ t`, `s.push(x)`, `s[i]`, `s.head()`, `s.tail()` | sequences |
| `s.len()`, `s.subsets()`, `maps(s, t)` | size, all subsets, all maps from `s` to `t` |
| `s.min()`, `s.max()` | the least and the greatest of a set of integers |
| `all x in s { p }`, `exists x: T { p }` | for all, there exists |
| `choose x in s { p }` | the least `x` with `p` |
| `if c { a } else { b }`, `match e { P => a, .. }` | conditionals; `match` must cover every value |
| `S { ..e, f: 1 }`, `m.update(k, v)`, `m.remove(k)`, `t.0` | update, tuple field |
| `enabled(self.a(x))` | `a(x)` can take a step |

- A binder is `x in s` or `x: T`, or a tuple of names: `{ v for (b, v) in votes }`.
- In a `match` arm, braces after `=>` start a block, so put a set or a map value in
  parentheses: `None => ({})`.
- A struct literal as the subject of an `if` or a `match` needs parentheses.

### Properties

```rust
fn safe(self) -> Bool { .. }                      // an invariant
fn grows(self, next: State) -> Bool { .. }        // a step property, of every step
fn progress() -> Temporal {                       // a temporal property
    all p: Proc {
        leads_to(fn(s: State) { s.pc[p] == Wait }, fn(s: State) { s.pc[p] == Critical })
    }
}
```

Temporal formulas are built with `always(..)`, `eventually(..)`, `leads_to(a, b)`, `!`, `&&`,
`||` and `==>`, over closures of a state, `fn(s: State) { .. }`. A closure of a step,
`fn(s: State, next: State) { .. }`, needs `always` or `eventually` around it.

For questions about alternative futures, a branching-time property is checked at **every
initial state** on the complete graph. `possibly(P)` means some path reaches `P`;
`inevitably(P)` means every progressing path does. `always(possibly(P))` means recovery
remains possible at every reachable state, not that every run recovers. `possibly_next(P)`
requires one step that actually changes the state. `within(2) { inevitably(P) }` allows at
most two state changes, not two seconds or two checks. A deadlock outside `P` fails even
with a large bound. Try `spock check specs/recovery_choices.spock`. For the supported
fragment and restrictions see RFD0012. These operators are available starting in v0.13.0.

In 0.14.0, `possibly_fair(P)` asks for a path to P that can **continue fairly**.
Try `spock check specs/fair_recovery.spock --model fair --json`. Successful top-level
`possibly` and `possibly_fair` queries show one shortest prefix in `witnesses`, not
in the counterexample `trace`. Every initial is checked even though only one example
is shown. The prefix alone does not prove an infinite run is fair.

To check a history, write `always(State::shipped ==> once(State::signed))`. The sign-off
must have happened on the very path that shipped the item. `since(P, Q)` starts at Q;
`previously(P)` is initially false and counts even a stutter, while `prev_distinct(P)`
reads the preceding different state run. See `specs/shipping_history.spock`.

For a finite random choice, write `random x in SET { STATE_EXPR }` in a direct arm of
`next`. A scheduler picks an arm of `any`; it does not pick the outcome of a draw.
Ask `almost_surely(eventually(State::delivered))` about every scheduler, or
`positively_all` / `positively_exists` about a positive chance. No weights or sampling:
`spock check specs/retrying_delivery.spock` contrasts retry, parking, and permanent loss.

## Models

A model picks the values to check with and what must hold. A file may have several.

| Setting | Means |
|---|---|
| `..fixed;` | first in a model: inherit `fixed`'s types, constants and settings, overriding any redeclared |
| `type Worker = {w1, w2};` | the atoms of `type Worker;` |
| `const JOBS = 3;` | the value of a `const` declared without one |
| `init = State::init;`, `next = State::next;` | the initial states, and the steps |
| `invariants = [State::safe];` | functions of a state that must hold in every state reached |
| `step_properties = [State::grows];` | functions of a step that must hold of every step |
| `properties = [State::all_done];` | temporal properties |
| `fairness = [weakly_fair(fn(s: State) { s.next() })];` | which actions must eventually take a step |
| `assumptions = [enough_jobs];` | `fn() -> Bool` of the constants, checked first |
| `constraints = [State::bounded];` | states outside one are checked, but not explored |
| `step_constraints = [State::fair_step];` | a step outside one is checked, but the state it reaches isn't explored |
| `symmetry = [Worker];` | states that differ by renaming workers count as one |
| `deadlock = false;` | a state with no step isn't a violation; it is by default |
| `terminal = State::is_done;` | valid terminal states (`fn(self) -> Bool`) when `deadlock` is true |
| `hidden = [State::lose];` | steps that a system's traces don't log |
| `expect = invariant(State::safe);` | what `spock check` expects (`ok` by default) |
| `spec = main;`, `refines = [other::main via State::as_other];` | see Refinement, below |

- **Model inheritance.** Start a bug or variant model from a base model with `..fixed;`
  first: `model bug { ..fixed; const CHECK = false; expect = invariant(State::safe); }`.
  It keeps everything `fixed` set and replaces only what it names.
- **Fairness.** `weakly_fair(a)` is TLA+'s `WF`: an action that stays enabled eventually
  takes a step. `strongly_fair(a)` is `SF`: an action enabled again and again eventually
  takes one. For each process, write
  `fairness = [all p: Proc { weakly_fair(fn(s: State) { s.step(p) }) }];`.
- **Deadlock and terminal states.** Deadlock is checked by default: a reachable state with
  no step is a violation. Set `terminal = State::is_done;` when valid terminal states may
  stop (without writing a manual `action done` stutter) while unexpected deadlocks must
  still fail, or `deadlock = false;` when any state may stop.
- **Constraints** bound a model whose state grows forever, such as a counter or a queue.
- **Refinement.** `spec main { init = ..; next = ..; fairness = [..]; }` names a behavior, and
  a model may say `spec = main;` in place of `init`, `next` and `fairness`.
  `refines = [other::main via State::as_other];` checks that this spec implements `other`'s
  `main`, through a function from this state to the other's.

- **Inductive invariants and unbounded proof models.** Set `inductive = [State::inv1, ..];`
  when an inductive invariant is stronger than `invariants`. Models checked by `spock prove`
  or `spock check --symbolic` may leave abstract types (`type RM;`) and constants
  (`const N: Int;`) unbound to prove safety for all sizes. `spock check` (and bare `spock`)
  automatically dispatches models with unbound types or constants to `spock prove` (matching
  `expect`, and requiring `deadlock = false;` and no unchecked liveness properties to pass
  `expect = ok`), so finite checks and unbounded proofs can live side by side in one `.spock`
  file and both run in CI. On unbounded sets and maps in `spock prove`, `len() == 0`,
  `len() <= 1`, `len() == 1`, and `len() >= 2` are supported directly; for larger
  cardinalities, write `all`/`exists` quantifiers.

## Formatting

`spock fmt` uses four spaces, a 100-column target and LF endings. Variants are vertical;
small `if` expressions stay compact, while record updates with fields and multi-element
model property lists are multiline. It preserves comments,
literal spellings, parentheses and item order, except for checked canonicalization of
redundant bound choices (`any p: P { any { a(p), b(p) } }` to flat arms when scope/comments
permit). It does not migrate Boolean `any` to `exists`, sort imports or require models to
type-check. Invalid syntax in a selected file prevents
batch writes. Write mode refuses changed read-only files and file symlinks; check mode
can inspect them. Each replacement is atomic, but the batch is not a transaction. These
commands are available in 0.14.0, not in 0.13.0.

## Project setup and editors

`spock init [DIR]` creates a commented `spock.toml` without overwriting an existing file.
Bare `spock` and `spock check` read the nearest config up to the Git root. The only settings
are `[check].max_distinct` (positive state budget) and `[check].gpu` (try GPU, with CPU
fallback). Explicit CLI flags override each field; `--no-gpu` forces CPU, `--config FILE`
selects one file and `--no-config` ignores configuration. Unknown keys are errors. Other
commands do not read this configuration, and it does not relocate `./spec` or import roots.

`spock lsp` runs a stdio authoring server: compiler diagnostics, hover, inlay types,
formatting, document symbols and definitions, including unsaved imported buffers. It never
checks or proves models. The Neovim plugin lives in `editors/spock.nvim` (see its README
for the lazy.nvim `config` hook adding it to `rtp`). Highlighting works without the binary;
the repository's VS Code integration is not a published Marketplace package.

The [ecosystem plugins](../../plugins/README.md) cover Jest, Go, pytest, Ruby,
Elixir, Erlang, Gleam, Kotlin, C# and Swift. They are unpublished examples, not integration
packages. Replay model-selected inputs and record independently observed implementation
post-state; never use model predictions as observations.

## Running checks

| Command | Does |
|---|---|
| `spock` | runs `spock check` with the same arguments: recursively under `./spec` by default |
| `spock check` | recursively checks every model under `./spec`; `--model NAME` selects matching names across files |
| `spock check [PATHS...]` | checks every selected model in files/directories against `expect`, including multi-model files |
| `spock check FILE --model NAME` | checks one model of several |
| `spock check FILE --gpu` | GPU-accelerated exact-state check (Apple Silicon Metal / Linux CUDA; automatic CPU fallback) |
| `spock check FILE --exact` | disables automatic COI + POR reductions for exact unreduced BFS counts (1:1 with TLC) |
| `spock check FILE --symbolic --depth N` | bounded symbolic model checking via SMT up to N steps |
| `spock prove [PATHS...] [--model NAME]` | proves the selected models' applicable obligations (built-in pure-Rust EPR + native SMT; optional `--solver z3\|cvc5`), then grades their expectations |
| `spock test [PATHS]` | discovers and runs `test name { .. }` blocks (`mode = dst` WASI/native DST or `mode = drive` + `ddmin`) |
| `spock test --list --json` | lists discovered `test` blocks without running them |
| `spock trace FILE TRACE` | checks a run log (file or `-` for stdin) emitted by your test suite against a model |
| `spock trace gen FILE` | generates concrete valid NDJSON traces (`--strategy coverage\|random\|bfs`), or enumerates bounded reachability/projection witnesses (`--goal FN`, `--project FN`, `--max-depth N`, `--limit N`, `--inputs-only`) |
| `spock lint [PATHS...]` | finds modeling bugs and state-space bloat, with concrete fixes and verification hints |
| `spock diff [A B]` | compares specs structurally and behaviourally (pair mode or git mode) with `--workers N`, `--max-states N`, `--structural`, and `--no-cache` |
| `spock migrate FILE.tla [FILE.cfg]` | migrates a TLA+ (`.tla` + `.cfg`) or Quint (`.qnt`) spec into typed `.spock` |
| `spock fmt [PATHS...]` | formats files/directories recursively; defaults to `./spec`, including helper libraries |
| `spock fmt --check [PATHS...]` | does not write; exits 1 if any selected source needs formatting |
| `spock fmt -` | formats stdin to stdout, without loading imports or checking models |
| `spock daemon start\|status\|watch\|stop` | manages the local Spock daemon (warm Cranelift JIT cache, file-watching pre-warmer, OOM watchdog) |
| `spock mcp [--root DIR]` | serves 23 MCP tools (check, prove, lint, fmt, trace, diff, interactive model REPL `session_{state,step,rewind,eval}`, `test_run`, `migrate`) and 3 resources (`spock://skill`, `spock://daemon/status`, `spock://violations`) over stdio |
| `spock x ir\|types\|dump-smt\|memory` | hidden developer utilities (lowered IR, TypeScript trace types, SMT-LIB2 dumps, host RAM stats) |
| `--filter SUBSTR` | check/prove/lint: select models whose `FILE MODEL` contains SUBSTR |
| `--workers N` | one total suite search/solver budget; default `$SPOCK_WORKERS`, otherwise available cores |
| `--root DIR` | fixed module root for check/prove/test/trace/lint; without suite paths, also selects DIR |
| `--quiet` | check/prove/lint: compact summary output; grading is unchanged |
| `--max-distinct N` | stops with an error after N distinct states |
| `--max-memory SIZE` | stops cleanly with `"Out of available memory"` above SIZE (e.g. `16G`, `4096M`, `75%`; host safety reserve is always enforced) |
| `--json` | check/prove: actual-report JSONL plus assessment metadata; trace/test/lint/migrate emit structured JSON |
| `--no-cache` | checks again, even when the cache has the answer |

| Default interface | Exit policy in 0.14.0 |
|---|---|
| `check` / `prove` | 0: all expectations match completely; 1: unexpected semantic answer; 15: unknown/incomplete scope; 150: source/checker/infrastructure error |
| `fmt --check` | 0: already formatted; 1: differs; 150: selection/syntax/I/O failure |
| `test` | 0: all selected `test` blocks match their expectation; 1: failure or coverage gate miss; 150: spec error |
| `diff` | 0: identical, bisimilar, or refines; 1: differs; 15: unknown; 150: error |
| Invalid command line | 2 |

For raw check/prove exits, pass `--ignore-expect`: 0/actual success, 10/false assumptions,
11/deadlock (check), 12/invariant or inductive obligation, 13/property, 15/unknown and
150/error. A raw success exit alone is not a complete proof when scope is unchecked.
`trace` retains 0/match, 12/invariant, 13/step property, 14/divergence, 16/matched but failed
coverage gates, and 150/error. It never grades the model's `expect`.

- `spock check --gpu` JIT-compiles bit-packed exact-state kernels to Apple Silicon Metal
  (macOS) or zero-SDK NVIDIA CUDA/PTX (Linux) with zero lossy fingerprints, replaying
  violations on CPU for shortest traces and falling back to CPU when a model is ineligible.
- A check of the same model with the same options by the same build answers from the cache,
  and says so on stderr. Use `--no-cache` when timing.
- `spock diff` caches migrated TLA+/Quint output in the content-addressed `spock_cache`
  store (`<cache-root>/migrate/v2`). Use `--no-cache` or `SPOCK_NO_CACHE=1` to bypass it,
  and `SPOCK_TIMINGS=1` for per-phase timings on stderr.
- `--json` prints `version`, `spec`, `model`, `outcome`, `distinct`, `generated`, `depth`,
  `seconds`, `unchecked` and `trace`, plus CLI `expected`, `expectation_matched` and
  `passed`. Suite success may include an expected counterexample; inspect `outcome`, not
  just the process exit. `outcome.kind` is `ok`, `assumption`, `invariant`,
  `step_property`, `property`, `deadlock` or `error`. A violation has a `name`, and an error
  has a `message` and a `location`. `trace` is a list of `{ action, args, state }`.
- In JSON, a struct is an object, a set, a sequence or a tuple is an array, a map is an
  array of `[key, value]` pairs, an atom or a constructor without fields is its name, and a
  constructor with fields is `{ "Name": fields }`, as in `{ "Busy": 0 }`.

## Check a run of the system

Log each step of a real run as a line of JSON: the action, its arguments after `self`, and
what the code can see of the state after the step. The first line is the initial state. A
line may leave out any field, and the spec fills it in with every value it allows:

```json
{"state":{"todo":[0,1,2],"done":[]}}
{"action":"take","args":["w1"],"state":{"todo":[1,2]}}
{"action":"take","args":["w1"],"state":{"todo":[2]}}
```

```console
$ spock trace jobs.spock run.jsonl --model finishes
error: no behavior of finishes matches line 3 of run.jsonl
 --> run.jsonl:3:1
  |
3 | {"action":"take","args":["w1"],"state":{"todo":[2]}}
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
the spec takes State::take here only as State::take(w2)
a behavior that matches lines 1 to 2, 2 states:
  1  State::init  // line 1
       todo = {0, 1, 2}
       status = {w1 -> Idle, w2 -> Idle}
       done = {}
  2  State::take(w1)  // line 2
       todo = {1, 2}
       status[w1] = Busy(0)
finishes: a behavior matches 2 of 3 states of run.jsonl (at most 1 candidate state, 10 generated in 0.02 s)
🖖 "Speculation is unnecessary when the facts contradict the model." — Spock
```

The worker `w1` took a second job while it was busy, which the spec doesn't allow. `spock
trace` also checks the model's range types, `invariants` and `step_properties` on every
initial, hidden and logged state or step along the trace (exiting 12 or 13 on a violation).

To catch misspelled actions and wrong argument tuples in TypeScript, generate the types
with `spock x types jobs.spock --model finishes > jobs-trace.ts`. Use `satisfies InitEvent`
for the first line and `satisfies StepEvent` for later lines, importing the types from
that file. This checks the shape of an observation, not whether the step is possible;
still pass the recorded lines to `spock trace`.

- A line without an action is any step, or none. Leave a field out to say it wasn't
  observed; `null` for a non-`Option` field and `{}` for a non-empty struct are errors.
  In `args`, `null` means `Option::None` for an `Option<T>` parameter (the same as
  `"None"`) and an unknown positional argument only for non-`Option` parameters. To leave
  an `Option<T>` argument unknown in a JSON trace, omit `"args"` on that line (JSON has
  no per-slot wildcard distinct from `None`; behavior-text traces accept `_` in any slot).
  A line may give one key of a map as a path: `{"status[w1]": "Idle"}`.
- Steps the system can't log, such as a lost message, go in the model's `hidden`. Any
  number of them may come between two lines.
- Log a step while the code still holds what makes it atomic, such as its lock. Otherwise
  another step can come between the change and its line.
- A behavior that `spock check` prints is a trace too. Pass `-` as the trace path
  (`spock trace jobs.spock - --model finishes --json`) to read a trace from stdin.
- Enforce trace coverage with `--require-all-actions`, `--require-actions a,b`,
  `--require-all-fields` (expanding nested struct fields as `p.a`, `p.b`),
  `--require-fields f,g`, `--require-all-fields-every-state`,
  `--require-fields-every-state f,g`, `--max-stutters N`, `--max-hidden N`,
  `--require-terminal` (established completion across all surviving final candidates), and
  `--complete` (requiring a trailing `{"end": true}` marker line) — all exit 16 on a gate
  failure; `--json` always includes `"coverage"`. Pass `--observe-fields f,g` to project a
  captured trace to selected state fields without rewriting it (identified in text and JSON),
  or pass multiple trace files (`spock trace spec.spock a.jsonl b.jsonl ...`) to check each
  independently from `init` while gating union action/field coverage across the suite.
- On a failed `spock prove`, spock automatically triages CTI pre-states up to
  `--triage-depth N` (default 6; 0 disables) to tell you whether a pre-state is reachable
  (with a concrete witness) or not found within N steps. The latter leaves reachability
  beyond the bound unresolved; it does not prove the CTI unreachable.

In a Rust test, with `spock_trace = "0.22"` and `serde_json = "1"`:

```rust
use serde_json::json;

let trace = spock_trace::Trace::new();
trace.init(json!({ "todo": [0, 1, 2], "done": [] }));
// Where the code takes a step, while it holds the lock:
trace.step("take", "w1", json!({ "todo": [1, 2] }));
// At the end of the test:
spock_trace::check("jobs.spock", Some("finishes"), &trace).unwrap();
```

`check` fails with what `spock trace` prints. `args` is one value, a list, or `()`.
`Trace::to_file(path)` and `Trace::for_test(name)` (with `SPOCK_TRACE_DIR`) also write
`.jsonl` files for `spock trace`. To capture traces directly from `tracing` events or `log`
records in `cargo test` without changing production code, enable `features = ["tracing"]`
(`spock_trace::tracing::{Layer, capture}`) or `features = ["log"]`
(`spock_trace::log::{Logger, capture}`). To record outside tests without spock's compiler
and engine, depend on `spock_trace` with `default-features = false`.

## Mistakes to avoid

- **A state space that never ends.** A field of type `Int` or `Nat` that only grows makes the check
  hit the host memory safety limit (`Out of available memory`). Give the field a range, add a
  constraint, or pass `--max-distinct` / `--max-memory`.
- **Forgetting `terminal = State::is_done;` or `deadlock = false;`** for a system that is
  meant to stop. Use `terminal` when only valid final states may stop (and unexpected
  deadlocks should still fail), or `deadlock = false;` when any state may stop.
- **"eventually" without fairness.** Without fairness, a behavior may stop taking steps at
  any point, so an `eventually` that doesn't hold at the start fails there.
- **Symmetry with temporal properties.** spock refuses to check liveness under symmetry.
  Put temporal properties in a model without `symmetry`.
- **`choose` over a symmetric type.** It answers the least atom, which a renaming changes, so
  the check may miss states, as in TLC.
- **Untyped empty values.** `{}`, `[]` and `None` need a place that gives their type. Write
  `let e: Set<Int> = {};`, or put them in a field, a parameter or a result.
- **Braces around one value make a set.** `let x = { s.x > 0 };` is a set of one `Bool`
  (outside `fn(...) { ... }`, `if`, `match`, `all`/`exists`, and `any` blocks). Group expressions
  with parentheses. In a `match` arm, braces start a
  block, so a set there is `({ .. })`.
- **Sequences index from 0,** and there is no sequence comprehension. Subset is `<=`.
- **Atoms belong to models.** A spec can't name a model's atoms, such as `w1`, but a model's
  `const` can. `min` and `max` take only integers.
- **`_` is a value only in traces,** where it means unknown.
- **Views.** `view = State::my_view;` projects states for deduplication (RFD0007); note views
  apply to explicit-state safety/deadlock checking and require CPU checking.

## Test real implementations (`spock test`)

Declare `test name { .. }` blocks alongside models in `.spock` files and run them with
`spock test` (defaults to recursive `./spec`). `..base;` inherits from another `test` block.

### `mode = dst` (universal WASI / deterministic simulation)

Compile your service (or a thin simulation harness) to WASI Preview 1 or Preview 2 (`.wasm`) —
or use a built-in native runtime (`rust`, `go`, `bun`, `node`, `python`, `ruby`, `beam`, `exec`)
— and point `entry` at it relative to the project root (the parent of `spec/` or manifest dir):

```spock
test wal_wasi_dst {
    model = wal_durable;
    mode = dst;
    runtime = wasm;               // built-in deterministic WASI P1/P2 host inside `spock`
    entry = "build/wal.wasm";     // path from project root
    seeds = 50;
    steps = 30;
    faults = { crash: 20, drop: 15 };
    coverage = strict;            // `strict` (all actions + non-ghost fields) or `partial`
    expect = ok;                  // ok | diverges | coverage | invariant(Name) | property(Name)
}

test wal_bug_no_fsync {
    ..wal_wasi_dst;               // inherit base test and inject a bug flag
    args = ["--bug-no-fsync"];
    expect = diverges;
}
```

How `mode = dst` runs each seed:
- Spock injects `SPOCK_SEED`, `SPOCK_STEPS`, and `SPOCK_FAULTS` (JSON object) into the guest.
- Inside `runtime = wasm`, Spock's built-in WASI host (`spock x dst-wasm`, no separate binary
  needed) exposes deterministic virtual clocks, VFS (power loss, torn writes, corruption),
  virtual network (partitions, drops, reordering), host SQLite snapshots, and the
  `/dev/spock_ctl` JSON-lines control plane (`{"op":"ping"}`, `{"op":"time.advance","ms":100}`,
  `{"op":"vfs.power_loss"}`, `{"op":"faults.chaos","intensity":"medium"}`, etc.).
- Your simulation writes observed NDJSON lines to stdout (`{"state":{...}}` for init, then
  `{"action":"...","args":[...],"state":{...}}` per step); Spock validates every seed against
  the model. Replay any seed deterministically with
  `spock test FILE --test NAME --local --seed N --steps S`.

### `mode = drive` (model-driven stdio testing + `ddmin` shrinking)

```spock
test ledger_drive {
    model = conserved;
    mode = drive;               // model-driven search + automatic ddmin counterexample shrinking
    runtime = bun;              // rust | js | bun | node | python | ruby | go | beam | exec
    entry = "driver/ledger.ts"; // resolved from project root
    args = ["--flag"];          // optional extra args passed to entry
    strategy = coverage;        // `coverage` (state-novelty + epsilon-random) or `random`
    seeds = 50;
    steps = 30;
    faults = { drop: 10, reorder: 20 }; // percentages 0..=100
    shrink = true;              // ddmin counterexample shrinking (default true in mode = drive)
    disabled_every = 4;         // optional: probe strictly-disabled inputs every N steps (F0022)
    coverage = strict;          // `strict` (all actions + non-ghost fields) or `partial`
    expect = ok;                // ok | diverges | refused_enabled | coverage | invariant(Name) | property(Name)
}
```

In `mode = drive`, `spock test` spawns your driver once and exchanges
one JSON object per line on stdin/stdout:

```text
-> {"op":"reset","run":0,"seed":0,"faults":{}}
<- {"state":{"free":2,"held":0}}
-> {"op":"step","action":"State::reserve","args":[]}
<- {"outcome":"took","state":{"free":1,"held":1},"saw":[]}
-> {"op":"quit"}
```

- `action` is the **qualified** spec action name (e.g. `"State::reserve"`; drivers may match on
  the short suffix after `"::"`).
- `outcome` is optional (default `"took"`): `"took"` applied the step, `"refused"` rejected it
  (must leave `state` unchanged; refusing an `All`-enabled step fails with `refused_enabled`),
  and `"unsupported"` drops that `(action, args)` for the rest of the run.
- `saw` is optional: intermediate states observed mid-call (via callbacks/hooks). Spock checks
  every intermediate state and that the final `state` follows from the last one via `mark`/`rewind`.
- Return `{"error":"..."}` if an operation fails unexpectedly. During `ddmin` shrinking, Spock
  only replays model-enabled actions (`require` guards hold) and truncates to the minimal
  failing prefix preserving the original failure class.
- Replay any failing seed deterministically with `spock test FILE --filter NAME --seed N`.

### Language SDKs & how to install them

Every language plugin supports `spock trace`, `mode = drive`, and `mode = dst` (`DstEnv`,
SplitMix64 `DstRng`, NDJSON `DstEmitter`, and `/dev/spock_ctl` `DstCtl`). Only `spock_trace`
(crates.io) and `spock-cli` / `vitest-spock` / `tear-spock` (npm) are published to registries
today; install the rest directly from `https://github.com/leostera/spock`:

| Language | Package / SDK | How to install |
|---|---|---|
| **Rust** | `spock_trace` (`spock_trace::dst`) | `cargo add spock_trace` (crates.io) |
| **JS / TS** | `vitest-spock`, `tear-spock`, `spock-trace`, `jest-spock` | `npm i -D vitest-spock` (npm); `spock-trace`/`jest-spock` from `plugins/npm/*` on GitHub |
| **Go** | `spocktest` + `spocktest/dst` | Clone/vendor `plugins/go/spocktest` (or `replace` in `go.mod`) |
| **Python** | `spock-trace` + `pytest-spock` (`spock_trace.dst`) | `pip install "git+https://github.com/leostera/spock.git#subdirectory=plugins/pypi/spock-trace"` (and `pytest-spock`) |
| **Ruby** | `spock-trace` + `minitest-spock` (`Spock::Dst`) | `gem "spock-trace", git: "https://github.com/leostera/spock", glob: "plugins/rubygems/spock-trace/*.gemspec"` |
| **Elixir / Erlang** | `spock` + `ex_unit_spock` (`spock_dst`) | `{:ex_unit_spock, git: "https://github.com/leostera/spock", sparse: "plugins/hexpm/ex_unit_spock"}` |
| **Gleam** | `gleeunit_spock` (`gleeunit_spock/dst`) | Local path dep to `plugins/hexpm/gleeunit_spock` from a checkout |
| **Swift** | `xctest-spock` (`SpockTrace`, `SpockDrive`, `DstCtl`) | Local SwiftPM package path to `plugins/swiftpm/xctest-spock` |
| **Kotlin / JVM** | `spock-trace` + `spock-junit5` (`SpockDrive`, `DstCtl`) | Clone & run `./gradlew :spock-trace:publishToMavenLocal :spock-junit5:publishToMavenLocal` in `plugins/maven/` |
| **C# / .NET** | `Spock.Trace` + `Spock.Xunit` (`SpockDrive`, `DstCtl`) | Clone & `dotnet pack` or `dotnet add reference` to `plugins/nuget/Spock.Trace` |

## Actors & Configurable Mailboxes

Message-passing protocols can be written with contextual `actor` declarations (RFD0026) that
desugar to standard Spock structs and actions before type checking and IR lowering:

```rust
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

struct TwoPhase { tm: TM, rms: Map<RM, ResourceManager> }
```

- `self` is the actor's local state; `&self` is its PID/address inside a `Map<Id, Actor>` pool
  (and `send(self, msg)` is shorthand for self-send);
  `send(target, Msg(..))` and `send_all(Id, Msg(..))` are structurally typed against the
  target actor's `receive` arms.
- Composing actors as fields of any `struct S` synthesizes `S::init`, `S::next`, and `S::done`
  (auto-wired to `terminal` when any actor declares `done(self)`).
- Configure transport semantics per `model` via `mailbox = [...]` (defaults: `[Ordered, RepeatsAllowed, Ephemeral]`):
  - Ordering: `Ordered` (FIFO), `Selective` (BEAM-style oldest-matching), `Unordered`
  - Multiplicity: `RepeatsAllowed` (e.g. `[1, 1, 1]`), `Deduplicated`
  - Durability: `Ephemeral` (cleared on `done`/crash), `Durable` (persists across crashes)
  - Optional capacity: `Cap(N)`
- Inject network/node faults per `model` via `faults = [drop, duplicate, reorder, crash]`
  (automatically marked `hidden` for trace validation).

## Coming from TLA+

For complete migration walkthroughs (including `spock migrate`), see
[Migrating from TLA+](https://spocklang.dev/migrate_from_tla.md) and
[Migrating from Quint](https://spocklang.dev/migrate_from_quint.md).

| TLA+ | spock |
|---|---|
| `VARIABLES x, pc` | `struct State { x: Int, pc: Map<Proc, Pc> }` |
| `CONSTANT Proc`, and `Proc <- {a, b}` in the `.cfg` | `type Proc;`, and `type Proc = {a, b};` in a model |
| `Init`, `Next` | `action init() -> State`, `action next(self) -> State` |
| `\E p \in Proc : A(p)` when `A` is an action | `any p: Proc { self.a(p) }` |
| `\E p \in Proc : P(p)` when `P` is a predicate | `exists p: Proc { self.p(p) }` |
| `\A p \in Proc : pc[p] = "done"` | `all p: Proc { self.pc[p] == Done }` |
| an enabling condition | `require cond;` |
| `x' = x + 1 /\ pc' = [pc EXCEPT ![p] = "done"] /\ UNCHANGED y` | `Self { ..self, x: self.x + 1, pc: self.pc.update(p, Done) }` |
| `[x \in S \|-> e]`, `DOMAIN f`, `[S -> T]` | `{ x -> e for x in S }`, `f.keys()`, `maps(S, T)` |
| `SUBSET S`, `Cardinality(S)`, `CHOOSE x \in S : P` | `S.subsets()`, `S.len()`, `choose x in S { P }` |
| `<<a, b>>`, `Append(s, x)`, `s \o t`, `Head(s)`, `Tail(s)` | `[a, b]`, `s.push(x)`, `s ++ t`, `s.head()`, `s.tail()` |
| `[]P`, `<>P`, `P ~> Q`, `[][A]_vars` | `always(..)`, `eventually(..)`, `leads_to(..)`, a step property |
| `WF_vars(Next)`, `SF_vars(A)` | `weakly_fair(State::next)`, `strongly_fair(State::a)` |
| `ASSUME`, `INVARIANT`, `PROPERTY`, `CONSTRAINT`, `SYMMETRY` | `assumptions`, `invariants`, `properties`, `constraints`, `symmetry` in a model |
| `INSTANCE M WITH N <- N` | `use m { const N = N; }` |
| `TypeOK` | the declared types, with ranges |

## More

- [Install & quick start](https://spocklang.dev/install.md) covers setup, basic commands, and project
  configuration.
- [Syntax reference](https://spocklang.dev/syntax.md) is the exhaustive language and syntax reference.
- [Migrating from TLA+](https://spocklang.dev/migrate_from_tla.md) and
  [Migrating from Quint](https://spocklang.dev/migrate_from_quint.md) walk through porting specs and
  running `spock migrate`.
- [Semantic diff](https://spocklang.dev/diff.md) covers `spock diff` pair/git modes, verdicts,
  `--workers`, and the migration cache.
- [Daemon upkeep](https://spocklang.dev/daemon.md) covers running, watching, and troubleshooting
  `spock daemon`.
- [Spec-driven bug hunting](https://spocklang.dev/bug_hunting.md) covers mapping contracts, driving
  real implementations, minimizing counterexamples, and proving invariants.
- [The specs](https://github.com/leostera/spock/tree/main/specs) has 125 specs ported from
  the TLA+ examples, among them Paxos, two-phase commit and the bakery algorithm. Read one
  close to your problem before you write a new one.
- [The language](https://github.com/leostera/spock/blob/main/docs/rfds/RFD0001-spock-language.md)
  has the grammar and every rule.
- [Trace validation](https://github.com/leostera/spock/blob/main/docs/rfds/RFD0008-trace-validation.md)
  says how `spock trace` matches a run.
- [The browser playground](https://spocklang.dev/try) runs spock locally in
  WebAssembly for quick spec experiments and sharing links.
