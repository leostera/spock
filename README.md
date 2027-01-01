# spock 🖖

**Know your system does what you meant.**

Write down what your system must do, in a language that reads like a little Rust. spock
checks every way it can run, shows the shortest path to each bug, and tells you the first
step where your real code stops matching. Every answer is exact and machine-readable, so
you, your CI or your coding agent can fix, rerun and see it get closer.

[Try it in your browser](https://spocklang.dev/try) · [Install](#install) ·
[Examples](examples/README.md) · [Book (draft)](https://spocklang.dev/book)

## Design and code check each other

A spec only helps if the code follows it. spock closes the loop:

1. **Check the design.** spock explores every state the spec can reach and prints the
   shortest run that breaks a property.
2. **Pick the inputs that matter.** Name a behavior you care about, and spock finds the
   shortest sequence of actions that reaches it.
3. **Replay them against the real system.** Log what the code did, one JSON line per step,
   and `spock trace` points at the first step where it stopped following the spec.
4. **Fix either side and replay the same case.** The saved inputs become a regression test.

Two workers each add one to a shared counter. In a log of the real run, the second write
produced 1:

```console
$ spock trace counter.spock run.jsonl --model two_procs
error: no behavior of two_procs matches line 5 of run.jsonl
 --> run.jsonl:5:1
  |
5 | {"action":"write","args":["b"],"state":{"x":1}}
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
the spec's State::write(b) gives x = 2, and the line says x = 1
```

The [bug-hunting examples](examples/README.md#a-bug-hunting-pattern-swap-the-order-read-both-views)
run the whole loop against SQLite, RxJS and lru-cache.

## Exact answers, not samples

- **Every state, not a sample.** spock explores every state your model can reach and stores
  each one exactly, on the CPU and the GPU. A pass means no reachable state breaks the
  property, not that a thousand random runs didn't. Suite pass/fail separately compares
  that actual answer with the model's declared `expect`, so an expected bug can pass CI.
- **The shortest path to each bug,** showing only what each step changed.
- **Proofs for every size.** `spock prove` checks inductive invariants for any number of
  processes or values. A failed inductive obligation produces a CTI; bounded reachability
  triage may exhibit a real bug, or leave its reachability unresolved.
- **A separate TLC parity oracle** compares actual verdicts and states against the
  translated TLA+ examples; historical corpus results are not a fresh release-wide proof.
- **A defined meaning.** Core semantics and temporal operators are mechanized in Lean 4,
  in [`formal/TypedTLA`](formal/TypedTLA/). That meta-theory is not a verification of the
  Rust checker or a theorem about every newer surface feature.

spock is exact about the model you wrote, and `spock trace` about the runs you logged.

## A signal your agent can climb

Every check ends in a verdict an agent can act on: an exit code for what was found, `--json`
with the shortest failing run, the first line where the code diverged, and the actions or
fields a run never exercised. An agent can fix, rerun and know it got closer; a pass means
the check holds, not that the output looked right. `spock skill` teaches agents to write,
check and trace specs:

```console
$ mkdir -p ~/.agents/skills/spock && spock skill > ~/.agents/skills/spock/SKILL.md
```

## Questions spock answers

| Ask | Write | Try |
|---|---|---|
| Can anything bad happen? | `invariants = [State::safe]` | [Museum capacity](examples/museum_capacity.spock) |
| Does every step keep its promise? | `step_properties = [..]` | [Seat reservations](examples/seat_reservations.spock) |
| Can stock ever become negative? | `Nat`, checked Int boundaries | [Natural stock](examples/natural_stock.spock) |
| Does it hold for every size? | `inductive = [..]`, `spock prove` | [Stock ledger](examples/stock_ledger.spock) |
| Does it always finish? | `eventually(P)` with `fairness` | [Tide ferry](examples/tide_ferry.spock) |
| From every state, is there still a way back? | `always(possibly(P))` | [Recovery routes](examples/recovery_routes.spock) |
| Must every path get back? | `inevitably(P)` | [Recovery routes](examples/recovery_routes.spock) |
| Within how many steps? | `within(2) { leads_to(A, B) }` | [Lease deadline](examples/lease_deadline.spock) |
| Did the review happen first, on this run? | `always(B ==> once(A))` | [Signed release](examples/signed_release.spock) |
| Do random retries get through? | `almost_surely(eventually(P))` | [Retry delivery](examples/retry_delivery.spock) |
| Does a counter wrap where the code's does? | `u8`, `wrapping_add` | [Sequence window](examples/sequence_window.spock) |

Each example pairs a model that holds with one that is supposed to fail.

## Fast enough for every commit

Specs compile to machine code, share a configurable worker budget, or run exactly on Apple
and NVIDIA GPUs when eligible. Linear opaque `any Trait` fields are automatically flattened
(SROA) and total post-commit branches folded across CPU, GPU and SMT; for safety + deadlock
models, Cone-of-Influence dead-field projection (COI, with concrete trace replay) and BFS
ample-set partial-order reduction (POR, C0/C1/C2/C3-BFS)—both proved sound in
[`formal/TypedTLA`](formal/TypedTLA/)—are enabled by default (pass `--exact` for unreduced 1:1
TLC state counts). Automatic host memory protection (configurable via `--max-memory`) stops
runaway checks cleanly with `Out of available memory` before exhausting host RAM. See the
[benchmarks](bench/README.md) for named
commits, workloads and measurement limits; those numbers are not a new-release speed claim.
An unchanged check answers from the cache.
`spock check` checks every model in CI against what it expects, including models that must
fail. It runs from Cargo or npm, in Vitest, in the browser and in Cloudflare Workers.

In 0.14.0, `check` and `prove` share recursive discovery under `./spec`, explicit
files/directories, `--model`, `--filter`, and one total `--workers` budget, and bare `spock`
is `spock check` with the same arguments. Both grade each model's `expect`; full output
shows expected counterexamples too. Use `--quiet` for dots/E and unexpected details, or
`--ignore-expect` for raw actual-outcome exits. JSON is actual-report JSONL with additive
assessment fields. `spock test` discovers and runs `test name { .. }` blocks against real
implementations (universal WASI deterministic simulation via `spock-dst-wasm` or closed-loop
`mode = drive` with `ddmin` shrinking); use `spock check` to model-check specs.
Proof progress shows real phases and obligation counts on stderr, without inventing states
or treating unknown/unchecked work as proved. Version 0.13.0 had the older separate command behavior.

Version 0.14.0 also adds `Nat` (nonnegative, unbounded in SMT; CPU overflow is an error), Boolean
`exists` distinct from nondeterministic `any`, and rooted `use lib/module` imports. Imports
resolve from one containing `spec` root, otherwise the entry directory, or `--root DIR`;
cycles and root escapes are rejected. See the [migration guide](https://spocklang.dev/migration.md) for the 0.13.0 differences.

`spock fmt` formats every `.spock` file under `./spec`, including helper libraries.
Use `spock fmt spec/ examples/foo.spock` for explicit paths, `spock fmt --check` in CI
(exit 1 when formatting differs), or `spock fmt -` for stdin-to-stdout editor integration.
It preserves comments and meaning; invalid syntax prevents batch writes. Formatting is
not a model check. Variants use one constructor per line; small `if` expressions stay
compact, while record updates with fields and multi-element model property lists are multiline.

## Project defaults

Run `spock init` to create a commented `spock.toml`, or `spock init my-project`
to create it in a new directory. Existing files are never overwritten. The starter
keeps today's defaults; edit it to share your project's checking preferences:

```toml
[check]
max_distinct = 1_000_000
gpu = false
```

Bare `spock` and `spock check` use the nearest config from the working directory
up to the Git root. Explicit flags win: `--max-distinct N`, `--gpu` or `--no-gpu`.
Use `--config FILE` to select a file or `--no-config` to ignore configuration.
The limit stops incomplete exploration with an error, never a proof. GPU checking
is opt-in with `gpu = true` or `--gpu`, and still falls back to CPU when
unsupported. Unknown settings are errors.

These defaults affect explicit-state checking only. They do not change where
`./spec` or imports resolve, and other commands do not load this configuration.
See [RFD0024](docs/rfds/RFD0024-project-configuration.md).

## Install

Install **0.21.0** and keep its examples at the same tag:

```sh
npm install -D spock-cli@0.21.0
# or globally: npm install -g spock-cli@0.21.0
# cargo (build from source): cargo install --locked spock-cli --version 0.21.0
git clone --branch v0.21.0 https://github.com/leostera/spock && cd spock
spock examples/
```

For the full progressive-disclosure guide (install, basic commands, `spock skill`, syntax,
migrations, daemon upkeep, bug hunting), start at [install.md](https://spocklang.dev/install.md).

To build from source, use that same release checkout:

```sh
git clone --branch v0.21.0 https://github.com/leostera/spock spock-source && cd spock-source
cargo gc build --release -p spock-cli
./target/release/spock check examples/natural_stock.spock
./target/release/spock prove examples/natural_stock.spock --model two_units
```

The repository uses the `cargo gc` build wrapper.
See [moving from 0.13.0 to 0.14.0](https://spocklang.dev/migration.md) before upgrading syntax or automation.

### NVIDIA GPUs on Linux

CUDA needs a glibc build, the NVIDIA driver (`libcuda.so.1`) and a `clang++`
with NVPTX support. The default Linux installer and npm package use portable
musl binaries for CPU checks. If the [release](https://github.com/leostera/spock/releases)
lists a `linux-gnu.tar.gz` archive for your x64 or arm64 system, request it
with `SPOCK_CUDA=1`. Run this from a Spock checkout to try the included example.

```sh
curl -fsSL https://spocklang.dev/install.sh | SPOCK_CUDA=1 sh
"$HOME/.local/bin/spock" check specs/tcommit.spock --gpu --no-cache
```

Look for `checked on CUDA GPU`. Spock reports a CPU fallback when the
model or host cannot use CUDA. To pin a release, pass its tag to
`SPOCK_CUDA=1 sh -s -- "$TAG"`. Releases before v0.22 only shipped musl
binaries; use the Cargo install above on a glibc host for those.

On Linux with glibc, local `spock check --gpu` starts a CUDA worker through
the local daemon on first use. Look for `resident worker` and its process ID
in the GPU note. Repeated checks reuse the CUDA context and up to four
loaded modules when the compiled PTX matches exactly. Each check gets
fresh search buffers and the exact program the CLI loaded, including imports
and model bindings. `--no-cache` skips the answer cache (RFD0002) but still
reuses compiled kernels: set `SPOCK_CUDA_NO_CACHE=1` to bypass the PTX disk
cache and module reuse too, and `SPOCK_NO_METAL_CACHE=1` for Metal archives.
The CUDA context stays warm.

To pay the context setup cost before your first check, run
`spock daemon start --gpu`. The worker releases the GPU after five idle
minutes. An automatically started daemon exits after ten idle minutes.
`spock daemon stop` shuts down the daemon and its worker.

Set `SPOCK_GPU_DAEMON=0` to check in the CLI process. Spock also uses this
path for GPU debugging, when a worker cannot be reached, or when the daemon
uses a different executable or CUDA device selection. Restart an old daemon
after upgrading to use the new worker. CPU and Metal checks are unchanged.

The development branch also checks eligible temporal properties with weak
and strong fairness on NVIDIA GPUs. For example, from a checkout of `main`,
check that a six-node ring eventually settles on one token and keeps it.

```sh
cargo gc build --release -p spock-cli
./target/release/spock check specs/token_ring.spock --model six --gpu
```

The first check compiles CUDA kernels. Later runs can reuse the compiled
kernels. A liveness violation triggers CPU replay to produce a concrete trace.

## Go deeper

- [Install & quick start](https://spocklang.dev/install.md) — progressive-disclosure guide covering install,
  basic commands, `spock skill`, project setup, and where to go next.
- [Language & syntax reference](https://spocklang.dev/syntax.md) — exhaustive syntax, types, actions,
  properties, models, actors, and trace rules.
- [Migrating from TLA+](https://spocklang.dev/migrate_from_tla.md) and
  [Migrating from Quint](https://spocklang.dev/migrate_from_quint.md) — porting existing specs and using
  `spock migrate`.
- [Daemon upkeep](https://spocklang.dev/daemon.md) — running, inspecting, watching, and troubleshooting
  `spock daemon` (warm Cranelift JIT cache, CUDA worker, and OOM watchdog).
- [Spec-driven bug hunting](https://spocklang.dev/bug_hunting.md) — mapping contracts, driving real
  implementations, minimizing counterexamples, and proving invariants.
- [Migration guide](https://spocklang.dev/migration.md) covers version-to-version upgrade notes, including
  `exists`/`any`, `Nat`, rooted imports, suite exits, JSON and formatter behavior in 0.14.0
  and `fn(...) { ... }` closures in 0.17.0.
- **Real-code testing (`spock test` & `spock trace`):** declare `test name { .. }` blocks
  for universal WASI DST (`spock-dst-wasm`: Rust, Go, Python, Ruby, TypeScript, BEAM, Zig, C)
  or model-driven `mode = drive` with automatic `ddmin` shrinking, or validate NDJSON traces
  emitted by your existing test suite with `spock trace <spec> <trace>` (`spock trace gen`
  generates concrete valid traces).
- **Linter & migration:** `spock lint` catches modeling bugs and state-space bloat (also wired
  into `spock lsp` and `spock mcp`); `spock migrate` translates TLA+ (`.tla` + `.cfg`) and
  Quint (`.qnt`) specs into typed `.spock`.
- **Semantic diff:** `spock diff` compares two specs structurally and behaviourally in pair
  mode or git mode, with proven isomorphism, bisimulation, refinement, and witnessed
  divergence verdicts. Use `--workers N` for parallel side exploration, and see
  [diff.md](https://spocklang.dev/diff.md) for `--no-cache`, `SPOCK_TIMINGS=1`, and the
  content-addressed TLA+/Quint migration cache.
- **Local daemon & MCP:** `spock daemon` keeps a warm Cranelift JIT cache, file-watching
  pre-warmer, and host OOM watchdog; `spock mcp` exposes 23 verification tools over stdio.
- [Ecosystem plugins](plugins/README.md) provide publishable trace-conformance packages
  under `./plugins/<pkg-registry>/<pkg-name>/` for Jest, Go, pytest, Ruby, Elixir,
  Erlang, Gleam, Kotlin, C# and Swift.
- [Editor support](editors/README.md) includes a [Neovim plugin](editors/spock.nvim/README.md), a
  [Tree-sitter grammar](editors/tree-sitter-spock/README.md) with highlighting/fold/indent
  queries for the editor ecosystem, and VS Code. Both start `spock lsp`
  ([RFD0023](docs/rfds/RFD0023-language-server.md)) for the compiler's diagnostics, hover,
  inlay types, formatting, symbols and go to definition; it does not model-check, and
  highlighting works without it.
- [The book (draft)](https://spocklang.dev/book) teaches spock from the first spec.
- [The examples](examples/README.md) each ask one question about a system.
- [The language guide](docs/rfds/RFD0001-spock-language.md#guide-level-explanation) covers
  types, actions, properties, fairness and models. `spock skill` has a TLA+ translation table.
- [Questions about time](docs/rfds/RFD0012-branching-and-bounded-properties.md): possible and
  inevitable, deadlines, history and probability. [Liveness](docs/rfds/RFD0006-liveness.md)
  covers `eventually`, `leads_to` and fairness.
- [Trace validation](docs/rfds/RFD0008-trace-validation.md) and the
  [`spock_trace`](crates/spock_trace/README.md) crate check real runs, including from Rust
  tests.
- [Proofs](docs/rfds/RFD0009-contracts-and-proofs.md), [the GPU](docs/rfds/RFD0010-gpu-model-checking.md),
  [WebAssembly and Workers](docs/rfds/RFD0011-wasm-and-workers.md) and
  [benchmarks](bench/README.md).
- [`specs/`](specs/) has over 120 specs ported from the TLA+ examples, among them Paxos,
  two-phase commit and the bakery algorithm.
- `spock --help` lists every command and option.

## Papers

- [*Spock: Statically Typed Temporal Logic of Actions with Native Compilation, Automatic
  Proofs, and Trace Conformance*](https://spocklang.dev/paper.pdf) ([source](docs/papers/spock.tex))
- [*Typed Temporal Logic of Actions*](https://spocklang.dev/typed-tla.pdf)
  ([source](docs/papers/typed-tla.tex))

To cite either, use [`CITATION.cff`](CITATION.cff) or GitHub's **Cite this repository**.

## License

MIT, in [`LICENSE`](LICENSE). The specs in [`specs/`](specs/) are ports of
[tlaplus/Examples](https://github.com/tlaplus/Examples), MIT-licensed by the TLA+ project and
its contributors.
