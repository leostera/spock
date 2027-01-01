# Changelog

Release posts with full walkthroughs and examples live at
[spocklang.dev/changelog](https://spocklang.dev/changelog). This file records
changes on `main` between releases.

## Unreleased

### Changed

- **`spock diff` exit codes**: `identical`, `bisimilar`, and `refines_a_b` / `refines_b_a`
  now exit `0`; `differs` exits `1`. `unknown` (`15`), `error` (`150`), CLI usage errors
  (`2`), and JSON `verdict` strings are unchanged. When multiple model pairs are compared,
  the worst verdict still wins (`identical < bisimilar < refines_* < differs < unknown < error`).

## 0.22.0 — 2027-01-01

In two-phase commit, waiting for two votes from two resource managers works
until the network delivers the same vote twice. The
[release post](https://spocklang.dev/changelog/v0.22) uses the new `spock diff`
to compare counting votes with tracking senders. With duplicates, the counter
reaches two more committed states. Deduplicate by sender and the graphs are
identical.

The TLA+ importer now migrates 1,270 of 1,336 real-world configurations. The
exact-state engine stores graphs more compactly and explores them in parallel,
and Linux releases include CUDA builds.

### Added

- **Semantic diff (`spock diff`)**: pair and git modes compare `.spock` and
  `.tla`/`.qnt` specs structurally and behaviourally, with proven isomorphism,
  bisimulation, refinement, and witnessed divergence verdicts. See
  [diff.md](https://spocklang.dev/diff.md) and
  [RFD0028](docs/rfds/RFD0028-diff.md).
- **Parallel diff exploration**: `--workers N` splits the budget across sides
  A and B, exploring both concurrently when `N >= 2` while keeping JSON output
  and error precedence byte-identical to `--workers 1` ([#114](https://github.com/leostera/spock/issues/114)).
- **Migration cache for diff**: migrated TLA+/Quint output is cached in the
  content-addressed `spock_cache` store under `<cache-root>/migrate/v2`, keyed
  by migration mode/options, binary `BuildId`, and BLAKE3 content digests. The
  v2 manifest records canonical symlink identities, transitive dependencies
  (`EXTENDS`, `INSTANCE`, `.cfg`, Quint imports), and negative missing-path
  probes. Bypass with `--no-cache` or `SPOCK_NO_CACHE=1`; set
  `SPOCK_TIMINGS=1` for per-phase stderr timings ([#116](https://github.com/leostera/spock/issues/116)).
- **Verified diff solvers**: incremental active-cell directed color refinement,
  interchangeable twin/component reduction, verified automorphism orbit pruning,
  Paige–Tarjan bisimulation, shared-quotient lazy watched-support completed
  simulation, and compact split-DAG HML witnesses, with checked state/memory
  budgets ([#117](https://github.com/leostera/spock/issues/117), [#118](https://github.com/leostera/spock/issues/118)).
- **Resident CUDA worker on Linux**: `spock` supervises a prewarmed CUDA worker
  daemon and reuses a thread-bound resident check session for GPU checks.
- **CUDA Linux builds**: `install.sh` accepts `SPOCK_CUDA=1` for a verified CUDA
  build, and releases now publish CUDA-capable GNU Linux archives alongside the
  portable musl builds. `spock upgrade` keeps the installed Linux ABI and
  verifies the staged version; `install.sh` warns when another `spock` on `PATH`
  masks the CUDA build.
- **Progressive-disclosure guides**: new Markdown guides for install, syntax,
  TLA+/Quint migration, daemon upkeep, bug hunting, and `spock diff` are served
  at `spocklang.dev/*.md`.
- **`spock_dst_wasm` crate**: moved from `dst/spock-dst-wasm` into the
  `crates/spock_dst_wasm` workspace crate.

### Changed

- **Engine graph/store stack**: compact encoded-word `ExploredGraph` with lazy
  decoding and CSR adjacency ([#113](https://github.com/leostera/spock/issues/113));
  deterministic parallel BFS in `explore_graph` ([#115](https://github.com/leostera/spock/issues/115));
  single-writer Store with quiescent-barrier reclamation of retired slot tables
  ([#122](https://github.com/leostera/spock/issues/122)); and automatic
  per-state JIT tier-up.
- **Compiler and engine lowerings**: lazy `min`/`max`, unified
  `is_empty`/disjointness, filtered identity set counting, domain streaming and
  Pascal rank-interval subset slicing, guarded-map narrowing, hoist/caching
  refinements, let sinking, invariant-guard loop breaks, and 0-arg memoization.
  `Op2::Disjoint` checks built-set `(A & B).is_empty()` in one operation without
  materializing the intersection (see
  `crates/spock_engine/bench/disjoint-2026-12-31.json`).
- **CLI defaults**: `spock init` prints a clear next step after creating a
  project. `spock check` remains CPU-by-default; GPU checking is opt-in with
  `--gpu` (or `[check].gpu = true` in `spock.toml`).
- **GPU and Metal**: CUDA records exact graphs, checks temporal properties on
  device, and runs product reachability and fair SCC decomposition on CUDA;
  Metal liveness checks validate every command completion and size every
  liveness part for all edges. Shared liveness/fairness automata reduce
  duplication across backends.
- **Documentation and site layout**: user guides now live in
  `sites/spocklang.dev/content/`, papers in `docs/papers/`, and the coding-agent
  skill in `skills/spock/SKILL.md` (with `crates/spock/SKILL.md` kept as a
  symlink for the binary's embedded copy). The dead `bughunt/` catalog and its
  unrouted site page were removed, public endpoints moved to `spocklang.dev`,
  and benchmark tabs now show each checker's fastest verified run.

### Fixed

- **Real-world TLA+/Quint migration ([#121](https://github.com/leostera/spock/issues/121))**:
  importer fixes raised corpus migration coverage from 1,135 to 1,270 of 1,336
  configurations on the original layout (`45f44eed7`; 66 remaining, one of them
  a missing root module, with all remaining failures classified in
  `docs/notes/migrate-triage-121.md`; #121 remains open as a follow-up),
  including repository-scoped import resolution for unique sibling modules
  (ambiguity is an error), TLC deadlock configuration, finite powersets with
  optional quorums, tagged records and message variants, sequence/map/domain
  inference, symbolic function domains, and fairness/`UNCHANGED`/`EXCEPT`
  handling.
- **Engine**: restored the fold depth limit and validated `match` exhaustiveness
  in `spock_ir::Program::validate`; preserved overflow and error order in
  recursive set folds; preserved ghost dependencies for fallible indexed
  updates; kept simultaneous assignment in tail-call loops; fixed partial-spawn
  and GrowGate deadlocks, chunk-cap guards, and retired-table reclamation.
- **Types**: fixed ambiguous trait implementation specialization, record
  indexing by a variant that names its fields, `Cardinality`/`Len` typing, and
  strong-fairness projection evaluation.
- **SMT and proofs**: model-based instantiation for quantified cvc5 witnesses,
  freshening quantifier and lambda binders, checked rational constants before
  lowering to `Real`, distinct conflicting extensional reads/calls, exclusion
  of constraints on excluded states/steps, and truncated-witness reporting
  ([#107](https://github.com/leostera/spock/issues/107)).
- **GPU and traces**: validated product automata before seeding/masking,
  rounded integer-to-f32 conversions once, checked a bound action's result
  before the next guard, fell back on recursive payloads before packed layouts,
  and fixed trace logger/action/field merging plus malformed DST control
  replies.
- **GPU opt-in probe**: when GPU checking is opted in via `[check].gpu = true`,
  a model the CPU finishes within a 50 ms budget stays on CPU instead of paying
  a GPU launch (device, kernel library, pipeline). CPU beats GPU on 54 of 60
  GPU-eligible specs in `specs/` (often 5–50×), including the 13k-state
  Rational models; explicit `--gpu` still exercises the GPU, and the
  multi-million-state models still use it.
- **Diff soundness**: scoped `spock_diff` docs so `NotIsomorphic` and
  `NotBisimilar` without a separate certificate are not described as certified;
  treated verifier failure as undecided and degraded post-violation runtime
  errors to `unknown`.
- **Formal scope**: clarified Lean proof scope wording — the Lean development
  proves verifier specifications and mathematical models, not the Rust
  implementations; new compact-graph, isomorphism, bisimulation/simulation, and
  lazy-set proofs are documented in `formal/TypedTLA/PROOF_SCOPE.md`.

### Performance

- **Engine**: lazy set/domain streaming, filtered identity counting,
  pre-interned small domains, narrowed guarded maps, lazy `min`/`max`,
  single-op disjointness, parallel `explore_graph`, and the compact graph/store
  stack.
- **Benchmarks**: Spock is fastest on all four homepage models on both hosts.
  On an Apple M4 Pro (12 cores, Metal), Spock is 1.24–1.59× faster than the
  fastest other checker, 50–241× faster than TLC, and 171–487× faster than
  Quint. On a Threadripper 2990WX (32 cores, 64 threads, RTX 2080 Ti CUDA), it is
  2.43–7.86× faster than the fastest other checker, 140–529× faster than TLC,
  and 193–807× faster than Quint. Comparisons are same-host only; Spock uses a
  warm compiled-kernel cache with the report store cleared before each launch,
  and other checkers use their GPU path only where it is usable. Raw timings:
  `bench/results/2026-12-31-checkers.json`.
- **Diff**: Paige–Tarjan bisimulation, twin/component and orbit pruning,
  concurrent side exploration, migration caching, and bounded simulation.
- **CLI, daemon, and GPU**: thread-local allocation for concurrent proofs on
  musl Linux ([#108](https://github.com/leostera/spock/issues/108),
  [#109](https://github.com/leostera/spock/issues/109)), report-cache
  avoidance for deadline-bound checks, CUDA PTX module reuse, parallel liveness
  kernels, deferred metadata reads, and DST adapter buffer reuse.

### Internal

- Release automation builds and verifies CUDA-capable GNU Linux archives
  alongside musl and accounts for the new `spock_diff` dependency.
- `spock_oracle` records TLC verdicts and replays them through parity checks;
  TLC answers are pinned for all 185 current configurations.
- Lean proofs cover finite collection domains and powerset masks, sequential
  breadth-first sleep sets, Store quiescent-barrier reclamation safety, parallel
  `explore_graph` determinism/error ordering, and migration-cache soundness.

## 0.21.0 — 2026-12-28

See the [Spock 0.21.0 release post](https://spocklang.dev/changelog/v0.21).
