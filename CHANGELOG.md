# Changelog

Release posts with full walkthroughs and examples live at
[spocklang.dev/changelog](https://spocklang.dev/changelog). This file records
changes on `main` between releases.

## Unreleased

### Added

- **Semantic diff (`spock diff`)**: pair and git modes compare `.spock` and
  `.tla`/`.qnt` specs structurally and behaviourally, with proven isomorphism,
  bisimulation, refinement, and witnessed divergence verdicts. See
  [diff.md](https://spocklang.dev/diff.md) and
  [RFD0028](docs/rfds/RFD0028-diff.md).
- **Parallel diff exploration**: `--workers N` splits the budget across sides
  A and B, exploring both concurrently when `N >= 2` while keeping JSON output
  and error precedence byte-identical to `--workers 1`.
- **Migration cache for diff**: migrated TLA+/Quint output is cached in the
  content-addressed `spock_cache` store under `<cache-root>/migrate/v2`, keyed
  by migration mode/options, binary `BuildId`, and BLAKE3 content digests. The
  v2 manifest records canonical symlink identities, transitive dependencies
  (`EXTENDS`, `INSTANCE`, `.cfg`, Quint imports), and negative missing-path
  probes. Bypass with `--no-cache` or `SPOCK_NO_CACHE=1`; set
  `SPOCK_TIMINGS=1` for per-phase stderr timings.
- **Verified diff solvers**: incremental active-cell directed color refinement,
  interchangeable twin/component reduction, verified automorphism orbit pruning,
  Paige–Tarjan bisimulation, shared-quotient lazy watched-support completed
  simulation, and compact split-DAG HML witnesses, with checked state/memory
  budgets.
- **`spock_dst_wasm` crate**: moved from `dst/spock-dst-wasm` to
  `crates/spock_dst_wasm` and deduplicated with the copy embedded in `spock`.
- **Cloud network policy**: Spock Cloud containers run with outbound internet by
  default so campaigns can install dependencies and run project tests. The New
  Campaign form exposes an unchecked **Airgapped** checkbox; `airgapped: true`
  is an opt-in in REST and MCP calls. Airgapped campaigns keep the strict
  no-network policy, and findings from airgapped campaigns always verify
  airgapped.
- **Cloud endpoints**: canonical cloud domain `cloud.spocklang.dev`; the public
  site is served at `spocklang.dev` and `www.spocklang.dev`, with
  `spock.leostera.dev` redirecting to `spocklang.dev`. `spock-cloud.leostera.dev`
  remains an alias.

### Changed

- **Engine graph/store stack**: compact encoded-word `ExploredGraph` with lazy
  decoding and CSR adjacency; deterministic parallel BFS in `explore_graph`;
  single-writer Store with quiescent-barrier reclamation of retired slot tables;
  and automatic per-state JIT tier-up.
- **Compiler and engine lowerings**: lazy `min`/`max`, unified
  `is_empty`/disjointness, filtered identity set counting, domain streaming and
  Pascal rank-interval subset slicing, guarded-map narrowing, hoist/caching
  refinements, let sinking, invariant-guard loop breaks, and 0-arg memoization.
  `Op2::Disjoint` checks built-set `(A & B).is_empty()` in one operation without
  materializing the intersection (see
  `crates/spock_engine/bench/disjoint-2026-12-31.json`).
- **Documentation and site layout**: user guides now live in
  `sites/spocklang.dev/content/`, papers in `docs/papers/`, and the coding-agent
  skill in `skills/spock/SKILL.md` (with `crates/spock/SKILL.md` kept as a
  symlink for the binary's embedded copy). The dead `bughunt/` catalog and its
  unrouted site page were removed.
- **Cloud web UI**: responsive layouts for mobile and tablet, touch-dismissible
  command palette, and an expanded Playwright responsive regression harness.

### Fixed

- Restored the fold depth limit and validated `match` exhaustiveness in
  `spock_ir::Program::validate`.
- Clarified Lean proof scope wording: the Lean development proves verifier
  specifications and mathematical models, not the Rust implementations; the
  new compact-graph, isomorphism, bisimulation/simulation, and lazy-set proofs
  are documented in `formal/TypedTLA/PROOF_SCOPE.md`.
- Scoped `spock_diff` soundness docs and notes so `NotIsomorphic` and
  `NotBisimilar` without a separate certificate are not described as certified.
- Many migrator fixes for TLA+/Quint parity (see `git log` for the individual
  commits).

## 0.21.0 — 2026-12-28

See the [Spock 0.21.0 release post](https://spocklang.dev/changelog/v0.21).
