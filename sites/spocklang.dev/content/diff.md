# Semantic Diff (`spock diff`)

`spock diff` compares two specifications structurally and behaviourally, using exact
state-space exploration (COI and POR disabled) so state counts, depths, deadlocks, and
transition graphs are directly comparable.

## Usage

### Pair mode

```sh
# Compare two .spock specs
spock diff old.spock new.spock

# Compare a TLA+ spec + .cfg against a .spock port (or migrated output)
spock diff DieHard.tla DieHard.cfg specs/die_hard.spock

# Auto-discover sibling .cfg when omitted
spock diff DieHard.tla specs/die_hard.spock

# Machine-readable NDJSON output (one JSON object per model pair per line)
spock diff --json old.spock new.spock
```

### Git mode (default)

Running `spock diff` with no positional arguments inspects all `.spock` and `.tla` files
changed in your branch and working tree (commits since base, staged, unstaged, and untracked)
against `--base` (defaulting to `origin/main`, or `HEAD` when `origin/main` does not exist):

```sh
spock diff
spock diff --base HEAD~1 --json
```

### Common flags

- `--json` — emit one JSON object per model pair per line on stdout.
- `--base <REV>` — base revision for git mode (default `origin/main` else `HEAD`).
- `--model <NAME>` — compare only the named model.
- `--max-states <N>` — per-side state exploration limit (default `100_000`).
- `--depth <K>` — maximum BFS depth per side.
- `--structural` — report only structural changes (fields, actions, guards, properties,
  constants) without running behavioural exploration.
- `--workers <N>` — worker thread budget for parallel exploration (default: `$SPOCK_WORKERS`,
  else one per core; must be `>= 1`). When `>= 2`, side A and side B transition systems (and
  two-sided temporal property rechecks) are explored concurrently with byte-identical output
  and deterministic side-A-first error precedence; pass `--workers 1` for strictly sequential
  exploration on the current thread.
- `--quiet` — suppress human output and report only via exit code.
- `--no-cache` — bypass the content-addressed TLA+/Quint migration cache (disables both cache
  reads and writes; can also be enabled via `SPOCK_NO_CACHE=1`).

### Migration cache and timings

When either side is a TLA+ (`.tla` + `.cfg`) or Quint (`.qnt`) specification, `spock diff`
caches the migrated `.spock` output in a content-addressed `spock_cache` store under
`<cache-root>/migrate/v2` (respecting `SPOCK_CACHE_DIR`, keyed by mode, running binary
`BuildId`, source path/git ref, migration options, and BLAKE3 content digests). Every cache hit
serially verifies the content digests and canonical (symlink-resolved) identity of the root
file and all transitively read dependencies (`EXTENDS`, `INSTANCE`, `.cfg`, Quint `from "..."`
imports), and the continued absence of every negative missing-path resolution probe (previously
absent imports or `.cfg` files). Corrupted or unreadable cache entries fall back silently to a
fresh migration.

Caching is enabled by `DiffOptions::default()`: library callers of `diff_pair_paths`/`diff_git`,
integration tests, and the `spock_diff` MCP tool read and write the user's cache directory unless
`no_cache` is set or `SPOCK_NO_CACHE=1`.

Set `SPOCK_TIMINGS=1` to print per-phase timings (migration cache hit/miss time, lowering, side
A/B exploration, comparison, and total wall time) on `stderr` without modifying `stdout` (so
`--json` remains valid NDJSON).

## Verdicts and exit codes

| Verdict | Exit code | Meaning |
|---|---|---|
| `identical` | `0` | Proven bijection between explored transition systems (up to renaming of fields/values). |
| `bisimilar` | `0` | Proven observable bisimulation over shared state fields (different state counts, identical observable behaviour). |
| `refines_a_b` / `refines_b_a` | `0` | Proven one-directional deadlock-preserving simulation over shared state fields. |
| `differs` | `1` | Provably different, accompanied by a verified trace, shared-property, or HML modal-formula witness. |
| `unknown` | `15` | Exploration hit a cap (`--max-states` / `--depth`), `--structural` was requested, or no witness could be constructed. |
| `error` | `150` | Parse, typecheck, TLA+ migration, or runtime evaluation error. |

All semantically good verdicts (`identical`, `bisimilar`, `refines_a_b`, `refines_b_a`) exit
`0`; only `differs` exits `1`, so `spock diff` can be used as a CI gate. `unknown` (`15`) and
`error` (`150`) remain non-zero. When multiple pairs are compared, the worst verdict wins
(`identical < bisimilar < refines_* < differs < unknown < error`).

CLI usage errors exit with code `2`, distinct from every semantic verdict.

### Note on `identical` and value renaming

`identical` proves a bijection between the two explored transition systems **up to renaming of
both fields and values**. As a consequence, changing a constant or guard can still report
`identical` when the reachable state graphs remain isomorphic — for example, `0 → 1 → 2 → 0`
versus `0 → 1 → 3 → 0` (via `2 ↦ 3`). Those edits still appear in the `structural` diff
(`guard_changed`, `consts.changed`).

The isomorphism bijection strictly forbids:

- mapping an initial state to a non-initial state (or vice versa),
- merging or splitting distinct states,
- reversing or dropping directed edges or self-loops (each side's transition relation
  `R ⊆ S × S` is a set of directed pairs matching TLA+ semantics; parallel arms producing the
  exact same `(u, v)` edge deduplicate to one edge),
- disagreeing on any shared named property (a shared property passing on one side and failing
  on the other always reports `differs`).

### Isomorphism solver, orbit pruning, and budgets

When both explored graphs are complete, `spock diff` proves or refutes transition-system
isomorphism through a verified multi-stage pipeline (`spock_diff::isomorphism`):

1. **Exact-state fast path (`O(|V| + |E|)`)**: when both sides share the exact same non-ghost
   state schema, matches states directly by canonical valuation and verifies the bijection.
2. **Interchangeable twin reduction**: iteratively collapses maximal false-twin (independent)
   and true-twin (mutually adjacent) vertex modules into a labeled quotient graph, resolving
   star graphs, complete bipartite graphs, and twin-heavy protocol states in linear time.
3. **Weakly connected component decomposition**: partitions disconnected transition systems
   into components, buckets them by sound structural fingerprints, and matches repeated
   components via equivalence-class clustering.
4. **Incremental active-cell directed color refinement**: initializes vertex colors from
   isomorphism invariants (label, initial flag, self-loop flag, out-degree, in-degree, BFS
   distance from initial states, and iterative Tarjan SCC size) and refines with a
   McKay/Hopcroft-style active-cell worklist over both outgoing and incoming edges in
   `O((|V| + |E|) log |V|)` time.
5. **Iterative backtracking with verified automorphism orbit pruning**: branches on an explicit
   heap stack (no recursion-depth stack overflow) with `O(|splits|)` trail rollback. When a
   target candidate `w₁` fails, bounded self-automorphism probes on the target graph discover
   automorphisms `τ ∈ Aut(H)` that are independently verified (`verify_bijection`) and checked
   to fix the current partial assignment pointwise, pruning all sibling targets in `w₁`'s
   verified orbit without losing completeness.
6. **Mandatory linear-time bijection gate**: every claimed `Isomorphic` bijection (including
   those lifted from twin quotients or component compositions) passes an independent
   `O(|V| + |E|)` `verify_bijection` check before returning `identical`.

All structural isomorphism phases share a checked `IsoBudget` (default: `1_000_000` states
memory guard, `50_000` search nodes, `100_000_000` elementary refinement/probe work units).
If a pathological graph exhausts the budget, `spock diff` returns `unknown` with an explicit
`isomorphism undecided` note and never reports the pair as `identical`. Every `identical`
verdict carries an independently verified bijection (`verify_bijection`); `NotIsomorphic` is a
search/invariant conclusion without a separate certificate and is only surfaced as an
`unknown` note when both graphs are complete. The specification-level soundness of the
bijection verifier, initial invariants, directed active-cell refinement, twin reindexing, and
verified prefix-fixing orbit pruning is mechanized in Lean 4 in
`formal/TypedTLA/TypedTLA/GraphIso.lean` (the Lean development proves the verifier
specifications, not the Rust linear-time implementations).

### Raising `--max-states`: what it buys, what it costs

`spock diff` defaults to `--max-states 100_000` per side so interactive runs and CI jobs stay
bounded in time and memory. When a pair hits the cap and both sides have matching explored
prefixes, `spock diff` keeps the verdict `unknown` (exit `15`) and checks the prefix via the
`O(|V| + |E|)` exact-state fast path (or a tightly budgeted renaming check only for small
prefixes `≤ 4_096` states) before adding a note such as:

```text
explored prefixes (100000 states each) are isomorphic up to renaming; verdict stays unknown — raise --max-states to prove
```

Because `spock diff` retains both sides' full state graphs in RAM for exact isomorphism and
bisimulation proofs, **peak RSS scales linearly (`O(N)`) with states explored**, with a
spec-dependent constant ranging from **`~1 KB/state`** on small integer specs to
**`~30–80 KB/state`** on record-heavy distributed-protocol specs (Raft, VSR, KRaft). Wall time
scales linearly to slightly superlinearly (`~1.1–1.3×` per `4×` state step).

Empirical sweep across a stratified 64-model sample of real-world TLA+ specs that hit a `50_000`
cap (measured on Apple M1 Ultra, 128 GB RAM; see [the diff cap notes](https://github.com/leostera/spock/blob/main/docs/notes/diff-caps.md)):

| `--max-states` | Additional capped specs resolved | Capped p50 wall / RSS | Capped p95 wall / RSS | Heavy worst-case (KRaft, ~80 KB/state) |
| --- | --- | --- | --- | --- |
| `50_000` | baseline (623 / 1,135 = 54.9% of corpus) | ~0.8s / ~0.5 GB | ~5.8s / ~2.3 GB | ~5.4s / 3.9 GB |
| `100_000` *(default)* | ~+44 (~58.8% of corpus) | ~2.0s / ~1.0 GB | ~11s / ~4.6 GB | ~12s / ~7.8 GB |
| `200_000` | ~+118 vs 50k (~65.3% of corpus) | 4.2s / 2.1 GB | 22.7s / 9.1 GB | 27.5s / 16.1 GB |
| `1_000_000` | resolves 200k–1M models (e.g. `MCCount4`, `HandleReplay`, `test19`) | 16.5s / 7.3 GB | >120s (timeout) | >120s / ~78–80 GB (proj.) |

Practical guidance:

- **Default (`100_000`)**: safe for laptops and 16 GB CI runners; completes in seconds even on
  large specs while resolving ~59% of real-world models out of the box.
- **`--max-states 200000`–`500000`**: recommended on 32+ GB machines when a model shows an
  isomorphic-prefix note and you know its state space is a few hundred thousand states.
- **`--max-states 1000000+`**: use on high-memory machines (64+ GB RAM) or on compact state
  spaces (`<10 KB/state`, e.g. `test19` at 400k states takes `1.1s` and `325 MB`; `ChildWorkflows`
  at 1M states takes `16.5s` and `8.35 GB`). On record-heavy specs (KRaft, VSR, Block12), `1M`
  per side can exceed 50–80 GB RSS.
- **Unbounded or huge state spaces**: pass `--depth <K>` for a fast bounded check, or
  `--structural` to diff declarations without state exploration.

### Bisimulation, quotient simulation, and solver budgets

When both explored graphs are complete and non-isomorphic over shared non-ghost fields,
`spock diff` proves observable equivalence or one-directional refinement using two certified
solvers:

- **Paige–Tarjan bisimulation (`O((n + m) log n)`)**: runs on the disjoint union `S_A ⊔ S_B` up
  to **`1_000_000` combined states** (guarded by a `1 GiB` checked workspace budget) and records
  an `O(n)` compact split tree. Distinguishing HML modal formulas are reconstructed lazily only
  after trace-witness search fails and are independently model-checked on both graphs.
- **Shared-quotient completed simulation**: reuses the verified strong-bisimulation quotients
  `(A/~, B/~)` once for both directions (`refines_a_b` and `refines_b_a`, with same-label
  stuttering when the refined side has extra fields) via a demand-driven lazy watched-support
  solver up to **`10_000_000` explored quotient pairs** (guarded by a `1 GiB` checked workspace
  budget). Both positive support certificates and strictly decreasing negative rank certificates
  are independently verified; any budget or verifier failure degrades cleanly to `unknown`.
  The specification-level soundness of the Paige–Tarjan refinement invariants, split-tree HML
  soundness, strong-bisimulation quotient invariance (strict and stuttering), and the
  positive/negative certificate verifiers is mechanized in Lean 4 in
  `formal/TypedTLA/TypedTLA/BisimSim.lean` (the Lean development proves the verifier
  specifications, not the Rust implementations).

## MCP tool (`spock_diff`)

When running `spock mcp`, agents can call `spock_diff` with either:

- Pair mode: `{ "a": "old.spock", "b": "new.spock" }` (plus optional `a_cfg`, `b_cfg`,
  `model`, `max_states`, `depth`, `structural`, `workers`, `no_cache`), or
- Git mode: `{}` (plus optional `base`, `model`, `max_states`, `depth`, `structural`,
  `workers`, `no_cache`).

For the complete formal contract and JSON schema, see
[RFD0028](https://github.com/leostera/spock/blob/main/docs/rfds/RFD0028-diff.md).
