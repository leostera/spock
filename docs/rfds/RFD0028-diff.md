# RFD0028 - Semantic specification diff (`spock diff`)

- Feature Name: `diff`
- Status: Implemented
- Author: Spock Contributors
- Start Date: 2026-12-30

## Summary

`spock diff` compares two specifications — `.spock` against `.spock`, `.tla` (+ `.cfg`) against
`.spock`, or `.tla` (+ `.cfg`) against `.tla` (+ `.cfg`) — or every specification changed in a
Git working tree and branch relative to a base revision. It reports both a **structural diff**
(fields, constants, actions, arms, guards, and properties) and a **sound behavioural verdict**
over exact, unreduced transition-system exploration (COI, POR, and automatic symmetry disabled).

Verdicts follow strict mathematical soundness rules:

- `identical` requires a proven, independently verified bijection between the explored
  transition systems preserving initial states and transitions (up to renaming of fields and
  values) — never a heuristic.
- `bisimilar` requires a proven, independently verified observable bisimulation over shared
  state fields.
- `refines_a_b` / `refines_b_a` requires a proven, independently verified deadlock-preserving
  (completed) simulation in one direction and its absence in the other.
- `differs` requires an independently verified witness: a concrete trace reachable in one side
  and provably unreachable in the other, a shared property passing on one side and failing on
  the other, or a model-checked distinguishing Hennessy–Milner Logic (HML) modal formula.
- Anything else — including state-cap or depth-cap truncation without an earlier verified
  witness — returns `unknown`, never a guess.

## Motivation

Line-oriented text diffs tell you which characters changed in a specification, not whether the
reachable behaviour changed. A pure refactoring (renaming fields, atoms, constructors, actions,
or splitting helpers) creates a large textual diff while leaving the transition system
isomorphic; a one-character guard typo (`<` vs `<=`) creates a tiny textual diff that silently
alters reachability or introduces deadlocks.

`spock diff` also provides an automated equivalence check for TLA+ -> Spock migrations: passing
`spock diff a.tla a.cfg b.spock` lowers the TLA+ side through `spock_migrate`, explores both
sides identically, and proves whether the migrated or hand-ported `.spock` model preserves the
transition system.

## CLI contract

```sh
spock diff [OPTIONS] [ARGS...]
```

### Modes

- **Pair mode**:
  - `spock diff A B` — compares `.spock <-> .spock`, `.tla <-> .spock`, or `.tla <-> .tla`
    (auto-discovering `<stem>.cfg` next to a `.tla` file when present).
  - `spock diff a.tla a.cfg b.spock` (or `spock diff a.spock b.tla b.cfg`).
  - `spock diff a.tla a.cfg b.tla b.cfg`.
- **Git mode** (default when no positional arguments are given):
  - `spock diff` finds all changed `.spock` and `.tla` files (commits since `--base`, staged
    edits, unstaged edits, untracked files, and `.tla` files whose sibling `.cfg` changed),
    reads the old side from `git show <base>:<path>`, and diffs each model pair.

### Options

| Flag | Default | Meaning |
|---|---|---|
| `--json` | off | Emit one JSON object per model pair per line (NDJSON) on stdout. |
| `--base <REV>` | `origin/main` else `HEAD` | Base revision for git mode (invalid with positional files). |
| `--model <NAME>` | all paired models | Select a specific model name. |
| `--max-states <N>` | `100_000` | Maximum distinct reachable states explored per side. |
| `--depth <K>` | unlimited | Maximum BFS depth explored per side (1-indexed, matching TLC / `spock check`). |
| `--structural` | off | Compute structural diff only; skip behavioural exploration (verdict is `unknown`). |
| `--workers <N>` | `$SPOCK_WORKERS` else per-core | Worker thread budget (`>= 1`). With `>= 2`, explores side A and side B concurrently (preserving byte-identical JSON and A-first error precedence); `1` runs strictly sequentially. |
| `--quiet` | off | Suppress human-readable output; exit code still reflects the worst verdict. |
| `--no-cache` | off | Bypass the on-disk TLA+/Quint migration cache (disables reads and writes; also controlled by `SPOCK_NO_CACHE=1`). |

Environment variables:

- `SPOCK_CACHE_DIR` — overrides the base cache directory (`<dir>/migrate/v2`).
- `SPOCK_NO_CACHE=1` — equivalent to `--no-cache`.
- `SPOCK_TIMINGS=1` — emits per-phase timings (migration cache hit/miss, lowering, side A/B
  exploration, comparison, total) on `stderr`, leaving `stdout` untouched so `--json` stays pure
  NDJSON.

### Exit codes

When multiple model pairs are compared, the process exits with the code of the worst verdict
(`identical < bisimilar < refines_* < differs < unknown < error`):

| Code | Meaning |
|---|---|
| `0` | `identical`, `bisimilar`, or `refines_a_b` / `refines_b_a` (or no changed specs in git mode) |
| `1` | `differs` (accompanied by a verified witness) |
| `15` | `unknown` (cap hit, `--structural`, or undecided without a witness) |
| `150` | `error` (parse, typecheck, migration, or runtime evaluation error) |

CLI usage errors exit with code `2`, distinct from every semantic verdict. JSON `verdict`
strings are unchanged (`identical`, `bisimilar`, `refines_a_b`, `refines_b_a`, `differs`,
`unknown`, `error`).

## JSON output schema

With `--json`, `spock diff` writes one JSON object per model pair per line on stdout:

```json
{
  "a": { "path": "...", "cfg": null, "model": "..." },
  "b": { "path": "...", "cfg": null, "model": "..." },
  "verdict": "identical|bisimilar|refines_a_b|refines_b_a|differs|unknown|error",
  "structural": {
    "fields": { "added": [], "removed": [], "changed": [] },
    "actions": {
      "added": [],
      "removed": [],
      "changed": [
        { "name": "...", "arms_added": [], "arms_removed": [], "guard_changed": [] }
      ]
    },
    "properties": { "added": [], "removed": [] },
    "consts": { "added": [], "removed": [], "changed": [] }
  },
  "behaviour": {
    "a": { "states": 14, "depth": 7, "deadlocks": 0, "truncated": false },
    "b": { "states": 14, "depth": 7, "deadlocks": 0, "truncated": false }
  },
  "witness": null,
  "properties": [
    { "name": "State::safe", "kind": "invariant", "a": "pass", "b": "fail" }
  ],
  "notes": []
}
```

`witness` is one of:

- `null` (for `identical`, `bisimilar`, `refines_*`, `unknown`, `error`),
- `{"kind": "trace", "side": "a"|"b", "trace": ["{ x: 0 }", "..."]}`, or
- `{"kind": "property", "formula": "...", "side": "a"|"b"}` (a named property or verified HML
  formula satisfied by `side` and not by the other side).

`properties` is omitted when empty (`skip_serializing_if = "Vec::is_empty"`).

## Reference-level explanation

### Exact exploration (`spock_engine::explore_graph`)

Both sides are lowered to `spock_ir::Program` and explored by `spock_engine::explore_graph`
with COI, POR, and `auto_symmetry` disabled so state counts, depths, edges (including explicit
self-loops), and deadlock counts are directly comparable. Unlike `spock check`, exploration does
not halt on the first invariant or deadlock violation; it explores the complete reachable graph
up to `max_states` and `max_depth`, counting every expanded state with zero raw successors
(excluding valid `terminal` states) as a deadlock and recording per-property violations.

Exploration also tracks `complete_depth`: the highest BFS level whose states were all fully
expanded. If exploration truncates, witnesses are only accepted up to `complete_depth + 1`
states (where the opponent graph is guaranteed complete).

When `--workers` (or `$SPOCK_WORKERS` / default per-core parallelism) is `>= 2`, side A and
side B `explore_graph` runs — and two-sided temporal property rechecks — execute concurrently
under a `std::thread::scope` barrier. Results are joined and inspected in strict A-then-B order
so verdicts, notes, witnesses, and error precedence remain byte-identical to `--workers 1`
regardless of thread completion order.

### TLA+ and Quint lowering (migration cache)

Any `.tla` or `.qnt` side is lowered through `spock_migrate::migrate_file_with_observer` (or
`migrate_str` in git mode) with its explicit or sibling `.cfg` file, producing `.spock` source
that is then parsed, typechecked, and explored identically to native `.spock` specs.

Migrated outputs (including exact `typecheck_errors`, diagnostics, and optimization metadata)
are cached in a content-addressed `spock_cache` store under `<cache-root>/migrate/v2` unless
`--no-cache` or `SPOCK_NO_CACHE=1` is set:

- Cache keys discriminate disk mode vs git mode and incorporate the running binary's
  `BuildId`, source path (and git revision in git mode), migration options, and BLAKE3 content
  digests.
- Disk-mode cache hits verify a serial content-digest manifest covering the root spec, `.cfg`,
  all transitively read `EXTENDS`/`INSTANCE`/Quint import dependencies, each file's canonical
  (symlink-resolved) identity, and negative candidate probes (preventing stale hits when a
  previously missing import or `.cfg` appears, or a symlink is re-pointed).
- Store commits are guarded by a short-lived advisory file lock around atomic temp+rename
  writes; missing, corrupt, or truncated entries always degrade silently to a cache miss.
- Caching is enabled by `DiffOptions::default()`, so library callers of `diff_pair_paths` /
  `diff_git`, integration tests, and the `spock_diff` MCP tool write to the user's cache
  directory unless `no_cache` is set or `SPOCK_NO_CACHE=1`.

### Decision pipeline and verification

1. **Shared property check**: Assumptions, invariants, range/type checks, step properties, and
   temporal properties are evaluated on both sides. If a property with the same name passes on
   one side and fails on the other, `differs` is returned with a `property` witness.
2. **Isomorphism (`identical`)**: When neither side is truncated, `spock_diff` first attempts an
   $O(|V| + |E|)$ exact state-preserving bijection (when schemas match). Otherwise it borrows
   forward adjacency directly from `ExploredGraph::successors`, builds a flat reverse CSR once
   in $O(|V| + |E|)$, and runs:
   - **Iterated interchangeable twin reduction**: collapses maximal false-twin and true-twin
     modules into a labeled quotient graph (lifting any quotient bijection back arbitrarily
     within matching classes).
   - **Weakly connected component decomposition**: buckets components by sound structural
     fingerprints and matches repeated components by isomorphism equivalence classes.
   - **Incremental active-cell directed color refinement**: seeds colors with label, initial
     flag, self-loop flag, out-degree, in-degree, BFS distance from initial states, and
     iterative Tarjan SCC size, then refines on both outgoing and incoming neighbors via a
     McKay/Hopcroft-style active-cell worklist ($O((|V| + |E|) \log |V|)$).
   - **Iterative individualization-refinement with verified orbit pruning**: explores branches
     on an explicit heap stack with trail rollback, discovering verified automorphisms
     $\tau \in \mathrm{Aut}(H)$ that fix the current partial assignment range pointwise to
     prune symmetric sibling candidates soundly and completely.
   - **Mandatory linear-time verifier gate & checked budgets**: every claimed `Isomorphic`
     bijection is independently verified in $O(|V| + |E|)$ time (`verify_bijection`) before
     returning `identical`. Resource usage is bounded by `IsoBudget` (default `1_000_000`
     states memory guard, `50_000` search nodes, `100_000_000` work units); budget exhaustion
     yields `IsoResult::Unknown` and is explicitly distinguished in `notes` from `NotIsomorphic`
     (an invariant/refinement/backtracking conclusion without a separate certificate). The
     specification-level soundness of the verifier, directed refinement invariance, twin
     automorphism reindexing, and prefix-fixing orbit pruning is formally proved in Lean 4
     (`formal/TypedTLA/TypedTLA/GraphIso.lean`); the Lean development proves verifier
     specifications, not the Rust linear-time implementations.

   On truncated pairs, the optional isomorphic-prefix hint note is guarded to the $O(|V| + |E|)$
   exact-state fast path on large graphs (falling back to a tightly budgeted renaming check
   only for small prefixes $\le 4{,}096$ states) so truncation never burns full isomorphism
   search.

   **Value-renaming consequence**: Because isomorphism allows renaming of both *fields and
   values*, an edit to a constant or guard can still yield `identical` whenever the two
   reachable transition graphs are isomorphic. For example, a 3-cycle `0 → 1 → 2 → 0` and a
   3-cycle `0 → 1 → 3 → 0` are proven `identical` via the value renaming `2 ↦ 3`. Such edits
   surface in the `structural` section (`actions.changed[].guard_changed`, `consts.changed`,
   `fields`) rather than as a behavioural divergence.

   **What the bijection does NOT allow**:
   - An initial state cannot map to a non-initial state (and vice versa): `u ∈ I_A ⇔ φ(u) ∈ I_B`.
   - Distinct states cannot be merged or split: `φ: S_A → S_B` must be a bijection.
   - Edge direction and self-loops cannot be altered: `(u, v) ∈ R_A ⇔ (φ(u), φ(v)) ∈ R_B`.
     (Note: each side's transition relation `R ⊆ S × S` is a set of directed transitions —
     deduplicated per `(u, v)` pair, matching TLA+ next-state relation semantics — so parallel
     action arms that emit the exact same `(u, v)` state pair collapse to one edge rather than
     tracking multigraph multiplicity.)
   - Shared property verdicts cannot disagree: if a named property passes on one side and fails
     on the other, step 1 returns `differs` regardless of graph isomorphism.
3. **Observable bisimulation and refinement (`bisimilar`, `refines_a_b`, `refines_b_a`)**: When
   neither side is truncated and both sides share at least one non-ghost state field:
   - **Paige–Tarjan bisimulation**: $O((n + m) \log n)$ relational partition refinement runs over
     zero-copy borrowed forward adjacency and a flat $O(n + m)$ reverse CSR (budget: up to
     `1_000_000` combined states and a `1 GiB` checked workspace memory guard), recording an
     $O(n)$ compact immutable split tree. Every final partition is independently verified for
     block-uniform labels, deadlock status, and successor-block sets before claiming `bisimilar`
     or building quotients.
   - **Shared-quotient lazy watched-support completed simulation**: If not bisimilar, the
     verified strong-bisimulation quotients $(A / {\sim},\, B / {\sim})$ are materialized once
     and reused for both directions ($A \sqsubseteq B$ and $B \sqsubseteq A$, permitting
     same-label stuttering when the source side has extra non-ghost fields). A demand-driven
     lazy watched-support AND/OR solver explores only reachable quotient pairs (budget: up to
     `10_000_000` pairs and a `1 GiB` checked workspace memory guard) and emits either a
     **positive support certificate** or a strictly decreasing **negative rank certificate**.
     Both certificates are independently verified before deciding `true` or `false`; any
     verification failure degrades to undecided (`unknown`), never a false verdict.
   - The specification-level soundness of the Paige–Tarjan refinement invariants, split-tree
     HML soundness, strong-bisimulation quotient invariance (both strict and stuttering), and
     positive/negative certificate verifiers is mechanized in
     `formal/TypedTLA/TypedTLA/BisimSim.lean` (Lean proves the verifier specifications, not
     the Rust linear-time implementations).
4. **Witnessed divergence (`differs`)**:
   - Shortest concrete observable trace via subset-construction BFS on common fields, verified
     on both graphs within `complete_depth`.
   - Renaming-invariant structural trace witnesses (empty vs non-empty init, step-$k$ deadlock
     reachability mismatch, trace-length impossibility, or Pigeonhole simple path longer than
     the opponent's state space).
   - Cleaveland-style Hennessy–Milner Logic (HML) distinguishing formula reconstructed lazily on
     demand from the $O(n)$ compact split tree (only after trace-difference search fails),
     bounded in depth/size, and independently model-checked on both graphs (`eval_hml`).
5. **Sound fallback (`unknown`)**: If none of the above produces a proof or verified witness,
   `spock diff` returns `unknown` with explanatory `notes`.

## MCP integration (`spock_diff`)

`spock mcp` exposes the `spock_diff` tool supporting both pair mode (`a`, optional `a_cfg`, `b`,
optional `b_cfg`) and git mode (omitting `a` and `b`, with optional `base`), plus `model`,
`max_states`, `depth`, `structural`, `workers`, and `no_cache`. All file paths enforce the MCP server's
workspace-root containment policy.
