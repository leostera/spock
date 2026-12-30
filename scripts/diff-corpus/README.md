# `spock diff` Corpus & Metamorphic Fixture Harness

Test harness and metamorphic refactoring suite for validating `spock diff` against its CLI, JSON, and exit-code contract (Python 3 stdlib only).

## Layout

- `stub_diff.py` — Executable stub implementing the `spock diff` CLI + JSON contract (pair mode, 3-arg TLA+ + cfg + Spock mode, and git mode) for testing the harness before or alongside the real binary.
- `pairs/` — 17 small (2–8 state) `.spock` metamorphic/refactor fixture pairs + `expectations.json`. Every `.spock` fixture is verified to compile and check cleanly with `spock check --exact`.
- `run_pairs.py` — Runs all fixture pairs against any `--binary`, validating JSON schema, verdict, contract exit code, witness kind, structural diff expectations, deadlocks, and truncation flags.
- `run_diff_corpus.py` — Resumable corpus runner over `~/stla-diff-corpus/corpus.tsv`: shallow-fetches each repo at commit, runs `<bin> migrate <module> <cfg> -o <tmp>/migrated.spock`, then `<bin> diff <module> <cfg> <tmp>/migrated.spock --json`, writing one JSON line per row into `~/stla-diff-corpus/diff-results.jsonl`. Records `unsupported` cleanly if `<bin>` has no `diff` subcommand.
- `run_parity.py` — Resumable correctness-parity runner over `~/stla-diff-corpus/corpus.tsv`: migrates each TLA+ module + cfg to `.spock`, runs `<bin> check --exact --workers 1 --no-config --no-cache --max-distinct <N>`, and grades each row against TLC's recorded exit code and distinct state count. Supports `--resume`, `--redo-outcomes`, and `--filter`.
- `compare_parity.py` — Summarizes a `run_parity.py` JSONL into an outcome histogram, parity rate over TLC-verdict rows, clustered `migrate_error` and `error` failures, every `verdict_mismatch` and `count_mismatch`, and optional `--json` output.
- `git_mode_test.sh` — End-to-end git-mode integration test: creates a temp git repo with 2 specs, edits one, runs `<bin> diff --json` (working tree), `<bin> diff --base HEAD~1 --json` (committed), and clean-tree check.

## Quick Start Commands

### 1. Run metamorphic fixture pairs against the stub (or real binary)

```bash
# Against the stub (strict + default)
scripts/diff-corpus/run_pairs.py --binary scripts/diff-corpus/stub_diff.py
scripts/diff-corpus/run_pairs.py --binary scripts/diff-corpus/stub_diff.py --strict

# Against a real `spock` binary
scripts/diff-corpus/run_pairs.py --binary target/release/spock

# Filter to a subset (matches id or category)
scripts/diff-corpus/run_pairs.py --binary target/release/spock --filter guard
```

### 2. Run git-mode integration test

```bash
# Against the stub (default)
scripts/diff-corpus/git_mode_test.sh

# Against a real `spock` binary
scripts/diff-corpus/git_mode_test.sh --binary target/release/spock
```

### 3. Run the TLA+ migration diff corpus

Corpus metadata lives outside git in `~/stla-diff-corpus/` (`corpus.tsv`, `repositories.tsv`, `spock-pairs.tsv`, cached repos under `~/stla-diff-corpus/repos/`, output in `~/stla-diff-corpus/diff-results.jsonl`).

```bash
# Smoke run (5 rows)
scripts/diff-corpus/run_diff_corpus.py --binary target/release/spock --limit 5

# Filter to a specific repo/module, cap states, and use 4 workers
scripts/diff-corpus/run_diff_corpus.py \
  --binary target/release/spock \
  --filter apalache-mc/apalache \
  --max-states 50000 \
  --workers 4 \
  --limit 20

# Resume an interrupted run (skips keys already in diff-results.jsonl)
scripts/diff-corpus/run_diff_corpus.py --binary target/release/spock --resume --workers 4
```

### 4. Run the TLC correctness-parity corpus

```bash
# Run full 1,336-row parity sweep (resumable)
scripts/diff-corpus/run_parity.py \
  --binary ~/.cache/spock/spock-<sha> \
  --out ~/stla-diff-corpus/parity-baseline.jsonl \
  --workers 10 \
  --max-distinct 200000 \
  --migrate-timeout 60 \
  --check-timeout 60 \
  --resume

# Re-run only specific outcomes (e.g. timeouts and errors) on resume
scripts/diff-corpus/run_parity.py \
  --binary ~/.cache/spock/spock-<sha> \
  --out ~/stla-diff-corpus/parity-baseline.jsonl \
  --resume \
  --redo-outcomes timeout,error

# Print histogram, parity rate, failure clusters, and mismatches (or `--json`)
scripts/diff-corpus/compare_parity.py ~/stla-diff-corpus/parity-baseline.jsonl
```

## Verdicts & Exit Codes

When multiple model pairs are compared, `spock diff` exits with the **worst** verdict code across all pairs:

| Verdict | Exit code | Meaning |
| --- | ---: | --- |
| `identical` | `0` | Same reachable behaviour (including syntax/alpha-renames, arm reordering, unreachable arms, inlined/split helpers, and property-only changes). |
| `bisimilar` | `1` | Behaviourally bisimilar (same observable transitions modulo auxiliary/ghost state or quotienting). |
| `refines_a_b` | `2` | Strict one-way trace inclusion: every behaviour of A is a behaviour of B, and B has additional behaviour (witness on side `b`). |
| `refines_b_a` | `2` | Strict one-way trace inclusion: every behaviour of B is a behaviour of A, and A has additional behaviour (witness on side `a`). |
| `differs` | `3` | Behaviourally different (new/removed reachable states, edges, or deadlocks); includes a `trace` or `property` witness. |
| `unknown` | `15` | Undecided, e.g. state-space exploration hit `--max-states` or `--depth` (`truncated: true`). |
| `error` | `150` | Tool/parse/type/runtime error preventing comparison. |
| *(usage error)* | `2` | Invalid CLI arguments (message on stderr, no JSON output). |

## Stub vs. Real Binary Semantics (`acceptable_verdicts`)

`pairs/expectations.json` records a primary `expected_verdict` (matched by `stub_diff.py` and enforced by `--strict`) plus `acceptable_verdicts` for the few cases where the real engine's equivalence strength can legitimately vary within the contract:

- **`02_field_renamed`**: Primary `identical` (exit 0); `bisimilar` (exit 1) is also accepted if the engine classifies renamed state-vector projections as graph-isomorphic bisimulation.
- **`10_ghost_field_added`**: Primary `bisimilar` (exit 1), since `#seen_max: Bool` expands the exact state space from 4 to 7 bisimilar states. `identical` (exit 0) is also accepted if `spock diff` erases unread non-interfering `#field` ghost state via COI before comparing.
- **`11_guard_weakened` / `12_guard_strengthened`**: Primary `differs` (exit 3) with a `trace` witness. If the real binary distinguishes strict one-way trace inclusion, `refines_a_b` (exit 2) for weakening and `refines_b_a` (exit 2) for strengthening are also accepted (with a trace witness). Pair `13_guard_diverged` changes transitions in both directions and requires strictly `differs` (exit 3).

In every case, `run_pairs.py` enforces that the process exit code strictly matches the contract code for the returned verdict.

## Adding a New Fixture Pair

1. Create `scripts/diff-corpus/pairs/<NN>_<short_name>/{base.spock,variant.spock}` with a small (2–20 state) self-contained `.spock` model.
2. Verify both files compile and check cleanly with `spock check --exact --no-config --no-cache`:
   ```bash
   spock check --exact --no-config --no-cache scripts/diff-corpus/pairs/<NN>_<short_name>/base.spock
   spock check --exact --no-config --no-cache scripts/diff-corpus/pairs/<NN>_<short_name>/variant.spock
   ```
3. Append an entry to `scripts/diff-corpus/pairs/expectations.json` with `id`, `category`, `description`, `base`, `variant`, `model`, `extra_args`, `expected_verdict`, `acceptable_verdicts`, `expected_witness_kind`, `behaviour` (exact state/depth/deadlock counts), `witness`, and `notes`.
4. Verify with `run_pairs.py --binary scripts/diff-corpus/stub_diff.py --strict` and against the real `spock` binary.
