# Real-World Corpus Validation of `spock diff`

## Migration recheck on 31 December 2026

At [a6f99db41](https://github.com/leostera/spock/commit/a6f99db41), **1,265 of 1,336 configurations migrated** on the original layout. This recheck covers the migration step of [#121](https://github.com/leostera/spock/issues/121). The earlier end-to-end diff measurements below remain the baseline for comparison verdicts and timings.

| Result | Original run | `a0950a6a7` | `b752c4802` | `e175c49cf` | `a6f99db41` | `45f44eed7` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Migration succeeded | 1,135 | 1,201 | 1,221 | 1,246 | 1,265 | 1,270 |
| Migration failed | 200 | 134 | 115 | 90 | 71 | 66 |
| Root module missing | 1 | 1 | 1 | 1 | 1 | 1 |

Every success from the previous recheck still migrated except `vanlightly/formal-methods-playground :: tla/sharding_plugin/sharding_plugin.tla`, which now refuses `RandomSubset` draws instead of replacing each independent draw with one fixed `choose` (the old emission could prove equal two independently sampled subsets).

What moved the number:

- **Repository-scoped import resolution** (`2d20e3b96`, `e175c49cf`): a module that is not beside its importer resolves from the nearest enclosing `.git` checkout when the exact filename is unique there; two copies are an explicit `ambiguous module` error, and the lookup marks the observer incomplete so `spock diff` does not cache it as a complete dependency manifest. +25 rows (21 TlaLink, 3 HashiCorp Raft, 1 Cassandra).
- **Integration of the unmerged migration work from `fix/industry-28`/`29`/`30`** (`a6f99db41`): 30 commits covering Apalache builders and left folds, tagged-record layouts and model-value tags, optional quorums, independent per-map helper signatures, selector resolution and record-domain inference. +20 rows across Apalache, Tarantool, Raft, Venice, gh-aw, PingCAP and TiKV, −1 for the `RandomSubset` refusal above.

What moved the number after `a6f99db41` (all commits pushed directly to `main`):

- **Empty sets in configured string tables** (`ff76c531a`): +1 (Cassandra `Notify`).
- **Boolean `.cfg` overrides at every call arity** (`a94c89b2f`): no count change, keeps `Op <- FALSE` exact.
- **First-listed collection import wins** (`172441ca5`): restores TLC's EXTENDS order for `Range`; recovers Dfinity `Consensus`, `DSM` and `StateManager`.
- **Stop a conjunction at a literal `FALSE` conjunct** (`c3c3a959f`): removes 160 typecheck errors from RaftBinding without changing the count.
- **Defer string-key map inference for record field reads** (`5de422aa7`) and **never evaluate an empty-domain function body** (`06792b2c6`): unblock the Mongo and Dfinity record layouts.
- **Reuse an instanced sentinel already defined by the parent** (`355481324`) and **emit a union field domain in its own sum type** (`482ac0d98`): +1 (swarmkit `WorkerImpl`), 0 regressions.
- **`SequencesExt` `FoldLeft`/`FoldRight`/`FoldSeq`** (`45f44eed7`): +3 (Dfinity `Abstract_Replicated_SM` and both `Abstract_Combined_SM` configurations). `FoldLeft` folds `op(acc, elem)` front to back, `FoldRight` folds `op(elem, acc)` back to front with its sequence second, and a function over a key range is read in key order when a fold needs a sequence.

Remaining 66 failures by class: 15 `_unresolved_tla_expression`, 10 unbounded `CHOOSE`, 9 `enumerating Nat requires a finite override` (TLC rejects the same specs), 8 primed expressions, 6 EtcdBinding init lost through `IF Bootstrapped THEN BootInit ELSE Init`, 6–8 Mongo `Map<TxId, …>` vs `Map<Shard, …>` instance typing, 4 HashiCorp RaftBinding `there's no type Rec3`, 4 recursive higher-order operators, plus a long tail of type mismatches. One row is a genuine blocker: `elastic/elasticsearch-formal-models` `Storage/tla/Storage.toolbox/model/MC.tla` is absent from its pinned commit.

The `45f44eed7` recheck used 16 workers, a 60-second migration limit, the same 1,336 keys and all 60 recorded repository commits, and finished in 22.7 seconds.

The Linux recheck used two isolated workers, a 60-second migration limit, the same 1,336 repository, module and configuration keys, and all 60 recorded repository commits. Each case had the sibling TLA+ sources, the selected configuration and the staged CommunityModules. The SHA-256 of the tab-separated manifest was `af7e415e09ee62edac0f062ce74d3d345b1283368dc96ceb882a89818a1828d6`.

### What happens when the importer can see the missing dependencies?

For 41 failures a needed module existed elsewhere in the pinned repository. A separate control staged uniquely identified dependencies without changing the original configuration. This recovered 21 TlaLink cases, three HashiCorp Raft cases and one Cassandra case. Six EtcdBinding imports needed a higher output limit to expose the remaining migration diagnostics. Including those 25 recoveries would leave 109 migration failures. The headline numbers keep the original layout.

## Original end-to-end run

Validation run of `spock diff` (release build from `v022/diff-realworld` at `ef35f260`, copied to
`~/.cache/spock/spock-diff-realworld`) across the **entire 1,336-row / 60-repository** industry
TLA+ corpus (`~/stla-diff-corpus/corpus.tsv`) on Apple Silicon (macOS, 8 workers).

## Command & Configuration

- **Binary**: `~/.cache/spock/spock-diff-realworld` (`cargo gc build --release -p spock-cli` at `ef35f260`)
- **Per-side cap**: `--max-states 50000` (exact BFS, COI+POR disabled)
- **Timeouts**: `--migrate-timeout 60 --diff-timeout 60`
- **Workers**: `8`
- **Output file**: `~/stla-diff-corpus/diff-realworld-results.jsonl` (1,336 JSONL records; untouched original `diff-results.jsonl` preserved)

```sh
scripts/diff-corpus/run_diff_corpus.py \
  --binary ~/.cache/spock/spock-diff-realworld \
  --out ~/stla-diff-corpus/diff-realworld-results.jsonl \
  --max-states 50000 \
  --workers 8 \
  --migrate-timeout 60 \
  --diff-timeout 60 \
  --resume
```

Each row runs `<bin> migrate <module> <cfg> -o <tmp>/migrated.spock` followed by
`<bin> diff <module> <cfg> <tmp>/migrated.spock --json --max-states 50000`. Because side A
lowers `<module> + <cfg>` via `spock_migrate` and side B loads `<tmp>/migrated.spock`, this is
a strict **self-consistency check**: every model that migrates and completes exploration without
runtime error must be proven `identical`, and any `differs` would indicate a real bug in `diff`
or nondeterminism in migration/exploration.

## Summary Output

```text
=== Corpus Diff Summary ===
Rows recorded: 1336  (migrate ok: 1135, migrate err: 201)  wall: 226.1s
Output file:   /Users/leostera/stla-diff-corpus/diff-realworld-results.jsonl

Verdicts:
  identical            623
  unknown              506
  migrate_error        200
  error                  6
  missing_module         1
```

## Verdict Distribution

### Across all 1,336 corpus rows (60 repos)

| Verdict | Count | % of 1,336 | % of 1,135 migrated |
| --- | ---: | ---: | ---: |
| `identical` | 623 | 46.6% | 54.9% |
| `bisimilar` | 0 | 0.0% | 0.0% |
| `refines_a_b` / `refines_b_a` | 0 | 0.0% | 0.0% |
| `differs` | 0 | 0.0% | 0.0% |
| `unknown` | 506 | 37.9% | 44.6% |
| `error` | 6 | 0.4% | 0.5% |
| `diff_timeout` | 0 | 0.0% | 0.0% |
| `unsupported` | 0 | 0.0% | 0.0% |
| `migrate_error` | 200 | 15.0% | — |
| `missing_module` | 1 | 0.1% | — |

### Self-consistency verdict

- **0 self-consistency failures** across all 1,135 migrated models (`0 differs`, `0 bisimilar`,
  `0 refines_*`, `0 timeouts`).
- **623 / 623** models that finished exploration within 50,000 states without a runtime `CHOOSE`
  evaluation error were proven **`identical`** (including models up to 49,976 states).

### Notable repositories

| Repository | Total | `identical` | `unknown` | `error` | `migrate_error` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `seaweedfs/seaweedfs` | 429 | 119 | 306 | 0 | 4 |
| `github/gh-aw` | 175 | 140 | 24 | 0 | 11 |
| `microsoft/duroxide` | 115 | 85 | 11 | 5 | 14 |
| `apalache-mc/apalache` | 97 | 63 | 6 | 1 | 27 |
| `informalsystems/apalache-tests` | 65 | 36 | 28 | 0 | 1 |
| `nvidia/stdexec` | 49 | 30 | 11 | 0 | 8 |
| `pingcap/tla-plus` | 46 | 19 | 17 | 0 | 10 |
| `vanlightly/kafka-tlaplus` | 20 | 3 | 12 | 0 | 5 |
| `cloudflare/agents` | 8 | 5 | 3 | 0 | 0 |

## Analysis of `unknown`, `error`, and `missing_module`

### `unknown` (506 models)

**100% (506 / 506)** of `unknown` verdicts occurred because both sides cleanly hit
`--max-states 50000` (`states_a == 50000`, `states_b == 50000`, `truncated: true`). **Zero**
models returned `unknown` below the state cap (zero isomorphism-budget overflows, zero undecided
complete graphs).

Comparing those 506 truncated models against TLC's recorded state counts in `corpus.tsv`:

- **173** genuinely have `TLC distinct states >= 50,000`.
- **332** recorded `< 50,000` states in TLC **only because TLC halted early on a violation or
  deadlock** (`TLC exit code` 11, 12, or 13). Because `spock diff` intentionally explores past
  invariant and deadlock violations to compare full transition systems, negative/bug-finding
  models (and unbounded counter specs whose invariant fails at state 15) continue expanding up to
  the 50,000-state cap and soundly return `unknown`.
- **0** models had `TLC exit code == 0` with `< 50,000` distinct states in TLC yet hit 50,000 in
  `spock diff` (confirming exact state-space parity on all passing finite models under the cap).
- **1** (`informalsystems/apalache-tests :: parametric/IntClocks/IntClocks_7.tla`) had blank TLC
  stats in `corpus.tsv` and is an unbounded integer-clock spec hitting 50,000 states.

### `error` (6 models)

**100% (6 / 6)** of `diff` runtime errors were the exact same evaluation error:

```text
error exploring side a: exploring transitions: choose found no element for which its condition holds
```

- `apalache-mc/apalache :: test/tlaplus-suite/etest8.tla` (`etest8.cfg`, `tlc_exit=11`, 2 states)
- `microsoft/duroxide :: docs/formal/durable-handles/DurableHandles.tla` — 5 negative-test
  configs (`ProtocolBadRefusal.cfg`, `ProtocolDropTrace.cfg`, `ProtocolLateAccepted.cfg`,
  `ProtocolLateTrace.cfg`, `ProtocolRefusal.cfg`; all `tlc_exit=12`, 11–160 states in TLC)

In all 6 cases, TLC halted early on deadlock/invariant violation (`exit 11`/`12`); continuing
BFS past the violation reaches a state where a `CHOOSE x \in S : P(x)` predicate has no witness,
which `spock_engine::explore_graph` surfaces cleanly as exit `150` (`error`).

### `missing_module` (1 row)

- `elastic/elasticsearch-formal-models :: Storage/tla/Storage.toolbox/model/MC.tla` — path does
  not exist at the recorded commit in the cached checkout.

## Wall-Clock Performance (`diff_secs`, release binary, `--max-states 50000`)

`diff_secs` measures the complete `spock diff <tla> <cfg> <migrated.spock> --json` invocation
(re-migrating side A from TLA+, compiling both sides, exact BFS on both sides, property
evaluation, and isomorphism verification):

| Subset | n | min | p50 | p95 | p99 | max |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All migrated (`diff` ran) | 1,135 | 0.013s | **0.782s** | **5.844s** | 7.433s | **10.266s** |
| `identical` | 623 | 0.013s | **0.118s** | **1.789s** | 3.772s | **9.678s** |
| `unknown` (50k cap × 2 sides) | 506 | 0.060s | **1.593s** | **6.974s** | 7.676s | **10.266s** |
| `error` | 6 | 0.020s | **0.727s** | **0.767s** | 0.767s | **0.767s** |

### Slowest 10 models (by `diff_secs`)

| `diff_secs` | Verdict | States (each side) | Model |
| ---: | --- | ---: | --- |
| 10.27s | `unknown` | 50,000 | `vanlightly/kafka-tlaplus :: kraft/kip_996/kraft_kip_996.tla` (`kip996_4node_safety.cfg`) |
| 9.68s | `identical` | 14,860 | `vanlightly/kafka-tlaplus :: kraft/kip_996/kraft_kip_996.tla` (`kip996_issue1_4_nondisruption.cfg`) |
| 9.19s | `unknown` | 50,000 | `vanlightly/kafka-tlaplus :: kraft/kip_853/kraft_kip_853.tla` (`kip853_4node_safety.cfg`) |
| 8.09s | `unknown` | 50,000 | `seaweedfs/seaweedfs :: seaweed-block/docs/spec/WALRecovery.tla` (`S3_wal_watermarkSB_I1_big.cfg`) |
| 7.82s | `unknown` | 50,000 | `seaweedfs/seaweedfs :: seaweed-block/docs/spec/WALRecovery.tla` (`S3_wal_watermarkSB_I2_big.cfg`) |
| 7.75s | `identical` | 12,280 | `vanlightly/kafka-tlaplus :: kraft/kip_996/kraft_kip_996.tla` (`kip996_reconfig_bfs.cfg`) |
| 7.70s | `unknown` | 50,000 | `vanlightly/kafka-tlaplus :: kraft/kip_996/kraft_kip_996.tla` (`kip996_asymmetric.cfg`) |
| 7.68s | `unknown` | 50,000 | `vanlightly/kafka-tlaplus :: kraft/kip_996/kraft_kip_996.tla` (`kip996_asymmetric_p2_safety.cfg`) |
| 7.67s | `unknown` | 50,000 | `vanlightly/kafka-tlaplus :: kraft/kip_996/kraft_kip_996.tla` (`kip996_issue3_asymmetric_prospective.cfg`) |
| 7.54s | `unknown` | 50,000 | `seaweedfs/seaweedfs :: seaweed-block/docs/spec/WALRecovery.tla` (`S3_wal_watermarkFull_I0Prefix.cfg`) |

Large `identical` models also proved isomorphism quickly, e.g.:
- `microsoft/duroxide-pg :: LeaseProtocol.tla` (`MAIN-deadlock-fetch.cfg`): 49,976 states in **1.94s**
- `nvidia/hyperflare-inference :: GrammarDelivery.tla`: 47,604 states in **1.09s**
- `cloudflare/agents :: DurablePause.tla`: 45,996 states in **0.80s**
- `seaweedfs/seaweedfs :: RetentionGCTiming.tla` (`S9_red_G3_noguard_big.cfg`): 45,566 states in **0.36s**

## Selected Interesting Non-`identical` Cases (Exact JSON Lines)

### 1. Unbounded linear counter failing an invariant early (`apalache-mc/apalache :: Config.tla`, `Config1.cfg`)
TLC stopped at 15 states (`exit 12`); `spock diff` explored past the `inv1` violation to depth 50,000 in 0.09s, reported `inv1: a=fail, b=fail`, and soundly returned `unknown` (exit `15`):

```json
{"a":{"path":"/Users/leostera/stla-diff-corpus/repos/apalache-mc__apalache/test/tla/Config.tla","cfg":"/Users/leostera/stla-diff-corpus/repos/apalache-mc__apalache/test/tla/Config1.cfg","model":"config"},"b":{"path":"/var/folders/qy/3zl3lsrj0s9fwtjgjs6dx6vr0000gn/T/diff-inspect-5bgqe97x/migrated.spock","cfg":null,"model":"config"},"verdict":"unknown","structural":{"fields":{"added":[],"removed":[],"changed":[]},"actions":{"added":[],"removed":[],"changed":[]},"properties":{"added":[],"removed":[]},"consts":{"added":[],"removed":[],"changed":[]}},"behaviour":{"a":{"states":50000,"depth":50000,"deadlocks":0,"truncated":true},"b":{"states":50000,"depth":50000,"deadlocks":0,"truncated":true}},"witness":null,"properties":[{"name":"State::awesome_liveness","kind":"temporal","a":"unknown","b":"unknown"},{"name":"State::inv1","kind":"invariant","a":"fail","b":"fail"}],"notes":["side a truncated: max_states (50000)","side b truncated: max_states (50000)","exploration truncated before proving equivalence or finding a verified witness"]}
```

### 2. Slowest model in corpus (`vanlightly/kafka-tlaplus :: kraft_kip_996.tla`, `kip996_4node_safety.cfg`)
4-node KRaft safety model with 9 assumptions (all passing) and 8 invariants; hits the 50,000-state cap on both sides at depth 11 in 10.27s (exit `15`):

```json
{"a":{"path":"/Users/leostera/stla-diff-corpus/repos/vanlightly__kafka-tlaplus/kraft/kip_996/kraft_kip_996.tla","cfg":"/Users/leostera/stla-diff-corpus/repos/vanlightly__kafka-tlaplus/kraft/kip_996/kip996_4node_safety.cfg","model":"kraft_kip_996"},"b":{"path":"/var/folders/qy/3zl3lsrj0s9fwtjgjs6dx6vr0000gn/T/diff-inspect-682t7ifk/migrated.spock","cfg":null,"model":"kraft_kip_996"},"verdict":"unknown","structural":{"fields":{"added":[],"removed":[],"changed":[]},"actions":{"added":[],"removed":[],"changed":[]},"properties":{"added":[],"removed":[]},"consts":{"added":[],"removed":[],"changed":[]}},"behaviour":{"a":{"states":50000,"depth":11,"deadlocks":0,"truncated":true},"b":{"states":50000,"depth":11,"deadlocks":0,"truncated":true}},"witness":null,"properties":[{"name":"State::durability","kind":"invariant","a":"unknown","b":"unknown"},{"name":"State::election_safety","kind":"invariant","a":"unknown","b":"unknown"},{"name":"State::leader_completeness","kind":"invariant","a":"unknown","b":"unknown"},{"name":"State::log_matching","kind":"invariant","a":"unknown","b":"unknown"},{"name":"State::no_illegal_state","kind":"invariant","a":"unknown","b":"unknown"},{"name":"State::state_machine_safety","kind":"invariant","a":"unknown","b":"unknown"},{"name":"State::type_ok","kind":"invariant","a":"unknown","b":"unknown"},{"name":"State::valid_roles_and_states","kind":"invariant","a":"unknown","b":"unknown"},{"name":"assumption_1","kind":"assumption","a":"pass","b":"pass"},{"name":"assumption_2","kind":"assumption","a":"pass","b":"pass"},{"name":"assumption_3","kind":"assumption","a":"pass","b":"pass"},{"name":"assumption_4","kind":"assumption","a":"pass","b":"pass"},{"name":"assumption_5","kind":"assumption","a":"pass","b":"pass"},{"name":"assumption_6","kind":"assumption","a":"pass","b":"pass"},{"name":"assumption_7","kind":"assumption","a":"pass","b":"pass"},{"name":"assumption_8","kind":"assumption","a":"pass","b":"pass"},{"name":"assumption_9","kind":"assumption","a":"pass","b":"pass"}],"notes":["side a truncated: max_states (50000)","side b truncated: max_states (50000)","exploration truncated before proving equivalence or finding a verified witness"]}
```

### 3. Production large state space with deadlocks (`cloudflare/agents :: ChildEvents.tla`, `ChildEvents.cfg`)
121,942 states in TLC; cleanly hits 50,000 states at depth 10 with matching 2,976 deadlocks on both sides in 1.11s (exit `15`):

```json
{"a":{"path":"/Users/leostera/stla-diff-corpus/repos/cloudflare__agents/design/models/ChildEvents.tla","cfg":"/Users/leostera/stla-diff-corpus/repos/cloudflare__agents/design/models/ChildEvents.cfg","model":"child_events"},"b":{"path":"/var/folders/qy/3zl3lsrj0s9fwtjgjs6dx6vr0000gn/T/diff-inspect-jt_plhlh/migrated.spock","cfg":null,"model":"child_events"},"verdict":"unknown","structural":{"fields":{"added":[],"removed":[],"changed":[]},"actions":{"added":[],"removed":[],"changed":[]},"properties":{"added":[],"removed":[]},"consts":{"added":[],"removed":[],"changed":[]}},"behaviour":{"a":{"states":50000,"depth":10,"deadlocks":2976,"truncated":true},"b":{"states":50000,"depth":10,"deadlocks":2976,"truncated":true}},"witness":null,"properties":[{"name":"State::chunks_in_order","kind":"invariant","a":"unknown","b":"unknown"},{"name":"State::every_stored_chunk_shown_once","kind":"invariant","a":"unknown","b":"unknown"},{"name":"State::type_ok","kind":"invariant","a":"unknown","b":"unknown"}],"notes":["side a truncated: max_states (50000)","side b truncated: max_states (50000)","exploration truncated before proving equivalence or finding a verified witness"]}
```

### 4. Storage recovery model with deadlocks (`seaweedfs/seaweedfs :: WALRecovery.tla`, `S3_wal_watermarkSB_I1_big.cfg`)
Hits 50,000 states at depth 8 with matching 609 deadlocks on both sides in 8.09s (exit `15`):

```json
{"a":{"path":"/Users/leostera/stla-diff-corpus/repos/seaweedfs__seaweedfs/seaweed-block/docs/spec/WALRecovery.tla","cfg":"/Users/leostera/stla-diff-corpus/repos/seaweedfs__seaweedfs/seaweed-block/docs/spec/cfg/S3_wal_watermarkSB_I1_big.cfg","model":"wal_recovery"},"b":{"path":"/var/folders/qy/3zl3lsrj0s9fwtjgjs6dx6vr0000gn/T/diff-inspect-134jcv0p/migrated.spock","cfg":null,"model":"wal_recovery"},"verdict":"unknown","structural":{"fields":{"added":[],"removed":[],"changed":[]},"actions":{"added":[],"removed":[],"changed":[]},"properties":{"added":[],"removed":[]},"consts":{"added":[],"removed":[],"changed":[]}},"behaviour":{"a":{"states":50000,"depth":8,"deadlocks":609,"truncated":true},"b":{"states":50000,"depth":8,"deadlocks":609,"truncated":true}},"witness":null,"properties":[{"name":"State::i1","kind":"invariant","a":"unknown","b":"unknown"}],"notes":["side a truncated: max_states (50000)","side b truncated: max_states (50000)","exploration truncated before proving equivalence or finding a verified witness"]}
```

### 5. `CHOOSE` with empty witness after exploring past an invariant violation (`microsoft/duroxide :: DurableHandles.tla`, `ProtocolRefusal.cfg`)
Representative of all 6 `error` cases (exit `150`):

```json
{"a":{"path":"/Users/leostera/stla-diff-corpus/repos/microsoft__duroxide/docs/formal/durable-handles/DurableHandles.tla","cfg":"/Users/leostera/stla-diff-corpus/repos/microsoft__duroxide/docs/formal/durable-handles/ProtocolRefusal.cfg","model":"durable_handles"},"b":{"path":"/var/folders/qy/3zl3lsrj0s9fwtjgjs6dx6vr0000gn/T/diff-inspect-2evzcl_k/migrated.spock","cfg":null,"model":"durable_handles"},"verdict":"error","structural":{"fields":{"added":[],"removed":[],"changed":[]},"actions":{"added":[],"removed":[],"changed":[]},"properties":{"added":[],"removed":[]},"consts":{"added":[],"removed":[],"changed":[]}},"behaviour":null,"witness":null,"notes":["error exploring side a: exploring transitions: choose found no element for which its condition holds"]}
```

### 6. Deliberate empty-`CHOOSE` test (`apalache-mc/apalache :: test/tlaplus-suite/etest8.tla`, `etest8.cfg`)
Exit `150`:

```json
{"a":{"path":"/Users/leostera/stla-diff-corpus/repos/apalache-mc__apalache/test/tlaplus-suite/etest8.tla","cfg":"/Users/leostera/stla-diff-corpus/repos/apalache-mc__apalache/test/tlaplus-suite/etest8.cfg","model":"etest8"},"b":{"path":"/var/folders/qy/3zl3lsrj0s9fwtjgjs6dx6vr0000gn/T/diff-inspect-bsbegyp7/migrated.spock","cfg":null,"model":"etest8"},"verdict":"error","structural":{"fields":{"added":[],"removed":[],"changed":[]},"actions":{"added":[],"removed":[],"changed":[]},"properties":{"added":[],"removed":[]},"consts":{"added":[],"removed":[],"changed":[]}},"behaviour":null,"witness":null,"notes":["error exploring side a: exploring transitions: choose found no element for which its condition holds"]}
```
