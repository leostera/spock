# 1,336-Row Real-World TLA+ Corpus Parity Baseline (`e23f24f6`)

Baseline correctness-parity run of `spock` (release build of `origin/main` at `e23f24f6`, `spock 0.21.0`)
against the TLC ground truth recorded in `~/stla-diff-corpus/corpus.tsv` across all **1,336 rows / 60 repositories**.

## Bottom Line

- **Overall parity rate**: **1,004 / 1,311 (76.58%)** across all rows with a TLC verdict (`0` ok, `11` deadlock, `12` invariant, `13` property) — up from **388** recorded for Spock `0.20.0` in `corpus.tsv` (**+616 rows**).
- **Agreement when Spock reaches a verdict**: **1,004 / 1,006 (99.80%)** — **0 `count_mismatch`** across all 272 exhaustive `ok` models, and only **2 `verdict_mismatch`** rows (both multi-violation `seaweedfs` models where deadlock and invariant violation are both reachable).
- **Zero timeouts** (`0 / 1,336` hit the 60s check or migrate timeout; median row 0.068s, max 5.307s, full corpus wall time **23.5s** with 10 workers on Mac Studio).
- **All 33 check-time `error` rows** are a single `SIGABRT` stack-overflow crash on `seaweedfs/seaweedfs :: SmartWALRecovery.tla`.

## Command & Configuration

- **Host**: `mac_studio` (Apple Silicon, macOS, 10 parallel workers)
- **Binary**: `~/.cache/spock/spock-e23f24f6` (`origin/main` commit `e23f24f6`, `spock 0.21.0`, built with `cargo build --release -p spock-cli`)
- **Corpus**: `~/stla-diff-corpus/corpus.tsv` (1,336 rows, 60 repos)
- **Output artifact**: `~/stla-diff-corpus/parity-baseline.jsonl` (1,336 JSONL records)
- **Per-row pipeline** (`scripts/diff-corpus/run_parity.py`):
  1. `<bin> migrate <module> <cfg> -o /tmp/parity-out/<hash>.spock` (`--migrate-timeout 60`)
  2. `<bin> check --exact --workers 1 --no-config --no-cache --max-distinct 200000 <migrated.spock>` (`--check-timeout 60`)

```sh
python3 scripts/diff-corpus/run_parity.py \
  --binary ~/.cache/spock/spock-e23f24f6 \
  --resume \
  --workers 10 \
  --max-distinct 200000 \
  --migrate-timeout 60 \
  --check-timeout 60 \
  --out ~/stla-diff-corpus/parity-baseline.jsonl

python3 scripts/diff-corpus/compare_parity.py \
  ~/stla-diff-corpus/parity-baseline.jsonl
```

## Outcome Histogram

| Outcome | Count | % of 1,336 | % of 1,311 TLC-verdict rows |
| --- | ---: | ---: | ---: |
| `parity` | 1,004 | 75.1% | 76.6% |
| `migrate_error` | 186 | 13.9% | 12.4% (162 TLC-verdict + 24 no-TLC-verdict) |
| `limit` | 110 | 8.2% | 8.3% (109 TLC-verdict + 1 no-TLC-verdict) |
| `error` | 33 | 2.5% | 2.5% |
| `verdict_mismatch` | 2 | 0.1% | 0.2% |
| `missing_module` | 1 | 0.1% | 0.1% |
| `count_mismatch` | 0 | 0.0% | 0.0% |
| `timeout` | 0 | 0.0% | 0.0% |
| `spock_only` | 0 | 0.0% | 0.0% |
| `missing_cfg` / `checkout_error` / `runner_error` | 0 | 0.0% | 0.0% |
| **Total** | **1,336** | **100.0%** | **1,311 TLC-verdict + 25 no-TLC-verdict** |

### Parity Breakdown by TLC Verdict

| TLC Verdict (exit code) | Parity / Total | Parity Rate | Non-Parity Breakdown |
| --- | ---: | ---: | --- |
| `ok` (`0`) | 272 / 416 | 65.4% | `migrate_error=99`, `limit=44`, `missing_module=1` (`count_mismatch=0`) |
| `deadlock` (`11`) | 257 / 346 | 74.3% | `migrate_error=34`, `limit=32`, `error=22`, `verdict_mismatch=1` |
| `invariant` (`12`) | 463 / 536 | 86.4% | `limit=33`, `migrate_error=28`, `error=11`, `verdict_mismatch=1` |
| `property` (`13`) | 12 / 13 | 92.3% | `migrate_error=1` |
| **All TLC-verdict rows** | **1,004 / 1,311** | **76.58%** | **305 no-verdict + 2 `verdict_mismatch`** |

### Comparison vs. Spock 0.20.0 (Recorded in `corpus.tsv`)

| Metric | Spock 0.20.0 | Spock 0.21.0 (`e23f24f6`) | Delta |
| --- | ---: | ---: | ---: |
| Parity (`ok` exact state match + violation verdict match) | 388 | 1,004 | +616 |
| `migrate_error` | 919 | 186 | -733 |
| `verdict_mismatch` | 13 | 2 | -11 |
| `count_mismatch` | 1 | 0 | -1 |

### Notable Repositories (Top 15 by Row Count)

| Repository | Total | `parity` | `migrate_error` | `limit` | `error` | `verdict_mismatch` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `seaweedfs/seaweedfs` | 429 | 361 | 4 | 29 | 33 | 2 |
| `github/gh-aw` | 175 | 162 | 11 | 2 | 0 | 0 |
| `microsoft/duroxide` | 115 | 114 | 0 | 1 | 0 | 0 |
| `apalache-mc/apalache` | 97 | 69 | 27 | 1 | 0 | 0 |
| `informalsystems/apalache-tests` | 65 | 43 | 1 | 21 | 0 | 0 |
| `nvidia/stdexec` | 49 | 36 | 8 | 5 | 0 | 0 |
| `pingcap/tla-plus` | 46 | 26 | 10 | 10 | 0 | 0 |
| `microsoft/tlalink` | 34 | 13 | 21 | 0 | 0 | 0 |
| `microsoft/pilotswarm` | 25 | 21 | 2 | 2 | 0 | 0 |
| `intel/dokimi` | 24 | 22 | 0 | 2 | 0 | 0 |
| `microsoft/duroxide-pg` | 22 | 14 | 0 | 8 | 0 | 0 |
| `vanlightly/kafka-tlaplus` | 20 | 12 | 5 | 3 | 0 | 0 |
| `nvidia/hyperflare-inference` | 19 | 17 | 1 | 1 | 0 | 0 |
| `antithesishq/hashicorp-raft-formalized` | 18 | 7 | 7 | 4 | 0 | 0 |
| `supabase/realtime` | 16 | 15 | 0 | 1 | 0 | 0 |

## Verdict & Count Mismatches

### `count_mismatch` (0)

None. Every one of the **272** passing `ok` models that completed within `--max-distinct 200000` matched TLC's distinct state count exactly.

### `verdict_mismatch` (2)

1. **`seaweedfs/seaweedfs|seaweed-block/docs/spec/PlainSealReplay.tla|seaweed-block/docs/spec/cfg/PlainSealReplay_layer.cfg`**
   - **TLC**: `invariant` (`rc=12`, 36 distinct states)
   - **Spock**: `deadlock` (36 distinct states, depth 4; `error: deadlock` at a 3-state trace `init -> read -> reply` with `pc = 3`)
   - **Diagnosis**: Both tools explored the exact same 36 distinct states; the model has both a terminal deadlock state and an invariant violation at the same frontier, and TLC vs. Spock report whichever violation check triggers first.

2. **`seaweedfs/seaweedfs|seaweed-block/docs/spec/WALReplica.tla|seaweed-block/docs/spec/cfg/S3_rep_nogate_I3.cfg`**
   - **TLC**: `deadlock` (`rc=11`, 195 distinct states)
   - **Spock**: `invariant` (62 distinct states, depth 4; `error: invariant State::i3 is violated` at a 4-state trace `init -> crash -> recover -> promote`)
   - **Diagnosis**: This config is an intentional bug-finding test for invariant `I3`, and Spock finds the `I3` violation at depth 4 (62 states), while TLC hit a terminal deadlock state first (195 states) under default deadlock checking.

## Failure Clusters

### Top `error` Clusters (33 rows across 1 distinct cluster)

| Count | TLC-Verdict Rows | Normalized Message | Example Keys |
| ---: | ---: | --- | --- |
| 33 | 33 | `thread '<unknown>' (<tid>) has overflowed its stack` (`check_rc=-6`, `SIGABRT`) | `seaweedfs/seaweedfs\|seaweed-block/docs/spec/SmartWALRecovery.tla\|seaweed-block/docs/spec/cfg/S3_sw2_current_I2.cfg`<br>`seaweedfs/seaweedfs\|seaweed-block/docs/spec/SmartWALRecovery.tla\|seaweed-block/docs/spec/cfg/S3_sw2_current_marker_I2.cfg`<br>`seaweedfs/seaweedfs\|seaweed-block/docs/spec/SmartWALRecovery.tla\|seaweed-block/docs/spec/cfg/S3_sw2_ordered_I2.cfg` |

All 33 rows are configurations of the single module `seaweedfs/seaweedfs :: seaweed-block/docs/spec/SmartWALRecovery.tla`.

### Top `migrate_error` Clusters (186 rows across 95 distinct clusters)

| Rank | Count | TLC-Verdict Rows | Normalized Message | Example Keys |
| ---: | ---: | ---: | --- | --- |
| 1 | 14 | 10 | `there's no function _unresolved_tla_expression` | `apalache-mc/apalache\|test/tla/HandshakeWithTypes.tla\|test/tla/HandshakeWithTypes_deadlock.cfg`<br>`apalache-mc/apalache\|test/tla/HandshakeWithTypes.tla\|test/tla/HandshakeWithTypes_no_deadlock.cfg`<br>`apalache-mc/apalache\|test/tlaplus-suite/etest11.tla\|test/tlaplus-suite/etest11.cfg` |
| 2 | 7 | 7 | ``expected `Seq<Int>`, found `Map<Int, Int>` `` | `apalache-mc/apalache\|test/tlaplus-suite/test18.tla\|test/tlaplus-suite/test18.cfg`<br>`microsoft/pilotswarm\|docs/formal/SessionEventWake.tla\|docs/formal/SessionEventWake.cfg`<br>`microsoft/pilotswarm\|docs/formal/SessionEventWake.tla\|docs/formal/SessionEventWake_witness.cfg` |
| 3 | 7 | 7 | ``expected `Values`, found `String` `` | `github/gh-aw\|specs/ledger/LedgerProtocol.tla\|specs/ledger/counter.cfg`<br>`github/gh-aw\|specs/ledger/LedgerProtocol.tla\|specs/ledger/log.cfg`<br>`github/gh-aw\|specs/ledger/LedgerProtocol.tla\|specs/ledger/map.cfg` |
| 4 | 6 | 0 | `error: EtcdBinding: EXTENDS TraceKit: <path>: No such file or directory (os error 2)` | `antithesishq/etcd-raft-formalized\|antithesis-fm/spec/EtcdBinding.tla\|antithesis-fm/spec/EtcdBinding.cfg`<br>`antithesishq/etcd-raft-formalized\|antithesis-fm/spec/EtcdBinding.tla\|antithesis-fm/spec/EtcdBinding5.cfg`<br>`antithesishq/etcd-raft-formalized\|antithesis-fm/spec/EtcdBinding.tla\|antithesis-fm/spec/EtcdBinding5Empty.cfg` |
| 5 | 6 | 6 | ``expected `Set<Map<Int, Atom>>`, found `Set<Map<Int, Int>>` `` | `antithesishq/etcd-raft-formalized\|antithesis-fm/spec/MCEtcd.tla\|antithesis-fm/spec/MCCount2.cfg`<br>`antithesishq/etcd-raft-formalized\|antithesis-fm/spec/MCEtcd.tla\|antithesis-fm/spec/MCBoot.cfg`<br>`antithesishq/etcd-raft-formalized\|antithesis-fm/spec/MCEtcd.tla\|antithesis-fm/spec/MCCount3.cfg` |
| 6 | 6 | 6 | ``expected a pattern, found `as` `` | `mongodb-labs/vldb25-dist-txns\|MCMultiShardTxn.tla\|models/MCMultiShardTxn.cfg`<br>`mongodb-labs/vldb25-dist-txns\|MCMultiShardTxn.tla\|models/MCMultiShardTxn_local_no_prepare_block.cfg`<br>`mongodb-labs/vldb25-dist-txns\|MCMultiShardTxn.tla\|models/MCMultiShardTxn_local_no_prepare_block_or_ww.cfg` |
| 7 | 5 | 5 | ``expected `Set<Option<Atom>>`, found `Set<Atom>` `` | `nvidia/stdexec\|formal/tla/StopWhen.tla\|formal/tla/StopWhen.cfg`<br>`nvidia/stdexec\|formal/tla/StopWhen.tla\|formal/tla/StopWhenNoFlag.cfg`<br>`nvidia/stdexec\|formal/tla/StopWhen.tla\|formal/tla/StopWhenOne.cfg` |
| 8 | 5 | 5 | ``expected `Set<Option<Server>>`, found `Set<Server>` `` | `vanlightly/raft-tlaplus\|specifications/pull-raft/PullRaft.tla\|specifications/pull-raft/PullRaft.cfg`<br>`vanlightly/raft-tlaplus\|specifications/pull-raft/KRaft.tla\|specifications/pull-raft/KRaft.cfg`<br>`vanlightly/raft-tlaplus\|specifications/pull-raft/PullRaftVariant2.tla\|specifications/pull-raft/PullRaftVariant2.cfg` |
| 9 | 4 | 0 | `error: RaftBinding: EXTENDS TraceKit: <path>: No such file or directory (os error 2)` | `antithesishq/hashicorp-raft-formalized\|antithesis-fm/spec/RaftBinding.tla\|antithesis-fm/spec/RaftBinding.cfg`<br>`antithesishq/hashicorp-raft-formalized\|antithesis-fm/spec/RaftBinding.tla\|antithesis-fm/spec/RaftBinding5.cfg`<br>`antithesishq/hashicorp-raft-formalized\|antithesis-fm/spec/RaftBinding.tla\|antithesis-fm/spec/RaftBindingNoPV.cfg` |
| 10 | 4 | 4 | ``expected `String`, found `Rids` `` | `seaweedfs/seaweedfs\|seaweed-block/docs/spec/ControlPlane.tla\|seaweed-block/docs/spec/cfg/S5_code.cfg`<br>`seaweedfs/seaweedfs\|seaweed-block/docs/spec/ControlPlane.tla\|seaweed-block/docs/spec/cfg/S5_reach.cfg`<br>`seaweedfs/seaweedfs\|seaweed-block/docs/spec/ControlPlane.tla\|seaweed-block/docs/spec/cfg/S5_red_noReserve.cfg` |
| 11 | 3 | 3 | `` `State` has no method mc_rw_tx_request_action `` | `microsoft/ccf\|tla/consistency/MCSingleNode.tla\|tla/consistency/MCSingleNode.cfg` |
| 12 | 3 | 3 | `error: MCInv: EXTENDS MCRaft: <path>: No such file or directory (os error 2)` | `antithesishq/hashicorp-raft-formalized\|antithesis-fm/spec/proof/MCInv.tla\|antithesis-fm/spec/proof/Inv_MCCount3.cfg` |
| 13 | 3 | 3 | `error: Uploader: cannot resolve INSTANCE TlaLinkCountingResource` | `microsoft/tlalink\|examples/Primitives/verification/Uploader.tla\|examples/Primitives/verification/Uploader.cfg` |
| 14 | 3 | 3 | ``expected `Elem`, found `String` `` | `apalache-mc/apalache\|test/tlaplus-suite/test25.tla\|test/tlaplus-suite/test25.cfg` |
| 15 | 3 | 3 | ``expected `Frames`, found `Rec1` `` | `nvidia/stdexec\|formal/tla/StopToken.tla\|formal/tla/StopToken.cfg` |
| 16 | 3 | 3 | ``expected `Option<Option<...<Atom>...>>`, found `Option<Option<...<Atom>...>>` `` | `vanlightly/kafka-tlaplus\|kraft/kip_853/kraft_kip_853.tla\|kraft/kip_853/kip853_issue1_partial_partition_livelock.cfg` |
| 17 | 3 | 0 | ``expected `Rec1`, found an empty set`` | `dfinity/ic\|rs/state_manager/tla/Abstract_Replicated_SM.tla\|rs/state_manager/tla/Abstract_Replicated_SM.cfg` |
| 18 | 3 | 3 | ``expected a pattern, found `||` `` | `apalache-mc/apalache\|test/tlaplus-suite/test46.tla\|test/tlaplus-suite/test46.cfg` |
| 19 | 3 | 3 | `there's no function quantify` | `vanlightly/log-drive-specs\|tlaplus/AtomicLog.tla\|tlaplus/AtomicLog.cfg` |

Note: `microsoft/tlalink` accounts for **21** `migrate_error` rows split across per-module `cannot resolve INSTANCE TlaLink*` messages (cross-directory `TLA-LIBRARY` lookup).

## Analysis of `limit` (110) and `missing_module` (1)

### `limit` (110 rows)

Every `limit` row cleanly exited `150` with `error: stopped after N distinct states (limit 200000)`:

- **44 `ok` rows**: **44 / 44 (100%)** have `tlc_states > 200,000` in `corpus.tsv`. Zero finite `ok` specs with `<= 200,000` TLC states hit the cap.
- **65 `deadlock` / `invariant` rows**: **63 / 65** have `tlc_states > 200,000`. The only 2 with `tlc_states <= 200,000` are:
  - `vanlightly/kafka-tlaplus|kraft/kip_853/kraft_kip_853.tla|kraft/kip_853/kip853_symmetric_safety.cfg` (`tlc_states=111,112`)
  - `vanlightly/kafka-tlaplus|kraft/kip_996/kraft_kip_996.tla|kraft/kip_996/kip996_asymmetric.cfg` (`tlc_states=131,801`)
  Both configs declare `SYMMETRY SymmServers` (3 servers, up to 6x symmetry quotienting in TLC), whereas `spock check --exact` runs unreduced BFS without symmetry reduction.
- **1 no-TLC-verdict row**: `informalsystems/apalache-tests|parametric/IntClocks/IntClocks_7.tla|parametric/IntClocks/IntClocks_7.cfg` (unbounded integer-clock spec with blank TLC stats).

### `missing_module` (1 row)

- `elastic/elasticsearch-formal-models|Storage/tla/Storage.toolbox/model/MC.tla|Storage/tla/Storage.toolbox/model/MC.cfg` (`tlc_rc=0`, `tlc_states=4,267`): the Toolbox-generated `MC.tla` file does not exist at the recorded commit in the repository checkout.

## Rows with No TLC Verdict (25)

| TLC Exit | Outcome | Spock Verdict | Key |
| ---: | --- | --- | --- |
| `75` | `migrate_error` | — | `antithesishq/etcd-raft-formalized\|antithesis-fm/spec/EtcdBinding.tla\|antithesis-fm/spec/EtcdBinding.cfg` |
| `75` | `migrate_error` | — | `antithesishq/etcd-raft-formalized\|antithesis-fm/spec/EtcdBinding.tla\|antithesis-fm/spec/EtcdBinding5.cfg` |
| `75` | `migrate_error` | — | `antithesishq/etcd-raft-formalized\|antithesis-fm/spec/EtcdBinding.tla\|antithesis-fm/spec/EtcdBinding5Empty.cfg` |
| `75` | `migrate_error` | — | `antithesishq/etcd-raft-formalized\|antithesis-fm/spec/EtcdBinding.tla\|antithesis-fm/spec/EtcdBindingEmpty.cfg` |
| `75` | `migrate_error` | — | `antithesishq/etcd-raft-formalized\|antithesis-fm/spec/EtcdBinding.tla\|antithesis-fm/spec/EtcdBindingM.cfg` |
| `75` | `migrate_error` | — | `antithesishq/etcd-raft-formalized\|antithesis-fm/spec/EtcdBinding.tla\|antithesis-fm/spec/EtcdBindingMEmpty.cfg` |
| `75` | `migrate_error` | — | `antithesishq/hashicorp-raft-formalized\|antithesis-fm/spec/RaftBinding.tla\|antithesis-fm/spec/RaftBinding.cfg` |
| `75` | `migrate_error` | — | `antithesishq/hashicorp-raft-formalized\|antithesis-fm/spec/RaftBinding.tla\|antithesis-fm/spec/RaftBinding5.cfg` |
| `75` | `migrate_error` | — | `antithesishq/hashicorp-raft-formalized\|antithesis-fm/spec/RaftBinding.tla\|antithesis-fm/spec/RaftBindingNoPV.cfg` |
| `75` | `migrate_error` | — | `antithesishq/hashicorp-raft-formalized\|antithesis-fm/spec/RaftBinding.tla\|antithesis-fm/spec/RaftBindingNoPV5.cfg` |
| `75` | `migrate_error` | — | `apalache-mc/apalache\|test/tla/HandshakeWithTypes.tla\|test/tla/HandshakeWithTypes_deadlock.cfg` |
| `75` | `migrate_error` | — | `apalache-mc/apalache\|test/tla/HandshakeWithTypes.tla\|test/tla/HandshakeWithTypes_no_deadlock.cfg` |
| `75` | `migrate_error` | — | `apalache-mc/apalache\|test/tlaplus-suite/etest10.tla\|test/tlaplus-suite/etest10.cfg` |
| `75` | `migrate_error` | — | `apalache-mc/apalache\|test/tlaplus-suite/etest11.tla\|test/tlaplus-suite/etest11.cfg` |
| `75` | `migrate_error` | — | `apalache-mc/apalache\|test/tlaplus-suite/etest4.tla\|test/tlaplus-suite/etest4.cfg` |
| `75` | `migrate_error` | — | `apalache-mc/apalache\|test/tlaplus-suite/etest6.tla\|test/tlaplus-suite/etest6.cfg` |
| `75` | `migrate_error` | — | `apalache-mc/apalache\|test/tlaplus-suite/etest9.tla\|test/tlaplus-suite/etest9.cfg` |
| `75` | `migrate_error` | — | `dfinity/ic\|rs/state_manager/tla/Abstract_Combined_SM.tla\|rs/state_manager/tla/Optimization_Correctness.cfg` |
| `75` | `migrate_error` | — | `dfinity/ic\|rs/state_manager/tla/Abstract_Combined_SM.tla\|rs/state_manager/tla/Optimized_Abstract_Combined_SM_Safety.cfg` |
| `75` | `migrate_error` | — | `dfinity/ic\|rs/state_manager/tla/Abstract_Replicated_SM.tla\|rs/state_manager/tla/Abstract_Replicated_SM.cfg` |
| `76` | `migrate_error` | — | `github/gh-aw\|specs/unified-agent-session/UnifiedAgentSession.tla\|specs/unified-agent-session/UnifiedAgentSession.cfg` |
| `blank` | `limit` | `limit` | `informalsystems/apalache-tests\|parametric/IntClocks/IntClocks_7.tla\|parametric/IntClocks/IntClocks_7.cfg` |
| `blank` | `migrate_error` | — | `informalsystems/apalache-tests\|performance/Bakery-Boulangerie/MC.tla\|performance/Bakery-Boulangerie/MC.cfg` |
| `255` | `migrate_error` | — | `microsoft/tlaplus-workshops\|BlockingQueueTrace.tla\|BlockingQueueTrace.cfg` |
| `75` | `migrate_error` | — | `tezedge/tezedge-specification\|consensus/Tenderbake/MC_safety.tla\|consensus/Tenderbake/MC_safety.cfg` |

## Harness Caveats

1. **Verdict parsing from output text**: `spock check --exact` grades against the model's `expect` clause (returning `0` on ok, `1` on semantic mismatch, `15` on violation + unchecked liveness, `150` on limit/error), so `run_parity.py` classifies `limit`, `deadlock`, `invariant`, `property`, and `error` from the rendered report text (matching `stopped after N distinct states (limit ...)` before generic `error:`) and parses distinct state count and depth from the summary line.
2. **Exact BFS vs. TLC `SYMMETRY`**: `spock check --exact` disables reductions for 1:1 unreduced state counts. Specs whose `.cfg` enables `SYMMETRY` can explore up to $k!$ more states under `--exact`, explaining the 2 `kafka-tlaplus` `limit` rows whose TLC symmetric state counts were below 200,000.
3. **Violation precedence on multi-violation models**: When a spec violates both deadlock-freedom and an invariant, whichever check fires first in BFS order determines the single reported verdict (accounting for both `verdict_mismatch` rows).
4. **CommunityModules**: `run_parity.py` copies missing `~/stla-diff-corpus/CommunityModules/*.tla` files into the target module's directory under the per-repo lock before running `migrate`, matching the legacy corpus runner; sibling/parent directories outside the module directory (such as `microsoft/tlalink` library paths) are not automatically added.
