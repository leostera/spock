# #121 migrate-corpus triage (mac_studio, read-only)

## Baseline

- Latest verified 1,336-row corpus result: `/tmp/rr13.jsonl` on starbase2 (1,270 ok / 66 fail), binary `~/stla-diff-corpus/bin/spock-main9` (built from `main` @ `45f44eed7`, FoldLeft/FoldRight/FoldSeq fix). Docs `docs/notes/diff-realworld.md` record the same 1,270/1,336 at `45f44eed7`.
- Prior point: `/tmp/rr12.jsonl` (1,267/1,336) at `482ac0d98`. The 3 rows recovered between rr12 and rr13 are all three `dfinity/ic` `rs/state_manager/tla` rows (`Abstract_Replicated_SM.cfg`, `Optimization_Correctness.cfg`, `Optimized_Abstract_Combined_SM_Safety.cfg`); no regressions.
- Every one of the 66 remaining failures was re-run on the original layout (staged CommunityModules, sibling TLA+ sources, original `.cfg`, 90 s timeout) with `spock-main9`, plus a second pass that keeps the emitted `.spock` (migrate exits rc=1 but still writes the file) so each failure could be `spock check`-ed for exact `file:line`. Raw logs: `/tmp/tri9/*.log` (starbase2 `/tmp/triage121-main9`), emitted files: starbase2 `/tmp/triage-out/*.spock`.
- Result: 0/66 pass on `spock-main9`; all 66 fail in `migrate` (typecheck errors or hard errors), none are timeouts.

### Manifest / command

```
python3 /tmp/triage121.py /home/leostera/stla-diff-corpus/bin/spock-main9 /tmp/triage121-main9
# per row: <bin> migrate <repo>/<module> <repo>/<cfg> -o <tmp>/migrated.spock  (cwd = repo checkout)
```

---

## Triage table (66 failing rows, 16 classes)

| # | Class | Rows | Specs (repo :: module :: cfg) | First error line | Suspected source |
|---|---|---:|---|---|---|
| 1 | `UNRESOLVED_EXPR` (`_unresolved_tla_expression` placeholder) | 11 | see 1a–1c below | `there's no function _unresolved_tla_expression` | `emit.rs:9951` `unresolved_expr`, `emit.rs:8061` `emit_expr_inner` |
| 1a | — unbounded `Nat` domain (`\E x \in Nat`, `Nat`-typed record fields) | 5 | `apalache-mc/apalache :: test/tla/HandshakeWithTypes.tla :: HandshakeWithTypes_deadlock.cfg`, `…_no_deadlock.cfg`; `informalsystems/apalache-tests :: performance/Bakery-Boulangerie/MC.tla :: MC.cfg`; `vanlightly/s3-wal-collection :: s2c/S2C.tla :: S2C.cfg` and `s2c/S2CFencing.tla :: S2CFencing.cfg` (mixed: 15× `enumerating Nat` **and** `there's no function seq` / `flatten_seq`) | `enumerating Nat requires a finite override` + `_unresolved_tla_expression` | `emit.rs:8141` / `emit.rs:10039` (`ExprKind::NatSet`, `shifted_nat_bound`) |
| 1b | — recursive action/operator not inlinable (`Write0`, `DriveWeakTail0`, `FirstHole`) | 3 | `vanlightly/log-drive-specs :: tlaplus/AtomicLog.tla :: AtomicLog.cfg`, `AtomicLog_B1.cfg`, `AtomicLog_B4.cfg` (B3 also has this as secondary) | `cannot inline recursive action Write0 into a conjunction`, `cannot inline recursive operator FirstHole in this context` | `emit.rs:6574`, `emit.rs:13650` |
| 1c | — missing builtins / unsupported constructs | 3 | `apalache-mc/apalache :: test/tlaplus-suite/etest11.tla` (`x \in STRING` → `Print argument: unsupported TLA+ expression`); `apalache-mc/apalache :: test/tlaplus-suite/etest6.tla` (primed expr `(c[2])'`); `vanlightly/formal-methods-playground :: tla/sharding_plugin/sharding_plugin.tla` (`no exact translation for RandomSubset`); `vanlightly/s3-wal-collection :: s2c/S2C.tla` + `S2CFencing.tla` (`there's no function seq` / `flatten_seq`, `SetToSeq`/`FlattenSeq` not lowered) | as listed | `emit.rs:13749` (`no exact translation for …`), `emit.rs:13850` (`RandomSubset`), `emit.rs:8261` (primed), `emit.rs:13743` (`STRING`/TLC builtins); `S2C` also `infer.rs:5683` (FoldSeq family) / `emit.rs:10569` (`Seq`) |
| 2 | `RECORD_FIELD_TYPE` (record/field typed as `Int`/`String`/`Seq` instead of the real record/atom; variant records collapse to one struct) | 9 | `mongodb-labs/conflict-free-si-specs :: SnapshotIsolation.tla :: SnapshotIsolation.cfg` (`BeginOpType has no field key`); `mongodb-labs/vldb25-dist-txns :: ClientCentricTests.tla :: ClientCentricTests.cfg` (`expected Seq<CCOperation>, found (CCOperation, CCOperation, CCOperation)`); `mongodb/mongo :: …/MoveRange/MCMoveRange.tla :: MCMoveRange.cfg` (`expected String, found Shards` at `donor: from`); `mongodb/mongo :: …/TxnsMoveRange/MCTxnsMoveRange.tla :: MCTxnsMoveRange.cfg` (`expected String, found Int`; `RspEntry` emitted as `Seq<Status>` and `["rsp"]` becomes `["rsp" - 1]`); `vanlightly/bookkeeper-tlaplus :: BookKeeperProtocol.tla :: BookKeeperProtocol.cfg` (`Map<Nat, Fragment> has no method push`); `vanlightly/bookkeeper-tlaplus :: BookKeeperProtocol_v4_13.tla` (`expected Rec1, found Rec2`); `vanlightly/log-drive-specs :: AtomicLog.tla :: AtomicLog_B3.cfg` (`Rec1 has no field wq`); `vanlightly/raft-tlaplus :: specifications/pull-raft/KRaft.tla :: KRaft.cfg` (`expected Rec5, found Rec6`, `Rec5 has no field mleader`); `vanlightly/raft-tlaplus :: specifications/standard-raft/RaftWithReconfigJointConsensus.tla` (`Rec4 has no field old`) | as listed | `infer.rs:2439` (`could not uniquely infer type for …; defaulting to Int`), `infer.rs` record-vs-tuple/record-vs-seq typing, `configured_records.rs`; `emit.rs:5294` `sequence_type` (1..n function fields not seen as Seq); variant collapse `emit.rs:581-596` |
| 3 | `OPTION_SENTINEL` (`None` sentinel collapsed to `Option<T>`; producer and consumer disagree) | 8 | `moby/swarmkit :: design/tla/SwarmKit.tla :: SwarmKit.cfg` (`expected Option<Node>, found Option<UnionVal2>`); `neondatabase/neon :: safekeeper/spec/MCProposerAcceptorReconfig.tla :: …_p2_a2_t2_l2_c3.cfg` (`expected Set<Acceptors>, found Option<Set<Acceptors>>`); `neondatabase/neon :: safekeeper/spec/MCProposerAcceptorStatic.tla :: …_p2_a3_t2_l2.cfg` (`expected Option<Int>, found Int`); `vanlightly/s3-wal-collection :: jay-jamieson-objwal/ObjWAL.tla :: ObjWAL.cfg` (`expected ManifestType, found Option<ManifestType>`); `vanlightly/table-formats-tlaplus :: delta-lake/basic_cow/delta_lake.tla` (`Option<Map<Int, Option<DeltaLogRecord>>> has no method keys`); `vanlightly/table-formats-tlaplus :: hudi/v5_spec/basic_cow/hudi.tla` (`a Option<Int> has no fields`); `vanlightly/vsr-tlaplus :: …/03-state-transfer/VR_STATE_TRANSFER.tla` and `…/04-application-state/VR_APP_STATE.tla` (`None needs a type here, such as a field's or a parameter's`) | as listed | sentinel collapse pass `emit.rs:588`, typed `None`/`Some` emission `emit.rs:9956-10010`, `infer.rs` sentinel typing; `Option` method/field dispatch in `emit.rs` (`.keys()`/field access on `Option<T>`) |
| 4 | `FIELD_DOMAIN` (record/map field domain bound to the wrong variable's domain: `Shard`/`Node` instead of `TxId`/`MTxId`) | 7 | `mongodb-labs/vldb25-dist-txns :: MCMultiShardTxn.tla :: models/MCMultiShardTxn.cfg`, `…_local_no_prepare_block.cfg`, `…_local_no_prepare_block_or_ww.cfg`, `…_local_with_prepare_block.cfg`, `…_rc_local.cfg`, `…_snapshot.cfg`; `mongodb-labs/vldb25-dist-txns :: Storage.tla :: Storage.cfg` | `expected Map<TxId, Seq<Rec4>>, found Map<Shard, Seq<Rec4>>` / `expected Map<MTxId, Seq<Rec3>>, found Map<Node, Seq<Rec3>>` (emitted `let log: Map<TxId, Seq<Rec4>> = {s -> storage_init_mlog(s) for s: Shard}`) | `infer.rs` record-field unification across vars (`log` field typed from `storage_init_mlog`'s param domain), `configured_records.rs`; `emit.rs` map-literal comprehension typing |
| 5 | `INIT_PLACEHOLDER` (`IF Bootstrapped THEN BootInit ELSE Init` init loses all assignments) | 6 | `antithesishq/etcd-raft-formalized :: antithesis-fm/spec/EtcdBinding.tla :: EtcdBinding.cfg`, `EtcdBinding5.cfg`, `EtcdBinding5Empty.cfg`, `EtcdBindingEmpty.cfg`, `EtcdBindingM.cfg`, `EtcdBindingMEmpty.cfg` | `expected an expression, found ','` at `State { current_term: /* TODO: init Map<Server, Int> */, … }` (plus `cannot evaluate unbounded CHOOSE`) | `emit.rs:4979` `/* TODO: init {} */` placeholder; `emit.rs` init emission for `IF`-selected init predicates (~`emit_init` 4900–4990); `emit.rs:8564` unbounded `CHOOSE` |
| 6 | `UNION_TAG` (union/model-value tag mismatch: wrong variant or atom named instead of value) | 6 | `block/buzz :: docs/spec/GitRefDB.tla :: GitRefDB.cfg` (`expected ModelVal3, found Rec2`); `oxia-db/oxia :: tlaplus/OxiaReplication.tla :: OxiaReplicationSmall.cfg` (`expected Values, found NodesAtom`, `there's no struct VMetadata`); `oxidecomputer/omicron :: trust-quorum/tla/trust_quorum.tla :: trust_quorum_nocrash.cfg` (`expected NODES, found Int`; `allconfigs_atom is an atom of the model; a spec can't name atoms`); `vanlightly/kafka-tlaplus :: transactions/diary/01_InitPidRequest/tlaplus/kafka_transactions.tla` and `…/02_AddPartitionsToTxn/tlaplus/kafka_transactions.tla` (`expected ModelVal1, found ModelVal2`); `vanlightly/s3-wal-collection :: conflux/ConfluxCheck.tla :: ConfluxCheck.cfg` (`expected TailVal, found Int`) | as listed | union/variant label synthesis `emit.rs:560-600` (`variant labels`), `infer.rs` atom vs model-value typing, `emit.rs` `format_ctor`/`resolve_enum_lit` (~`emit.rs:8120-8135`) |
| 7 | `ENUM_STRING` (string-set enum synthesized but a field/param still `String`, or vice versa) | 5 | `github/gh-aw :: specs/unified-agent-session/UnifiedAgentSession.tla :: UnifiedAgentSession.cfg` (`expected String, found Elem`); `informalsystems/apalache-bench :: performance/two-phase/MC3Inv.tla :: MC.cfg` (`expected RM, found String`); `informalsystems/hermes :: docs/spec/tla/fungible-token-transfer/IBCTokenTransfer.tla` (`expected PortID, found String`, 61 errors); `informalsystems/hermes :: docs/spec/tla/packet-delay/IBCPacketDelay.tla` (`expected PortIDs, found String`, 57 errors); `tarantool/tarantool :: proofs/tla/test/unit/relay/relayTests.tla :: relayTests.cfg` (`expected String, found Servers`) | as listed | `infer.rs:1403` string-set enum merge, `emit.rs:523` string-set enum synthesis, `configured_records.rs` field types; hermes also `could not uniquely infer type for param …; defaulting to Int` (instanced-module params) |
| 8 | `MISSING_STRUCT` (variant references `Rec3` that is never emitted) | 4 | `antithesishq/hashicorp-raft-formalized :: antithesis-fm/spec/RaftBinding.tla :: RaftBinding.cfg`, `RaftBinding5.cfg`, `RaftBindingNoPV.cfg`, `RaftBindingNoPV5.cfg` | `there's no type Rec3` at `| VRec3 { val: Rec3 }` (plus `cannot evaluate unbounded CHOOSE`) | variant struct emission `emit.rs:560-600` / `emit.rs:15431` `emit_record_lit`; `configured_records.rs` (struct dropped when variants were merged) |
| 9 | `TLC_ERROR_TEST` (TLC itself rejects the spec; spock mirrors the TLA+ type error) | 3 | `apalache-mc/apalache :: test/tlaplus-suite/etest10.tla` (`expected String, found Int`), `etest9.tla` (`expected String, found Int`), `etest4.tla` (`a ModelVal1 can't be indexed`) | as listed (TLC exit 75 on all three) | not a spock bug: deliberate TLC-negative tests; candidate to record as "TLC rejects same spec" rather than fix |
| 10 | `MISSING_OP` (higher-order param or TLC IO builtin emitted as a call) | 2 | `microsoft/tlaplus-workshops :: BlockingQueueTrace.tla :: BlockingQueueTrace.cfg` (`there's no function io_deserialize`, TLC IO builtin); `tezedge/tezedge-specification :: consensus/Tenderbake/MC_safety.tla :: MC_safety.cfg` (`there's no function ff` in `valid_chain_bimap(ff, tl(s), acc && ff(s[0], s[1]))` — higher-order param `ff` not substituted) | as listed | `emit.rs:13650` higher-order/recursive op inlining; `emit.rs:13743` TLC builtin list (`IOEnv`/`IOExec`/`io_deserialize`) |
| 11 | `TUPLE_ATOM` (tuple-valued element where an atom is expected) | 1 | `dfinity/formal-models :: tla/sns-swap/Swap.tla :: tla/sns-swap/Swap.cfg` | `expected Set<USERSAtom>, found Set<(USERSAtom, USERSAtom)>` (plus `Rec4 has no field account`, `there's no function set_to_seq`) | `infer.rs` record/tuple typing for instanced modules; `emit.rs` `SetToSeq` lowering |
| 12 | `STRUCT_UPDATE_PLACEHOLDER` (record `EXCEPT` emitted as `/* TODO: Struct */ { ..x, … }`) | 1 | `linkedin/venice :: specs/TLA+/LeapFrog/MCleapfrog.tla :: MCleapfrog.cfg` | `expected an expression, found '..'` (plus `no exact translation for TLCGet`) | `emit.rs:16083`, `emit.rs:16180`, `emit.rs:16193` (`/* TODO: Struct */`) |
| 13 | `TLC_POSTCONDITION` (cfg `POSTCONDITION` refused) | 1 | `microsoft/ccf :: tla/consistency/TraceMultiNodeReads.tla :: TraceMultiNodeReads.cfg` | `error: unsupported TLC POSTCONDITION TraceMatchedNonTrivially` | `lib.rs:122-123` `validate_cfg` (deliberate refusal; a POSTCONDITION does not change the transition system, so accepting it would be sound) |
| 14 | `PARSE_SYNTAX` (valid TLA+ rejected: `|->` function literal as a record-set field) | 1 | `vanlightly/vsr-tlaplus :: vsr-revisited/paper/VSR.tla :: VSR.cfg` | `TLA+ line 221, column 9: syntax error` at `log: [Nat |-> LogEntryType]` inside `RecoveryResponseMsgType == [type: …, log: [Nat |-> LogEntryType], …]` | `parse.rs:59` (`syntax error`); TLC parses this file (2,692,588 distinct states), so it is a spock parser gap in record-set/function-literal parsing (repro: `Rec == [a: 1, log: [Nat |-> Int]]` fails to parse; `[Nat -> Int]` parses) |
| 15 | `MISSING_MODULE` (file absent at the pinned commit) | 1 | `elastic/elasticsearch-formal-models :: Storage/tla/Storage.toolbox/model/MC.tla :: MC.cfg` | `No such file or directory (os error 2)` — checkout only has `Storage.toolbox/Storage___model.launch` | genuine blocker; not fixable in `spock_migrate` |
| 16 | `OTHER` | 0 | — | — | — |

Counts: 11 + 9 + 8 + 7 + 6 + 6 + 5 + 4 + 3 + 2 + 1 + 1 + 1 + 1 + 1 = **66**.

---

## Top 3 classes by count

1. **`UNRESOLVED_EXPR` — 11 rows** (`_unresolved_tla_expression` placeholder emitted; 3 sub-causes: unbounded `Nat` domain 5, recursive action/operator inlining 3, missing builtins/constructs 3; `AtomicLog_B3` also hits the recursive inliner but fails first on `Rec1 has no field wq`, so it is counted under `RECORD_FIELD_TYPE`). Source: `emit.rs:9951` `unresolved_expr` + `emit.rs:8141/10039` (Nat), `emit.rs:6574/13650` (recursive), `emit.rs:13743/13749/13850/8261` (builtins, RandomSubset, primed expr).
2. **`RECORD_FIELD_TYPE` — 9 rows** (record/field typed `Int`/`String`/`Seq` instead of the real record/atom; `RspEntry` emitted as `Seq<Status>` so `["rsp"]` becomes `["rsp" - 1]`; `donor: String` instead of `Shards`; `Map<Nat, Fragment>` missing Seq methods; raft message variants collapsed into one `Rec5`/`Rec8`). Source: `infer.rs:2439` ("defaulting to Int"), `infer.rs` record-vs-tuple/seq typing, `configured_records.rs`, `emit.rs:5294` `sequence_type`, variant collapse `emit.rs:581-596`.
3. **`OPTION_SENTINEL` — 8 rows** (`None` sentinel collapsed to `Option<T>` but producer/consumer disagree, or `None` has no type: `Option<ManifestType>` vs `ManifestType`, `Option<Set<Acceptors>>` vs `Set<Acceptors>`, `Option<Map<…>> has no method keys`, `a Option<Int> has no fields`, `None needs a type here`). Source: sentinel collapse `emit.rs:588`, typed `None`/`Some` emission `emit.rs:9956-10010`, `infer.rs` sentinel typing, `Option` method/field dispatch in `emit.rs`.

Next: `FIELD_DOMAIN` 7 (Mongo `Map<TxId,…>` vs `Map<Shard,…>` — one root cause, 7 rows), `INIT_PLACEHOLDER` 6 (EtcdBinding `IF Bootstrapped THEN BootInit ELSE Init` losing init assignments, `emit.rs:4979`), `UNION_TAG` 6, `ENUM_STRING` 5, `MISSING_STRUCT` 4.

## Notes for splitting work

- `FIELD_DOMAIN` (7 rows, 2 modules) and `INIT_PLACEHOLDER` (6 rows, 1 module) are the best parallel chunks: small, single-module, well-localized.
- `RECORD_FIELD_TYPE` is 9 rows but at least 3 distinct causes (record-vs-tuple, record-vs-seq 1..n, variant collapse) — worth splitting into 2–3 sub-tasks; the Mongo `MCTxnsMoveRange` `["rsp" - 1]` case is a separate bug from the raft variant collapse.
- Genuinely hard/blocked rows: `elastic` missing module (1, blocker), `etest4/9/10` TLC-rejects-same-spec (3, record as expected-fail rather than fix), `TraceMultiNodeReads` POSTCONDITION (1, one-line refusal in `lib.rs:122`), `VSR.tla` parser gap (1, `parse.rs`, valid TLA+ that TLC accepts).
- `docs/notes/diff-realworld.md` at `5543bca87` already lists the same classes at 66; its "Remaining 66 failures by class" counts differ slightly from this table (it predates the line-by-line re-run and does not split `UNRESOLVED_EXPR`).
- No repo code was modified; nothing was pushed.

---

## Follow-up sweep — 1 January 2027 (mac_studio, `f8222562`)

Historical re-run of the full **1,336-row** corpus with staged dependencies after the `emit.rs`
option-sentinel / sum-variant / int-keyed-function work landed (commits `dc041530` → `f8222562`).

- Binary: release build (`cargo build --release -p spock-cli`) from a clean checkout of
  `origin/main` @ `f8222562` (`spock 0.22.0`), copied to `/tmp/spock-121-f8222562`.
- Per row: `<bin> migrate <repo>/<module> <repo>/<cfg> -o <tmp>/migrated.spock` (cwd = repo
  checkout, sibling TLA+ sources and staged `CommunityModules` in place, 120 s limit), then
  `<bin> check --exact --workers 1 --no-cache <tmp>/migrated.spock` (120 s limit) on the emitted
  output. Raw records: `/tmp/sweep-f8222562.jsonl` (1,336 JSONL lines).
- Result: **1,271 / 1,336 migrate** (was 1,270 at `45f44eed7`), **65 failures** (was 66).
- Re-run on `b4e5d9b0`: identical outcomes on all 1,336 rows
  (`/tmp/sweep-b4e5d9b0.jsonl`, zero differences vs `/tmp/sweep-f8222562.jsonl`).

| Result | `45f44eed7` | `f8222562` |
| --- | ---: | ---: |
| Migration succeeded | 1,270 | 1,271 |
| Migration failed | 66 | 65 |
| Of those failures: root module missing | 1 | 1 |
| Emitted file `check --exact` produced counts | — | 1,269 (2 time out at 120 s, see below) |

`spock check --exact` on the 1,271 emitted models: 1,269 produced state counts (`ok` 397, invariant
violation 534, deadlock 324, other errors 14 including a successor evaluation error in WorkerImpl);
2 hit the 120 s check limit (`dfinity/ic` `Abstract_Combined_SM`
`Optimization_Correctness.cfg` and `Optimized_Abstract_Combined_SM_Safety.cfg`, which are
large-state configurations and are not migration failures). No emitted model fails to typecheck
or compile.

### What moved

- `vanlightly/s3-wal-collection :: jay-jamieson-objwal/ObjWAL.tla :: ObjWAL.cfg`: **now migrates
  and model-checks clean** (75,793 distinct states, depth 44) after `4eebcb80` (int-keyed
  function read back into sequence layout) and `dc041530` (option-sentinel consumers). This was
  the only `OPTION_SENTINEL` row that fully cleared.
- No regressions: every row that migrated at `45f44eed7` still migrates.
- Symptom-level progress on the other classes (the row still fails, but the originally triaged
  error is gone and a different, later error is now first):
  - `INIT_PLACEHOLDER` (6 EtcdBinding rows): the `/* TODO: init … */` placeholder and the
    `expected an expression, found ','` syntax error are gone; the rows now fail on typecheck
    errors (`expected Server, found String`, `Rec1 has no field from`, `_unresolved_tla_expression`).
  - `MISSING_STRUCT` (4 RaftBinding rows): `there's no type Rec3` is gone (dangling sum variants
    whose payload struct was absorbed into a tagged enum are dropped); the rows now fail on
    `expected Server, found String`, `expected Msg, found Rec5`, `Rec16 has no field …`.
  - `TLC_POSTCONDITION` (TraceMultiNodeReads): the cfg `POSTCONDITION` refusal is gone
    (`lib.rs::validate_cfg` accepts it); the row now fails on `_unresolved_tla_expression`,
    `no function nd_json_deserialize`, `Rec3 has no field act`, `TLCGet/TLCSet`.
  - `PARSE_SYNTAX` (VSR.tla): the line-221 `syntax error` is gone (`parse.rs` keyword-field
    rewrite); the row now fails on `None needs a type here`, `PrepareMsgType has no field commit`,
    `expected PrepareMsgType, found PrepareOkMsgType`.
  - `STRUCT_UPDATE_PLACEHOLDER` (venice MCleapfrog): the `/* TODO: Struct */` / `found '..'`
    error is gone; the row now fails on `expected KEYS, found String` / `expected String, found
    VALUES` / `no exact translation for TLCGet`.
  - `RECORD_FIELD_TYPE`: 4 of 9 rows still show their original field error; the other 5
    (SnapshotIsolation, ClientCentricTests, both Mongo MoveRange rows, BookKeeper) now fail on
    later errors (`expected Seq<CCOperation>, found (CCOperation, …)`, `expected String, found
    Shards`, `expected String, found Int`, `Map<Nat, Fragment> has no method push`).
  - `OPTION_SENTINEL`: 7 rows remain, 3 still show the original symptom (`a Option<Int> has no
    fields`, `Option<Map<…>> has no method keys`, `None needs a type here`); the rest moved on to
    key/type mismatches (`expected Set<Acceptors>, found Set<Nat>`, `expected UnionVal2, found
    Int`, `expected Option<Node>, found Node`, phase `ModelVal4/Rec1`).

### Remaining 65 failures by class

Class assignment is kept from the original 66-row triage table so counts are comparable.

> Correction (1 January 2027): the exit-code column in this historical table is not a reliable
> invalidity signal. An exact-ID join against `~/stla-diff-corpus/corpus.tsv` shows 18 of the 65
> baseline nonmigrations (not 62) have TLC exit 75. Only the three Apalache `etest` rows
> (etest4, etest9, etest10) are confirmed TLC-negative fixtures where TLC rejects the same spec;
> the other 15 exit-75 rows (6 EtcdBinding, 4 RaftBinding, 2 HandshakeWithTypes, etest11,
> etest6, MC_safety) are ordinary migration failures. TLC exited nonzero on those too, but
> spock fails there on unsupported constructs or typing, and exit code alone proves nothing
> about the spec's validity.

| Class | Old rows | Now failing | Now migrating | First current error (one per row) |
|---|---:|---:|---:|---|
| `UNRESOLVED_EXPR` | 11 | 11 | 0 | `there's no function _unresolved_tla_expression` (plus `enumerating Nat`, recursive inliner, `no exact translation for …`) |
| `RECORD_FIELD_TYPE` | 9 | 9 | 0 | `` `BeginOpType` has no field key ``; `expected Seq<CCOperation>, found (CCOperation, …)`; `expected String, found Shards`; `expected String, found Int`; `Map<Nat, Fragment> has no method push`; `` `Rec1` has no field wq ``; `expected Rec5, found Rec6`; `` `Rec4` has no field old `` |
| `OPTION_SENTINEL` | 8 | 7 | 1 (ObjWAL) | `expected UnionVal2, found Int`; `expected Set<Acceptors>, found Option<Set<Acceptors>>`; `expected Set<Acceptors>, found Set<Nat>`; `a Int has no fields`; `a ModelVal1 has no fields`; `None needs a type here` |
| `FIELD_DOMAIN` | 7 | 7 | 0 | `expected Map<TxId, Seq<Rec4>>, found Map<Shard, Seq<Rec4>>`; `expected Map<MTxId, Seq<Rec3>>, found Map<Node, Seq<Rec3>>` |
| `INIT_PLACEHOLDER` | 6 | 6 | 0 | `expected Server, found String` (placeholder gone) |
| `UNION_TAG` | 6 | 6 | 0 | `expected ModelVal3, found Rec2`; `expected Values, found NodesAtom`; `expected NODES, found Int`; `expected ModelVal1, found ModelVal2`; `expected TailVal, found Int` |
| `ENUM_STRING` | 5 | 5 | 0 | `expected String, found Elem`; `expected RM, found String`; `expected PortID, found String`; `expected PortIDs, found String`; `expected String, found Servers` |
| `MISSING_STRUCT` | 4 | 4 | 0 | `expected Server, found String` (`there's no type Rec3` gone) |
| `TLC_ERROR_TEST` | 3 | 3 | 0 | `expected String, found Int` (etest9/10); `a ModelVal1 can't be indexed` (etest4) — TLC rejects the same specs |
| `MISSING_OP` | 2 | 2 | 0 | `there's no function io_deserialize`; `there's no function ff` |
| `TUPLE_ATOM` | 1 | 1 | 0 | `expected Set<USERSAtom>, found Set<(USERSAtom, USERSAtom)>` |
| `STRUCT_UPDATE_PLACEHOLDER` | 1 | 1 | 0 | `expected KEYS, found String` (venice; `/* TODO: Struct */` gone) |
| `TLC_POSTCONDITION` | 1 | 1 | 0 | `there's no function _unresolved_tla_expression` (POSTCONDITION accepted) |
| `PARSE_SYNTAX` | 1 | 1 | 0 | `None needs a type here` (VSR.tla; parse error gone) |
| `MISSING_MODULE` | 1 | 1 | 0 | module file absent (elastic; genuine blocker) |
| **Total** | **66** | **65** | **1** | |

## Combined original-layout verification — 1 January 2027

The independent run of the corrected emitter and inference changes (QA tree `62ca2160`)
migrated **1,273 of 1,336** rows. It used pinned repository layouts without copying
CommunityModules beside the specs. Of the 63 remaining failures, 62 failed migration
and one was missing its source files. No previously migrating row was lost.

| Newly migrating or corrected model | Exact distinct states | Depth | Source vs output (`spock diff`) |
|---|---:|---:|---|
| moby/swarmkit · SwarmKit | 5,190 | 24 | identical |
| github/gh-aw · UnifiedAgentSession | 2,280 | 11 | identical |
| moby/swarmkit · WorkerImpl | 1,490 | 27 | identical |

WorkerImpl already migrated but previously stopped at 12 states: a guard read an
unassigned node before testing whether the transition applied. Preserving guard
order fixes the error. The corrected membership tests lift a concrete node to
`Some(node)` rather than forcing a value out of every absent node in a set.

- Of the historical failure classes above, `OPTION_SENTINEL` fell from 7 to 6 and
  `ENUM_STRING` from 5 to 4. All other class counts are unchanged. All six
  EtcdBinding rows still fail migration; they are not counted as checked.
- 1,271 emitted files returned state counts: 400 OK, 534 invariant violations,
  324 deadlocks and 13 other errors. The same two dfinity/ic checks timed out.
  These are check outcomes, not a claim that every model satisfies its properties.
- Of 192 changed successful translations, 97 comparisons were identical and 95
  returned `unknown` with both sides truncated at 200,000 states. No count or
  verdict mismatch was observed. Capped comparisons are not proofs of equivalence.
  The verifier reused check and diff evidence for byte-identical output. Studio
  artifacts: `/tmp/qa-121/62ca2160/{report,delta}.jsonl`.

### Blockers and open work

- At elastic/elasticsearch-formal-models commit `9e62f90637cae0e608748bb54d5149898be6b281`,
  neither `Storage/tla/Storage.toolbox/model/MC.tla` nor the matching `MC.cfg` exists.
  Substituting `Storage.tla` would not check the requested configuration.
- The Apalache negative tests remain failures, not successes. A nonzero reference
  exit alone does not establish that a model is invalid.
- Venice's `MaxDiameter` depends on `TLCGet("level")`. The CCF trace also needs
  external data and TLC registers. Dropping the constraint or inventing register
  values changes the model. Likewise, deterministic sampling cannot replace
  `RandomSubset` in sharding_plugin.
- Unbounded domains used only in membership predicates need structural tests,
  not invented finite bounds. Recursive actions and record and variant inference
  remain open. No additional importer failures were found in the pinned layouts.

## Combined original-layout verification — MoveRange (1 January 2027)

The inference owner's corrected lookup-only narrowing landed on top of the emitter batch as
`76da6bef` (patch-id identical to the QA-approved `105f6fe6`, migrate tree
`58bf687ccdcd5c88474b0e04e05d6da452770fb5`). Independent QA result, `/tmp/qa-121/105f6fe6/`:

- **1,274 / 1,336** migrate on pinned original layouts: 61 type failures, 1 missing Elastic
  input, 1,272 emitted files completed `check --exact` (401 ok, 534 invariant, 324 deadlock,
  13 other), same two dfinity/ic timeouts.
- Newly recovered: `mongodb/mongo :: Sharding/MoveRange/MCMoveRange.tla :: MCMoveRange.cfg`
  (id 704), **220,597 distinct states, depth 26** (527,042 generated), six invariants and four
  assumptions pass, untruncated self-diff identical; counts match the TSV TLC reference.
- No common count/depth/verdict regression; 18 changed successes freshly checked, 1,256
  byte-identical outputs reused. 17 untruncated self-diffs identical; one capped comparison
  (#1290) reviewed, both sides truncated at 200,000 states, no mismatch.
- 24/24 focused probes passed in default and `--no-opt` modes, including the earlier
  `CopyVar`/`InSet`/`BadCopy` regressions from the rejected generic-unify attempt.

Installed on Studio from clean `origin/main` `76da6bef`: `spock 0.22.0`, SHA-256
`054161b7382584d6ab3aeb093359233a5098cc511a9bbd5b1dc6bdbd01f17342`, 803 crate tests passed
(1 ignored), strict Clippy clean. Installed-binary checks: SwarmKit 5,190 states depth 24 and
self-diff identical, WorkerImpl ok, MoveRange ok, sentinel D0 ok.

Remaining 62 failures: 61 type/migration errors across the classes above (RECORD_FIELD_TYPE is
now 8 rows after MoveRange), plus the one missing Elastic input.

## RaftBinding error accounting after the tagged-carrier fix (2 January 2027)

`MISSING_STRUCT` (4 RaftBinding rows) was already known to have lost its `there's no type
Rec3` error. The 25 -> 15 error drop is real, but it is **not** a clean subset: the tagged-enum
candidate that consumes the message shapes also absorbs the TraceKit event shape, so a new
error class appears.

Measured on the exact landed tree (`73f69260`, also `6d1786d8`; all four cfgs
`RaftBinding.cfg`, `RaftBinding5.cfg`, `RaftBindingNoPV.cfg`, `RaftBindingNoPV5.cfg` give the
same breakdown):

| Error | `d4ea67be` (before `80a7f13f`) | `80a7f13f` / `73f69260` |
|---|---:|---:|
| `a Msg has no fields` | 0 | **7 (new class)** |
| `a Int has no fields` | 4 | 4 |
| `Rec14 has no method keys` | 0 | 2 |
| `there's no function _unresolved_tla_expression` | 1 | 1 |
| param-defaulting diagnostics (`PreGrantFact`, `AckFact`, `SnapReq`, `SnapFacts`) | 4 | 4 |
| `cannot evaluate unbounded CHOOSE` | 1 | 1 |
| `Rec16 has no field e/kind/to/term/snap_term/index/first_index` | 12 | 0 |
| `expected Msg, found Rec4` / `found Rec5` | 4 | 0 |
| `Rec1 has no field key` / `Rec1 has no field e` | 2 | 0 |
| `Rec11 has no field e` | 1 | 0 |
| **Total** | **25** | **15** |

Root cause of the new class: once `80a7f13f` promotes `Rec3/4/5/8/10` into
`TaggedEnum Msg`, the field-access fallback in `infer_expr` (a `Ty::Var` receiver whose field
matches exactly one candidate owner across structs *and* tagged enums) binds the TraceKit event
parameter `ev` to `Msg` for `src` / `lastLogIndex` / `lastLogTerm`. `stream_event(i)` and
`has(ev, field)` then return/take `Msg` instead of the event shape `Rec16`, orphaning `Rec16`
and moving the event away from the TraceKit reader contract (see 970's reader work).

Repro:

```
cd /tmp/infer121/rb            # HashicorpRaft.tla, MCRaft.tla, RaftBinding.tla, TraceKit.tla
spock migrate RaftBinding.tla RaftBinding.cfg -o /tmp/rb.spock
# typecheck errors (15): 7x "a Msg has no fields", 4x "a Int has no fields",
# 2x "Rec14 has no method keys", 1x _unresolved_tla_expression,
# 4x param-defaulting, 1x "cannot evaluate unbounded CHOOSE"
grep -n 'fn stream_event\|fn has(' /tmp/rb.spock   # -> Msg (was Rec16 at d4ea67be)
```

Tracked in a GitHub issue on `leostera/spock`. The carrier fix (`73f69260`) intentionally did
not change this: it only rejects a partial tagged enum when an excluded shape feeds the same
carrier variable, and an experimental removal of the tagged-enum half of the field-access
candidate list restores `Rec16` but raises RaftBinding 15 -> 20 with new `expected Rec13,
found Rec16` errors. A follow-up fix must not block untagged helpers (only reject a candidate
when an excluded shape is actually stored into / referenced by the same carrier slot).

### Field-access heuristic follow-up: negative result (2 January 2027)

The proposed infer.rs lever — change the `Ty::Var` field-access fallback in `infer_expr`
(around `infer.rs:7040`) so a tagged-enum candidate is not bound when a struct candidate also
exists, or when it does not agree with the variable's other uses — was tried on `73f69260`
and **dropped**. Nothing was committed. Issue:
<https://github.com/leostera/spock/issues/126>.

Measured on `RaftBinding.cfg` (all four cfgs behave the same):

| rule | errors | outcome |
|---|---:|---|
| baseline `73f69260` | 15 | 7 `a Msg has no fields`, 4 `a Int has no fields`, 2 `Rec14 has no method keys`, 1 `_unresolved_tla_expression`, 1 unbounded `CHOOSE` (plus 4 param-defaulting diagnostics) |
| A. never bind an already-resolved struct variable to a tagged enum | 15 | no effect: `ev` is still a `Ty::Var` when the fallback fires |
| B. bind a `Ty::Var` only when the candidate covers **all** of that variable's field accesses in the operator (struct or enum) | 15 | **0 `a Msg has no fields`**, but 4 new error classes at the same total: 2 `expected Map<String, Int>, found Int` (`ev.vote_term`), 1 `expected String, found Int` (`ev.value`), 1 `expected Int, found String` (`ev.kind == "heartbeat"`), 1 `expected Rec11, found Rec16`, and 7 `a Int has no fields` (3 new: `ev.req` / `ev.resp` on `Rec16`) |
| C. same as B, restricted to tagged-enum candidates | 16 | same new classes plus `expected Rec1, found Rec16` |
| D. disable the whole `Ty::Var` field fallback | 21 | 12 `expected Int, found String` (fields default to `Int`) |

Root cause of the negative result: under B, `ev` does bind to `Rec16` in
`bind` / `send` / `reply` / `role` / `boot` — but `Rec16` is the `Alias` state-snapshot
record (`vote_term: Map<String, Int>`; no `e`, `kind`, `req`, `resp`), **not** the TraceKit
event record. Both the 7 new `a Msg has no fields` and the earlier `Rec16 has no field
e/kind/to/term/index/snap_term/first_index` are symptoms of there being no record shape for
the stream event in plain migrate: `StreamEvent(i) == CHOOSE ev : TRUE` lowers to
`_unresolved_tla_expression`, and an event shape only exists as `TracekitEventShape` in the
recorded-replay path (`tracekit/table.rs`). This matches the internal-`Msg` design note
(§5, "Concrete test cases for the fix", item 1, residual list): the `Rec16`/`Rec1`/`Rec11`
missing-field errors belong to the TraceKit event-shape contract, not to inference. Issue
#126 is handed to the TraceKit event-shape work for a record shape for the stream event in
plain migrate (not just recorded replay). Evidence:
`/tmp/infer121/rb/rb-{d4ea,new,expB,expC,expD,noenum2}.spock` and the issue comment
<https://github.com/leostera/spock/issues/126#issuecomment-8300717089>.

#### Correction: no design-note §5.1; plain migrate has no stream-event shape (2 January 2027)

The citation above originally read "the internal-`Msg` design note §5.1". **That section does
not exist**: the note has only §1–§6, and §5 is "Concrete test cases for the fix" (the
residual list is its item 1). Corrected in place.

What the TraceKit investigation established (owner `4797b921`, no edits, repros in `/tmp/tk/`):

- **Plain migrate never synthesizes a stream-event shape.** `TracekitEventShape` and
  `TracekitRows` exist only in `crates/spock_migrate/src/tracekit.rs` (consts `SHAPE` /
  `ROWS`, `TRACEKIT` sha256 pin `1fc391b6…`) and are installed only by
  `tracekit/table.rs::install_rows`, reachable only via `parse.rs::recorded_module`
  (`check_origin`, gated by the pinned reviewed `TraceKit.tla`). The reviewed placeholder
  `StreamEvent(i) == CHOOSE ev : TRUE` is unbounded, and the sha256 pin must not change, so
  plain migrate cannot derive a shape from it.
- **Hand-supplied shapes cannot reach rc0 either.** `CHOOSE` over a named record type (or
  `{ s.f : s \in Shape }`) does not lower (it emits `_unresolved_tla_expression` inside the
  comprehension), and `Int \cup STRING` record-field domains do not lower. A concrete
  singleton record-set shape *does* lower and drops RaftBinding 15 -> 4, but all 4 residuals
  are the independent `@@`-on-structs bug below.
- **The remaining 4 RaftBinding residuals are an emitter bug, not inference.**
  `render_function_override` (`emit.rs:359`) emits
  `_override_args.0.keys() | _override_args.1.keys()` for `f @@ g` when both operands are
  records/structs; spock records/structs have no `.keys()` (only Map). Repro without
  TraceKit: `x' = (([a |-> 1, b |-> 2] @@ [b |-> 3]))["a"]` -> `` `Rec1` has no method
  keys ``. It is 2 errors at baseline (`Rec14`) and 4 once the shape changes struct
  numbering. **Assigned to `f029c5a0` / `eff96e3e` (emit/infer `@@` record union).**
- **The real fixture cannot be expressed as one shape, and the recorded path rejects it
  too.** `prevote/stream.ndjson` (4808 events) has 9 tags / 10 distinct (tag, keyset) pairs
  and a heterogeneous `stable.set.value` (int 75x / str 33x); `--completed-recording
  stream.ndjson` fails at event 22 with `incompatible field types or nested layouts within
  one TraceKit variant` (`table.rs::merge` cannot merge a heterogeneous scalar or an
  optional key). That merge work is `4797b921`'s (233e2916).

So #23–26 stay `migrate_fail` until (a) the `@@`-on-structs emitter bug lands and (b) the
TraceKit/table.rs owners decide whether plain migrate synthesizes a default event shape and
make `table.rs::merge` accept optional keys and heterogeneous scalars.
