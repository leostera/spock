## Family `type-mismatch` - 56 cases, owner: infer

Emitted expression has a type the operator/field does not accept.

### 7x `expected Seq<Int>, found Map<Int, Int>`

- likely missing: function-as-sequence: `[1..N -> T]` is inferred as Map instead of Seq (or a Seq is used where a function is expected).
- projects: `pingcap/tla-plus` (4), `microsoft/pilotswarm` (2), `apalache-mc/apalache` (1)
- reproduce: `0f8389019faa5b93aeb9` (DDL/FastAddIndexDifferentHandleDMLWitness.cfg), `41eaf6ebb7117d840aad` (test/tlaplus-suite/test18.cfg), `607f45e8b1b4d74f2d1d` (DDL/FastAddIndexMergeHistoryLegacyWitness.cfg)
- also seen: expected Rec1, found Map<Elem, Int> x1; expected Map<Int, Rec1>, found (Rec1, Rec1, Rec1) x1; expected String, found Elem x1

### 6x `expected Values, found String`

- likely missing: string-set enum synthesis: a set of strings became a unit enum (`Values`) where String is expected; also breaks `to_string` and field access on String.
- projects: `github/gh-aw` (6)
- reproduce: `31433970a24bc4a8c770` (specs/ledger/set.cfg), `61c430e8d7715d52f451` (specs/ledger/map.cfg), `81487b39cffa7daa0e84` (specs/ledger/counter.cfg)
- also seen: there's no function to_string x6; expected Set<Keys>, found Set<String> x6; a String has no fields x6

### 4x `expected String, found Rids`

- likely missing: string-set enum `Rids` synthesized for a set of strings where String is expected.
- projects: `seaweedfs/seaweedfs` (4)
- reproduce: `302e0f14bae1784742a5` (seaweed-block/docs/spec/cfg/S5_red_noUncertain.cfg), `471f8b010bd2ad8f4e5d` (seaweed-block/docs/spec/cfg/S5_code.cfg), `7300d44f48fdffa317bd` (seaweed-block/docs/spec/cfg/S5_reach.cfg)

### 4x `expected Set<Option<Server>>, found Set<Server>`

- likely missing: None sentinel collapse: `None` in a set of records is lowered to Option<T> at the element but the container type is not lifted to Set<Option<T>>.
- projects: `vanlightly/raft-tlaplus` (4)
- reproduce: `7fc0a09c0867887c85e7` (specifications/raft-and-fsync/RaftFsync.cfg), `86c96171b234b5ddd2ff` (specifications/pull-raft/PullRaftVariant2.cfg), `9113ff91c3f9f62dcdb7` (specifications/standard-raft/Raft.cfg)
- also seen: expected Option<Server>, found Server x4; expected Rec1, found Rec2 x2; expected Rec1, found Rec4 x2

### 3x `expected Frames, found Rec1`

- likely missing: record literal typed `Rec1` must unify with the named record/variant type `Frames` (record-type aliasing).
- projects: `nvidia/stdexec` (3)
- reproduce: `35b393510dcdaee39cab` (formal/tla/StopTokenNonBlocking.cfg), `7e5de8d5d8f7985818af` (formal/tla/StopToken.cfg), `fdf8c0aefe35940757bc` (formal/tla/StopTokenNonAtomic.cfg)
- also seen: expected Pc, found String x3; None needs a type here, such as a field's or a parameter's x3

### 3x `expected Elem, found String`

- likely missing: string-set enum `Elem` vs String mismatch (same root cause as Values/String).
- projects: `apalache-mc/apalache` (2), `github/gh-aw` (1)
- reproduce: `4c1934f7c4cf438a8bed` (specs/outcomes/OutcomeEvaluation.cfg), `bc28fe50d0ecb3e64830` (test/tlaplus-suite/test25.cfg), `c0713a4b8942e5ae0846` (test/tlaplus-suite/test52.cfg)
- also seen: expected String, found Statuses x1; a Int has no fields x1; expected Int, found Set<Elem>: braces around one value make a set; group with parentheses x1

### 3x `expected Option<Option<Option<Option<Option<Option<Option<Option<Option<Atom>>>>>>>>>, found Option<Option<Option<Option<Option<Option<Option<Atom>>>>>>>`

- likely missing: nested Option collapse: repeated None-sentinel lowering yields a different Option depth on the two sides.
- projects: `vanlightly/kafka-tlaplus` (3)
- reproduce: `99ea01cb7f80949d297c` (kraft/kip_853/kip853_reconfig_bfs.cfg), `bef29f5bc4fd97441916` (kraft/kip_853/kip853_issue1_partial_partition_livelock.cfg), `d66754aa7bf5dd5f1ba5` (kraft/kip_996/kip996_issue2_lease_deadlock.cfg)
- also seen: expected Option<Option<Option<Option<Option<Option<Option<Atom>>>>>>>, found Option<Option<Option<Option<Option<Option<Option<Option<Atom>>>>>>>> x3; expected Option<Option<Option<Option<Option<Option<Option<Option<Option<Atom>>>>>>>>>, found Option<Option<Option<Option<Option<Option<Option<Option<Atom>>>>>>>> x3

### 2x `expected String, found Elem`

- likely missing: string-set enum `Elem` vs String mismatch (same root cause as Values/String).
- projects: `antithesishq/hashicorp-raft-formalized` (2)
- reproduce: `46bc9fc04f23bb50fdde` (antithesis-fm/spec/MCFullTiny5PV.cfg), `ef94c065902e37a7e8f8` (antithesis-fm/spec/MCFullSnap.cfg)
- also seen: State has no method proto_vars x2

### 2x `expected KeyWrite, found Rec1`

- likely missing: record literal must unify with named record type `KeyWrite` (record-type aliasing).
- projects: `pingcap/tla-plus` (2)
- reproduce: `66a2df118c86f14f2a61` (CollapseRollbacks/Test1.cfg), `e2dec7c86d1d7590d486` (CollapseRollbacks/Test2.cfg)

### 2x `expected SafetyStatuses, found GatewayDecisions`

- likely missing: two named enum/variant types are not unified: a GatewayDecisions value used where SafetyStatuses is expected (nominal vs structural enum identity).
- projects: `google/cybernetic-agent-governance-engine` (2)
- reproduce: `cc64c93947dc242fbb2e` (proof/LangGraphHarness.cfg), `f07eebf51214980d520f` (proof/LangGraphHarness_unguarded.cfg)
- also seen: State::resolve is an action: it takes a step, in an action, enabled(..) or steps_to(..) x2; expected GatewayDecisions, found String x2

### 1x `expected Values, found NodesAtom`

- projects: `oxia-db/oxia` (1)
- reproduce: `0106a3e2eed57d4a757a` (tlaplus/OxiaReplicationSmall.cfg)
- also seen: expected ModelVal1, found ModelVal4 x1; there's no struct VMetadata x1; expected NodesAtom, found ModelVal2 x1

### 1x `expected Option<Int>, found Int`

- projects: `neondatabase/neon` (1)
- reproduce: `144d5ba5f42d960e1748` (safekeeper/spec/models/MCProposerAcceptorStatic_p2_a3_t2_l2.cfg)
- also seen: a Int has no fields x1; expected Map<String, Int>, found Rec3 x1; expected Rec3, found Map<String, Int> x1

### 1x `expected Int, found String`

- projects: `informalsystems/modelator-py` (1)
- reproduce: `1c354f3242852760c588` (tests/resource/TlcTraceParse.cfg)

### 1x `expected Seq<N..=NUM_OPS>, found Map<Int, Int>`

- projects: `mongodb/mongo` (1)
- reproduce: `2d9a498b6f011ca1316a` (src/mongo/tla_plus/Replication/PipelinedOplog/MCPipelinedOplog.cfg)

### 1x `expected View, found CatalogViews`

- projects: `github/gh-aw` (1)
- reproduce: `438e0606df4d9602360d` (specs/model-alias/ModelAliasDiscovery.cfg)
- also seen: expected Terminal, found Phase x1; expected Phase, found Terminal x1; expected Failures, found View x1

### 1x `expected (Int, Int), found Seq<Int>`

- projects: `pingcap/tla-plus` (1)
- reproduce: `490d710bdb88556d0f72` (DDL/FastAddIndexOwnerHistoryTest.cfg)
- also seen: State::begin_txn is an action: it takes a step, in an action, enabled(..) or steps_to(..) x1; State has no method vars x1

### 1x `expected Configuration, found Int`

- projects: `oxidecomputer/omicron` (1)
- reproduce: `4be0c598a8675cea8d2b` (trust-quorum/tla/trust_quorum_nocrash.cfg)
- also seen: expected NODES, found Int x1; AllConfigs is an atom of the model; a spec can't name atoms x1; Self has no field msgs x1

### 1x `expected Map<Nat, Int>, found Int`

- projects: `dfinity/ic` (1)
- reproduce: `51533b88eca3808aaf49` (rs/state_manager/spec/StateManager.cfg)

### 1x `expected Int, found Map<Int, Int>`

- projects: `apalache-mc/apalache` (1)
- reproduce: `58de2db7c45d225cfe42` (test/tlaplus-suite/test45.cfg)
- also seen: a Int can't be indexed x1

### 1x `expected Int, found Rec1`

- projects: `apalache-mc/apalache` (1)
- reproduce: `605ec4026b81612ae79c` (test/tla/test.cfg)
- also seen: a Int has no fields x1

### 1x `expected (Seq<Int>, Seq<Int>, Seq<Int>), found Map<N..=N, Seq<Int>>`

- projects: `nvidia/hyperflare-inference` (1)
- reproduce: `6302d91b104754a0d276` (verification/helios-lifecycle/CacheOwnership.cfg)

### 1x `expected Int, found Bool`

- projects: `apalache-mc/apalache` (1)
- reproduce: `67a95d532d607c22e80d` (test/tlaplus-suite/test29.cfg)

### 1x `expected ModelVal3, found Rec2`

- projects: `block/buzz` (1)
- reproduce: `8b80c580974961dc81d1` (docs/spec/GitRefDB.cfg)
- also seen: a ModelVal3 has no fields x1; expected ModelVal3, found Rec3 x1; a ModelVal3 can't be indexed x1

### 1x `expected ModelVal1, found Int`

- projects: `elastic/elasticsearch-formal-models` (1)
- reproduce: `d32406ad7d7c9b57e37e` (Storage/tla/Toolbox_Storage.cfg)
- also seen: expected Int, found ModelVal1 x1

### 1x `expected Map<Int, Int>, found (Int, Int, Int)`

- projects: `apalache-mc/apalache` (1)
- reproduce: `d9dedc7c387a91fd8939` (test/tlaplus-suite/test2.cfg)

### 1x `expected Set<Option<Atom>>, found Set<Atom>`

- projects: `nvidia/stdexec` (1)
- reproduce: `db1ce0e207104ead4fed` (formal/tla/StopWhenOne.cfg)
- also seen: expected String, found Int x1

### 1x `expected Int, found (Int, Int)`

- projects: `apalache-mc/apalache` (1)
- reproduce: `de1e2f88d6942adf8323` (test/tlaplus-suite/test44.cfg)

### 1x `expected ChannelEnds, found ChainAChannelEnds`

- projects: `informalsystems/hermes` (1)
- reproduce: `e3f84b1a8d0c41def039` (docs/spec/tla/fungible-token-transfer/IBCTokenTransfer.cfg)
- also seen: expected ChainIDs, found PortID x1; expected PortID, found PortIDs x1; a Msg has no fields x1

### 1x `expected Atom, found Addr`

- projects: `apalache-mc/apalache` (1)
- reproduce: `fb68e33b5c76da259c22` (test/tlaplus-suite/test27.cfg)
- also seen: expected UnionVal6, found Seq<Atom> x1

### 1x `expected PortIDs, found PortID`

- projects: `informalsystems/hermes` (1)
- reproduce: `fbc3aaa0bfa06179351b` (docs/spec/tla/packet-delay/IBCPacketDelay.cfg)
- also seen: expected RecRec2, found Rec x1; a Msg has no fields x1; expected ChannelStates, found String x1

## Family `empty-literal` - 2 cases, owner: infer

Empty collection literal needs an explicit type annotation before use.

### 1x `an empty sequence needs a type here, such as a field's`

- projects: `apalache-mc/apalache` (1)
- reproduce: `30547f7731ca28224af1` (test/tlaplus-suite/test43.cfg)
- also seen: unsupported TLA+ expression x1

### 1x `an empty set needs a type here, such as a field's`

- projects: `tikv/tlaplus-specs` (1)
- reproduce: `697c2426ed8f64bb7cee` (raft/Raft.cfg)



CASE TABLE (key | project | module | config | total errors)
0106a3e2eed57d4a757a | oxia-db/oxia | tlaplus/OxiaReplication.tla | tlaplus/OxiaReplicationSmall.cfg | 12
0c51ac749e13c225d448 | tarantool/tarantool | proofs/tla/test/unit/wal/walTests.tla | proofs/tla/test/unit/wal/walTests.cfg | 7
0f8389019faa5b93aeb9 | pingcap/tla-plus | DDL/FastAddIndexDifferentHandleDML.tla | DDL/FastAddIndexDifferentHandleDMLWitness.cfg | 1
109a9aad55a446945060 | apalache-mc/apalache | test/tlaplus-suite/test46.tla | test/tlaplus-suite/test46.cfg | 1
144d5ba5f42d960e1748 | neondatabase/neon | safekeeper/spec/MCProposerAcceptorStatic.tla | safekeeper/spec/models/MCProposerAcceptorStatic_p2_a3_t2_l2.cfg | 5
1c354f3242852760c588 | informalsystems/modelator-py | tests/resource/TlcTraceParse.tla | tests/resource/TlcTraceParse.cfg | 1
2d9a498b6f011ca1316a | mongodb/mongo | src/mongo/tla_plus/Replication/PipelinedOplog/MCPipelinedOplog.tla | src/mongo/tla_plus/Replication/PipelinedOplog/MCPipelinedOplog.cfg | 1
302e0f14bae1784742a5 | seaweedfs/seaweedfs | seaweed-block/docs/spec/ControlPlane.tla | seaweed-block/docs/spec/cfg/S5_red_noUncertain.cfg | 1
30547f7731ca28224af1 | apalache-mc/apalache | test/tlaplus-suite/test43.tla | test/tlaplus-suite/test43.cfg | 2
31433970a24bc4a8c770 | github/gh-aw | specs/ledger/LedgerProtocol.tla | specs/ledger/set.cfg | 7
35b393510dcdaee39cab | nvidia/stdexec | formal/tla/StopToken.tla | formal/tla/StopTokenNonBlocking.cfg | 3
379208d7ce1e31ea4e94 | antithesishq/etcd-raft-formalized | antithesis-fm/spec/MCEtcd.tla | antithesis-fm/spec/MCMemCount2.cfg | 7
387dd886d1251a9f0955 | github/gh-aw | specs/workflow-security/SafeOutputTargetAuthorization.tla | specs/workflow-security/SafeOutputTargetAuthorization.cfg | 1
3d09b0aa74cbc5345d49 | informalsystems/modelator-py | tests/resource/TlcMultipleTraceParse.tla | tests/resource/TlcMultipleTraceParse.cfg | 1
41eaf6ebb7117d840aad | apalache-mc/apalache | test/tlaplus-suite/test18.tla | test/tlaplus-suite/test18.cfg | 2
438e0606df4d9602360d | github/gh-aw | specs/model-alias/ModelAliasDiscovery.tla | specs/model-alias/ModelAliasDiscovery.cfg | 6
46bc9fc04f23bb50fdde | antithesishq/hashicorp-raft-formalized | antithesis-fm/spec/MCRaft.tla | antithesis-fm/spec/MCFullTiny5PV.cfg | 2
471f8b010bd2ad8f4e5d | seaweedfs/seaweedfs | seaweed-block/docs/spec/ControlPlane.tla | seaweed-block/docs/spec/cfg/S5_code.cfg | 1
490d710bdb88556d0f72 | pingcap/tla-plus | DDL/FastAddIndexOwnerHistoryTest.tla | DDL/FastAddIndexOwnerHistoryTest.cfg | 3
4be0c598a8675cea8d2b | oxidecomputer/omicron | trust-quorum/tla/trust_quorum.tla | trust-quorum/tla/trust_quorum_nocrash.cfg | 9
4c1934f7c4cf438a8bed | github/gh-aw | specs/outcomes/OutcomeEvaluation.tla | specs/outcomes/OutcomeEvaluation.cfg | 3
51533b88eca3808aaf49 | dfinity/ic | rs/state_manager/spec/StateManager.tla | rs/state_manager/spec/StateManager.cfg | 1
58de2db7c45d225cfe42 | apalache-mc/apalache | test/tlaplus-suite/test45.tla | test/tlaplus-suite/test45.cfg | 2
605ec4026b81612ae79c | apalache-mc/apalache | test/tla/TestVariants.tla | test/tla/test.cfg | 2
607f45e8b1b4d74f2d1d | pingcap/tla-plus | DDL/FastAddIndexMergeHistory.tla | DDL/FastAddIndexMergeHistoryLegacyWitness.cfg | 1
61c430e8d7715d52f451 | github/gh-aw | specs/ledger/LedgerProtocol.tla | specs/ledger/map.cfg | 7
6302d91b104754a0d276 | nvidia/hyperflare-inference | verification/helios-lifecycle/CacheOwnership.tla | verification/helios-lifecycle/CacheOwnership.cfg | 1
642eff49d5223cb8851c | apalache-mc/apalache | test/tlaplus-suite/test23.tla | test/tlaplus-suite/test23.cfg | 3
66a2df118c86f14f2a61 | pingcap/tla-plus | CollapseRollbacks/Test1.tla | CollapseRollbacks/Test1.cfg | 1
67a95d532d607c22e80d | apalache-mc/apalache | test/tlaplus-suite/test29.tla | test/tlaplus-suite/test29.cfg | 1
67dc3b30a90ab0fce4ca | antithesishq/etcd-raft-formalized | antithesis-fm/spec/MCEtcd.tla | antithesis-fm/spec/MCMemCount3.cfg | 7
697c2426ed8f64bb7cee | tikv/tlaplus-specs | raft/Raft.tla | raft/Raft.cfg | 1
6f0b6c2d92ab4e6e4bfa | pingcap/tla-plus | DDL/FastAddIndexMergeHistory.tla | DDL/FastAddIndexMergeHistory.cfg | 1
713d11a39894e3bc1cb5 | moby/swarmkit | design/tla/SwarmKit.tla | design/tla/models/SwarmKit.cfg | 10
7300d44f48fdffa317bd | seaweedfs/seaweedfs | seaweed-block/docs/spec/ControlPlane.tla | seaweed-block/docs/spec/cfg/S5_reach.cfg | 1
7c64925400d0c91a5509 | pingcap/tla-plus | RaftMerge/RaftMerge.tla | RaftMerge/Test1.cfg | 9
7e5de8d5d8f7985818af | nvidia/stdexec | formal/tla/StopToken.tla | formal/tla/StopToken.cfg | 3
7fc0a09c0867887c85e7 | vanlightly/raft-tlaplus | specifications/raft-and-fsync/RaftFsync.tla | specifications/raft-and-fsync/RaftFsync.cfg | 9
81487b39cffa7daa0e84 | github/gh-aw | specs/ledger/LedgerProtocol.tla | specs/ledger/counter.cfg | 7
847446141e9199c33c51 | seaweedfs/seaweedfs | seaweed-block/docs/spec/ControlPlane.tla | seaweed-block/docs/spec/cfg/S5_red_noReserve.cfg | 1
86c96171b234b5ddd2ff | vanlightly/raft-tlaplus | specifications/pull-raft/PullRaftVariant2.tla | specifications/pull-raft/PullRaftVariant2.cfg | 9
8b26048d21cbfaed8710 | nvidia/stdexec | formal/tla/StopWhen.tla | formal/tla/StopWhenPair.cfg | 3
8b80c580974961dc81d1 | block/buzz | docs/spec/GitRefDB.tla | docs/spec/GitRefDB.cfg | 4
9113ff91c3f9f62dcdb7 | vanlightly/raft-tlaplus | specifications/standard-raft/Raft.tla | specifications/standard-raft/Raft.cfg | 9
94132bd171c1071d5ce1 | github/gh-aw | specs/ledger/LedgerProtocol.tla | specs/ledger/raw.cfg | 7
99ea01cb7f80949d297c | vanlightly/kafka-tlaplus | kraft/kip_853/kraft_kip_853.tla | kraft/kip_853/kip853_reconfig_bfs.cfg | 3
b1ad634c060f2f9fe05d | nvidia/stdexec | formal/tla/StopWhen.tla | formal/tla/StopWhenNoFlag.cfg | 3
bafb25c0f91550e5292d | microsoft/pilotswarm | docs/formal/SessionEventWake.tla | docs/formal/SessionEventWake_witness.cfg | 1
bc28fe50d0ecb3e64830 | apalache-mc/apalache | test/tlaplus-suite/test25.tla | test/tlaplus-suite/test25.cfg | 1
bef29f5bc4fd97441916 | vanlightly/kafka-tlaplus | kraft/kip_853/kraft_kip_853.tla | kraft/kip_853/kip853_issue1_partial_partition_livelock.cfg | 3
bf5748caaad50a970d56 | antithesishq/etcd-raft-formalized | antithesis-fm/spec/MCEtcd.tla | antithesis-fm/spec/MCBoot.cfg | 7
c0713a4b8942e5ae0846 | apalache-mc/apalache | test/tlaplus-suite/test52.tla | test/tlaplus-suite/test52.cfg | 3
c3b7cb945d65ff18b617 | tarantool/tarantool | proofs/tla/test/unit/utils/utilsTests.tla | proofs/tla/test/unit/utils/utilsTests.cfg | 4
c6f0d866a30d6bcb03e0 | tarantool/tarantool | proofs/tla/test/unit/relay/relayTests.tla | proofs/tla/test/unit/relay/relayTests.cfg | 6
c8ac759bf1a6a58739f4 | antithesishq/etcd-raft-formalized | antithesis-fm/spec/MCEtcd.tla | antithesis-fm/spec/MCCount2.cfg | 7
c8b428e70b7513704972 | antithesishq/etcd-raft-formalized | antithesis-fm/spec/MCEtcd.tla | antithesis-fm/spec/MCCount3.cfg | 7
cc64c93947dc242fbb2e | google/cybernetic-agent-governance-engine | proof/LangGraphHarness.tla | proof/LangGraphHarness.cfg | 3
cdf8f932bf6b7c9fb7cf | github/gh-aw | specs/ledger/LedgerProtocol.tla | specs/ledger/table.cfg | 7
d192a6e386fd6abaa30f | vanlightly/raft-tlaplus | specifications/pull-raft/PullRaft.tla | specifications/pull-raft/PullRaft.cfg | 8
d32406ad7d7c9b57e37e | elastic/elasticsearch-formal-models | Storage/tla/Toolbox_Storage.tla | Storage/tla/Toolbox_Storage.cfg | 2
d66754aa7bf5dd5f1ba5 | vanlightly/kafka-tlaplus | kraft/kip_996/kraft_kip_996.tla | kraft/kip_996/kip996_issue2_lease_deadlock.cfg | 3
d66f0f64fd5b1fe87afd | github/gh-aw | specs/ledger/LedgerProtocol.tla | specs/ledger/log.cfg | 7
d9dedc7c387a91fd8939 | apalache-mc/apalache | test/tlaplus-suite/test2.tla | test/tlaplus-suite/test2.cfg | 1
db1ce0e207104ead4fed | nvidia/stdexec | formal/tla/StopWhen.tla | formal/tla/StopWhenOne.cfg | 2
db979ce164d0aa84c658 | pingcap/tla-plus | DistributedTransaction/Test3.tla | DistributedTransaction/Test3.cfg | 2
dbc9f5fc04c3bda35f7d | pingcap/tla-plus | RaftMerge/RaftMerge.tla | RaftMerge/Test2.cfg | 9
de1e2f88d6942adf8323 | apalache-mc/apalache | test/tlaplus-suite/test44.tla | test/tlaplus-suite/test44.cfg | 1
df9c363bff486a9bec66 | nvidia/stdexec | formal/tla/StopWhen.tla | formal/tla/StopWhenSerial.cfg | 3
e2dec7c86d1d7590d486 | pingcap/tla-plus | CollapseRollbacks/Test2.tla | CollapseRollbacks/Test2.cfg | 1
e3ecb93277bfa9d90122 | microsoft/pilotswarm | docs/formal/SessionEventWake.tla | docs/formal/SessionEventWake.cfg | 1
e3f84b1a8d0c41def039 | informalsystems/hermes | docs/spec/tla/fungible-token-transfer/IBCTokenTransfer.tla | docs/spec/tla/fungible-token-transfer/IBCTokenTransfer.cfg | 12
eae15b094f55e9474b15 | tarantool/tarantool | proofs/tla/test/unit/txn/txnTests.tla | proofs/tla/test/unit/txn/txnTests.cfg | 7
ef94c065902e37a7e8f8 | antithesishq/hashicorp-raft-formalized | antithesis-fm/spec/MCRaft.tla | antithesis-fm/spec/MCFullSnap.cfg | 2
f07eebf51214980d520f | google/cybernetic-agent-governance-engine | proof/LangGraphHarness.tla | proof/LangGraphHarness_unguarded.cfg | 3
fb68e33b5c76da259c22 | apalache-mc/apalache | test/tlaplus-suite/test27.tla | test/tlaplus-suite/test27.cfg | 2
fbc3aaa0bfa06179351b | informalsystems/hermes | docs/spec/tla/packet-delay/IBCPacketDelay.tla | docs/spec/tla/packet-delay/IBCPacketDelay.cfg | 11
fdf8c0aefe35940757bc | nvidia/stdexec | formal/tla/StopToken.tla | formal/tla/StopTokenNonAtomic.cfg | 3
fe987934e6966fa9838b | pingcap/tla-plus | DDL/FastAddIndexSQLLookupTest.tla | DDL/FastAddIndexSQLLookupTest.cfg | 3