# Parity Migrate-Emit Handoff (`v022/parity-emit`)

Summary of work landed on `origin/v022/parity-emit` (commits `d5746b59`, `252cf44e`, `d77884ba`, `93cc28d4`, plus this commit) and the downstream `infer.rs` / type-inference issues exposed once module loading, syntax emission, stdlib desugaring, and structural membership blockers were removed.

## 1. Corpus Module-Resolution Classification (41 rows)

All 41 `EXTENDS`/`INSTANCE` missing-module failures in `diff-realworld-results.jsonl` were **real Spock loader bugs** (not missing corpus files): every referenced `.tla` file exists elsewhere in the checked-out repository (`antithesis-fm/tracekit/tla/TraceKit.tla`, `antithesis-fm/spec/MCRaft.tla`, `formalise/accord/execution/tla/AccordExec.tla`, `proofs/tla/src/{utils,definitions}.tla`, `conflux/spec/Conflux.tla`, `src/tlalink/Tla/Primitives/TlaLink*.tla`).

All 41 now resolve via repo-wide nearest-ancestor-first search (`d5746b59`), with 29+ of them migrating cleanly immediately (including all 17/17 `microsoft/tlalink` rows and all 4/4 `antithesishq/hashicorp-raft-formalized` `RaftBinding` rows).

## 2. Landed Fixes on `v022/parity-emit`

- **`d5746b59` (Batch 1 — Repo-wide `EXTENDS`/`INSTANCE` resolution)**:
  - `parse.rs`: `find_module_file_with_fallback` across module dir, entry dir, `TLA_LIBRARY`, and nearest-ancestor-first BFS up to `.git` root; wired into `load_module_graph`, `load_instance_module`, `expand_aliased_instances`, and `expand_let_instances_in_expr`.
- **`252cf44e` (Batch 2 — Emitted `.spock` syntax & layout fixes)**:
  - `emit.rs`: escaped `as` keyword in binder/atom names (clears 6 `MCMultiShardTxn` parse errors); parenthesized record-mismatch blocks and multi-disjunct sum match arms (clears 3 `expected a pattern, found ||` errors); parenthesized struct-literal match scrutinees (clears `DistributedTransaction/Test3`); split `IF` branches and nullary/existential helpers in `emit_init_owned`; filtered stale `env.sums` referencing pruned structs (unblocks 4 `RaftBinding` cfgs); disambiguated colliding string-enum constructors (`Tenderbake/MC_safety`); lowered `EXCEPT !.field` on `Map<String|Enum, _>` to `ExceptStep::Index`.
- **`d77884ba` (Batch 3 — Community stdlib, `MC*` actions, transitive primed refs, model-value indexing)**:
  - `parse.rs`: desugared `Last`, `Contains`, `Quantify`, and `Relation`'s `Is*Under` predicates.
  - `emit.rs`: kept `MC*` actions reachable from `.cfg` roots (clears all 7 `microsoft/ccf` `` `State` has no method mc_*_action `` errors); removed `IsStrictlyTotallyOrderedUnder` from unresolved rejections (`MCabs`); added transitive primed-var detection/hoisting (unblocks `MCCountingResource` -> `microsoft/tlalink` 17/17 clean); lowered indexing of `Ty::Atom(_)` and self-primed expressions to demanded runtime errors (unblocks `etest4`, `etest6`); unwrapped `Option<T>` in `guess_expr_ty` for record `Except`.
- **`93cc28d4` (Batch 4 — Structural infinite-set membership, no-stutter actions, bool `.cfg` overrides)**:
  - `emit.rs`: skip unreferenced overridden base ops (`SubBag <- MCSubBag`) and membership-only 0-arg infinite set defs (`LogType`); structural membership over `LET`, `DOMAIN f`, `CartProd`, `Cup`/`Cap`/`SetMinus` with structural operands (unblocks `LedgerChaining` to clean migration), `Tuple` in `FuncSet`/`Seq`, and `Option<Seq<T>>` in `Seq(S)`; beta-reduce directly applied infinite-domain function literals; lower `<<Act>>_vars` in conjunctions and expressions (unblocks `test32` with exact 1-state parity and `etest11` with demanded runtime error); unwrap `Option<Seq<T>>` in `Len`/`Head`/`Tail`/`Append`/`Range`/`ToSet`.
  - `lib.rs`: lower `.cfg` boolean literal overrides (`Op <- FALSE` / `TRUE`, even on parameterized actions) before `cfg_checks::apply_overrides` (unblocks MongoDB `Storage.cfg`).
- **Batch 5 (Sum-of-tuples indexing/len, scalar-vs-RecordSet membership, `Option<Map>` domain)**:
  - `emit.rs`: fold scalar membership in `RecordSet` to `false` and decompose `Sum` union membership structurally when any arm is structural (unblocks TiKV `raft/Raft.tla` to clean migration); project constant tuple indexing and `Len` over heterogeneous tuple sums (unblocks LinkedIn Venice `MCBoundedCollection.tla` with exact 34/34 state parity); unwrap `Option<Map|Seq|Tuple|Struct>` in `PrefixOp::Domain` (clears all 11 `Option<Map<...>> has no method keys` errors in `delta_lake.tla`).

## 3. Handoff to `parity migrate-types` (`infer.rs` Issues Exposed)

The following specs are now unblocked past all loader/parse/emit bugs and fail solely due to `infer.rs` type inference gaps:

1. **`vanlightly/vsr-tlaplus` (`VR_STATE_TRANSFER.tla`, `VR_APP_STATE.tla` — 2 rows, formerly `None needs a type here`)**:
   - `PrepareMsgType.dest` is inferred as `Int` (from `TypeOK`'s `dest : Nat`) even though `SendPrepareMsg` constructs `[..., dest |-> Nil, ...]` before `BroadcastFunc` overwrites `dest`; because `Nil` is collapsed as a sentinel (`None`), `dest: None` triggers `None needs a type here` in a non-Option field.
   - `ANY_DEST: ModelVal1` vs `Int`, `PrepareMsgType` vs `GetStateMsgType` (not unified into a sum), and `Map<Nat, LogEntryType>` vs `Seq<LogEntryType>` are also inferred separately.
2. **`vanlightly/s3-wal-collection` (`ObjWAL.tla` — 1 remaining error)**:
   - After emit-side `Option<Seq<Values>>` unwrapping, only 1 error remains: `PrefixTrimmedEntries` return type is inferred as `Map<Int, EntryType>` instead of `Seq<EntryType>`.
3. **`informalsystems/modelator-py` (`TlcMultipleTraceParse.tla` — 1 error, `expected ',', '->', 'for' or '}', found ':'`)**:
   - Anonymous record literal `[dog |-> 3]` nested inside a tuple `(1, "cat", [dog |-> 3])` inside a record field `c` is not registered as a struct in `env.structs`, causing `emit.rs` to fall back to `/* TODO: struct */ { dog: 3 }`.
4. **`microsoft/ccf` (7 `consistency/MC*.tla` rows, formerly `` `State` has no method mc_*_action ``; plus `MCabs.tla`)**:
   - All 7 consistency specs now reach typecheck and fail on `Map<String, Int>` vs record field access / string-enum vs `String` mismatches.
   - `MCabs.tla` now fails only on `expected Set<Seq<2..=4>>, found Set<Map<Int, 2..=4>>`.
5. **`pingcap/tla-plus` (`RaftMerge.tla`, 2 cfgs, formerly `_unresolved_tla_expression`)**:
   - Now fails on `expected RecRec3, found Rec` and `expected ModelVal1, found ModelVal3` (plus `entries` defaulting to `Int`).
6. **`vanlightly/s3-wal-collection` (`S2C.tla`, `S2CFencing.tla`, formerly `expected a pattern, found ||`)**:
   - Now fail on `expected SnapshotTypeVal, found UnionVal4`, `a ConditionalVal has no fields`, `expected Map<Nat, BatchVal>, found Map<Int, BatchVal>`.
7. **`vanlightly/bookkeeper-tlaplus` (`BookKeeperProtocol.tla`, formerly `there's no function last`)**:
   - Now fails on `` `Map<Nat, Fragment>` has no method push `` (sequence inferred as `Map`), `Rec1` vs `Rec2`, and `MetaVersionVal` vs `Int`.
8. **`mongodb-labs/vldb25-dist-txns` (`Storage.tla` / `Storage.cfg`, formerly `unknown override target FALSE`)**:
   - Now fails on `Map<MTxId, Seq<Rec3>>` vs `Map<Node, Seq<Rec3>>`, `Map<String, Bool>` vs `Rec2` (and `.field` on `Map<String, Bool>`).
9. **`github/gh-aw` (`SafeOutputTargetAuthorization.tla`, formerly `expected an expression, found '}'`)**:
   - Now fails on string-set enum unification (`expected Repos, found Elem`, `expected Discussions, found String`).
10. **`apalache-mc/apalache` (`test11.tla`, `test23.tla`, formerly `_unresolved_tla_expression`)**:
    - Both cleared `_unresolved_tla_expression` and now fail only on string-set enum unification (`expected String, found Elem` / `expected S, found String`).
11. **`mongodb/mongo` (`MCMultiShardTxn` — 6 rows, formerly `expected a pattern, found as`)**:
    - Now reach typecheck and fail on downstream `infer.rs` mismatches.
12. **`vanlightly/table-formats-tlaplus` (`delta_lake.tla`)**:
    - All 11 `Option<Map<...>> has no method keys` errors are cleared; remaining errors are `Option<Option<Writers>>`, `Int` has no fields, `None` in non-Option slot, plus recursive action `WriteFiles`.

## 4. Non-Emit / Out-of-Scope Boundaries Remaining

- **Genuine unbounded `Nat` enumeration (TLC itself exits 75 or times out)**: `HandshakeWithTypes.tla` (2 cfgs, `tlc_exit=75`), `Bakery-Boulangerie/MC.tla` (`tlc_exit=""`, `\E k \in Nat`).
- **Unsupported TLA+ / TLC features**:
  - `TraceMultiNodeReads.cfg`: `POSTCONDITION TraceMatchedNonTrivially` (explicitly unsupported by `validate_cfg`).
  - `BlockingQueueTrace.tla`: `IODeserialize` (external file I/O from CommunityModules `IOUtils`).
  - `MCleapfrog.tla`: `TLCGet` (TLC runtime register inspection).
  - `AtomicLog.tla` (4 cfgs): recursive actions `Write0` / `DriveWeakTail0` in conjunctions + recursive `FirstHole`.
  - `test10.tla`, `test5.tla`, `test209.tla`: TLC torture tests exercising infinite-domain function `EXCEPT` updates (`[f1 EXCEPT ![3] = [i \in Int |-> @ + i]]`) and TLA+ subexpression tree selectors (`F(2)!3!<<!<<!>>`).
- **`tree-sitter-tlaplus` parser grammar limitations (3 rows)**:
  - `test206.tla`, `test219.tla` (subexpression label selector syntax).
  - `vanlightly/vsr-tlaplus` `VSR.tla` line 221 (`log: [Nat |-> LogEntryType]` — author typo using `|->` instead of `:` with `Nat` as field name; SANY treats `Nat` as an identifier in record literal position while `tree-sitter-tlaplus` lexes `nat_number_set`).

## 5. Combined-Sweep (`5dd7cac6`) Regressions Resolved

All regressions from the `5dd7cac6` combined sweep have been diagnosed and resolved across `v022/parity-emit` and `v022/parity-types` (`4c5aa383`):

- **`microsoft/duroxide` `DurableHandles.tla` (14x `expected Kinds, found Kind` / `expected ConditionalVal, found WorkersAtom`)**: fixed in `emit.rs` — inside structural `Sum` union membership decomposition (`x \in Pos \cup High`), when an arm `Pos` already has element type `Ty::Sum(sn)`, re-wrap the unpacked variant payload as `{fq} { val: _sv } in Pos` instead of testing the raw variant payload `_sv` against `Set<Sum>`. Combined with `v022/parity-types` (`4c5aa383`), all **44 / 44** `DurableHandles.tla` configs now migrate cleanly (`rc=0`).
- **`pingcap/tla-plus` `FastAddIndex*` (17x `expected (Int, Int), found Seq<Int>`)**: fixed on `v022/parity-types` (`4c5aa383`); verified 33/34 `rc=0`, 0 regressions on combined `parity-emit + parity-types`.
- **`github/gh-aw` `LedgerProtocol.tla` (7x soundness)**: replaced empty-string `ToString` stub with exact `_tla_int_to_string`, `Bool`, `String`, and `Enum` lowering outside `Print`/`PrintT` (and rejected non-scalar `ToString` outside `Print`/`PrintT` as unsupported). Verified all **7 / 7** configs match TLC exact distinct state counts (`counter` 26,009; `log` 4,637; `notes` 203,331; `map` 19,241; `set` 19,097; `raw` 4,637; `table` 111,795).
- **`nvidia/stdexec` `Associate.tla` (5x regression)**: made `collect_assigned_or_unchanged_transitive` descend into called actions so wrapper actions (`ReleaseData(self) == rd1(self)`) are not misclassified as `inline_subactions`. Verified all **5 / 5** configs match TLC exact verdict & state counts.
- **`apalache/test29.tla`**: prevented hoisting `\E` conjuncts whose binder domains reference unbound primed state variables ahead of sibling primed assignments. Verified exact parity (`rc=0`, 1 distinct state).
- **`bookkeeper/LedgerChaining.tla`**: lowered `s @@ (k :> v)` on `Seq<T>` with exact TLA+ `@@` semantics (`push` on `k == len + 1`, unchanged on `1 <= k <= len`), and fixed `Map` `@@` to match `TLC.tla` left-wins semantics. Verified exact parity (`rc=0`, 375,963 distinct states).
- **`raft/PullRaftVariant2.tla` & `s3-wal/BufferAsWAL.tla`**: dropped unused 0-arg bindings in `action_let_bindings` and lazily deferred low-use partial bindings (`FuncApply`, `Head`, `Tail`, `Div`, `Mod`) under conditionals. Verified `PullRaftVariant2` exact deadlock parity (`rc=11`) and `BufferAsWAL` runs cleanly without `key isn't in the map`.
