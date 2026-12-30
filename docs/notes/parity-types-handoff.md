# Parity Types -> Emit Handoff Notes (`v022/parity-types`)

While clearing type-inference mismatches in `crates/spock_migrate/src/infer.rs` (38 / 113 type-error corpus rows now migrate cleanly with `rc=0` on `v022/parity-types`), the following remaining failures have clean inferred types in `TypeEnv` and only need targeted `emit.rs` fixes. Together, these unblock **~25+ additional real-world corpus rows** cleanly.

## 1. `FuncLit` domain does not propagate `Map` key expected type (~4 rows)
- **Specs unblocked**: `vanlightly/raft-tlaplus` `Raft.tla` (1/1 errors left), `PullRaft.tla` (2/2 errors left), `PullRaftVariant2.tla` (2/2 errors left), plus `KRaft.tla` (1 of its remaining errors) and `RaftWithReconfigJointConsensus.tla`.
- **Location**: `crates/spock_migrate/src/emit.rs` (`ExprKind::FuncLit { bounds, body }` around line 7332).
- **Root cause**: `FuncLit` extracts `v_exp` from `expected == Some(Ty::Map(k, v))` and passes `v_exp` to `body`, but calls `self.emit_binders_into(bounds, scope, &mut inner)` without propagating `Some(Ty::Set(k))` into a single-bound domain (e.g. `messages @@ [msg \in { [mtype |-> RequestVoteRequest, ...] : j \in Server \ {i} } |-> 1]`).
- **Symptom**: `expected Set<DataMsgVal>, found Set<Rec1>` because `Rec1 { ... }` inside the domain `SetMap` is not wrapped in `DataMsgVal::VRec1 { val: Rec1 { ... } }`.
- **Fix**: When `expected` is `Some(Ty::Map(k, _))` and `bounds.len() == 1 && bounds[0].pats.len() == 1`, emit `bounds[0].domain` with expected type `Some(&Ty::Set(k.clone()))` (or bind the domain using `k` when `k` is a `Ty::Sum(_)` / `Ty::Option(_)`).

## 2. `guess_expr_ty` missing `"Len"` and `"Cardinality"` -> `Some(Ty::Int)` (5 rows)
- **Specs unblocked**: `nvidia/stdexec` `StopWhen.tla` (all **5** configs — only 2 errors each, both identical!).
- **Location**: `crates/spock_migrate/src/emit.rs` (`guess_expr_ty`, `ExprKind::Apply`, around line 12966).
- **Root cause**: `guess_expr_ty` handles `"Head"`, `"Tail"`, `"Append"`, `"SetToBag"`, etc., but does not return `Some(Ty::Int)` for builtin `"Len"` or `"Cardinality"`. As a result, `ORDER.len()` is not wrapped in `FieldVal::VInt { val: ORDER.len() }` when passed to a `FieldVal` (`Int | String`) parameter or compared with `self.top(t).pc: FieldVal`.
- **Symptom**: `expected FieldVal, found Int` on `frame("destroy", Some(f), None, ORDER.len())` and `self.top(t).pc == ORDER.len()`.
- **Fix**: Add `"Len" | "Cardinality" if args.len() == 1 && !self.defs.contains_key(fname.as_str()) => return Some(Ty::Int),` in `guess_expr_ty`.

## 3. `LET x == [i \in 1..N |-> body] IN ...` not lowered to `Seq` when `x` is used as a sequence (7–8 rows)
- **Specs unblocked**: `microsoft/pilotswarm` `SessionEventWake.tla` (2 configs, 1/1 error each), `pingcap/tla-plus` `FastAddIndexDifferentHandleDML.tla` (1/1 error), `FastAddIndexMergeHistory.tla` (2 configs, 1/1 error each), `mongodb/mongo` `MCPipelinedOplog.tla` (1/1 error), `apalache-mc/apalache` `test18.tla`.
- **Location**: `crates/spock_migrate/src/emit.rs` (`ExprKind::Let` + `ExprKind::FuncLit` around line 7273).
- **Root cause**: `FuncLit` already lowers `[i \in 1..N |-> body]` to a sequence (`_seq_from_k` / unrolled `[...]`) when `expected == Some(Ty::Seq(_))`, but `LET` bindings are emitted with `expected = None`, so `LET new_seqs == [i \in 1..batch |-> ...] IN delivered_seqs \o new_seqs` and `LET ops_seq == [j \in 1..size |-> ...] IN [ops |-> ops_seq, ...]` emit `Map<Int, Int>` instead of `Seq<Int>`.
- **Fix**: When a `LET` binding's RHS is `FuncLit` over `1..hi` and the `LET` body uses the bound name in a sequence position (`\o`, `SelectSeq`, `Len`, `Head`, `Tail`, `SubSeq`, or passed to a `Seq<T>` field/param), emit the `LET` RHS with `expected = Some(&Ty::Seq(elem_ty))` and record `Ty::Seq(elem_ty)` in `inner.local_tys`.

## 4. Missing parentheses around block-headed disjunction in sum-record membership match arm (2 rows)
- **Specs unblocked**: `pingcap/tla-plus` `CollapseRollbacks/Test1.tla` and `Test2.tla` (1/1 error each; zero type errors remain after `infer.rs` stopped building a closed `TaggedEnum` for dynamic-tag `KeyWrite`).
- **Location**: `crates/spock_migrate/src/emit.rs` (sum-of-structs record-set membership arm emission).
- **Symptom**: `expected a pattern, found ||` at:
  `VKeyWriteRec2 { val: _sv } => { let _record = _sv; false } || ((_sv.kind in {"rollback"}))`
- **Fix**: Wrap the match arm expression in parentheses `( ... )` when joining multiple arm clauses with `||`, because Spock terminates a match arm after a leading `{ ... }` block.

## 5. `guess_expr_ty` on `Except` with field updates over `Option<Struct>` returns `Option<Struct>` instead of `Struct` (1–2 rows)
- **Specs unblocked**: `vanlightly/s3-wal-collection` `ObjWAL.tla` (1/1 error left!) and clears the `expected Option<Rec1>, found Rec1` error in `BufferAsWAL.tla`.
- **Location**: `crates/spock_migrate/src/emit.rs` (`guess_expr_ty` for `ExprKind::Except`, and `LET` local type recording).
- **Root cause**: `let new_manifest = [r_manifest[r] EXCEPT !.epoch = @ + 1, !.version = @ + 1]` emits a plain `ManifestType { ..(match self.r_manifest[r] { ... }), ... }` (unwrapped `ManifestType`), yet `guess_expr_ty` propagates `Option<ManifestType>` from `base = r_manifest[r]`, causing downstream `manifest: new_manifest` to emit an invalid `match new_manifest { Some(_opt_v) => _opt_v, ... }`.
- **Fix**: When `emit_expr` / `guess_expr_ty` handles `Except` with field updates on `Option<Struct(sn)>`, unwrap to `Ty::Struct(sn)`.

## 6. Empty-domain `FuncLit` `[x \in {} |-> dummy]` emits dead dummy body instead of empty map `{}` (4–5 rows)
- **Specs unblocked**: `dfinity/ic` `Abstract_Replicated_SM.tla` & `Abstract_Combined_SM.tla` (3 rows: `expected Rec1, found an empty set`), `Swap.tla` (`expected Rec5, found an empty set`), and helps `neondatabase/neon` `MCProposerAcceptorStatic` / `MCProposerAcceptorReconfig` (`EmptyF == [x \in {} |-> 42]`).
- **Location**: `crates/spock_migrate/src/emit.rs` (`ExprKind::FuncLit`).
- **Root cause**: TLA+ has no empty-map literal, so specs write `[x \in {} |-> {}]` or `[x \in {} |-> 42]`. Emitting `{x -> {} for x in {}}` forces the dead body `{}` / `42` to typecheck against the map's actual value type (`Rec1` / `Rec4`).
- **Fix**: When a `FuncLit` has an empty domain (`SetLit([])`) and `expected` is `Some(Ty::Map(..))`, emit an empty map `{}` (or typed empty map) without emitting the dead body expression.

## 7. Tag-set splitting (`split_vars`) splits `msgs` when unsplit `msgs` is used in `m \in msgs` or `Cardinality(msgs)` (6 rows)
- **Specs unblocked**: `antithesishq/etcd-raft-formalized` `MCEtcd.tla` (all **6** configs).
- **Location**: `crates/spock_migrate/src/emit.rs` (`split_vars` eligibility / `msgs` emission).
- **Symptom**: `expected Set<MsgAck>, found Set<MsgAppend>` on `require m in (self.msgs_ack | self.msgs_append | self.msgs_grant | self.msgs_vote)` and `(self.msgs_ack | self.msgs_append | self.msgs_grant | self.msgs_vote).len() <= MAX_MSGS`.
- **Fix**: Either rewrite `Cardinality(msgs)` to sum per-bucket `.len()` and reject splitting a variable used in untagged `m \in msgs` / union contexts, or bail out of tag-set splitting when any expression references the full unsplit set across distinct bucket types.

## 8. Small additional `emit.rs` items seen during triage
- **`Option<Set<T>>` in `<=` (`SubsetEq`)**: `c.next <= {x for x: Acceptors}` (in `MCProposerAcceptorReconfig` / `IsConfig`) emits without unwrapping `Option<Set<T>>`.
- **Indexing a `Ty::Sum` of tuples** (`MCBoundedCollection.tla`, 3/3 errors): `x[1]` / `x[2]` on `UnionVal = VTuple | VTuple2` needs a `match` dispatch over variants (like field access on a sum of structs).
- **`ModelVal == Set<Int>`** (`apalache/test34.tla`, 1/1 error) and **`Map<Int, Int> != Tuple`** (`apalache/test2.tla`, 1/1 error): incompatible equality comparisons in TLA+ evaluate to `false` / `true` (extending `scalar_comparison`).

---

## Combined-Sweep Regression Triage (`5dd7cac6` vs `e23f24f6`)

Verified on `v022/parity-types`: **1,135 / 1,135** previously `migrate_ok` rows in `diff-realworld-results.jsonl` pass with **0 regressions** after fixing `MCPipelinedOplog` (`InflightElt` out-of-range record-literal widening) and `17x FastAddIndex*` (`detect_polymorphic_struct_ops` `Tup:` guard).

The remaining combined-sweep regressions belong to `v022/parity-emit` (`emit.rs`/`parse.rs`):

### A. `14x microsoft/duroxide` `DurableHandles.tla` (`11x expected Kinds, found Kind`; `3x expected ConditionalVal, found WorkersAtom`)
- **Status on `v022/parity-types` alone**: **44 / 44** `DurableHandles.tla` rows in `diff-realworld-results.jsonl` (all 24 previously-`identical` + all 14 previously-`migrate_error` + 5 `error` + 1 `unknown`) migrate with `rc=0`.
- **Root cause in `v022/parity-emit`**: `DurableHandles.tla` relies on `emit_configured`'s `configured_records::slice` retry (`retry.typecheck_errors.is_empty() && retry.diagnostics.is_empty()`). When an `emit.rs`/`parse.rs` change causes any single error or diagnostic on the sliced retry, `emit_configured` discards the retry and falls back to the raw pass-1 string-enum result — which produces the exact errors `expected Kinds, found Kind` (when `Kinds = {"spawned"}`) and `expected ConditionalVal, found WorkersAtom` (when `Kinds = {"legacy", "spawned"}`).

### B. `5x nvidia/stdexec` `Associate.tla` (`State::rd1 is an action`)
- **Status on `v022/parity-types` alone**: **5 / 5** `Associate.tla` rows (`Associate`, `AssociateDestroyAfterJoin`, `AssociateReleaseFirst`, `Spawn`, `SpawnReleaseFirst`) migrate with `rc=0`.
- **Root cause in `v022/parity-emit`**: `emit.rs` action/subaction handling changes (`inline_subactions` / transitive primed-ref logic in `d77884ba`).

### C. `7x github/gh-aw` `LedgerProtocol.tla` (`verdict_mismatch`: `no_early_durability` violated)
- **Root cause in `emit.rs` (`ToString` stub)**: Once `infer.rs` fixed `LedgerProtocol.tla` migration, `emit.rs` emits `TLC!ToString(n)` as `{ let _shown = (n, ""); _shown.1 }` (always `""`). As a result, `Id(n) == "agent-" \o ToString(n)` collapses every request ID to `"agent-"`, causing spurious request-ID collisions.

### D. `4x migrate_error -> error` runtime failures
1. **`apalache/test29.tla` (`choose found no element`)**: `emit.rs` does not substitute `x_next` into `\E i \in 1..x' : i < x'`, and `d77884ba` lowered `/* TODO: prime self.x */` to a demanded `choose` error (no `infer.rs` involvement; single `x: Int` var).
2. **`vanlightly/raft-tlaplus` `PullRaftVariant2.tla` (`choose found no element`)**: `emit.rs` evaluates `let log_ok = m.mlast_log_term ...` eagerly **before** `require m.mtype == REQUEST_VOTE_REQUEST` in `HandleRequestVoteRequest`, triggering the missing-field `choose` arm when `m` is an `AppendEntries` message (`VRec4`).
3. **`vanlightly/bookkeeper-tlaplus` `LedgerChaining.tla` (`index 1 out of range for seq length 0`)**: unblocked to clean migration by `v022/parity-emit` (`d77884ba` `Last` desugaring + `93cc28d4` structural membership); runtime indexing of an empty sequence in emitted code.
4. **`vanlightly/s3-wal-collection` `BufferAsWAL.tla` (`key isn't in the map`)**: unblocked to clean migration by `v022/parity-emit` (`d77884ba` `Quantify` + `e7bfefdf` `Option<Struct>` EXCEPT); runtime map lookup before domain guard in emitted code.

---

## Follow-Up After Clearing `parity-emit-handoff.md` `infer.rs` Items

All high-impact `infer.rs` items from `docs/notes/parity-emit-handoff.md` have now been addressed on `v022/parity-types` (verified **1,135 / 1,135** previously `migrate_ok` rows pass with **0 regressions**):
- **`TlcMultipleTraceParse.tla`**: Fixed (`rc=0`) — nested record literals inside tuples inside `SetLit` now register anonymous structs.
- **`pingcap/tla-plus` `RaftMerge.tla` (2 rows)**: Cleared to **0 `infer.rs` errors** (persisted `struct_sum_upgrades` across pass resets; upgraded tagged `Set<Struct>` and nested struct-field `Seq<Struct>`).
- **`microsoft/ccf` `consistency/MC*.tla` (7 rows)**: Cleared **all 20+ record-sum errors and all 6 `*EventIndexes` diagnostics** (`history: Seq<DataMsgVal>`, `DOMAIN` of concrete `Seq` -> `Set<Int>`). Remaining 1 type error in `InvalidNotObservedByCommittedInv` is a genuine cross-type TLA+ equality `(Int, Int) == DataMsgVal` (`history[k].tx_id = history[l]` -> `false` in TLA+; needs `emit.rs` cross-type `==` lowering for `Tuple` vs `Sum`).
- **`vanlightly/vsr-tlaplus` `VR_STATE_TRANSFER.tla` / `VR_APP_STATE.tla` (2 rows)**: Cleared `None needs a type here`, all 11 `expected Int, found ModelVal3`, and `NewStateMsgType.log` (`Map<Nat, LogEntryType>` vs `Seq<LogEntryType>`). Two small `emit.rs` items remain:
  1. `Some(VInt { val: (Some(1 + ...)) })` double-`Some` wrap when inlining a state-reading pure op (`Primary(m.view_number)`) into an `Option<Sum>` struct field (`dest`).
  2. Non-1-based slice comprehension `[on \in (m.op_number + 1)..rep_op_number[r] |-> rep_log[r][on]]` assigned to `Seq<LogEntryType>`.
- **`vanlightly/bookkeeper-tlaplus` `BookKeeperProtocol.tla`**: Cleared `Rec1`/`Rec2` bag errors, `Rec3.bookie` (`Bookies` vs `Int`), and `ClientState.fragments` (`Map<Nat, Fragment>` vs `Seq<Fragment>`).
- **`vanlightly/kafka-tlaplus` `kafka_transactions.tla` (2 rows)**: Cleared `InitPidRequestType`/`InitPidResponseType` sum and `CASE`-guard/arm-set bare model-value clustering (`ModelVal1` vs `ModelVal2`/`ModelVal4`).
- **Two additional `emit.rs` items exposed on other handoff specs**:
  1. **`microsoft/ccf` `MCabs.tla`**: `PrefixOp::Union` (`emit.rs:6900`) lowers `UNION { [1..n -> S] : n \in lo..hi }` and `n \in Nat` to `_seqs_upto`, but does not yet match `n \in SetLit([0, 2, 4])` (`expected Set<Seq<2..=4>>, found Set<Map<Int, 2..=4>>`).
  2. **`neondatabase/neon` `MCProposerAcceptorStatic.tla`**: `EmptyF == [x \in {} |-> 42]` is a 0-arg polymorphic empty-map op used at both `Map<Acceptors, Vote>` (`votes`) and `Map<Terms, ...>` (`elected_history`); needs 0-arg `polymorphic_ops` inlining in `emit_ident` (like `EmptyBag` -> `{}`).

