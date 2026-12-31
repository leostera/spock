# Tenth pass through the industrial models

We verified 20 more configurations against sTLA+ 1.12.0. Of the [1,295 pinned pairs](reference-keys.txt), 1,148 have matching searches or counterexamples, 73 have matching early safety failures with later checks still outstanding, and 74 remain open. The [previous pass](ROUND9.md) explains the baseline. These counts cover the pinned inputs with reference verdicts, not every configuration in the downloaded projects.

## What the checks established

| Models | Result |
| --- | --- |
| etcd MCCount2 and MCCount3 | Both tools completed with 17,168 and 305,896 distinct states. The larger run generated 8,649,673 states at depth 22. |
| etcd MCMemCount2 and MCMemCount3 | Both completed with 15,800 and 204,552 distinct states. |
| Apalache test43, test45, test46 and etest3 | Three searches passed. The fourth reproduced a two-state deadlock. For test43 and etest3 a separate failing invariant checks that the runner actually tests the assertion. |
| DFINITY StateManager | One distinct state and two generated states. The record keeps the element type of an empty collection even when another field contradicts a type hint. |
| PingCAP Percolator and ConcurrentPercolator Test1 | Both tools found the same typed deadlocks at depth 27, with 729,673 and 1,847,984 distinct states respectively. We also repeated both comparisons without symmetry. |
| NVIDIA StopWhen | StopWhenOne completed at 7,540 distinct states. Pair, NoFlag and Serial failed the corresponding invariants at depths 8, 11 and 17. Later properties remain unchecked on those three runs. |
| Modelator Hello | Both the successful run and the initial invariant failure persisted when we removed a duplicate inherited declaration in a separate control. |
| Modelator-py TlcLassoTraceParse, Supabase Presence3_w1 and NVIDIA TaskSchedulerNever | Both tools found a temporal violation. A second sTLA+ run reproduced the typed states and the edge closing the loop. |

For the temporal replays we retained the original specification, properties, actions and fairness assumptions. The replay additionally requires repeated visits to the proposed loop state. We check the failed property, every state, the loop boundary and the graph counts. The replay can confirm a counterexample. A successful run of the restricted model could not establish the original property. We exclude these replays and the other controlled runs from timing comparisons.

## Reproduce these results

Use the [Linux setup](README.md#run-from-the-spock-root) and the pinned sTLA+ binary. The [20 case IDs](round10-keys.txt) select these additions. The offline archive now includes 996 configurations, 158 of which run in the short suite. Some projects require the pinned external sources.

```sh
dir=redteam/stla/industry
python3 "$dir/run.py" --all --fetch --keys "$dir/round10-keys.txt" \
  --seconds 200 --workers 1 --spock-gib 6 \
  --spock target/release/spock --stla "$STLA" \
  --output /tmp/spock-round10 --check-advisories --replay-witnesses
```

We retranslated all 1,295 configurations at `c83b86eef` and compared them with the verified baseline at `68282e8c0`. The 1,243 previously successful imports produced identical source and diagnostics. Of the other 52, 13 now import. We rechecked new results using the same checker and the updated witness controls.

## What remains open

Of the 74 unresolved inputs, 39 fail to import, 13 have no reachable states, 12 need witness review, five have warnings, three leave properties unchecked and two disagree on which failure appears first. The [stateless checks](assumption_controls.py) exercise assumptions separately. They do not add to the graph comparison count.
