# Sixth pass through the industrial models

Spock can now check MongoDB’s buffered initial sync model and reproduce a nine-state counterexample in Google’s unguarded LangGraph harness. These are two of **19 new matches** with sTLA+. All [1,133 prior results](ROUND5.md) held.

## Where the checkers agree

| Evidence | Configurations |
| --- | ---: |
| Complete search with matching distinct states, generated states and depth | 293 |
| Constant invariant checked with positive and negative controls | 32 |
| Counterexample with matching typed states | 657 |
| Alternate invariant counterexample verified by sTLA+ replay | 102 |
| Alternate deadlock verified by sTLA+ replay | 3 |
| Early safety failure with later checks outstanding | 65 |
| Unresolved after a successful import | 54 |
| Import failed | 89 |
| **Total with a recorded reference verdict** | **1,295** |

The first five rows give **1,087 matching results**. The 65 confirmed early failures bring the total to **1,152** under the [previous reporting convention](ROUND5.md). Each early failure establishes a bug and leaves later obligations open.

Of 25 newly imported configurations, 16 completed with matching search statistics and three produced matching counterexamples. Six need further work. Across the whole comparison, **143 configurations remain unresolved**. Of the 54 that import, 26 need closer counterexample comparison, 13 did not finish, 10 need warning review, three have unchecked obligations and two report a different failure first.

## What changed

- The importer keeps nested state helpers reachable and preserves action arguments when building the next state. MongoDB’s `MCBufferedInitialSync` reached 9,610,407 distinct states, 39,107,880 generated states and depth 20 in both tools.
- Google’s guarded LangGraph model completed with 83,729 distinct states. Removing the guard exposes a violation of `SingleUseDeferralTicket` in both tools. Keeping both variants checks that the translation can distinguish the two outcomes.
- A recursive record in SeaweedFS SmartWALRecovery could overflow the stack during GPU layout planning. Spock now falls back before packing that layout. Live sTLA+ runs confirmed 22 deadlocks and 11 invariant violations across all 33 configurations. These were already in the previous comparison and contribute no new matches.

## How we checked

We used the [pinned reconstruction](README.md) and the same 1,295 recorded reference verdicts as the fifth pass. We imported every one again and regraded every result. For 1,109 searches we reused raw successful or counterexample output from this pass when both the checker implementation and the translated input bytes matched. We ran the other 97 successful imports again. No time or memory limit counts as a match. These runs on a shared Linux host measure correctness.

Separately, we checked 41 configurations against live sTLA+ 1.12.0 and matched seven complete searches and 34 counterexamples. One of those searches, Microsoft’s HandleReplay `REPLAY-group-spawn-wake.cfg`, exceeded a 200,000-state screening limit. With that limit removed, both tools found 215,952 distinct states, generated 218,214 states and reached depth 25. Its new reference result is outside the fixed comparison above.
