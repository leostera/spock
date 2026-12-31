# Eleventh pass through the industrial models

Five more configurations now match sTLA+ 1.12.0. Of the [1,295 pinned pairs](reference-keys.txt), 1,153 have matching searches or counterexamples. Another 73 agree on an early safety failure and leave later checks outstanding. There are 69 unresolved pairs.

## What changed

- **etcd MCBoot** violated `NotBooted` after 18 states. Symmetry reduced the sTLA+ search to 63,155 distinct states. Without reduction both tools visited 368,549 distinct states, generated 7,932,979 and agreed on every state of the counterexample. The offline archive includes both reference runs.
- **Apalache test11** can count the four million functions from a two-element domain to a 2,000-element range without building the set. Both checkers saw one distinct state and two generated states. Separate passing and failing controls check that the assertion runs.
- **Apalache test27** completed at 63,504 distinct states, 1,109,824 generated and depth 7. It exercises `LazyCache`.
- **PingCAP CollapseRollbacks** preserves message tags when copying records. Both configurations reproduced deadlocks. Test2 visited 4,280 distinct states at depth 14. Test1 visited 1,847,984 at depth 27. With symmetry disabled both tools agreed on the Test1 counterexample, 11,086,448 distinct states and 46,188,723 generated.

We retranslated all 1,295 pairs at `17e019c93` against the [previous pass](ROUND10.md). The 1,256 successful imports produced identical Spock source and diagnostics. Four more imported successfully. We ran the five cases above with the updated witness checks. The archive now covers 997 configurations, including 158 in the short suite.

## Reproduce

Follow the [Linux setup](README.md#run-from-the-spock-root). Apalache and PingCAP use the pinned external sources.

```sh
dir=redteam/stla/industry
python3 "$dir/run.py" --all --fetch --keys "$dir/round11-keys.txt" \
  --seconds 200 --workers 1 --spock-gib 6 \
  --spock target/release/spock --stla "$STLA" \
  --output /tmp/spock-round11 --check-advisories --replay-witnesses
```

## Remaining gaps

35 pairs still fail to import, 13 have no reachable states, 11 need witness review, five have warnings, three leave properties unchecked and two disagree on the first failure. The [assumption controls](assumption_controls.py) remain separate from the graph comparison.
