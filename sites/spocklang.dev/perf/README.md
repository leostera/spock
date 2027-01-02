# Site performance harness

Measures how fast spocklang.dev loads and how fast the benchmark page reacts to a click,
in a real Chrome, through Lighthouse.

## Run it

```sh
bun perf/run.ts --target local=http://127.0.0.1:8898 --runs 3
bun perf/run.ts --target live=https://spocklang.dev --target local=http://127.0.0.1:8898
bun perf/summary.ts perf/results/<file>.json
```

Flags: `--target label=origin` (repeatable), `--runs N` (default 3), `--chrome /path/to/Chrome`.

Start a preview first, from `sites/spocklang.dev`:

```sh
INSPECTOR_PORT=9312 bunx cf dev --port 8898 --host 127.0.0.1
```

## What it measures

Per target, per run, on both Lighthouse form factors (mobile with simulated throttling, and
desktop):

| Scenario | What it is |
| --- | --- |
| `/` and `/benchmarks` | Lighthouse navigation audits: performance score, FCP, LCP, TBT, CLS. |
| `switch section tab` | A Lighthouse timespan around one click on a section tab. |
| `open row drawer` | A Lighthouse timespan around opening the TwoPhase row drawer. |
| `copy drawer link` | A Lighthouse timespan around the copy-link button. |
| `hero replay (6 s)` | rAF frame deltas over the hero card's 6 s replay, not Lighthouse. |

Every sample records absolute milliseconds and the scenario that produced it. Nothing here
publishes a claim: the JSON is raw data, `summary.ts` prints medians.

## Two numbers that need care

- **Timespan CLS.** Lighthouse counts a layout shift inside a timespan even when the person's
  own click caused it, because it cannot tell them apart within 500 ms of the window opening.
  The web-vitals rule is that a shift within 500 ms of an interaction does not count, so this
  harness measures the window's CLS in the page, where `hadRecentInput` is available, and
  stores that. It is the honest number and it is usually 0.
- **Local numbers measure the laptop.** A preview on `127.0.0.1` has no network latency, so
  compare it against the deployed origin, not as a claim about production.

## Results

`perf/results/*.json` is gitignored raw output. One file per run, named by timestamp, with
the commit, whether the tree was dirty, the Lighthouse and Chrome versions, and the host.
