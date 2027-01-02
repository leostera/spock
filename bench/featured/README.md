# Four workloads across eight model checkers

The homepage and the first group on [/benchmarks](https://spocklang.dev/benchmarks#checkers)
use the same four workloads. Run one of them from the repository root with Python 3 and
Spock `ff76c531` (a pre-v0.22.0 main build; reports `0.21.0`) on your PATH.

```sh
python3 bench/featured/run.py ewd426_7
python3 bench/featured/run.py all
```

The runner appends the model in [cases.json](cases.json) to the matching spec. Running the
base file alone can select a different size. Each successful result includes all wall times,
the generated count and the distinct count. The runner checks the verdict and both counts
on every launch. The chart only ranks completed, comparable results.

| Key | What the checker verifies | Distinct states |
| --- | --- | ---: |
| two_phase_9 | No two participants reach conflicting decisions in two-phase commit | 10,340,352 |
| tcommit_14 | The same consistency rule for abstract transaction commit | 4,799,352 |
| readers_writers_4 | At most one writer, and no readers during a write | 2,192,020 |
| ewd426_7 | Seven nodes eventually stabilize under weak fairness of Next | 823,543 |

For TwoPhase, the TLA+ input includes the same consistency invariant used by the other
ports. The original type check alone would miss conflicting decisions. The Quint port
of TokenRing uses the inclusive range `0.to(6)` and seven counter values. It checks the
same counter pattern as `UniqueToken` in TLA+ and includes weak fairness. The standalone
[TCommit port](tcommit_14.qnt) models the abstract protocol separately from TwoPhase.

## Reproduce the comparison

Both hosts used the same tool versions, taken from the latest releases on
2026-12-31:

- Spock main build `ff76c531` (`0.21.0+ff76c531`, pre-v0.22.0: reports 0.21.0, 79 commits before the v0.22.0 release)
- [sTLA+ 1.47.0](https://github.com/vjeux/stlaplus/releases/tag/v1.47.0)
- warpspec 0.5.0 (commit `a2a8d54e`; no tag yet)
- [manyan 0.39.0](https://github.com/soasme/manyan/releases/tag/v0.39.0)
- everystate 0.4.15 (no tag yet; latest release is 0.4.14)
- [ttla 0.19.0](https://github.com/voiys/tiger-tla/releases/tag/v0.19.0)
- [TLC 1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0) with OpenJDK 27.0.1.1
- `@informalsystems/quint@0.35.1` with Node 26.13.1 and its TLC backend (Apalache 0.63.0)

Install these tools on PATH and set the three paths below to the corresponding local
files or checkouts.

```sh
export TLA_EXAMPLES=/path/to/Examples
export QUINT_REPO=/path/to/quint
export TLC_JAR=/path/to/tla2tools.jar

python3 bench/featured/run.py two_phase_9 --tool sTLA+
python3 bench/featured/run.py all --tool all --workers 64
```

Use [tlaplus/Examples at edebd2a](https://github.com/tlaplus/Examples/tree/edebd2a47f09eb49e8c5a2fe6ea02259bed252f2)
and [quint-co/quint at c61f2fe](https://github.com/quint-co/quint/tree/c61f2fe6b42eec930d917571e38c8efed1e55250).
Let Quint finish installing its backend before timing.

## Reading the times

The chart shows **the fastest verified wall time per tool and model** on each host,
from [the raw timings](../results/2026-12-31-checkers.json). The clock starts at
process launch and stops at exit. It includes startup, compilation and checking.
It excludes preparing inputs and downloading tools. Each launch gets a fresh working
directory and a 120-second limit. We take three measurements if the first finishes in
under 15 seconds, otherwise one. A timeout or incomplete series cannot win.

Both hosts run the same eight tools, each with every core it has and its GPU path
where the GPU is usable:

| Host | Machine | Workers | GPU |
| --- | --- | ---: | --- |
| macOS 27.3 | Apple M4 Pro | 12 | Metal |
| Linux 7.0.0-43 | Threadripper 2990WX | 64 | RTX 2080 Ti (CUDA) |

Spock uses `--gpu` (Metal on macOS, CUDA on Linux), sTLA+ its native compiler,
manyan `-jit -lncheck final`, everystate `-lncheck final`, ttla `--gpu` (CPU JIT
fallback on macOS, CPU fallback on Linux because Metal is unavailable), TLC `-lncheck final`, and Quint its TLC backend.
warpspec 0.5.0's Metal path fails or hangs on four of the five re-measured models in
the earlier-runs group (cf1s-folklore-4, boulanger-3, slush-medium, dijkstra-mutex-4),
so those entries ran with `--cpu --threads N`; two-phase-10 checked on Metal with `--gpu`.

Spock is timed with a warm compiled-kernel cache and no cached answers: the report
store is cleared before every launch. On Linux, `--no-cache` also discards the CUDA
PTX cache and pays a 0.4–1.7 s clang++ compile per launch, so it is not used. Each
timed launch is gated on the 1-minute load average (< 4.0); raw JSONL records the load
averages and binary hashes.

Cache conditions are not identical across tools, so read the table with that in mind:
warpspec keeps a persistent compile cache (`~/.cache/warpspec/v1`, including
`*.metalarchive` files), so its times are warm the same way Spock's are. sTLA+,
manyan, everystate, TLC and Quint were run with no cache flag and compile or JIT on
each launch; ttla has an opt-in `--cache` that was not used.

## Cold and warm starts

[`cold_cache.py`](cold_cache.py) builds
[`2027-01-01-spock-cold-cache.json`](../results/2027-01-01-spock-cold-cache.json), the
cold-vs-warm table on `/benchmarks`, from raw JSONL runs. Cold is a fresh
`SPOCK_CACHE_DIR` per launch; warm keeps the compiled-kernel cache and clears only the
report store. It refuses to mix a cold and a warm cell from different binaries or a
launch above the load gate, so the two sides are always the same build on the same
host.

```sh
python3 bench/featured/cold_cache.py \
  --cold macos=cold_mac.jsonl --warm macos=warm_mac.jsonl \
  --cold linux=cold_linux.jsonl --warm linux=warm_linux.jsonl \
  --no-daemon linux=cold_linux_nodaemon.jsonl \
  --first-launch linux=first_launch_linux.jsonl \
  --spock-version '0.22.0 (6cf58e0a) on Linux; 0.21.0+ff76c531 (pre-v0.22.0) on macOS' \
  --platform-version 'linux=0.22.0 (6cf58e0a)' \
  --platform-version 'macos=0.21.0+ff76c531 (pre-v0.22.0)' \
  --commit macos=ff76c531 --commit linux=6cf58e0a \
  --versions bench/results/2026-12-31-checkers.json \
  --checkers bench/results/2026-12-31-checkers.json \
  --out bench/results/2027-01-01-spock-cold-cache.json
```

`--platform-version` names the build each host actually measured; `--spock-version` is
the combined label the snapshot records at the top level, so it must name both hosts
when they differ (the hosts above ran the v0.22.0 release on Linux and a development
build on macOS). If only one host carries a `--platform-version`, the top-level version
still comes from `--spock-version`.

`--commit` records the source commit behind each host's measured binary, and
`--checkers` copies the fastest competing tool per case into `fastest_other`, so the
page can state with numbers where a cold start is not the fastest time instead of
leaving that to be spotted across two tables.

`--no-daemon` takes a cold run with `SPOCK_GPU_DAEMON=0`, where no GPU worker is running
and every launch starts from scratch; it must be the same binary as `--cold` and must
not have been served by a resident worker. `--first-launch` takes a raw JSONL of a
launch with no worker running yet (the worker is stopped before each trial), and the
cell is the fastest of the last three trials, the same rule as every other cell. Both
files carry a `meta` line with `spock_sha256_16`, so a mismatched binary is refused.

The Linux TwoPhase (9 RMs) worker-start cell uses the **first complete load-recorded
series** on 2027-01-01, not the fastest series. The driver cache
(`~/.nv/ComputeCache`) was not cleared. These are whole checks, not isolated startup times.
The three captures are retained separately; only the first row enters the snapshot.

| Capture | First launches in order (ms) | Reason |
| --- | --- | --- |
| rel3, 13:58:15 UTC | 434.002, 342.176, 351.222 | First trio with binary identity and loads; minimum 342.176 ms |
| rel3b, 13:58:21 UTC | 356.141, 353.557, 360.093 | Later confirmation, excluded |
| Earlier uninstrumented rel3 | 343.734, 347.581, 346.507 | No hash or loads; excluded (median 346.507 ms) |

Test the generator offline with `python3 -m unittest discover -s bench/featured -p test_cold_cache.py`.

**Compare tools only within one host.** These are same-host comparisons: the two
machines have different core counts and GPUs, so a time from one row must not be
compared with a time from the other. Hardware and startup costs affect the results,
and small differences can vary from run to run. The older Metal and arena results use
their own machines, releases and test configurations.
