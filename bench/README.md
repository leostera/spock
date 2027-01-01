# Benchmarks

The saved datasets below belong to their named commits and machines, not to unreleased
main or a future release. No fresh timings are implied by a documentation update.
For new correctness/benchmark harnesses, distinguish the actual engine report from suite
expectation grading: main's `check`/`prove --ignore-expect` retains raw exits; default suite
success may include an expected counterexample. Keep that capability probe outside timed
regions when comparing an older binary, and match the spec syntax to each build.

For the four homepage comparisons, see the [CPU benchmark recipe](featured/README.md).

`run.ts` answers one question: how long do `spock check` and TLC take to check the same model,
on one worker and on every core, and do they agree? The models are the ports in
`specs/pairs.json`; TLC checks the TLA+ spec each was ported from, with its config. TLC is the
baseline, run as `spock_oracle` runs it (RFD0003), with `-workers` set per point.

A point is one engine, one model and one number of workers: one unmeasured warm-up run, then
`--repeats` measured runs. A run is the whole command, timed with the wall clock around it. For
spock that is parsing, type checking, compiling and checking; for TLC it includes the JVM's
start. Each run records the answer (verdict, distinct states, depth), its exit code and the
load averages when it started.

```console
$ cargo gc build --release -p spock-cli
$ node bench/run.ts --examples ~/Developer/github.com/tlaplus/Examples/main \
    --tlc ~/.cache/spock/tlc-deps/tools/tla2tools.jar \
    --class-path ~/Developer/github.com/tlaplus/tlapm/main/library \
    --class-path ~/Developer/github.com/tlaplus/CommunityModules/main/modules \
    --models lamport_mutex,bakery,game_of_life,paxos_commit --workers 1,4,8,12 --repeats 3
$ node bench/plot.ts bench/results/RUN.json
```

- `--models` names ports by file (`specs/NAME.spock`); `--engines spock,tlc` picks engines.
- `--workers` lists the worker counts; `--repeats` the measured runs per point.
- `--deadline` stops a run after that many seconds (900 by default); it is recorded as a
  timeout.
- `--name` names the run; by default it is the date and the commit.
- `--baseline BIN --baseline-commit SHA` adds spock built from an earlier commit as a third
  engine, `baseline`. Spock and the baseline take turns, run by run, so a change in the
  machine's load touches both. Build the baseline in its own worktree, never by stashing.
- `--tlc-repeats` and `--tlc-warmup no` give TLC fewer runs: a long TLC run varies little,
  and the large models take minutes each.

Results go to `bench/results/RUN.json` after every point, with the commit, whether the tree
was dirty, the machine, the TLC and Java versions and the full configuration. `plot.ts` draws
`RUN.svg` from them, the median of each point against workers on linear axes from zero, and
prints a table of the medians with parity: spock's verdict, distinct states and depth against
TLC's with one worker, whose depth is exact, and against the baseline's, which a change to the
engine must not alter. Points from other result files can be added, so a run of spock alone
can be drawn against an earlier run of TLC.

Caveats for the TLC corpus suite:

- The machine may be shared. Compare the load averages in the results before trusting a run,
  and rerun points taken under load.
- TLC's time includes the JVM's start, about half a second. That is what a user waits for, but
  it dominates small models.
- TLC with several workers reports a depth that is an estimate, and its generated count varies.

## Five language features, three other checkers

[`features/run.ts`](features/run.ts) asks how long it takes to answer the **same finite question** from
source, including startup and any counterexample the CLI normally prints. These are paired cases and
negative controls, not a comparison of the full languages. The `179 models: … the same` oracle is a
correctness check on a different corpus, not this benchmark.

![Six matched checks, median end-to-end milliseconds](results/2026-12-04-de99e3c-features.svg)

[All 27 cases and individual runs on an M1 Ultra](results/2026-12-04-de99e3c-features.json).
The six panels have independent scales. Read these as command latencies, not engine speedups:
NuSMV represents the fleet symbolically; PRISM and Quint → TLC include JVM startup.
Spock is the build of `de99e3c`, not the v0.12.0 release that shares its version string.

| Port | Matched questions | What makes the comparison valid |
| --- | --- | --- |
| [NuSMV](https://nusmv.fbk.eu/userman/v27/nusmv.pdf) (native BDD checker) | From every state is a goal reachable (`AG EF`)? Does it become inevitable by change *k*? Was a shipment signed on **this** path? Does an unsigned byte wrap as specified? | Same initial state and successors; no fairness declarations or nonterminal self-loops. NuSMV's `ABF 0..k` counts transitions; on this chain those are changes until the terminal. For past time the inclusive `O` predicate is stutter-invariant. Word addition is compared to **explicit wrapping**, not Spock's checked `+`. |
| [PRISM](https://www.prismmodelchecker.org/manual/PropertySpecification/ThePOperator) (`-explicit`) | Does delivery have probability one under **every** scheduler? Positive probability under all or some? | A retry's self and advance outcomes are one distribution, unlike a separate scheduler arm that can park forever. PRISM assigns each outcome ½; only their positive support matters here. Require the expected state/choice/transition counts and `maybe=0` from its graph classification, never a numerical threshold estimate. |
| [Quint → TLC](https://quint.sh/docs/model-checkers) | Does the sequence counter stay in byte range around a full cycle, and is “never zero” false at 254 → 255 → 0? | Exhaustive finite TLC BFS (normal TLC fingerprint caveat), not Quint random simulation or bounded Apalache checking. Quint encodes wrap explicitly with `int`; it is **not** a native word-arithmetic comparison. Time includes Node, Quint→TLA+ via a new Apalache process, and the TLC JVM. |

Use a saved release-build Spock from the named commit. Install external tools **before** timing; nothing
requires a system-wide install. The reference versions are native [NuSMV 2.7.0](https://nusmv.fbk.eu/downloads.html),
[PRISM 4.12](https://github.com/prismmodelchecker/prism/releases/tag/v4.12),
[`@informalsystems/quint@0.35.1`](https://github.com/quint-co/quint/releases/tag/v0.35.1), a JDK 21,
and [Apalache 0.63.0](https://github.com/apalache-mc/apalache/releases/tag/v0.63.0) extracted at
`$QUINT_HOME/apalache-dist-0.63.0/apalache/`. Do not launch a shared translation service.

```sh
export SPOCK_BIN="$HOME/.cache/spock/spock-$(git rev-parse --short HEAD)" SPOCK_REV="$(git rev-parse HEAD)"
# Set NUSMV_BIN, PRISM_BIN and QUINT_BIN to the installed executables,
# JAVA_HOME to the JDK (with bin/java and release), QUINT_HOME to the preseeded cache.
node --test --test-concurrency=1 bench/features/*.test.ts
node bench/features/run.ts --ports nusmv,prism,quint --repeats 3 --out bench/results/my-feature-run.json
node bench/features/table.ts bench/results/my-feature-run.json bench/results/my-feature-run.svg
```

Node 22.18+ on POSIX. Select whole ports or use `--cases` with comma-separated case IDs.
**One checker invocation at a time per user**, including its subprocesses. The lock is
`~/.cache/spock/feature-bench.lock`; never remove a live owner's lock. Don't schedule builds or other
benchmarks during a run. Checks run at nice +10 with one search worker, a 30 s wall deadline, a
70,000-state Spock cap, 512 MiB per Java heap and 2 GiB **sampled** process-group RSS (every 200 ms;
short peaks can be missed). Inputs are deliberately small and fixed. No GPU or remote service is timed;
Quint's local translator and its loopback calls are part of the command.

Each case warms each tool once, then rotates Spock JIT, Spock VM and the other checker in each round.
Round zero, all absolute millisecond samples, tool IDs, the load, input hashes and known state counts are
saved in JSON. On timeout, an unchecked property, unexpected diagnostic, wrong count or missing answer,
the run stops **incomplete**; the table refuses to use it. Do not infer checker throughput from CLI
latency on a tiny model, or compare state counts from a BDD with explicitly enumerated states.
The `fleet-repair-14` case is a useful contrast: repairing 14 independent sites in any order yields
16,384 reachable subsets but a compact symbolic representation. It asks the same `AG EF` question.

## Built-set disjointness (`Op2::Disjoint`)

[`crates/spock_engine/bench/disjoint.rs`](../crates/spock_engine/bench/disjoint.rs) measures
`(A & B).is_empty()` on two already-built sets across 12 scenarios (40×40 row sets, overlaps,
uneven sizes, `Set<Int>`, and a lazy operand still streamed without materialization). Each
state checks `self.a` against 50 sets in `self.bs` for 5,000 transitions; every run must find
the expected 5,001 distinct states and `Ok` outcome on both the machine-code and VM backends.

```sh
cargo gc run --release -p spock_engine --example disjoint -- 5000 3
```

Saved results: [`crates/spock_engine/bench/disjoint-2026-12-31.json`](../crates/spock_engine/bench/disjoint-2026-12-31.json)
(Apple M1 Ultra, 128 GB, macOS 26.5, 2026-12-31). The early-exit merge behind
`Op2::Disjoint` is proved equal to membership testing in
[`formal/TypedTLA/TypedTLA/LazySets.lean`](../formal/TypedTLA/TypedTLA/LazySets.lean)
(`disjointMerge_eq_all_not_mem`).

## Trait-aware engine optimizations (`75de712` vs `23e3ff2`)

[`traits/run.py`](traits/run.py) compares the pre-optimization baseline (`75de712`) against
`23e3ff2` across five trait-based models in `bench/traits/` exercising:

- **SROA subfield flattening** (always on, exact parity): flattens linear opaque `any Trait`
  fields on `State` into top-level scalar/map fields, eliminates temporary trait `Struct`
  allocations (including partial `Update` over `Struct`), unlocks total-map GPU packing, and
  unflattens counterexamples back to the original nested `State`.
- **Commit-rule totality folding & pre-commit `enabled()` slicing** (always on, exact parity):
  short-circuits `Yield::Flag` (`enabled()`, fairness, guard coverage) on provably total
  error-free continuations, folds deterministic-total post-commit `if` trees into
  `FieldWrite::Cond` on GPU and single `Branch` expressions in SMT.
- **Cone-of-Influence dead-subfield projection (`--coi`)**: backward-slices provably dead,
  range/eval-safe fields (e.g. diagnostic counters like `FlakyDb.flushes`, `LossyNet.dropped`,
  `AuditedNet.sent_count`, `State.retries`) out of safety + deadlock BFS on CPU and Metal GPU,
  replaying genuine concrete counterexamples on violation, and automatically unlocking the
  in-process EPR prover in `spock prove`.
- **BFS Ample-Set Partial-Order Reduction (`--por`)**: uses per-subfield `(reads, writes)`
  independence over SROA-flattened `State` fields with static connected-component and
  disabled-dependent Peled C1 + C3-BFS cycle proviso for safety + deadlock models. `--reduce`
  enables `--coi --por`.

Raw alternating samples (1 warmup + 5 repeats; 3 repeats for `--symbolic`, `--no-cache`,
Apple M4 Pro, 12 cores): [`results/2026-12-10-23e3ff2-traits.json`](results/2026-12-10-23e3ff2-traits.json).
Conformance against `75de712` on `specs/pairs.json`: 180/180 models `SAME` (`spock_oracle --baseline`).

### Explicit CPU (1 worker, median engine ms & distinct states)

| Model | Baseline `75de712` | SROA exact `23e3ff2` | `--coi` | `--por` | `--reduce` (`--coi --por`) |
| --- | ---: | ---: | ---: | ---: | ---: |
| `ring_shitty` | 128 (4.25 ms) | 128 (3.45 ms, 1.23×) | 16 (3.16 ms, **8.0×** states) | 128 (3.47 ms) | 16 (3.19 ms, **8.0×** states) |
| `ring_audited` | 177 (4.99 ms) | 177 (3.84 ms, 1.30×) | 16 (3.10 ms, **11.1×** states) | 177 (3.78 ms) | 16 (3.12 ms, **11.1×** states) |
| `app_flaky_4` | 32,836 (39.00 ms) | 32,836 (23.69 ms, **1.65×**) | 7,732 (9.55 ms, **4.2×** states) | 8,212 (14.66 ms, **4.0×** states) | 1,936 (9.01 ms, **17.0×** states / **4.3×** faster) |
| `app_flaky_5` | 166,996 (195.25 ms) | 166,996 (119.18 ms, **1.64×**) | 31,988 (27.67 ms, **5.2×** states) | 41,752 (42.36 ms, **4.0×** states) | 8,000 (14.38 ms, **20.9×** states / **13.6×** faster) |
| `four_rms_audited` | 1,568 (6.91 ms) | 1,568 (6.08 ms, 1.14×) | 1,568 (5.45 ms) | 1,568 (6.07 ms) | 1,568 (5.48 ms) |
| `kv_3` | 432 (5.82 ms) | 432 (4.62 ms, 1.26×) | 27 (3.42 ms, **16.0×** states) | 432 (4.55 ms) | 27 (3.41 ms, **16.0×** states) |
| `kv_4` | 1,296 (7.24 ms) | 1,296 (6.04 ms, 1.20×) | 81 (3.67 ms, **16.0×** states) | 1,296 (5.89 ms) | 81 (3.66 ms, **16.0×** states) |
| `dual_20` | 5,292 (4.70 ms) | 5,292 (3.47 ms, 1.35×) | 5,292 (3.41 ms) | 442 (2.99 ms, **12.0×** states) | 442 (3.02 ms, **12.0×** states) |
| `dual_50` | 31,212 (11.02 ms) | 31,212 (7.42 ms, **1.49×**) | 31,212 (7.58 ms) | 1,072 (3.40 ms, **29.1×** states / **3.2×** faster) | 1,072 (3.35 ms, **29.1×** states / **3.3×** faster) |

### Metal GPU (`--gpu` and `--gpu --coi`)

| Model | Baseline `75de712` | SROA `23e3ff2` | `--gpu --coi` `23e3ff2` |
| --- | --- | --- | --- |
| `app_flaky_4` | 2 words, 16.3 ms BFS (32,836 states) | 2 words, 14.2 ms BFS (32,836 states) | **1 word**, **7.1 ms BFS** (7,732 states, **2.3×**) |
| `app_flaky_5` | 2 words, 27.4 ms BFS (166,996 states) | 2 words, 20.9 ms BFS (166,996 states) | 2 words, **15.0 ms BFS** (31,988 states, **1.8×**) |
| `kv_4` | 2 words, 5.6 ms BFS (1,296 states) | **1 word**, 5.9 ms BFS (1,296 states) | **1 word**, **4.8 ms BFS** (81 states) |
| `ring_audited` | 1 word, 6.8 ms BFS (177 states) | 1 word, 6.8 ms BFS (177 states) | 1 word, **5.1 ms BFS** (16 states) |

### SMT inductive proofs (`spock prove`) & bounded symbolic (`spock check --symbolic`)

| Command / Model | Baseline `75de712` | Optimized `23e3ff2` | Speedup |
| --- | ---: | ---: | ---: |
| `prove` `two_phase_traits::prove_setnet` | 109 obl, 128.61 ms (Z3) | **41 obl, 4.99 ms (EPR)** | **25.8×** |
| `prove` `two_phase_traits::prove_audited` | 117 obl, 123.16 ms (Z3) | **41 obl, 5.10 ms (COI → EPR)** | **24.1×** |
| `check --symbolic --depth 6` `ring_shitty` | 3.367 s | **1.452 s** | **2.32×** |
| `check --symbolic --depth 6` `app_flaky_4` | 18.178 s | **11.368 s** | **1.60×** |
| `check --symbolic --depth 6` `kv_3` | 13.843 s | **12.673 s** | **1.09×** |

Reproduce with:

```sh
python3 bench/traits/run.py \
  --baseline ~/.cache/spock/spock-75de712 --baseline-commit 75de712 \
  --spock ~/.cache/spock/spock-23e3ff2 --spock-commit 23e3ff2 \
  --repeats 5 --symbolic-repeats 3 --out bench/results/my-traits-run.json
```
