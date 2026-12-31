# Industrial TLA+ models

The [sTLA+ industry table](https://github.com/vjeux/stlaplus/blob/a610e1d4e7740d89213ead9ecfcbe8edff2cb1c6/BENCHMARKS.md) reports 1,336 results across 60 projects. The [methodology](https://github.com/vjeux/stlaplus/releases/tag/v1.0.0) describes selection and exclusions. At this revision neither source specifies the exact configuration list or all source revisions. This is a pinned reconstruction. A candidate is a module paired with a configuration, including fault injections, intentional errors, timeouts and inputs that may not work in sTLA+. Do not divide a Spock result by 1,336.

See the [current comparison](ROUND11.md) for verified configurations and remaining gaps. The [tenth pass](ROUND10.md) covers etcd, PingCAP and NVIDIA StopWhen. The [ninth pass](ROUND9.md) covers PlusCal controls and symmetry checks. The [eighth pass](ROUND8.md) covers KRaft safety models and symmetry controls. The [seventh pass](ROUND7.md) covers LedgerProtocol and FastAddIndex. The [sixth pass](ROUND6.md) covers MongoDB and LangGraph. The [fifth pass](ROUND5.md) covers DurableHandles and Apalache. The [fourth pass](ROUND4.md) includes the most recent performance results and timing methodology. The [first](RESULTS.md), [second](ROUND2.md) and [third](ROUND3.md) passes are preserved for comparison.

## Run from the Spock root

Use Linux and Python 3.11+. Build the release CLI with `cargo gc build --release --locked -p spock-cli`. The integrity checks and the small CI regressions run offline with util-linux installed.

```sh
dir=redteam/stla/industry
python3 -m unittest discover -s "$dir"
python3 "$dir/smoke.py" --spock target/release/spock
# Include every confirmed case with bundled inputs.
python3 "$dir/smoke.py" --spock target/release/spock --extended
```

The differential runner also needs bubblewrap, unprivileged user namespaces, and the [sTLA+ 1.12.0 executable](https://github.com/vjeux/stlaplus/releases/tag/v1.12.0) at `$STLA`. It takes a fresh output directory. It exits nonzero for an unresolved comparison and preserves raw logs, including failures.

```sh
# Run the vendored subset, including negative controls.
python3 "$dir/run.py" --spock target/release/spock --stla "$STLA" --output /tmp/industry

# Replay the 1,295 pairs that produced a reference verdict in the original scan.
python3 "$dir/run.py" --spock target/release/spock --stla "$STLA" --all --fetch \
  --keys "$dir/reference-keys.txt" --seconds 600 --output /tmp/industry-reference

# Include projects pinned by digest only. Use --sources /path/to/root for local files instead of --fetch.
python3 "$dir/run.py" --spock target/release/spock --stla "$STLA" --all --fetch \
  --seconds 600 --output /tmp/industry-all

# Limit by project or use --keys with one case ID per line.
python3 "$dir/run.py" --spock target/release/spock --stla "$STLA" \
  --project intel/dokimi --repeats 3 --output /tmp/industry-intel
```

## What is in the snapshot

- `models.json` records every project, upstream revision, published count, source path, SHA-256, unpaired config, module dependency group and candidate. Paths are relative to `<owner>/<repo>`. A case key is the first 20 hex digits of SHA-256 over the project, slash, config path, newline and module path. Select a single candidate with that key. The corpus digest in each run identifies the precise input versions.
- The reconstruction uses public GitHub sources near the v1.0 publication, with older revisions when the default tree had removed the models. The manifest pins the exact commits. The 1,714 candidates include 548 explicit project mappings (including shared configurations), 536 same-stem matches, 625 inferred pairs from an unambiguous module or variant prefix, and five Elastic Toolbox wrappers. Nine unmatched configurations are listed separately. Inferred pairs require particular scrutiny. For example, unrelated files in a test directory can look like a module and config.
- `fixtures.zip` contains the original module and configuration bytes and notices for 1,230 pairs from 40 projects. Each project's license and applicable notices are inside its directory. Original terms apply to those files. The remaining 20 projects have pinned metadata and a fetch reason. Supply local copies under `--sources <root>/<owner>/<repo>` (pass only `<root>` as the flag value) or explicitly request downloads. Missing, changed and extra archive entries are errors in the integrity test.
- Elastic uses Toolbox launch metadata. `toolbox.json` identifies the original files and generated wrappers. The original modules and launches are intact. The generated .tla and .cfg files preserve the configured behavior, active checks, constants, symmetry and deadlock choice. These are separate derived inputs.
- Each run stages one configuration and the module group in a fresh directory. The live audit mounts the tool and system libraries read-only, unshares the network and runs no upstream scripts. It limits individual output files, stack and process address space (Spock) or heap (sTLA+). Those different memory limits are safeguards, not a memory benchmark.

## Evidence

Spock migrates the original inputs and checks the result with one worker, no cache, no project defaults, ignored model expectations and exact exploration. `spock check --json` prints the actual report on stdout and any GPU or cache note on stderr as its own JSON line (`kind` is `note`). The runner merges those streams. Comparison reads JSON lines and ignores notes; a second report is still invalid. sTLA+ runs the original inputs with one worker, seed 1 and fingerprint polynomial 1. Use `--workers 8` to give both tools eight workers instead. Compare only within the same worker budget. Successful checks require matching generated and distinct states and depth, a complete queue, no unchecked obligations, placeholders or diagnostics. This is a regression signal. Matching counts alone cannot prove graph equivalence. A witness needs the same failure class, target where applicable and a supported exact state-by-state comparison. Both checkers can stop at the same safety failure before checking liveness. The `early-witness` category requires the full typed failing path, the original temporal setup notice without a temporal verdict, and an exact match between the unchecked list and every configured temporal property in the generated model. The result retains the unchecked names. It confirms only the first failure and is ineligible for timings. Unsupported traces stay under review.

`reference-keys.txt` selects every pair that returned a success, deadlock, invariant violation or temporal violation from sTLA+ 1.12.0 in the screening run. It includes empty searches and failures in the initial state. The full live runner keeps all 419 other candidates available for further testing. A timeout or dependency error leaves support unknown.

`regressions.json` selects verified offline cases by ID. CI runs a small subset, and `--extended` includes the larger models and additional configuration variants. `oracles.zip` stores the matching sTLA+ outputs so CI can compare new Spock results offline. To expand the set, first run the live comparison, inspect both logs and the exact model pair, and add the reference log and corresponding entry. Never update the oracle from Spock's own output.

Use `--workers 8` to give both tools eight workers. With `--repeats 3`, each eligible pair has one untimed warm-up and three timed samples. The runner alternates which tool starts first. Wall times include launch, isolation and shutdown. Compare sTLA+ to both checking an already imported model and the sum of Spock migration and checking. Summaries use the median and range, with no timing credit for differing graphs, warnings, negative cases, resource limits or an unstable result. A run with no repetitions is for correctness only.

### PlusCal renaming advisories

When sTLA+ reports only that it renamed symbols while parsing a PlusCal algorithm, `--check-advisories` runs both tools again on a scratch copy. The control replaces the two dashes inside the opening `(*--algorithm` comment with spaces. It keeps the generated TLA+ translation, configuration and line positions unchanged. Spock must emit the same code and migration messages. Both searches must succeed without warnings and reproduce the original nonempty state counts and depth. The `controlled-pluscal` verdict records this evidence separately and excludes it from timings. Violations, unchecked properties and multiple warnings remain under review.

### Inherited variable declarations

With `--check-advisories` the runner can confirm duplicate variable declarations in a module that extends one user module. It checks the exact warning for each name and source location against both declarations. The two complete variable lists must agree. The control removes only the local declaration block and reruns both tools. Spock must emit identical code and migration output. A successful search must reproduce every count. An initial invariant violation must reproduce the target and every typed field. The original and warning-free reference logs are both retained. The `controlled-declarations` result gets no timing credit.

### Constant invariant advisories

sTLA+ warns when a configured invariant contains no state variables and evaluates to true. The default comparison keeps that case under review. Pass `--check-advisories` to run two further checks on temporary copies. The original warning must be the only one, both tools must complete the same nonempty search or reproduce an identical deadlock with matching counts and depth, and the importer must have no diagnostics.

The positive control conjoins the original invariant with equality of a state variable to itself. Both tools must finish the same search without warnings. The negative control conjoins it with the opposite comparison. Both tools must fail the new invariant at the same typed initial state. The `controlled-invariant` result retains the original advisory and both control logs. It certifies that the original verdicts agree and both tools detect the injected failure. A constant true invariant imposes no restriction on reachable states. These runs cannot earn timing credit.

For a deadlock the positive control must reproduce every typed state, the original failure and all three graph metrics. The negative control must still fail in the first state. This produces `controlled-deadlock`. If TLC repeats a literal `Print` while reconstructing a deadlock, the line between its two error headers must match the initial and trailing output, the source expression and the generated Spock expression.

### Alternate invariant witnesses

Pass `--replay-witnesses` to ask sTLA+ to reproduce a different counterexample for the same configured invariant. The runner first preserves the unrestricted result. It then extends the unchanged module and adds a state constraint over the proposed trace. The filter can restrict which states sTLA+ explores. It cannot add an initial state or transition. A filter may omit fields that cannot be rendered safely. The verifier still requires every typed field of every state and the same invariant to match the new reference log.

TLC may report an invariant violation on a generated successor even when the state constraint excludes that successor. If the filtered run misses the proposed trace, the runner can retry with the filter conjoined to the original initial condition and the original next-state relation. A primed filter checks the destination. All steps must still satisfy the original action. This retry requires a recognized specification and preserves its fairness clauses. It is available only for invariant failures.

A successful replay gives a `replayed-witness` result. If both searches stopped before checking liveness, the stricter early-witness rules apply to the replay as well. The `replayed-early-invariant` result includes the exact deferred obligations. The state filter alone cannot validate deadlocks, because it could remove the final state's only successor.

### Alternate deadlock witnesses

For a deadlock or invariant violation with one standalone `SYMMETRY` directive, the replay option can rerun the full sTLA+ search without that directive. The translated Spock code and migration messages must stay identical, apart from an optional notice that Spock already disabled that reduction because fixed atoms share a model-value type. Both reference traces must match the complete Spock trace and the same failure, including the invariant name where applicable. The unreduced sTLA+ run must also match the generated and distinct counts and depth. These cases are marked `unreduced-deadlock` or `unreduced-invariant` and excluded from timing comparisons. The check does not establish the validity of a symmetry reduction.

For an invariant with an empty-set operator override, the control also verifies the override independently. It checks the unary definition in the pinned dependency and the literal empty replacement in the wrapper. Each call must be the domain of an existential quantifier over a configured set. A second scratch migration replaces those calls with `{}` and removes the override. Both migrations must produce byte-identical code and metadata. The full reference search keeps the original override. The witness reader verifies tagged message constructors using the original record fields and checks optional payloads against the configured sentinel.

When both tools reduce a finite actor domain, the deadlock check also accepts a literal wrapper with a uniform integer assignment to all actors. It verifies the complete domain, the assignment, and the matching permutation in both configurations. It then removes just the symmetry directive, checks that the rest of the generated code and migration output stayed identical, and repeats both searches on the full graph. Generated and distinct counts and depth must agree between tools separately for each graph. All four runs must report the same typed deadlock trace. This remains an unreduced-deadlock result with no timing credit.

For simple specifications using `Init` and a tuple of all state variables, the replay option can also check a second deadlock path. A temporary module restricts initial states and intermediate steps to the projected path. Outside the terminal projection it always enables a self-loop. At every state in the terminal projection it checks the entire original transition relation. Thus no earlier state can appear deadlocked due to filtering, and a terminal deadlock has no original successor. Replay still needs the complete typed trace. The temporary configuration changes only the specification name, preserving constants, fairness and checks. The validator rejects overrides, symmetry and user constraints.

These cases report `replayed-deadlock` or `replayed-early-witness` when liveness remains unchecked. The output retains both logs and the generated replay module and configuration. Offline regressions store both logs. Replay cannot certify successful searches or liveness and never earns timing credit.

### Alternate temporal counterexamples

Two exhaustive searches can visit the same graph and find different violating cycles. For a temporal property with matching counts, target, path length and loop closure but different state values, `--replay-witnesses` can ask sTLA+ for Spock's path. This replay supports up to twelve states to bound the cost of temporal checks.

The wrapper extends the unchanged module. It conjoins a requirement to the entire original specification, including its fairness clauses. For example, `Spec /\ <>(P /\ []<>Q)` asks for a behavior that visits `P` and then visits `Q` infinitely often. Every such behavior still satisfies `Spec`. No transition is added, removed or replaced. The extra condition selects a finite prefix and a recurring state from Spock's proposed trace. A temporary constant can name a model value that is already in a verified finite domain.

The `replayed-lasso` result requires two complete reference graph summaries with identical generated counts, distinct counts and depth, no warnings, and no pending checks. The replay must fail the original property and match every typed state, including fields omitted from the selection predicate. The closing action and loop index, or the final stutter, must also match. Neither run earns timing credit.

### Memory for large runs

The offline extended suite allows 8 GiB of virtual address space per Spock check and 240 seconds per process. The short smoke test retains its 4 GiB and 20 second limits. For example, WorkQueueV6 builds a temporal graph of over six million states and can exceed the smaller limit. On the live runner use `--spock-gib 8 --seconds 240` to reproduce those limits. The runner records the Spock limit in `run.json`. This virtual address limit includes reserved stacks. It differs from peak resident memory and from sTLA+'s 4096 MiB heap setting.

### Check assumption-only modules

The twelve pinned Apalache modules with no reachable states and explicit assumptions contain
183 top-level assumptions. To test them against a local sTLA+ binary on Linux,
use the same pinned model checkout as the full corpus run.

```sh
python3 redteam/stla/industry/assumption_controls.py \
  --spock target/release/spock --stla /path/to/stla --sources /path/to/sources
```

Use `--fetch` in place of `--sources` to retrieve the pinned files. The runner
checks the original module, then negates each assumption in its own copy.
Both checkers must reject the same declaration. A zero-state run alone proves
nothing about those expressions. These results cover assumption evaluation
only. They carry no state-search, printed-output or theorem-proof claim.
