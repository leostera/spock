import type { ReleasePost } from '../types.ts';

const before = `struct Counter { n: Int }

impl Counter {
    action init() -> Counter { Counter { n: 0 } }
    action step(self) -> Counter { Counter { n: self.n + 1 } }
    action next(self) -> Counter { self.step() }
}

model counter {
    init = Counter::init;
    next = Counter::next;
}`;

const after = before.replace('self.n + 1', 'self.n + 2');

export const V0_22: ReleasePost = {
  slug: 'v0.22',
  version: '0.22.0',
  tag: 'v0.22.0',
  prevTag: 'v0.21.0',
  date: '2027-01-01',
  dateLabel: 'Jan. 1, 2027',
  title: 'Does it really behave the same?',
  summary:
    'Bring a TLA+ or Quint spec into Spock, prove the migration preserves behaviour, and check it faster.',
  ogImage: 'https://spocklang.dev/og/v0.22.png',
  intro: [
    'You have a TLA+ or Quint model that has served you well. Now you want to move it to Spock — or change a spec without breaking its behaviour. How do you know the new one means the same thing?',
    'Spock 0.22.0 introduces **`spock diff`**, which compares two specs structurally and behaviourally and gives you a proof or a concrete counterexample. Alongside it, a large round of TLA+/Quint importer fixes brings far more real-world specs across, and the engine is faster on every core.',
    'Already on Spock 0.19 or later? Run `spock upgrade`. For a fresh install, use the command below.',
  ],
  installCmd: 'curl -fsSL https://spocklang.dev/install.sh | sh',
  sections: [
    {
      id: 'diff',
      heading: 'Compare two specs, not two diffs',
      blocks: [
        {
          kind: 'p',
          text: '`spock diff` compares two `.spock` specs, or a `.tla`/`.qnt` spec against its Spock port, in pair mode or across a git range. It answers with **identical**, **isomorphic**, **bisimilar**, **refines**, or a **witnessed divergence** — and says `unknown` instead of guessing when a budget runs out.',
        },
        {
          kind: 'p',
          text: 'The two specs below differ by one line. In the old one, every step advances `n` by one. In the new one, every step advances `n` by two. Run `spock diff` and it tells you whether their behaviour still matches, or shows you the first state where they disagree.',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'old.spock',
          code: before,
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Compare the old and new specs',
          code: `$ spock diff old.spock new.spock --workers 4
$ spock diff old.spock new.spock --json`,
        },
        {
          kind: 'bullets',
          items: [
            '**Parallel exploration.** `--workers N` runs sides A and B concurrently while keeping JSON output and error precedence byte-identical to `--workers 1`.',
            '**Migration cache.** Migrated TLA+/Quint output is cached by content, options and binary build, including transitive imports and negative missing-path probes. Use `--no-cache` to bypass it, or `SPOCK_TIMINGS=1` for phase timings.',
            '**Verified solvers.** Isomorphism uses color refinement with twin/component reduction and verified automorphism orbits; bisimulation uses Paige–Tarjan partition refinement; simulation shares verified quotients with lazy watched-support exploration and compact HML witnesses. Every search has checked state and memory budgets.',
          ],
        },
        {
          kind: 'p',
          text: 'See the [semantic diff guide](https://spocklang.dev/diff.md) and [RFD0028](https://github.com/leostera/spock/blob/v0.22.0/docs/rfds/RFD0028-diff.md) for the verdict rules and soundness scope.',
        },
      ],
    },
    {
      id: 'migration',
      heading: 'Bring the real world over from TLA+ and Quint',
      blocks: [
        {
          kind: 'p',
          text: 'The real-world corpus is 1,336 TLA+ configurations across 60 repositories. Migration coverage rose from **1,135 to 1,270 of 1,336** configurations in the latest recheck, with the remaining 66 failures classified in the [triage notes](https://github.com/leostera/spock/blob/v0.22.0/docs/notes/migrate-triage-121.md) (one is a genuinely missing root module). Issue #121 stays open as a follow-up for the remaining classes.',
        },
        {
          kind: 'p',
          text: 'The importer now resolves repository-scoped and sibling imports, reads TLC’s configured deadlock flag without inventing runtime settings, lifts finite powersets with optional quorums, preserves tagged records and message variants, and handles sequence/map/domain inference, symbolic function domains, fairness, `UNCHANGED`, and `EXCEPT` more faithfully.',
        },
        {
          kind: 'p',
          text: 'Every migrated model is also a self-consistency test for `spock diff`: when a model finishes exploration within the state cap, its migrated Spock form is proven identical to the source. Across the corpus there were **0 `differs` verdicts**.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Migrate a TLA+ spec and check that the result behaves the same',
          code: `$ spock migrate Spec.tla Spec.cfg -o Spec.spock
$ spock diff Spec.tla Spec.cfg Spec.spock --max-states 100000`,
        },
        {
          kind: 'p',
          text: 'Read the [TLA+ migration guide](https://spocklang.dev/migrate_from_tla.md), [Quint migration guide](https://spocklang.dev/migrate_from_quint.md), [corpus notes](https://github.com/leostera/spock/blob/v0.22.0/docs/notes/diff-realworld.md), and [remaining-failure triage](https://github.com/leostera/spock/blob/v0.22.0/docs/notes/migrate-triage-121.md).',
        },
      ],
    },
    {
      id: 'speed',
      heading: 'Check faster on every core',
      blocks: [
        {
          kind: 'p',
          text: 'The exact-state engine now stores compact encoded words and CSR adjacency in `ExploredGraph` with lazy decoding, runs deterministic parallel BFS across workers, uses a single-writer Store that reclaims retired slot tables at quiescent barriers, and tiers JIT code up automatically per state.',
        },
        {
          kind: 'p',
          text: 'The compiler and lowerings got sharper too: lazy `min`/`max`, unified emptiness and disjointness checks, filtered identity set counting, streamed domains and Pascal rank-interval subset slicing, narrowed guarded maps, hoisted/cached lets, invariant-guard loop breaks, and zero-argument memoization. `Op2::Disjoint` checks built-set `(A & B).is_empty()` in one operation without materializing the intersection.',
        },
        {
          kind: 'p',
          text: 'On the four homepage models, Spock is fastest on all four on both hosts. On an Apple M4 Pro (12 cores, Metal), Spock is **1.24–1.59× faster** than the fastest other checker, **50–241× faster** than TLC, and **171–487× faster** than Quint. On a Threadripper 2990WX (64 cores, RTX 2080 Ti CUDA), it is **2.43–7.86× faster** than the fastest other checker, **140–529× faster** than TLC, and **193–807× faster** than Quint.',
        },
        {
          kind: 'table',
          caption: 'Fastest verified launch per model, same-host comparisons only',
          headers: ['Model', 'Spock · M4 Pro', 'Fastest other · M4 Pro', 'Spock · 2990WX', 'Fastest other · 2990WX'],
          rows: [
            ['Two-Phase Commit (9 RMs)', '129 ms', 'warpspec 187 ms (1.45×)', '72 ms', 'ttla 526 ms (7.31×)'],
            ['Transaction Commit (14 RMs)', '92 ms', 'warpspec 146 ms (1.59×)', '65 ms', 'ttla 412 ms (6.31×)'],
            ['Readers-Writers (4 actors)', '76 ms', 'ttla 111 ms (1.47×)', '38 ms', 'ttla 300 ms (7.86×)'],
            ['EWD426 Token Ring (7 nodes)', '99 ms', 'sTLA+ 124 ms (1.24×)', '177 ms', 'sTLA+ 431 ms (2.43×)'],
          ],
        },
        {
          kind: 'p',
          text: 'Comparisons are same-host only, and every tool above ran on its GPU path on both hosts, including warpspec 0.5.0 with `--gpu`. Spock uses a warm compiled-kernel cache with the report store cleared before every launch; cold-cache CUDA launches are slower, as recorded on the benchmarks page. In the earlier-runs group below, warpspec 0.5.0\'s Metal path fails or hangs on four of the five re-measured models (cf1s-folklore-4, boulanger-3, slush-medium, dijkstra-mutex-4), so those four entries ran on CPU; two-phase-10 checked on Metal. Every winning time comes from a completed run that matched the exact state count; see the [benchmarks page](https://spocklang.dev/benchmarks) and [raw timings](https://github.com/leostera/spock/blob/v0.22.0/bench/results/2026-12-31-checkers.json).',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Try a check with all cores and no cache',
          code: '$ spock check specs/slush.spock --model medium --workers 20 --no-cache',
        },
      ],
    },
    {
      id: 'gpu',
      heading: 'Use the GPU on Linux',
      blocks: [
        {
          kind: 'p',
          text: 'Release archives now include CUDA-capable GNU Linux builds alongside the portable musl builds. On Linux, `install.sh` accepts `SPOCK_CUDA=1` for a verified CUDA build, and `spock upgrade` keeps the installed Linux ABI and verifies the staged version. The installer also warns when another `spock` earlier on `PATH` is masking the CUDA build.',
        },
        {
          kind: 'p',
          text: 'On CUDA, Spock records exact graphs, checks temporal properties on device, and runs product reachability and fair SCC decomposition on the GPU. A supervised resident CUDA worker and a thread-bound check session keep the GPU warm between checks. GPU checking is opt-in with `--gpu` (or `[check].gpu = true` in `spock.toml`); CPU remains the default for `spock check`. When GPU checking is opted in through config, a 50 ms CPU-before-GPU probe keeps small models on CPU; explicit `--gpu` still exercises the GPU.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Install the CUDA build on Linux',
          code: '$ curl -fsSL https://spocklang.dev/install.sh | SPOCK_CUDA=1 sh',
        },
      ],
    },
    {
      id: 'more',
      heading: 'A few more things to try',
      blocks: [
        {
          kind: 'bullets',
          items: [
            '**Types and proofs.** Ambiguous trait implementation specialization, record indexing by a variant that names its fields, `Cardinality` and `Len` typing, and strong-fairness projection evaluation are fixed. `spock prove` now handles quantified cvc5 witnesses, fresher quantifier/lambda binders, checked rational constants, conflicting extensional reads/calls, and reports truncated witnesses by search depth.',
            '**Engine and traces.** Restored the fold depth limit and `match` exhaustiveness validation; preserved overflow and error order in recursive set folds, ghost dependencies for fallible indexed updates, and simultaneous assignment in tail-call loops; fixed partial-spawn/GrowGate deadlocks and retired-table reclamation; fixed trace logger/action/field merging and malformed DST control replies.',
            '**Progressive guides.** Install, syntax, TLA+/Quint migration, daemon upkeep, bug hunting, and semantic diff guides are served as Markdown at `spocklang.dev/*.md`. User guides now live in `sites/spocklang.dev/content/`, papers in `docs/papers/`, and the coding-agent skill in `skills/spock/SKILL.md`.',
            '**Formal scope.** The Lean development now covers finite collection domains and powerset masks, sequential breadth-first sleep sets, Store quiescent-barrier reclamation safety, parallel `explore_graph` determinism and error ordering, and migration-cache soundness. `formal/TypedTLA/PROOF_SCOPE.md` states exactly what is proved about the verifier specifications and models.',
          ],
        },
      ],
    },
    {
      id: 'thanks',
      heading: 'Thanks for the bug reports and examples',
      blocks: [
        {
          kind: 'p',
          text: 'Thanks to [Josh Vera](https://github.com/joshvera) for engine, importer, and trace cases, [Robert Penner](https://github.com/robertpenner) for SMT and proof reports, [Perfloop](https://github.com/perfloop) for engine profiling, [Matej](https://github.com/voiys) for migration and engine findings, [Risav Karna](https://github.com/risavkarna) for TLA+ import bugs, [digoburigo](https://github.com/digoburigo) for SMT soundness reports, and [HIIKA](https://github.com/HIIKA) for the questions behind our examples.',
        },
        {
          kind: 'p',
          text: 'If you find a spec that migrates differently, or a diff verdict that looks wrong, open an issue with the smallest reproducer you can share. Happy bug hunting!',
        },
      ],
    },
  ],
};
