import type { ReleasePost } from '../types.ts';

const setSpec = `type RM;
struct TM { prepared: Set<RM>, votes: Int, committed: Bool }

impl TM {
    action init() -> TM {
        TM { prepared: {}, votes: 0, committed: false }
    }

    action on_prepared(self, rm: RM) -> TM {
        require !self.committed;
        let n = if self.votes < 2 { self.votes + 1 } else { 2 };
        Self { ..self, prepared: self.prepared | {rm}, votes: n }
    }

    action commit(self) -> TM {
        require all rm: RM { rm in self.prepared };
        Self { ..self, committed: true }
    }

    action next(self) -> TM {
        any { any rm: RM { self.on_prepared(rm) }, self.commit() }
    }
}

model two_rms {
    type RM = {r1, r2};
    init = TM::init;
    next = TM::next;
}`;

export const V0_22: ReleasePost = {
  slug: 'v0.22',
  version: '0.22.0',
  tag: 'v0.22.0',
  prevTag: 'v0.21.0',
  date: '2027-01-01',
  dateLabel: 'Jan. 1, 2027',
  title: 'Semantic Diffs for Specs',
  summary:
    'Spock 0.22.0 adds spock diff, which compares the behaviour of two specs, alongside TLA+ migration for 1,270 of 1,336 real-world configurations, a more compact and parallel exact-state engine, and CUDA builds for Linux.',
  ogImage: 'https://spocklang.dev/og/v0.22.png',
  intro: [
    "In the [two-phase commit example from 0.19](/changelog/v0.19#actors), the transaction manager waits for every resource manager to prepare. With two resource managers, waiting for two `Prepared` messages gives you the same protocol right up until the network delivers one twice.",
    "Spock 0.22.0 adds **`spock diff`**, which explores both versions and compares their transition systems: `identical`, `bisimilar`, a refinement in one direction, or `differs` with a verified witness. If it can’t establish a verdict, it reports `unknown`.",
    "`spock diff` also reads TLA+ and Quint, so you can compare a port with the spec it came from. The importer now migrates **1,270 of 1,336** configurations in our real-world TLA+ corpus, up from 1,135. The exact-state engine stores graphs more compactly and explores them in parallel, and Linux releases include **CUDA** builds.",
    "If you already have Spock 0.19 or later, run `spock upgrade`. For a fresh install:",
  ],
  installCmd: 'curl -fsSL https://spocklang.dev/install.sh | sh',
  sections: [
    {
      id: 'diff',
      heading: "Compare what two specs do with spock diff",
      blocks: [
        {
          kind: 'p',
          text: "Here’s the decision to commit in isolation. Each call to `on_prepared` records the sender in a set and counts the delivery. The counter saturates at two, since the guard only cares whether we’ve reached that threshold:",
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: "set.spock: commit when every RM is in the prepared set",
          code: setSpec,
        },
        {
          kind: 'p',
          text: "Copy `set.spock` to `count.spock` and change just the guard in `commit` to `require self.votes == 2;`.",
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: "The set-based manager refines the counting one, but not the other way around",
          code: `$ spock diff set.spock count.spock
set.spock (two_rms)  <->  count.spock (two_rms)
  verdict: refines_a_b
  a: 7 states, depth 4, 0 deadlocks
  b: 9 states, depth 4, 0 deadlocks
  actions: +[] -[] ~[TM::commit]
    TM::commit guards: all rm in RM { (rm in self.prepared) } -> (self.votes == 2)
  note: every observable behavior of a is simulated by b over field(s): committed, prepared, votes`,
        },
        {
          kind: 'p',
          text: "`count.spock` can do everything `set.spock` can, plus reach two more states. Deliver `Prepared(r1)` twice and the manager can commit with `prepared = {r1}`. The other extra state is its mirror image, with only `r2` prepared. If delivery is deduplicated, the rewrite is fine: add `require !(rm in self.prepared);` to `on_prepared` in both files and the verdict is `identical`, with five states on each side.",
        },
        {
          kind: 'p',
          text: "With no arguments, `spock diff` compares the specs changed on your branch and in your working tree against `origin/main` (or `HEAD` if there’s no `origin/main`). For CI, `--json` prints one object per model pair:",
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: "Compare your branch, pick another base, or explore both sides in parallel",
          code: `$ spock diff
$ spock diff --base HEAD~1 --json
$ spock diff set.spock count.spock --workers 4`,
        },
        {
          kind: 'bullets',
          items: [
            "*What the verdicts cover:* `identical` is a bijection between the two explored graphs, up to renaming fields and values. Bisimulation and refinement compare the fields both specs share. Run the original pair with `--max-states 4` and the prefixes match, but exploration stops there: `unknown`.",
            "*Parallel exploration:* `--workers N` explores both sides concurrently when `N` is at least 2. JSON output and error precedence are byte-identical to `--workers 1`.",
            "*Migration cache:* migrated TLA+ and Quint output is cached by content, options, and binary build, including transitive imports and paths that were probed and missing. `--no-cache` bypasses it, and `SPOCK_TIMINGS=1` prints phase timings.",
            "*Solvers:* isomorphism uses color refinement with twin/component reduction and verified automorphism orbits, bisimulation uses Paige–Tarjan partition refinement, and simulation explores lazily over shared quotients and produces compact HML witnesses. All of them run under checked state and memory budgets.",
          ],
        },
        {
          kind: 'p',
          text: "The [semantic diff guide](https://spocklang.dev/diff.md) has the full verdict and exit-code table, and [RFD0028](https://github.com/leostera/spock/blob/v0.22.0/docs/rfds/RFD0028-diff.md) covers the soundness scope.",
        },
      ],
    },
    {
      id: 'migration',
      heading: "Bring more TLA+ and Quint specs across",
      blocks: [
        {
          kind: 'p',
          text: "Our real-world corpus has 1,336 TLA+ configurations from 60 repositories. **1,270** of them now migrate, up from 1,135. The other 66 are classified in the [triage notes](https://github.com/leostera/spock/blob/v0.22.0/docs/notes/migrate-triage-121.md), including one whose root module is missing from its repository, and [#121](https://github.com/leostera/spock/issues/121) stays open for them.",
        },
        {
          kind: 'p',
          text: "Much of the work went into how real repositories are laid out and configured. The importer resolves sibling and repository-scoped modules, reads TLC’s configured deadlock flag, lifts finite powersets with optional quorums, and preserves tagged records and message variants. Sequence, map, and domain inference, symbolic function domains, fairness, `UNCHANGED`, and `EXCEPT` are handled more faithfully too.",
        },
        {
          kind: 'p',
          text: "For the full two-phase commit spec, run these commands from the [transaction_commit directory in tlaplus/Examples](https://github.com/tlaplus/Examples/tree/fd8de28dded6278d5091ab981923843aad787a4c/specifications/transaction_commit), with `TCommit.tla` alongside `TwoPhase.tla` and `TwoPhase.cfg`:",
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: "Migrate two-phase commit and compare both files (migration log omitted)",
          code: `$ spock migrate TwoPhase.tla TwoPhase.cfg -o TwoPhase.spock
$ spock diff TwoPhase.tla TwoPhase.cfg TwoPhase.spock --max-states 100000
TwoPhase.tla (two_phase)  <->  TwoPhase.spock (two_phase)
  verdict: identical
  a: 288 states, depth 11, 0 deadlocks
  b: 288 states, depth 11, 0 deadlocks
  property verdicts:
    State::tp_type_ok (invariant): a=pass, b=pass`,
        },
        {
          kind: 'p',
          text: "`spock diff` reads the TLA+ side through the same importer, so this checks that the two agree with each other; it isn’t an independent proof of the translation. We ran the same self-check over the 1,135 configurations that migrated originally, with a cap of 50,000 states per side: **623 were `identical`, 506 hit the cap and returned `unknown`, 6 stopped on evaluation errors, and none returned `differs`**. The [corpus notes](https://github.com/leostera/spock/blob/v0.22.0/docs/notes/diff-realworld.md) have the details.",
        },
        {
          kind: 'p',
          text: "Once you start editing the port, the same command tells you when it stops matching the original. See the [TLA+](https://spocklang.dev/migrate_from_tla.md) and [Quint](https://spocklang.dev/migrate_from_quint.md) migration guides for the supported subset.",
        },
      ],
    },
    {
      id: 'speed',
      heading: "Explore large models with a more compact, parallel engine",
      blocks: [
        {
          kind: 'p',
          text: "The exact-state engine now keeps explored graphs as compact encoded words with CSR adjacency, and decodes states only when something needs them. Graph exploration is a deterministic parallel BFS, the single-writer store reclaims retired slot tables at quiescent barriers, and JIT code tiers up automatically per state.",
        },
        {
          kind: 'p',
          text: "The compiler also avoids building values it only needs to inspect. `(A & B).is_empty()` on built sets is now one operation that never materializes the intersection. `min` and `max` are lazy, set domains are streamed, filtered identity sets are counted directly, guarded maps are narrowed, and zero-argument functions are memoized.",
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: "Check the medium Slush model (9,886,336 distinct states) without the report cache",
          code: `$ spock check specs/slush.spock --model medium --no-cache`,
        },
        {
          kind: 'p',
          text: "On the four homepage models, Spock had the fastest time on both of our benchmark machines. On an Apple M4 Pro with Metal, it was **1.24–1.59× faster** than the next-fastest checker, 50–241× faster than TLC, and 171–487× faster than Quint. On a Threadripper 2990WX with an RTX 2080 Ti, it was **2.43–7.86× faster** than the next-fastest checker, 140–529× faster than TLC, and 193–807× faster than Quint.",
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
          text: "Compare times within a host only. Each cell is the fastest verified launch and matched the exact state count. Spock ran with `--gpu`, a warm compiled-kernel cache, and its report store cleared before every launch; cold-cache CUDA launches are slower. warpspec 0.5.0 ran with `--gpu`; the run notes record CPU fallback for ttla on both hosts. The timings come from a main build (`ff76c531`, which reports 0.21.0 and is 79 commits before this release); the cold/warm cache table on the benchmarks page also has Linux numbers from the v0.22.0 release (`6cf58e0a`). The [benchmarks page](https://spocklang.dev/benchmarks) has the full matrix, and the [raw timings](https://github.com/leostera/spock/blob/v0.22.0/bench/results/2026-12-31-checkers.json) include versions and commands.",
        },
      ],
    },
    {
      id: 'gpu',
      heading: "Check on NVIDIA GPUs with the Linux release builds",
      blocks: [
        {
          kind: 'p',
          text: "Linux releases now include CUDA-capable GNU builds alongside the portable musl ones. Set `SPOCK_CUDA=1` when you install to get a verified CUDA build; `spock upgrade` then stays on the same Linux ABI and verifies the new version before switching. If another `spock` earlier on your `PATH` hides the CUDA build, the installer warns you.",
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: "Install the CUDA build, then check a model on the GPU",
          code: `$ curl -fsSL https://spocklang.dev/install.sh | SPOCK_CUDA=1 sh
$ spock check specs/two_phase.spock --gpu`,
        },
        {
          kind: 'p',
          text: "Liveness runs there too: Spock records the exact graph, checks temporal properties, and does product reachability and fair SCC decomposition on the device. A supervised CUDA worker stays resident between checks, so later runs reuse a warm GPU session.",
        },
        {
          kind: 'p',
          text: "`spock check` still uses the CPU by default. Pass `--gpu` for a single run, or set `[check].gpu = true` in `spock.toml` for a project. On a cache miss with the config setting, Spock can try the CPU for up to 50 ms first, so small models finish without paying for a GPU launch. An explicit `--gpu` skips that probe.",
        },
      ],
    },
    {
      id: 'more',
      heading: 'Fixes, guides, and proofs',
      blocks: [
        {
          kind: 'bullets',
          items: [
            '*Types and proofs:* ambiguous trait implementation specialization, record indexing by a variant that names its fields, `Cardinality` and `Len` typing, and strong-fairness projection evaluation are fixed. `spock prove` now handles quantified cvc5 witnesses, fresher quantifier/lambda binders, checked rational constants, conflicting extensional reads/calls, and reports truncated witnesses by search depth.',
            '*Engine and traces:* restored the fold depth limit and `match` exhaustiveness validation; preserved overflow and error order in recursive set folds, ghost dependencies for fallible indexed updates, and simultaneous assignment in tail-call loops; fixed partial-spawn/GrowGate deadlocks and retired-table reclamation; fixed trace logger/action/field merging and malformed DST control replies.',
            '*Progressive guides:* install, syntax, TLA+/Quint migration, daemon upkeep, bug hunting, and semantic diff guides are served as Markdown at `spocklang.dev/*.md`. User guides now live in `sites/spocklang.dev/content/`, papers in `docs/papers/`, and the coding-agent skill in `skills/spock/SKILL.md`.',
            '*Formal scope:* the Lean development now covers finite collection domains and powerset masks, sequential breadth-first sleep sets, Store quiescent-barrier reclamation safety, parallel `explore_graph` determinism and error ordering, and migration-cache soundness. `formal/TypedTLA/PROOF_SCOPE.md` states exactly what is proved about the verifier specifications and models.',
          ],
        },
      ],
    },
    {
      id: 'upgrading',
      heading: "Upgrading to 0.22.0",
      blocks: [
        {
          kind: 'p',
          text: "From 0.19 or later, `spock upgrade` is all you need. The shell installer, Cargo, and npm work as before:",
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: "Upgrade in place, or install with Cargo or npm",
          code: `$ spock upgrade

# Cargo
$ cargo install --locked spock-cli --version 0.22.0

# npm
$ npm install -D spock-cli@0.22.0`,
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
          text: 'If you find a spec that migrates differently, or a diff verdict that looks wrong, open an issue with the smallest reproducer you can share.',
        },
      ],
    },
  ],
};
