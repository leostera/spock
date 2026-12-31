import type { ReleasePost } from '../types.ts';

export const V0_16: ReleasePost = {
  slug: 'v0.16',
  version: '0.16.0',
  tag: 'v0.16.0',
  prevTag: 'v0.15.0',
  date: '2026-12-11',
  dateLabel: 'Dec. 11, 2026',
  title: 'Faster Metal search, automatic state reduction, and better spec composition',
  summary:
    'Spock 0.16.0 checks millions of states in ~100 ms on Apple Silicon, automatically skips dead fields and redundant interleavings with Lean 4 soundness proofs, adds generics and traits for better spec composition, and integrates with Tokio turmoil and @anomaly/tear.',
  ogImage: 'https://spocklang.dev/og/v0.16.png',
  intro: [
    'Spock 0.16.0 is out. This release makes everyday model checking up to **13× faster** than 0.15 (and up to **514× faster** than TLC), adds generics and traits for better spec composition, and connects your `.spock` models directly to deterministic fault-injection tests in Rust and TypeScript.',
    'If you already have Spock installed, you can upgrade to 0.16.0 with:',
  ],
  installCmd: 'curl -fsSL https://spocklang.dev/install.sh | sh',
  sections: [
    {
      id: 'gpu',
      heading: 'Faster GPU checking on Apple Silicon',
      blocks: [
        {
          kind: 'p',
          text: 'Checking millions of states on a laptop GPU now feels instant. On an Apple M4 Pro, Two-Phase Commit with 9 resource managers (10.34 million exact states) finishes in **136 ms**, Transaction Commit with 14 resource managers (4.80 million states) finishes in **88 ms**, and EWD426 Token Ring finishes in **115 ms**. Every run still checks exact canonical states with zero hash-collision approximation.',
        },
        {
          kind: 'p',
          text: 'We achieved this by learning from [Praveen Perera’s](https://x.com/praveenperera) [WarpSpec](https://github.com/praveenperera/warpspec), and implemented:',
        },
        {
          kind: 'bullets',
          items: [
            '**Direct bitmaps for compact models:** When a model’s state fits in 28 bits or fewer, Metal now tracks visited states with a dense 1-bit-per-state atomic bitmap (at most 32 MiB) instead of a hash table. No hashing, no probing, and compact 4-byte frontiers — cutting Transaction Commit (14 RMs) from 153 ms down to **88 ms**. Larger models fall back cleanly to the hash table automatically.',
            '**On-disk Metal shader cache:** Compiled Metal compute pipelines are now cached under `$SPOCK_CACHE_DIR/metal/` via `MTLBinaryArchive` (keyed by GPU, macOS build, and shader source), alongside lazy pipeline creation and fused buffer zeroing. Repeat runs skip shader compilation entirely, bringing Two-Phase Commit (9 RMs) down to **136 ms**.',
            '**Streaming initial states:** Large `maps` and `subsets` comprehensions are now streamed directly instead of materialized all at once, and GPU seed states are packed in place — cutting EWD426 Token Ring from **526 ms** down to **115 ms**.',
          ],
        },
        {
          kind: 'table',
          caption: 'End-to-end wall time on Apple M4 Pro (12 workers / 16-core Metal GPU, exact states)',
          headers: ['Model', 'Exact states', 'Spock 0.16', 'warpspec', 'tla-ts', 'TLC'],
          numericCols: [1, 2, 3, 4, 5],
          rows: [
            ['TwoPhase (9 RMs)', '10,340,352', '136 ms', '168 ms', '7.87 s', '49.52 s'],
            ['TCommit (14 RMs)', '4,799,352', '88 ms', '268 ms', '12.99 s', '45.25 s'],
            ['EWD426 TokenRing (7)', '823,543', '115 ms', '3.58 s', '803 ms', '1.75 s'],
            ['DijkstraMutex (4)', '33,288,512', '298 ms', '425 ms', '53.93 s', '88.31 s'],
            ['EWD998 (N = 4)', '248,006,200', '1.65 s', '37.75 s', 'timeout >2m', '401.5 s'],
          ],
        },
        {
          kind: 'links',
          items: [{ label: 'See the full benchmark matrix →', href: '/benchmarks' }],
        },
      ],
    },
    {
      id: 'reductions',
      heading: 'Smaller state spaces, automatically',
      blocks: [
        {
          kind: 'p',
          text: '`spock check` now skips work that doesn’t affect your model’s results. On real stateful specs, Spock explores **10× to 29× fewer states** automatically, without changing a single line of your spec, while still returning the exact same verdict and full counterexample traces.',
        },
        {
          kind: 'p',
          text: 'As a spec grows to look more like a real system, two things quietly inflate the state space: bookkeeping fields (retry counters, flush tallies, dropped-message counts) that your invariants never inspect, and independent components whose actions can interleave in thousands of equivalent orders. Exploring every value of a dead counter or every ordering of unrelated steps burns time without uncovering new bugs.',
        },
        {
          kind: 'p',
          text: 'Spock 0.16 turns on two classic model-checking reductions by default for safety and deadlock checks:',
        },
        {
          kind: 'bullets',
          items: [
            '**Dropping fields that cannot affect your properties** *(Cone-of-Influence projection)*: Before exploring, Spock traces backward from your invariants, action guards, and any expression that could error to find which state fields actually matter. Unused fields are omitted during search. If Spock finds a bug, it replays the counterexample on the full spec so the trace you read still shows every concrete field and action label.',
            '**Skipping equivalent action orderings** *(Ample-Set Partial-Order Reduction)*: When two actions touch disjoint parts of state and cannot interfere with each other or your invariants, taking A then B reaches the same outcome as B then A. Spock detects these independent steps and explores one representative order instead of every permutation — falling back to full expansion whenever cycles, shared state, or subtle interactions could matter.',
          ],
        },
        {
          kind: 'viz',
          viz: 'coi',
          caption:
            'Cone-of-Influence projection: because the invariant only reads val, retries is dropped during search and each column of 4 states collapses into 1.',
        },
        {
          kind: 'table',
          caption: 'Exact search vs. default reductions on composed specs (Apple M4 Pro, 1 worker)',
          headers: ['Model', 'Without reductions', 'Spock 0.16 default', 'State reduction', 'Engine time'],
          numericCols: [1, 2, 3, 4],
          rows: [
            ['dual_50', '31,212 states', '1,072 states', '29.1× fewer', '11.0 ms → 3.4 ms'],
            ['app_flaky_5', '166,996 states', '8,000 states', '20.9× fewer', '195.2 ms → 14.4 ms'],
            ['kv_4', '1,296 states', '81 states', '16.0× fewer', '7.2 ms → 3.7 ms'],
            ['ring_audited', '177 states', '16 states', '11.1× fewer', '5.0 ms → 3.1 ms'],
          ],
        },
        {
          kind: 'p',
          text: 'Optimization bugs in a model checker are the worst kind because they can silently hide real bugs. To make sure these reductions never miss a violation or invent a false one, we mechanized their soundness and completeness proofs in Lean 4 (`TypedTLA/COI.lean` and `TypedTLA/POR.lean`, zero `sorry`) and cross-check every commit against unreduced search. Auditing the Rust implementation against the Lean proofs caught and fixed 7 subtle edge cases before release.',
        },
        {
          kind: 'callout',
          title: 'Want unreduced 1:1 TLC state counts?',
          text: 'Pass `--exact` (or `--no-coi` / `--no-por` individually) whenever you want to compare exact unreduced state counts against TLC or an earlier Spock version.',
        },
        {
          kind: 'links',
          items: [{ label: 'Browse the Lean 4 proofs →', href: '/research#lean' }],
        },
      ],
    },
    {
      id: 'language',
      heading: 'Write specs once, check them against every fault model',
      blocks: [
        {
          kind: 'p',
          text: 'When designing a distributed system, you usually want to check the same protocol against several environments: an ideal network, a lossy network, a duplicating network, or a flaky disk. Until now, swapping the underlying transport or storage layer meant duplicating large chunks of your spec.',
        },
        {
          kind: 'p',
          text: 'Spock 0.16 introduces **generics** and **traits** so you can write your protocol against an abstract interface (`any KvStore`, `any Net`), plug in multiple implementations, and let Spock check every combination automatically:',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'traits.spock — checking a protocol against any KvStore implementation',
          code: `trait KvStore {
    action init() -> Self;
    action write(self, k: Key, v: Val) -> (Self, Ack);
    fn read(&self, k: Key) -> Val;
    spec fn version(&self, k: Key) -> Val;
}

struct State {
    store: any KvStore,
    acked: Map<Key, Val>,
}

impl State {
    action bump(self, k: Key) -> State {
        let cur = self.store.read(k);
        require cur < 2;
        let (store2, ack) = self.store.write(k, cur + 1);
        match ack {
            Ack::Ok => Self { ..self, store: store2, acked: self.acked.update(k, cur + 1) },
            Ack::Retry | Ack::Err => Self { ..self, store: store2 },
        }
    }
}`,
        },
        {
          kind: 'p',
          text: 'Three compile-time rules keep trait-based specs honest:',
        },
        {
          kind: 'bullets',
          items: [
            '**Real encapsulation:** An `any Trait` field only exposes methods declared on the trait. Your protocol cannot cheat by reaching into private fields of a concrete storage or network implementation. (Invariants can still inspect abstract state through `spec fn` methods.)',
            '**No dropped or reused handles:** Read-only methods take `&self`; state-changing methods consume `self` and return the updated handle. The compiler rejects using an old handle after a move or forgetting to store the new one back into `State`.',
            '**No wishing away failures:** Once an action calls a state-changing trait method, Spock forbids a later `require` from rejecting the step. That prevents a subtle TLA+ pitfall where a guard accidentally discards `Ack::Err` or `Ack::Retry` outcomes instead of forcing your protocol to handle them.',
          ],
        },
        {
          kind: 'p',
          text: 'You also pay no runtime penalty for structuring specs this way. Generics monomorphize at compile time, and the compiler flattens trait structs directly into top-level state fields (scalar replacement) so the CPU engine, Metal GPU bitpacker, reductions, and SMT prover all see the same flat layout as a hand-inlined spec.',
        },
        {
          kind: 'p',
          text: 'Alongside generics and traits, module imports now use uniform `::` paths (`use lib::db::{Db, Mem};`) with selective imports, and helper actions can return arbitrary values — such as tuples like `(Self, Ack)` — and destructure them with `let`.',
        },
      ],
    },
    {
      id: 'testing',
      heading: 'Check real implementations under simulated faults',
      blocks: [
        {
          kind: 'p',
          text: 'A verified spec proves your design is sound; checking traces proves your real code actually follows that design. Spock 0.16 adds first-class adapters for two deterministic simulation testing (DST) frameworks so you can hammer your implementation with simulated network partitions, packet loss, and random scheduling while validating every run against your `.spock` model.',
        },
        {
          kind: 'code',
          lang: 'rust',
          caption: 'tests/distributed_ledger.rs — multi-seed Tokio turmoil simulation verified by Spock',
          code: `use spock_trace::{Coverage, Spec};

const LEDGER: Spec<'static> = Spec::new("spec/stock_ledger.spock", Some("conserved"));

#[test]
fn distributed_ledger_conforms_across_seeds() {
    LEDGER
        .turmoil()
        .seeds(0..20)
        .configure(|b| { b.fail_rate(0.05); })
        .coverage(Coverage::new().require_all_actions().require_all_fields())
        .assert_conforms(|sim, trace| {
            // Register turmoil hosts & clients that record into \`trace\`
            Ok(())
        });
}`,
        },
        {
          kind: 'bullets',
          items: [
            '**Tokio `turmoil` (`spock_trace`):** Enable `features = ["turmoil"]` in `[dev-dependencies]` to run multi-seed distributed simulations with fault injection and spec coverage gates. When a seed diverges from the spec, Spock prints the exact trace discrepancy alongside a one-line `SPOCK_TURMOIL_SEED=<seed>` replay command.',
            '**`@anomaly/tear` (`tear_spock` & `tear-spock`):** New Rust (`tear_spock`) and TypeScript (`tear-spock`) packages bridge Tear’s model-based and property-based testing directly to Spock’s trace checker, reporting structured assertion failures so Tear shrinks failing command sequences automatically.',
          ],
        },
      ],
    },
    {
      id: 'json',
      heading: 'Reliable JSON output for CI and coding agents',
      blocks: [
        {
          kind: 'p',
          text: 'If you drive Spock from CI scripts or an AI coding agent, parsing mixed terminal text is fragile. In 0.16, passing `--json` guarantees that stdout and stderr emit strictly valid JSON lines — never interleaved progress banners or plain-text errors. `spock check`, `spock prove`, and `spock trace` also accept `--json-out FILE` to write structured reports straight to disk.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          code: `$ spock check spec/ --json-out target/spock-report.jsonl
$ spock check spec/two_phase.spock --exact --json`,
        },
      ],
    },
    {
      id: 'upgrading',
      heading: 'Upgrading to 0.16.0',
      blocks: [
        {
          kind: 'p',
          text: 'Most existing specs work unchanged and run noticeably faster after upgrading. Two small things to keep in mind:',
        },
        {
          kind: 'bullets',
          items: [
            '**State counts may be lower:** Because automatic reductions are now on by default, `spock check` can finish in far fewer states than 0.15 on the same model. If a test or benchmark script asserts an exact unreduced state count, pass `--exact`.',
            '**Module paths use `::`:** Update any slash-separated `use` imports (such as `use lib/ledger;`) to `::` (`use lib::ledger;`).',
          ],
        },
        {
          kind: 'code',
          lang: 'terminal',
          code: `# Shell installer
$ curl -fsSL https://spocklang.dev/install.sh | sh

# Cargo
$ cargo install --locked spock-cli --version 0.16.0

# npm
$ npm install -D spock-cli@0.16.0`,
        },
      ],
    },
  ],
};
