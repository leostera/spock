import type { ReleasePost } from '../types.ts';

export const V0_18: ReleasePost = {
  slug: 'v0.18',
  version: '0.18.0',
  tag: 'v0.18.0',
  prevTag: 'v0.17.0',
  date: '2026-12-14',
  dateLabel: 'Dec. 14, 2026',
  title: 'Closing the loop on formal verification with agents',
  summary:
    'Spock 0.18.0 lets you and your coding agents close the verification loop end to end: test real production code deterministically (spock test), drive checks and proofs over spock mcp and a warm spock daemon, catch spec bugs early (spock lint), migrate TLA+ and Quint specs (spock migrate), check 158 real specs faster than any exact TLA+ checker, and explore safely without OOMing your laptop.',
  ogImage: 'https://spocklang.dev/og/v0.18.png',
  intro: [
    'Formal specs are usually disconnected from the code you ship: a model passes in isolation, and then you — or your coding agent — are left hoping the implementation actually matches it. This release closes that loop. You can now check a design in milliseconds, catch modeling mistakes early, test your real production code against the spec under injected faults, and let coding agents drive every step directly.',
    'Everything in 0.18 is built to keep that loop tight enough to use on every change: deterministic simulation testing (`spock test`), a 16-tool MCP server backed by a warm local daemon (`spock mcp` + `spock daemon`), spec linting (`spock lint`), automatic TLA+ and Quint migration (`spock migrate`), **#1 exact-state speed** across all 158 real-world specs of the TLA+ Arena (**21.33 s** multi-core / **89.23 s** single-core), and automatic host OOM protection so an unbounded model never freezes your machine.',
    'If you already have Spock installed, you can upgrade to 0.18.0 with:',
  ],
  installCmd: 'curl -fsSL https://spocklang.dev/install.sh | sh',
  sections: [
    {
      id: 'wasi-dst',
      heading: 'Test real production code against your spec with spock test',
      blocks: [
        {
          kind: 'p',
          text: 'Model checking tells you your *design* holds. It cannot tell you whether your implementation dropped a lock, misordered a retry, or corrupted a write-ahead log on power loss. **`spock test`** closes that gap by letting you put executable `test` blocks right next to your models and run real code across hundreds of deterministic seeds, schedules, and injected faults.',
        },
        {
          kind: 'p',
          text: 'Pick whichever mode fits your stack:',
        },
        {
          kind: 'bullets',
          items: [
            '*Universal WASI simulation (`mode = dst`):* compile your service to WASI (from Rust, Go, Python, Ruby, TypeScript, BEAM, Zig, or C) and point `entry` at the `.wasm` binary with `runtime = wasm`. Clocks, filesystems, networks, and SQLite all run under a controlled seed — so Spock can inject torn writes, crashes, partitions, packet drops, and reordering, then replay any failure byte-for-byte.',
            '*Model-driven testing (`mode = drive`):* point `entry` at any script or binary speaking line-delimited JSON. Spock steers your code toward unexplored states, probes actions that *should* be rejected, and shrinks any bug down to a minimal reproducing trace automatically.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'Point `spock test` at a WASI `.wasm` binary (`mode = dst`) or a stdio driver (`mode = drive`)',
          code: `test wal_wasi_dst {
    model = wal_durable;
    mode = dst;
    runtime = wasm;
    entry = "build/wal.wasm";   // path from project root
    seeds = 50;
    steps = 30;
    faults = { crash: 20, drop: 15 };
    coverage = strict;
}

test ledger_drive {
    model = conserved;
    mode = drive;
    runtime = bun;         // rust | bun | node | python | ruby | go | exec
    entry = "driver/ledger.ts";
    strategy = coverage;
    seeds = 50;
    steps = 30;
    shrink = true;
    coverage = strict;
}`,
        },
        {
          kind: 'p',
          text: 'Already have a test suite? Keep running Jest, Vitest, Go, pytest, Ruby, Elixir, Erlang, Gleam, Kotlin, C#, or Swift as usual and pipe observed NDJSON traces straight into `spock trace <spec> - --json` for conformance checking.',
        },
      ],
    },
    {
      id: 'agents-daemon',
      heading: 'Built for coding agents: spock mcp, a warm daemon, and a cleaner CLI',
      blocks: [
        {
          kind: 'p',
          text: 'When a coding agent edits a protocol or fixes a bug, waiting on cold startups or parsing ad-hoc terminal output breaks the loop. **`spock mcp`** gives agents 16 structured tools over stdio — covering model checking, SMT proofs, linting, TLA+/Quint migration, trace validation, formatting, and live session stepping — so an agent can verify its own changes before asking you to review them.',
        },
        {
          kind: 'p',
          text: 'Underneath, **`spock daemon`** (`start`, `status`, `watch`, `stop`) replaces the old separate `spockd` binary. One binary keeps your compiled models warm in memory and pre-warms edits on save, so editor diagnostics, test-runner plugins, and agent tool calls answer in milliseconds instead of recompiling from scratch.',
        },
        {
          kind: 'p',
          text: 'We also tightened the CLI down to 12 clear commands so both humans and agents spend less time guessing flags: default reductions are always on (`--exact` turns them off when you want unreduced TLC state counts), redundant commands are gone, and low-level diagnostics live out of the way under `spock x`.',
        },
      ],
    },
    {
      id: 'lint',
      heading: 'Catch subtle spec mistakes early with spock lint',
      blocks: [
        {
          kind: 'p',
          text: 'Some of the costliest modeling mistakes still pass `spock check` — an invariant that is vacuously true, an action that can never fire, a shadowed variable, or an unbounded counter that silently balloons your state space. **`spock lint`** flags these patterns before you trust a false green check and prints concrete fix hints.',
        },
        {
          kind: 'p',
          text: 'The same checks run everywhere you work: in the terminal (`spock lint`), live in your editor (`spock lsp`), and automatically as a tool in `spock mcp`.',
        },
      ],
    },
    {
      id: 'migrate',
      heading: 'Bring existing TLA+ and Quint specs over with spock migrate',
      blocks: [
        {
          kind: 'p',
          text: 'If you already maintain TLA+ (`.tla` + `.cfg`) or Quint (`.qnt`) models, you don’t have to rewrite them by hand to try Spock. **`spock migrate`** translates them into readable, statically typed `.spock` — inferring struct, enum, range, and map types and turning primed formulas and `UNCHANGED` clauses into clean record updates.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Translate a TLA+ spec and verify exact state parity immediately',
          code: `$ spock migrate TwoPhase.tla TwoPhase.cfg -o two_phase.spock
$ spock check two_phase.spock --exact`,
        },
        {
          kind: 'p',
          text: 'Every single one of the 158 real-world specs in the TLA+ Arena migrates cleanly and matches TLC state-for-state — so you can bring existing specs straight into `spock check`, `spock lint`, and `spock test` on day one.',
        },
      ],
    },
    {
      id: 'fastest-checker',
      heading: 'Fast enough to stay in flow: #1 on the 158-spec TLA+ Arena',
      blocks: [
        {
          kind: 'p',
          text: 'Speed is what turns formal verification from an overnight CI job into something you — and your agent — run after every edit. In 0.18, tiny specs finish immediately with zero compilation overhead while large models hit native machine speed right away, without relaxing exact canonical state storage or changing a single semantic answer.',
        },
        {
          kind: 'p',
          text: 'Across all 158 real-world specifications in [tlaplus/Examples](https://github.com/tlaplus/Examples), Spock 0.18.0 now finishes ahead of `ttla 0.12.0` on both multi-core and single-worker runs with exact TLC parity on every spec:',
        },
        {
          kind: 'table',
          caption: '158 Real-Specs TLA+ Arena totals (Apple M4 Pro, --exact --no-cache, 158/158 exact TLC parity)',
          headers: ['Checker', 'Auto (12 workers)', 'Single worker (1w)', 'Parity'],
          numericCols: [1, 2],
          rows: [
            ['Spock 0.18.0 (default COI+POR)', '21.26 s', '—', '158 / 158'],
            ['Spock 0.18.0 (--exact)', '21.33 s', '89.23 s', '158 / 158 (exact TLC)'],
            ['ttla 0.12.0', '23.86 s', '91.15 s', '158 / 158'],
          ],
        },
        {
          kind: 'p',
          text: 'On our 9-spec single-threaded regression suite, 0.18.0 is **1.26× faster** than 0.17.0 overall, with up to **1.49×** speedups on data-structure and allocator models:',
        },
        {
          kind: 'table',
          caption: 'Single-worker CPU speedups: Spock 0.18.0 vs. 0.17.0 (Apple M4 Pro, median of 3 runs, --no-cache)',
          headers: ['Spec', 'Distinct states', 'Spock 0.17 (1w)', 'Spock 0.18 (1w)', 'Speedup'],
          numericCols: [1, 2, 3, 4],
          rows: [
            ['btree.spock', '374,727', '2,041 ms', '1,374 ms', '1.49×'],
            ['allocator_implementation.spock', '17,701', '937 ms', '657 ms', '1.43×'],
            ['paxos.spock', '185,369', '1,290 ms', '944 ms', '1.37×'],
            ['readers_writers.spock', '21,527', '494 ms', '369 ms', '1.34×'],
            ['bcast_byz.spock', '45', '461 ms', '361 ms', '1.28×'],
            ['lamport_mutex.spock', '724,274', '1,014 ms', '800 ms', '1.27×'],
            ['paxos_commit.spock', '1,321,761', '4,116 ms', '3,438 ms', '1.20×'],
            ['bakery.spock', '655,200', '956 ms', '906 ms', '1.05×'],
            ['cf1s_folklore.spock', '2,057,174', '3,753 ms', '3,761 ms', '1.00×'],
          ],
        },
      ],
    },
    {
      id: 'oom-gpu',
      heading: 'Never freeze your machine: host OOM protection and GPU reliability',
      blocks: [
        {
          kind: 'p',
          text: 'Exploring a large or accidentally unbounded model should *never* lock up your laptop or trigger the OS OOM killer — especially when an agent is iterating autonomously. Spock 0.18 automatically reserves a host RAM safety floor (10% of RAM, clamped between 512 MiB and 4 GiB) across CPU search, Apple Silicon Metal GPU search, and `spock daemon`.',
        },
        {
          kind: 'p',
          text: 'Need a tighter ceiling on a shared machine or CI runner? Pass **`--max-memory`** or set `$SPOCK_MAX_MEMORY` (for example `16G`, `4096M`, or `75%`). When a run hits its budget, Spock stops cleanly in milliseconds with exit code `150` and `Out of available memory`, without caching a partial result.',
        },
        {
          kind: 'p',
          text: 'Metal GPU search also handles recursive helpers cleanly now: `MCbtree --gpu` finishes in 0.70 s instead of hanging, and all 158 Arena specs complete cleanly under `--gpu`.',
        },
      ],
    },
    {
      id: 'upgrading',
      heading: 'Upgrading to 0.18.0',
      blocks: [
        {
          kind: 'p',
          text: 'Install or upgrade with the shell installer, Cargo, or npm:',
        },
        {
          kind: 'code',
          lang: 'terminal',
          code: `# Shell installer
$ curl -fsSL https://spocklang.dev/install.sh | sh

# Cargo
$ cargo install --locked spock-cli --version 0.18.0

# npm
$ npm install -D spock-cli@0.18.0`,
        },
        {
          kind: 'links',
          items: [
            { label: 'Explore the interactive /benchmarks matrix', href: '/benchmarks' },
            { label: 'Read the full install & workflow guide', href: '/install.md' },
            { label: 'Browse v0.18.0 on GitHub', href: 'https://github.com/leostera/spock/releases/tag/v0.18.0' },
          ],
        },
      ],
    },
  ],
};
