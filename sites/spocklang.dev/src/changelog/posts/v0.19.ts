import type { ReleasePost } from '../types.ts';

export const V0_19: ReleasePost = {
  slug: 'v0.19',
  version: '0.19.0',
  tag: 'v0.19.0',
  prevTag: 'v0.18.0',
  date: '2026-12-22',
  dateLabel: 'Dec. 22, 2026',
  title: 'Model-checking Actors',
  summary:
    'Spock 0.19.0 brings first-class actor syntax for distributed protocols — with configurable mailbox semantics and declarative network faults — alongside a built-in pure-Rust SMT solver (zero external Z3 install), Apple Silicon Metal GPU liveness checking, 33% lower CPU memory backed by 46 Lean 4 proofs, two-way TLA+/Quint export, atomic spock upgrade, and stricter trace validation.',
  ogImage: 'https://spocklang.dev/og/v0.19.png',
  intro: [
    'When you model a distributed protocol in a state-machine language, half the file is usually plumbing: a per-process map for every role, a hand-rolled message bag, and a sprawling `next` dispatcher before you even get to the algorithm. Spock 0.19.0 makes actors a first-class part of the language — letting you write `actor`, `receive`, `send`, and `send_all` directly, then swap transport semantics and network faults (`drop`, `duplicate`, `reorder`, `crash`) per `model` without rewriting your protocol.',
    'The rest of 0.19.0 makes every verification workflow self-contained and sharper: **`spock prove`** and **`spock check --symbolic`** now run on a built-in pure-Rust SMT solver with zero external `z3` install, Apple Silicon GPUs check full **LTL liveness and fairness**, tighter type-directed packing cuts peak RAM by **33%** on Slush while opt-in **`--auto-symmetry`** collapses symmetric state spaces — every optimization formally proved sound in **46 Lean 4 theorems** (`0 sorry`). Rounding out the release are two-way `.spock` ↔ TLA+/Quint export, SHA-256 verified **`spock upgrade`**, stricter trace validation gates and witness generation, in-process **`runtime = bunkerd`**, zero-dependency C/C++/Zig SDKs, an interactive MCP REPL, and multi-file `TraceSession` support in `spock_wasm`.',
    'If you already have Spock installed, you can upgrade to 0.19.0 with:',
  ],
  installCmd: 'curl -fsSL https://spocklang.dev/install.sh | sh',
  sections: [
    {
      id: 'actors',
      heading: 'Write distributed protocols like protocols with first-class actors',
      blocks: [
        {
          kind: 'p',
          text: 'Distributed systems are naturally built out of independent processes exchanging messages — not global maps mutated inside one giant `next` action. RFD0026 adds contextual **`actor`**, **`loop`**, **`done`**, **`receive`**, **`send`**, **`send_all`**, and **`&self`** syntax so your spec reads directly like the protocol you’re designing.',
        },
        {
          kind: 'p',
          text: 'Each actor owns its local state and handlers, and Spock derives its message interface structurally from its `receive` arms. Even better, network assumptions stay cleanly separated from protocol logic: in your `model`, you choose mailbox ordering, multiplicity, durability, capacity (`Cap(N)`), and declarative faults (`drop`, `duplicate`, `reorder`, `crash`) — letting you check the exact same actors under BEAM-style mailboxes, lossy TCP, or durable crash-recovery.',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'Write the actor once, then verify it across different mailbox and fault models',
          code: `actor TM(TMState) {
    init() { TMState { phase: Collecting, prepared: {} } }
    done(self) { self.phase == Committed || self.phase == Aborted }

    action commit(self) {
        require all rm: RM { rm in self.prepared };
        send_all(RM, Commit);
        TMState { ..self, phase: Committed }
    }

    loop(self) {
        any {
            receive {
                Prepared(rm: RM) => TMState { ..self, prepared: self.prepared | { rm } },
            },
            self.commit(),
        }
    }
}

model tcp_lossy {
    ..beam_process;
    mailbox = [Unordered, Ephemeral, RepeatsAllowed, Cap(3)];
    faults = [drop, duplicate];
    deadlock = false;
}

model durable_crash {
    ..beam_process;
    mailbox = [Ordered, Durable, RepeatsAllowed, Cap(3)];
    faults = [crash];
}`,
        },
        {
          kind: 'p',
          text: 'Because actors lower cleanly into standard Spock models, everything already works on them on day one: CPU checking, Metal/CUDA GPU checking, `spock prove`, `spock trace`, `spock test`, `spock lint`, and updated Tree-sitter, Neovim, VS Code, and web highlighters.',
        },
      ],
    },
    {
      id: 'native-smt',
      heading: 'Prove properties out of the box — no external Z3 required',
      blocks: [
        {
          kind: 'p',
          text: 'Until now, checking finite models with `spock check` needed nothing beyond the `spock` binary, but running unbounded inductive proofs (`spock prove`) or bounded symbolic checks (`--symbolic`) meant installing `z3` or `cvc5` first — an awkward extra step on fresh laptops, CI runners, and agent sandboxes.',
        },
        {
          kind: 'p',
          text: 'In 0.19.0, Spock ships its own built-in, pure-Rust **CDCL(T) SMT solver** as the default backend. You install one binary and get both explicit checking and unbounded proofs immediately across the entire language — integers, naturals, fixed-width machine integers (`u8..u64`, `i8..i64`), IEEE-754 floats, strings, sequences, sets, maps, algebraic data types, and quantifiers — with content-addressed proof caching and verified proof certificates.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Run unbounded proofs and symbolic bug finding with zero external setup',
          code: `$ spock prove spec/tcommit.spock --model unbounded
$ spock check spec/protocol.spock --model any_n --symbolic --depth 8

# Want an independent second opinion? External solvers still work too:
$ spock prove spec/tcommit.spock --solver z3`,
        },
      ],
    },
    {
      id: 'gpu-liveness',
      heading: 'Check liveness on Apple Silicon GPUs — not just safety',
      blocks: [
        {
          kind: 'p',
          text: 'Safety invariants tell you nothing bad happened; liveness properties tell you something *good* eventually happens — a consensus round terminates, a lock is eventually granted, a message is eventually delivered. Until 0.19.0, checking liveness meant dropping back to CPU.',
        },
        {
          kind: 'p',
          text: 'Spock 0.19.0 adds a native **Metal GPU LTL liveness engine**. Full state-graph recording, SCC decomposition, weak and strong fairness, and cycle detection all run directly on Apple Silicon — replaying any counterexample on CPU so you still get the exact shortest concrete lasso trace. On `cf1s_folklore` (4 nodes), GPU liveness now finishes in **0.25 s** median.',
        },
        {
          kind: 'p',
          text: 'More real-world specs stay on the GPU too: **`Nat`** and **fixed-width integers (`u8..u64`, `i8..i64`)** now lower natively on GPU, and tighter numeric and enum packing fit larger exact state spaces comfortably inside unified memory.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Verify both invariants and temporal liveness directly on Apple Silicon Metal',
          code: `$ spock check spec/cf1s_folklore.spock --gpu`,
        },
      ],
    },
    {
      id: 'type-directed-lean',
      heading: '33% less memory, automatic symmetry, and 46 Lean 4 proofs',
      blocks: [
        {
          kind: 'p',
          text: 'Static types don’t just catch typos before a run starts — they tell Spock’s compiler the exact shape and range of every field in your state. In 0.19.0, the CPU engine uses that information to store exact states far more compactly and eliminate redundant work:',
        },
        {
          kind: 'bullets',
          items: [
            '*Tighter exact state storage:* compact bitset representations for small sets and enums plus denser state packing cut **peak RAM by 33%** on Slush while keeping 100% exact state exploration.',
            '*Opt-in automatic symmetry (`--auto-symmetry`):* when your model uses symmetric IDs like `Node` or `Client`, pass `--auto-symmetry` to detect interchangeable atom types automatically and collapse equivalent states without hand-annotating symmetry sets.',
            '*Mechanized soundness in Lean 4:* every new CPU and GPU layout and reduction optimization is backed by **46 Lean 4 theorems** (`0 sorry`), verified on every commit in CI so speedups never trade away correctness.',
          ],
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Collapse symmetric node permutations automatically when exploring large models',
          code: `$ spock check spec/slush.spock --auto-symmetry`,
        },
      ],
    },
    {
      id: 'migrate-upgrade',
      heading: 'Share specs back to TLA+ or Quint, and upgrade in one command',
      blocks: [
        {
          kind: 'p',
          text: 'Adoption works best when you’re never locked in. **`spock migrate`** is now two-way: alongside importing `.tla` and `.qnt` files into Spock, you can export a `.spock` model back to **TLA+** (`.tla` + `.cfg`) or **Quint** (`.qnt`) — handy when collaborating with teams running TLC or Apalache, or cross-checking a protocol in another tool.',
        },
        {
          kind: 'p',
          text: 'Keeping your local CLI up to date is a single command now too. **`spock upgrade`** checks GitHub Releases, verifies the download against `SHA256SUMS.txt`, and atomically replaces the binary in place (`--check`, `--version`, `--force`, `--json`).',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Export .spock models to TLA+ or Quint, and self-upgrade with SHA-256 verification',
          code: `$ spock migrate spec/two_phase.spock --to tla -o TwoPhase.tla
$ spock migrate spec/two_phase.spock --to quint -o two_phase.qnt
$ spock upgrade --check`,
        },
      ],
    },
    {
      id: 'trace-validation',
      heading: 'Make green trace checks mean what you think they mean',
      blocks: [
        {
          kind: 'p',
          text: 'Trace validation catches real bugs when your implementation diverges from your spec — but a naive trace check can still go green for the wrong reasons: a crashed test that wrote half a log, a step that silently dropped fields, or a stretch of unbounded `hidden` transitions papered over between two events. 0.19.0 gives you crisp gates to close those blind spots, plus better ways to synthesize test inputs from your model:',
        },
        {
          kind: 'bullets',
          items: [
            '*Catch truncated logs and drift:* `--complete` requires an explicit trailing `{"end": true}` marker, `--require-terminal` requires surviving final states to satisfy `terminal`, and `--max-hidden <N>` caps how many unlogged `hidden` steps may bridge two events.',
            '*Validate every state & whole suites:* enforce field presence on every step (`--require-all-fields-every-state`, `--require-fields-every-state`), project traces on the fly (`--observe-fields`) without rewriting files, and pass multiple trace files to gate combined coverage across a whole test suite.',
            '*Generate targeted witnesses:* `spock trace gen` adds `--goal` witness enumeration, `--project` shortest-path corpora, and `--inputs-only` output so you can turn interesting spec states directly into test cases.',
            '*Clearer write diagnostics:* engine reports now explain unwitnessed write mutations and undefined-behavior traps directly instead of leaving you guessing.',
          ],
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Gate a test suite’s traces strictly and synthesize minimal witness inputs from a model',
          code: `$ spock trace spec/ledger.spock traces/*.ndjson --max-hidden 2 --require-terminal --complete
$ spock trace gen spec/ledger.spock --goal State::settled --inputs-only`,
        },
      ],
    },
    {
      id: 'runtimes-and-agents',
      heading: 'Faster test targets across Bun, C, C++, Zig, browsers, and MCP',
      blocks: [
        {
          kind: 'p',
          text: 'Connecting real implementations — and coding agents — to your models is faster and reaches more stacks in 0.19.0:',
        },
        {
          kind: 'bullets',
          items: [
            '*In-process `runtime = bunkerd`:* run TypeScript and JavaScript deterministic simulation targets in-process for much lower per-seed overhead, alongside a hardened `spock-dst-wasm` simulation host.',
            '*Zero-dependency C11, C++20, and Zig SDKs:* write deterministic WASI simulation, trace, and drive targets directly in systems languages with drop-in headers and packages under `plugins/`.',
            '*Interactive MCP REPL:* coding agents using `spock mcp` (backed by `spock daemon`) can now step through models interactively to inspect reachable states and test hypotheses before editing code.',
            '*Richer `spock_wasm` for browsers and Workers:* pass multi-file specs via `options.files`, drive stateful traces incrementally with `TraceSession` (including frontier reopen), and tune per-check Worker budgets.',
          ],
        },
      ],
    },
    {
      id: 'upgrading',
      heading: 'Upgrading to 0.19.0',
      blocks: [
        {
          kind: 'p',
          text: 'Install or upgrade with the shell installer, Cargo, or npm — and once you’re on 0.19.0, future releases are just `spock upgrade`:',
        },
        {
          kind: 'code',
          lang: 'terminal',
          code: `# Shell installer
$ curl -fsSL https://spocklang.dev/install.sh | sh

# Once on 0.19.0+, upgrade directly from the CLI
$ spock upgrade

# Cargo
$ cargo install --locked spock-cli --version 0.19.0

# npm
$ npm install -D spock-cli@0.19.0`,
        },
        {
          kind: 'links',
          items: [
            { label: 'Explore the interactive /benchmarks matrix', href: '/benchmarks' },
            { label: 'Read the full install & workflow guide', href: '/install.md' },
            { label: 'Browse v0.19.0 on GitHub', href: 'https://github.com/leostera/spock/releases/tag/v0.19.0' },
          ],
        },
      ],
    },
  ],
};
