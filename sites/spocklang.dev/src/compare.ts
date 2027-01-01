/**
 * /compare, /compare/tla, /compare/quint, /compare/lemmascript —
 * Deep, honest architectural and modeling comparisons between Spock and
 * TLA+ (TLC, warpspec, everystate, manyan), Quint, and LemmaScript.
 */
import { highlight } from './highlight.ts';
import { esc } from './html.ts';
import { pageHero, pageShell } from './ui.ts';

type CompareSlug = 'index' | 'tla' | 'quint' | 'lemmascript';

function shell(opts: {
  slug: CompareSlug;
  title: string;
  description: string;
  heading: string;
  lede: string;
  body: string;
}): string {
  const pill = (slug: CompareSlug, href: string, label: string): string =>
    `<a class="cmp-pill${opts.slug === slug ? ' is-active' : ''}" href="${href}"${opts.slug === slug ? ' aria-current="page"' : ''}>${esc(label)}</a>`;

  const url =
    opts.slug === 'index'
      ? 'https://spocklang.dev/compare'
      : `https://spocklang.dev/compare/${opts.slug}`;
  return pageShell({
    active: 'learn',
    title: `${opts.title} — spock`,
    ogUrl: url,
    description: opts.description,
    body: `${pageHero({
      id: 'compare-title',
      title: opts.heading,
      ledeHtml: opts.lede,
      subnavHtml: `<nav class="cmp-subnav" aria-label="Comparisons">
        ${pill('index', '/compare', 'Overview')}
        ${pill('tla', '/compare/tla', 'vs TLA+')}
        ${pill('quint', '/compare/quint', 'vs Quint')}
        ${pill('lemmascript', '/compare/lemmascript', 'vs LemmaScript')}
      </nav>`,
    })}\n\n${opts.body}`,
  });
}

const SPOCK_2PC = `type RM;
type RMState =
  | Working | Prepared | Committed | Aborted
type TMState =
  | Init | Done { committed: Bool }
type Message =
  | PreparedMsg { rm: RM } | Commit | Abort

struct State {
    rm_state: Map<RM, RMState>,
    tm_state: TMState,
    tm_prepared: Set<RM>,
    msgs: Set<Message>,
}

impl State {
    action tm_commit(self) -> State {
        require self.tm_state == Init
            && all rm: RM { rm in self.tm_prepared };
        Self {
            ..self,
            tm_state: Done { committed: true },
            msgs: self.msgs | {Commit},
        }
    }
}`;

const TLA_2PC = `VARIABLES rmState, tmState, tmPrepared, msgs

TypeOK ==
  /\\ rmState \\in [RM -> {"working", "prepared",
                         "committed", "aborted"}]
  /\\ tmState \\in {"init", "committed", "aborted"}
  /\\ tmPrepared \\subseteq RM
  /\\ msgs \\subseteq [type: {"Prepared"}, rm: RM]
                    \\cup [type: {"Commit", "Abort"}]

TMCommit ==
  /\\ tmState = "init"
  /\\ tmPrepared = RM
  /\\ tmState' = "committed"
  /\\ msgs' = msgs \\cup {[type |-> "Commit"]}
  /\\ UNCHANGED <<rmState, tmPrepared>>`;

const QUINT_2PC = `type RM = str
type RMState = Working | Prepared | Committed | Aborted
type TMState = Init | Done(bool)
type Message = PreparedMsg(RM) | Commit | Abort

var rmState: RM -> RMState
var tmState: TMState
var tmPrepared: Set[RM]
var msgs: Set[Message]

action tmCommit: bool = all {
  tmState == Init,
  tmPrepared == RMs,
  tmState' = Done(true),
  msgs' = msgs.union(Set(Commit)),
  rmState' = rmState,
  tmPrepared' = tmPrepared,
}`;

const LEMMASCRIPT_CODE = `//@ requires len(xs) > 0
//@ ensures result == max(xs)
function findMax(xs: number[]): number {
  let best = xs[0];
  let i = 1;
  //@ invariant 1 <= i <= len(xs)
  //@ invariant best == max(xs[0..i])
  while (i < xs.length) {
    if (xs[i] > best) best = xs[i];
    i += 1;
  }
  return best;
}`;

const SPOCK_TRACE_CODE = `// 1. Model the protocol once, prove for any N
invariant consistent(self) {
    all r1: RM, r2: RM {
        !(self.rm_state[r1] == Committed && self.rm_state[r2] == Aborted)
    }
}

// 2. Check live traces from TypeScript, Rust, Go, Python, Elixir...
//    vitest-spock / tear-spock / spock_trace -> spock trace`;

export function compareIndexPage(): string {
  const body = `
  <section class="subpage-band" aria-label="Comparison guides">
    <div class="container">
      <div class="cmp-card-grid">
        <a class="cmp-index-card" href="/compare/tla">
          <span class="cmp-index-kicker">Language &amp; Ecosystem</span>
          <h2>Spock vs TLA+</h2>
          <p>Covers TLA+ modeling and every major TLA+ checker — <strong>TLC</strong>, <strong>warpspec</strong>, <strong>everystate</strong>, <strong>manyan</strong>, and <strong>TLAPS</strong>: untyped sets vs static types, <code>UNCHANGED</code> footguns, logics, and measured speed.</p>
          <span class="cmp-index-cta">Read comparison →</span>
        </a>

        <a class="cmp-index-card" href="/compare/quint">
          <span class="cmp-index-kicker">Typed TLA-Family</span>
          <h2>Spock vs Quint</h2>
          <p>Two statically typed successors to TLA+: syntax, Rust/Apalache/TLC execution vs native CPU JIT + Metal/CUDA GPU, unbounded inductive proofs, extra temporal logics, and MBT workflows.</p>
          <span class="cmp-index-cta">Read comparison →</span>
        </a>

        <a class="cmp-index-card" href="/compare/lemmascript">
          <span class="cmp-index-kicker">Protocol vs Code Proofs</span>
          <h2>Spock vs LemmaScript</h2>
          <p>Protocol-level temporal model checking and trace conformance vs TypeScript-level deductive proofs via Dafny and Lean 4 — how they differ and how they compose.</p>
          <span class="cmp-index-cta">Read comparison →</span>
        </a>
      </div>
    </div>
  </section>`;

  return shell({
    slug: 'index',
    title: 'Compare',
    description:
      'Detailed technical comparisons between Spock and TLA+ (TLC, warpspec, everystate, manyan), Quint, and LemmaScript.',
    heading: 'Compare Spock',
    lede: 'Honest, side-by-side engineering comparisons covering language ergonomics, temporal logics, proof backends, execution speed, and when to reach for each tool.',
    body,
  });
}

export function compareTlaPage(): string {
  const body = `
  <section class="subpage-band" aria-labelledby="tla-modeling">
    <div class="container cmp-article">
      <h2 id="tla-modeling">1. Modeling in TLA+ vs Spock</h2>
      <p>
        Spock is directly descended from Leslie Lamport’s Temporal Logic of Actions. Almost every protocol in <code>tlaplus/Examples</code> translates cleanly to Spock — in fact, Spock’s conformance oracle checks <strong>179 ported specs</strong> against TLC and everystate on every release.
      </p>
      <p>
        The biggest day-to-day difference is what the language checks <em>before</em> exploration starts. TLA+ is deliberately untyped: everything is a ZFC set, so every spec begins with a hand-written <code>TypeOK</code> invariant that TLC re-evaluates on every state, and every action must manually list every untouched variable in <code>UNCHANGED &lt;&lt;...&gt;&gt;</code>. Forget one variable and you introduce a subtle stuttering or unconstrained-next-state bug.
      </p>
      <p>
        Spock replaces <code>TypeOK</code> with a static type system mechanized in Lean 4, and replaces <code>UNCHANGED</code> tuples with functional struct update syntax (<code>Self { ..self, ... }</code>). Variant matching is exhaustive, <code>Nat</code> is distinct from <code>Int</code> (negative values fail loudly instead of silently wrapping or slipping past guards), and records cannot accidentally gain misspelled fields.
      </p>

      <div class="cmp-split">
        <figure class="code-card">
          <figcaption>TwoPhase.tla (TLA+)</figcaption>
          <pre><code>${highlight(TLA_2PC, 'tla')}</code></pre>
        </figure>
        <figure class="code-card">
          <figcaption>two_phase.spock (Spock)</figcaption>
          <pre><code>${highlight(SPOCK_2PC, 'spock')}</code></pre>
        </figure>
      </div>
    </div>
  </section>

  <section class="subpage-band subpage-band-tinted" aria-labelledby="tla-engines">
    <div class="container cmp-article">
      <h2 id="tla-engines">2. One language vs the TLA+ checker ecosystem</h2>
      <p>
        Because TLA+ is a long-standing specification standard, several checkers now execute <code>.tla</code> files. Each makes a different tradeoff — and all of them inherit TLA+’s untyped semantics, meaning they must carry runtime value tags or restrict the language subset to compile fast. The times below are same-host (Apple M4 Pro, 12 workers); see <a class="inline-link" href="/benchmarks">the benchmarks page</a> for both hosts.
      </p>
      <div class="table-card bm-wrap">
        <table class="data-table">
          <thead>
            <tr>
              <th scope="col">Checker</th>
              <th scope="col">Input</th>
              <th scope="col">Execution</th>
              <th scope="col">Strengths &amp; Tradeoffs</th>
            </tr>
          </thead>
          <tbody>
            <tr>
              <th scope="row">TLC</th>
              <td>TLA+</td>
              <td>JVM explicit-state</td>
              <td>The gold-standard reference oracle for 25+ years; full LTL + fairness; slow on multi-million-state models (31.1 s on TwoPhase 9 RMs) and uses lossy 64-bit fingerprints by default.</td>
            </tr>
            <tr>
              <th scope="row">warpspec</th>
              <td>TLA+</td>
              <td>Native CPU + Metal GPU</td>
              <td>Blazing-fast compiled GPU checker for safety/invariants on TLA+ specs (187 ms on TwoPhase 9 RMs, 88.3 s on 562M LamportMutex); no liveness/fairness, no unbounded proofs, no trace checking.</td>
            </tr>
            <tr>
              <th scope="row">everystate</th>
              <td>TLA+</td>
              <td>Rust native + WASM</td>
              <td>Clean Rust TLA+ checker with liveness, browser WASM, and <code>conform</code> trace validation; 2–176× slower than Spock on large finite models (2.20 s on TwoPhase 9 RMs, 11.9 s on TCommit 14 RMs).</td>
            </tr>
            <tr>
              <th scope="row">manyan</th>
              <td>TLA+</td>
              <td>Go native + C JIT</td>
              <td>Fast multi-process Go TLA+ checker with optional C JIT (<code>-jit</code>), bounded <code>-symbolic</code> mode, and trace/MBT tools; 1.4–140× slower than Spock on large finite models (4.38 s on TwoPhase 9 RMs, 2.27 s on TCommit 14 RMs).</td>
            </tr>
            <tr>
              <th scope="row">Spock</th>
              <td>Typed <code>.spock</code></td>
              <td>CPU JIT + Metal/CUDA GPU + WASM + SMT/EPR</td>
              <td>Static types enable packed exact-state bit representations (zero lossy fingerprints), dense atomic GPU bitmaps, formally proved COI/POR reductions, and direct SMT/EPR translation — <strong>129 ms</strong> on TwoPhase 9 RMs, <strong>22.5 s</strong> on 562M LamportMutex, plus unbounded proofs in milliseconds.</td>
            </tr>
          </tbody>
        </table>
      </div>
      <p class="cmp-link-note">See every measured rubric side-by-side on the <a class="inline-link" href="/benchmarks">Benchmarks matrix →</a></p>
    </div>
  </section>

  <section class="subpage-band" aria-labelledby="tla-logics">
    <div class="container cmp-article">
      <h2 id="tla-logics">3. Logics and verification modes</h2>
      <p>
        TLA+ shines at safety invariants, linear temporal logic with weak/strong fairness (<code>WF</code>/<code>SF</code>), and refinement mappings, with TLAPS available when you are ready to write interactive hierarchical proofs by hand.
      </p>
      <p>
        Spock supports all of those — safety, LTL with fairness, and stuttering refinement — and also checks the TLA+ behavioral operators that <strong>TLC, Apalache, Quint, WarpSpec, and Everystate all refuse</strong>, plus four additional property families that require awkward ghost-variable encodings or external tools in TLA+:
      </p>
      <div class="table-card bm-wrap">
        <table class="data-table">
          <thead>
            <tr>
              <th scope="col">TLA+ Behavioral Operator</th>
              <th scope="col">Spock</th>
              <th scope="col">TLC</th>
              <th scope="col">Apalache</th>
              <th scope="col">Quint</th>
              <th scope="col">WarpSpec</th>
              <th scope="col">Everystate</th>
            </tr>
          </thead>
          <tbody>
            <tr>
              <th scope="row">Assume–guarantee <code>guarantees</code> (<code>-+-&gt;</code>)</th>
              <td><strong>Yes</strong> (CPU/VM/SMT)</td>
              <td>No</td>
              <td>No</td>
              <td>No</td>
              <td>No</td>
              <td>No</td>
            </tr>
            <tr>
              <th scope="row">Temporal hiding <code>exists_var</code> / <code>forall_var</code> (<code>\\EE</code>/<code>\\AA</code>) &amp; <code>refines ... hiding</code></th>
              <td><strong>Yes</strong> (CPU/VM/SMT)</td>
              <td>No</td>
              <td>No</td>
              <td>No</td>
              <td>No</td>
              <td>No</td>
            </tr>
          </tbody>
        </table>
      </div>
      <ul class="cmp-list">
        <li><strong>Assume–guarantee (<code>guarantees(F, G)</code>, TLA+ <code>-+-&gt;</code>):</strong> verify circular open-system contracts without vacuous simultaneous failures, via a 1-bit monitor for safety (Phase 1) and safety-closure powerset DFAs for general LTL (Phase 2), plus native SMT <code>prove</code> and <code>--symbolic</code>.</li>
        <li><strong>Temporal hiding (<code>exists_var</code> / <code>forall_var</code>, TLA+ <code>\\EE</code> / <code>\\AA</code> &amp; <code>refines ... hiding</code>):</strong> check history, stuttering, and Abadi–Lamport prophecy refinements without polluting <code>State</code> — using stuttering-closed belief-set tracking (Phase 1), Miyano–Hayashi &amp; Kupferman–Vardi Büchi complementation for liveness and abstract fairness (Phase 2), and <code>S × T</code> product checking for <code>forall_var</code>. Proved sound and complete in <strong>100+ Lean 4 theorems</strong> (<code>0 sorry</code>) in <code>TemporalOps.lean</code>.</li>
        <li><strong>Past time (<code>once</code>, <code>since</code>, <code>previously</code>):</strong> assert history directly (“every commit was preceded by all votes”) without polluting the state vector with manual ghost flags.</li>
        <li><strong>Step-bounded temporal (<code>within(k)</code>):</strong> bound recovery deadlines natively without adding clock variables that multiply the state space.</li>
        <li><strong>Branching time (<code>CTL ∖ X</code>):</strong> check recoverability (<code>AG EF healthy</code>) and inevitable recovery (<code>AF</code>), which LTL cannot express.</li>
        <li><strong>Qualitative MDP probability (<code>random x in S</code>):</strong> verify randomized protocols like consensus coin flips with <code>almost_surely</code> (probability 1 under adversarial schedulers) directly in the engine.</li>
        <li><strong>Automatic unbounded proofs (<code>spock prove</code>):</strong> discharge inductive invariants for <em>any N</em> via a built-in pure-Rust EPR + native SMT solver (optional Z3/cvc5 cross-checking) without writing manual TLAPS proof scripts — with content-addressed per-VC caching.</li>
      </ul>
    </div>
  </section>

  <section class="subpage-band subpage-band-tinted" aria-labelledby="tla-when">
    <div class="container cmp-article">
      <h2 id="tla-when">4. When to choose which</h2>
      <div class="cmp-verdict">
        <div class="cmp-verdict-box">
          <h3>Choose TLA+ when…</h3>
          <ul>
            <li>Your organization already maintains a large library of <code>.tla</code> specs or relies on interactive TLAPS proofs for non-EPR mathematical theorems.</li>
            <li>You need exact compatibility with existing TLA+ Toolbox / PlusCal workflows and decades of published TLA+ textbooks.</li>
          </ul>
        </div>
        <div class="cmp-verdict-box is-spock">
          <h3>Choose Spock when…</h3>
          <ul>
            <li>You want static types, modern syntax, instant feedback (sub-second checks on 10M+ states, GPU scaling to 500M+), and zero lossy-fingerprint risk.</li>
            <li>You want one tool covering finite checking, unbounded <code>any N</code> SMT proofs, past/bounded/branching/probabilistic properties, and live trace conformance across 10+ languages.</li>
          </ul>
        </div>
      </div>
    </div>
  </section>`;

  return shell({
    slug: 'tla',
    title: 'Spock vs TLA+ (TLC, warpspec, everystate, manyan)',
    description:
      'Detailed comparison of Spock vs TLA+ and its checker ecosystem (TLC, warpspec, everystate, manyan, TLAPS): typing, modeling ergonomics, logics, and measured speed.',
    heading: 'Spock vs TLA+',
    lede: 'Comparing Spock against TLA+ and every major checker in its ecosystem — <strong>TLC</strong>, <strong>warpspec</strong>, <strong>everystate</strong>, <strong>manyan</strong>, and <strong>TLAPS</strong>.',
    body,
  });
}

export function compareQuintPage(): string {
  const body = `
  <section class="subpage-band" aria-labelledby="quint-shared">
    <div class="container cmp-article">
      <h2 id="quint-shared">1. Shared goals, different architecture</h2>
      <p>
        <strong>Quint</strong> (from Informal Systems) and <strong>Spock</strong> start from the same diagnosis: TLA+’s underlying math is extraordinary, but untyped ASCII math notation and slow feedback loops keep engineers from using formal methods every day. Both give you a statically typed, readable, modern syntax over TLA semantics.
      </p>
      <p>
        Where they diverge sharply is the <strong>verification engine and logic stack</strong>. Quint compiles specs to an intermediate representation executed by a randomized Rust simulator (<code>quint run</code>), delegates symbolic bounded model checking to <strong>Apalache</strong> (JVM/Z3), or delegates exhaustive checking to <strong>TLC</strong> (JVM). Spock compiles directly to a unified native stack: a Cranelift/native JIT CPU checker, Metal and CUDA GPU kernels, a WebAssembly engine for the browser, and a built-in SMT/EPR inductive prover — with zero JVM dependency.
      </p>

      <div class="cmp-split">
        <figure class="code-card">
          <figcaption>two_phase.qnt (Quint)</figcaption>
          <pre><code>${highlight(QUINT_2PC, 'quint')}</code></pre>
        </figure>
        <figure class="code-card">
          <figcaption>two_phase.spock (Spock)</figcaption>
          <pre><code>${highlight(SPOCK_2PC, 'spock')}</code></pre>
        </figure>
      </div>
    </div>
  </section>

  <section class="subpage-band subpage-band-tinted" aria-labelledby="quint-speed">
    <div class="container cmp-article">
      <h2 id="quint-speed">2. Exhaustive speed &amp; unbounded proofs</h2>
      <p>
        Quint’s Rust simulator (<code>quint run</code>) is great for fast randomized bug hunting, but when you need <em>exhaustive</em> verification over every reachable state, Quint shells out to TLC or Apalache. Because Spock compiles typed specs straight to packed bit-vectors on CPU and GPU, exhaustive checking finishes orders of magnitude faster on identical models (Apple M4 Pro, 12 workers):
      </p>
      <div class="table-card bm-wrap">
        <table class="data-table">
          <thead>
            <tr>
              <th scope="col">Model</th>
              <th scope="col">Exact states</th>
              <th scope="col">Spock</th>
              <th scope="col">Quint (TLC backend)</th>
              <th scope="col">Speedup</th>
            </tr>
          </thead>
          <tbody>
            <tr>
              <th scope="row">TwoPhase (9 RMs)</th>
              <td>10,340,352</td>
              <td><strong>129 ms</strong></td>
              <td>62.8 s</td>
              <td><strong>487×</strong></td>
            </tr>
            <tr>
              <th scope="row">TCommit (14 RMs)</th>
              <td>4,799,352</td>
              <td><strong>92 ms</strong></td>
              <td>20.4 s</td>
              <td><strong>221×</strong></td>
            </tr>
            <tr>
              <th scope="row">ReadersWriters (4)</th>
              <td>2,192,020</td>
              <td><strong>76 ms</strong></td>
              <td>12.9 s</td>
              <td><strong>171×</strong></td>
            </tr>
            <tr>
              <th scope="row">EWD426 TokenRing (7)</th>
              <td>823,543</td>
              <td><strong>99 ms</strong></td>
              <td>17.5 s</td>
              <td><strong>176×</strong></td>
            </tr>
          </tbody>
        </table>
      </div>
      <p>
        Beyond finite bounds, Quint’s Apalache backend checks up to a bounded step depth (<code>--max-steps</code>) for fixed finite parameters. Spock additionally ships <code>spock prove</code>, which generates inductive verification conditions and discharges them via a built-in pure-Rust EPR + native SMT solver (with optional Z3/cvc5 cross-checking) for <strong>any N</strong> — proving properties hold for 3 nodes, 100 nodes, or a million nodes in milliseconds.
      </p>
    </div>
  </section>

  <section class="subpage-band" aria-labelledby="quint-mbt">
    <div class="container cmp-article">
      <h2 id="quint-mbt">3. Logics, MBT, and mechanized soundness</h2>
      <ul class="cmp-list">
        <li><strong>Temporal &amp; probabilistic logics:</strong> Quint focuses on state invariants and temporal properties via Apalache — neither Quint nor Apalache nor TLC supports assume–guarantee (<code>-+-&gt;</code>) or temporal hiding (<code>\\EE</code>/<code>\\AA</code>). Spock natively supports LTL + WF/SF fairness, <code>guarantees(F, G)</code> (<code>-+-&gt;</code>), <code>exists_var</code> / <code>forall_var</code> (<code>\\EE</code>/<code>\\AA</code>) &amp; <code>refines ... hiding</code>, past-time (<code>once</code>, <code>since</code>), step-bounded <code>within(k)</code>, branching <code>CTL ∖ X</code> (<code>AG EF</code>), and qualitative MDP probability (<code>random</code> + <code>almost_surely</code>).</li>
        <li><strong>Model-based testing &amp; trace checking:</strong> Quint has an excellent ITF trace ecosystem and <code>quint-connect</code> for Rust/Go/TS MBT. Spock ships first-class trace and MBT packages across 10+ ecosystems (<code>vitest-spock</code>, <code>tear-spock</code>, Rust <code>spock_trace</code> with <code>turmoil</code>, plus Go, Python, Ruby, Elixir, Gleam, Swift, Kotlin, and C#).</li>
        <li><strong>Mechanized meta-theory:</strong> Spock’s core type system, COI/POR reductions, symmetry, refinement, branching, qualitative probability, and Phase 1 &amp; Phase 2 assume–guarantee and temporal hiding constructions (<strong>100+ theorems in <code>TemporalOps.lean</code></strong>) are mechanized in <strong>34,000+ lines of Lean 4</strong> with <code>0 sorry</code> (<a class="inline-link" href="/research">read the papers →</a>).</li>
      </ul>
    </div>
  </section>

  <section class="subpage-band subpage-band-tinted" aria-labelledby="quint-when">
    <div class="container cmp-article">
      <h2 id="quint-when">4. When to choose which</h2>
      <div class="cmp-verdict">
        <div class="cmp-verdict-box">
          <h3>Choose Quint when…</h3>
          <ul>
            <li>You want Quint’s interactive REPL, fast randomized simulation (<code>quint run</code>) for huge state spaces, or tight integration with Apalache and the Cosmos/ITF toolchain.</li>
            <li>Your team already uses <code>quint-connect</code> or pairs Quint with LemmaScript via <code>lemmascript-quint</code>.</li>
          </ul>
        </div>
        <div class="cmp-verdict-box is-spock">
          <h3>Choose Spock when…</h3>
          <ul>
            <li>You want exhaustive CPU + GPU model checking in milliseconds (with no JVM), unbounded <code>any N</code> inductive proofs, or past/bounded/branching/probabilistic temporal properties.</li>
            <li>You want a single static binary with built-in LSP, browser WASM playground, and drop-in trace validation for Vitest, Tear, Rust/turmoil, and 10+ runtimes.</li>
          </ul>
        </div>
      </div>
    </div>
  </section>`;

  return shell({
    slug: 'quint',
    title: 'Spock vs Quint',
    description:
      'Engineering comparison between Spock and Quint: typed TLA syntax, native CPU/GPU vs Apalache/TLC execution, unbounded inductive proofs, logics, and MBT.',
    heading: 'Spock vs Quint',
    lede: 'Two statically typed successors to TLA+: comparing syntax, exhaustive CPU/GPU speed, unbounded proofs, temporal logics, and model-based testing.',
    body,
  });
}

export function compareLemmaScriptPage(): string {
  const body = `
  <section class="subpage-band" aria-labelledby="ls-layers">
    <div class="container cmp-article">
      <h2 id="ls-layers">1. Protocol verification vs code-level verification</h2>
      <p>
        <strong>LemmaScript</strong> and <strong>Spock</strong> solve adjacent, complementary layers of the software correctness stack — understanding that boundary makes choosing (or combining!) them obvious.
      </p>
      <p>
        <strong>LemmaScript</strong> lets you annotate ordinary TypeScript functions with specification comments (<code>//@ requires</code>, <code>//@ ensures</code>, <code>//@ invariant</code>) and compiles them to <strong>Dafny</strong> or <strong>Lean 4 (Velvet 2)</strong> to mathematically prove that your TypeScript implementation satisfies its pre/postconditions and loop invariants. It verifies <em>code</em> directly.
      </p>
      <p>
        <strong>Spock</strong> verifies <em>concurrent and distributed systems</em> at the protocol and state-machine level: arbitrary message reorderings, crashes, retries, fairness, liveness, deadlocks, recoverability (<code>AG EF</code>), randomized schedulers (<code>almost_surely</code>), and unbounded <em>N</em>-node inductive invariants — and then checks your real implementation’s executions against the spec via trace conformance and model-based testing across 10+ languages (including TypeScript with <code>vitest-spock</code> and <code>tear-spock</code>).
      </p>

      <div class="cmp-split">
        <figure class="code-card">
          <figcaption>LemmaScript — verifying a TypeScript function</figcaption>
          <pre><code>${highlight(LEMMASCRIPT_CODE, 'lemmascript')}</code></pre>
        </figure>
        <figure class="code-card">
          <figcaption>Spock — verifying a distributed protocol + live traces</figcaption>
          <pre><code>${highlight(SPOCK_TRACE_CODE, 'spock')}</code></pre>
        </figure>
      </div>
    </div>
  </section>

  <section class="subpage-band subpage-band-tinted" aria-labelledby="ls-matrix">
    <div class="container cmp-article">
      <h2 id="ls-matrix">2. Side-by-side comparison</h2>
      <div class="table-card bm-wrap">
        <table class="data-table">
          <thead>
            <tr>
              <th scope="col">Dimension</th>
              <th scope="col">Spock</th>
              <th scope="col">LemmaScript</th>
            </tr>
          </thead>
          <tbody>
            <tr>
              <th scope="row">Primary target</th>
              <td>Distributed protocols, state machines, concurrent algorithms, and runtime traces</td>
              <td>TypeScript functions, data structures, and imperative algorithms</td>
            </tr>
            <tr>
              <th scope="row">Verification method</th>
              <td>Exhaustive CPU/GPU model checking + unbounded SMT/EPR proofs + trace conformance</td>
              <td>Deductive verification compiled to Dafny or Lean 4 (Velvet 2)</td>
            </tr>
            <tr>
              <th scope="row">Concurrency &amp; time</th>
              <td>Native nondeterminism, LTL + fairness, past time, <code>within(k)</code>, <code>CTL ∖ X</code>, MDP probability</td>
              <td>Sequential pre/postconditions &amp; loop invariants (pairs with Quint for protocol MBT)</td>
            </tr>
            <tr>
              <th scope="row">Counterexamples</th>
              <td>Shortest concrete multi-step execution trace pinpointing the exact bug</td>
              <td>Verifier failure on the failing assertion / postcondition</td>
            </tr>
            <tr>
              <th scope="row">Implementation languages</th>
              <td>Language-agnostic trace &amp; MBT checking (TS, Rust, Go, Python, Ruby, Elixir, Gleam, Swift, Kotlin, C#)</td>
              <td>TypeScript directly (zero separate spec file for function-level proofs)</td>
            </tr>
          </tbody>
        </table>
      </div>
    </div>
  </section>

  <section class="subpage-band" aria-labelledby="ls-together">
    <div class="container cmp-article">
      <h2 id="ls-together">3. Better together (and when to pick each)</h2>
      <p>
        Because Spock proves protocol-level concurrency invariants while LemmaScript proves function-level TypeScript correctness, they compose naturally: design and exhaustively verify your distributed protocol in Spock (catching race conditions, split-brain commits, and liveness bugs before writing code), prove tricky pure TypeScript helper functions in LemmaScript, and wire <code>vitest-spock</code> or <code>tear-spock</code> into CI so every test run validates real traces against the Spock model.
      </p>
      <div class="cmp-verdict">
        <div class="cmp-verdict-box">
          <h3>Choose LemmaScript when…</h3>
          <ul>
            <li>Your hardest bugs are inside pure or imperative TypeScript algorithms (parsers, math, accounting invariants, state transitions) and you want Dafny/Lean proofs attached directly to <code>.ts</code> source files.</li>
          </ul>
        </div>
        <div class="cmp-verdict-box is-spock">
          <h3>Choose Spock when…</h3>
          <ul>
            <li>Your hardest bugs come from concurrency, retries, crashes, network partitions, fairness, or multi-service interactions — or your services are written across Rust, Go, TypeScript, Python, or Elixir.</li>
          </ul>
        </div>
      </div>
    </div>
  </section>`;

  return shell({
    slug: 'lemmascript',
    title: 'Spock vs LemmaScript',
    description:
      'Detailed comparison of Spock vs LemmaScript: protocol-level temporal model checking and trace conformance vs TypeScript code-level deductive proofs via Dafny and Lean 4.',
    heading: 'Spock vs LemmaScript',
    lede: 'Protocol-level temporal model checking and unbounded system proofs vs TypeScript code-level deductive verification in Dafny and Lean 4.',
    body,
  });
}
