/**
 * /features — Human-first walkthrough of how Spock's language, temporal logics,
 * reductions, inductive proofs, GPU/CPU engines, and live trace checking work,
 * laid out in the same alternating left/right rhythm as the landing page.
 */
import { highlight } from './highlight.ts';
import { esc } from './html.ts';
import { EXAMPLES_CATALOGUE, EXAMPLES_VERSION, FEATURE_EXAMPLES, exampleSource } from './preview.ts';
import { pageHero, pageShell, sectionBand } from './ui.ts';

interface FeatureSection {
  readonly id: string;
  readonly navLabel: string;
  readonly tag: string;
  readonly title: string;
  readonly leadHtml: string;
  readonly howHtml: string;
  readonly file: string;
  readonly code: string;
  readonly note?: string;
}

const SECTIONS: readonly FeatureSection[] = [
  {
    id: 'types',
    navLabel: 'Type system',
    tag: 'Static typing',
    title: 'Types that catch spec bugs before you run the checker',
    leadHtml:
      'In untyped spec languages, a misspelled field or bad map lookup silently turns into nonsense at runtime. Spock checks your model up front with algebraic <code>struct</code>s, tagged <code>enum</code>s with exhaustive <code>match</code>, sets, maps, sequences, and traits.',
    howHtml:
      'Use unbounded <code>Int</code> and nonnegative <code>Nat</code> for mathematical quantities, or fixed-width <code>u8</code>–<code>u64</code> and <code>i8</code>–<code>i64</code> when machine arithmetic matters. Writing <code>wrapping_add</code> models real 8-bit wraparound, while out-of-bounds map keys fail loudly instead of returning arbitrary values.',
    file: 'sequence_window.spock',
    code: `struct Window {
    head: u8,
    tail: u8,
    pending: Set<u8>,
}

impl Window {
    action send(self) -> Window {
        let next_tail = self.tail.wrapping_add(1u8);
        require next_tail != self.head;
        Window {
            head: self.head,
            tail: next_tail,
            pending: self.pending.insert(self.tail),
        }
    }

    fn no_wrap_collision(self) -> Bool {
        !(self.head in self.pending) || self.head != self.tail
    }
}`,
  },
  {
    id: 'actions',
    navLabel: 'Actions',
    tag: 'State transitions',
    title: 'Describe every legal move — Spock explores them all',
    leadHtml:
      'Instead of hand-writing one test scenario at a time, you describe how your system can step forward as typed <code>action</code>s. A <code>require</code> line says when a move is allowed; <code>any { ... }</code> says any of these moves can happen next.',
    howHtml:
      'Starting from <code>init</code>, Spock explores every reachable interleaving, stores exact states (no hash-collision misses), catches deadlocks automatically, and prints the shortest trace to any broken invariant. Use <code>exists</code> and <code>all</code> in invariants, <code>enabled(Action)</code> to check readiness, and <code>symmetry</code> to fold identical nodes together.',
    file: 'two_phase.spock',
    code: `enum RmState { Working, Prepared, Committed, Aborted }

action prepare(self, rm: RM) -> State {
    require self.rm_state[rm] == RmState::Working;
    State {
        rm_state: self.rm_state.set(rm, RmState::Prepared),
        msgs: self.msgs.insert(Msg::Prepare(rm)),
        ..self
    }
}

action next(self) -> State {
    any {
        self.tm_commit(),
        self.tm_abort(),
        any rm: RM { self.prepare(rm), self.rm_decide(rm) },
    }
}

fn consistent(self) -> Bool {
    all r1: RM {
        all r2: RM {
            !(self.rm_state[r1] == RmState::Aborted
              && self.rm_state[r2] == RmState::Committed)
        }
    }
}`,
  },
  {
    id: 'ltl',
    navLabel: 'LTL & fairness',
    tag: 'Progress & liveness',
    title: 'Check that good things eventually happen, not just that bad things don’t',
    leadHtml:
      'Safety invariants catch corrupted state, but a system that freezes forever passes every safety check. Liveness properties like <code>leads_to</code>, <code>eventually</code>, and <code>always</code> verify that requests actually complete and waiting workers get their turn.',
    howHtml:
      'Real protocols only make progress if healthy processes actually get scheduled. Mark actions <code>weakly_fair</code> (if it stays ready, it eventually runs) or <code>strongly_fair</code> (if it keeps becoming ready, it eventually runs). If progress can still stall, Spock prints the exact repeating loop that traps it.',
    file: 'fair_lock.spock',
    code: `fn starvation_free(p: Proc) -> Temporal {
    leads_to(
        fn(s: State) { s.pc[p] == Pc::Waiting },
        fn(s: State) { s.pc[p] == Pc::Critical },
    )
}

model fair_mutex {
    init = State::init;
    next = State::next;
    invariants = [State::mutual_exclusion];
    fairness = [
        all p: Proc { weakly_fair(State::enter(p)) },
        all p: Proc { weakly_fair(State::exit(p)) },
    ];
    properties = [all p: Proc { State::starvation_free(p) }];
}`,
  },
  {
    id: 'assume-guarantee',
    navLabel: 'Assume–guarantee & hiding',
    tag: 'Compositional TLA+',
    title: 'Check assume–guarantee contracts and hidden-state refinements',
    leadHtml:
      'For decades, TLA+ had <code>-+-&gt;</code> (while-plus assume–guarantee) and <code>\\EE</code> / <code>\\AA</code> (temporal hiding for history, stuttering, and prophecy variables) — and TLC refused to check any of them. Spock checks all three exactly, across both explicit-state search and native SMT.',
    howHtml:
      'Use <code>guarantees(F, G)</code> for sound circular assume–guarantee contracts where <code>G</code> must hold at least one step longer than <code>F</code>. Use <code>exists_var x: T { ... }</code> (with <code>after(x)</code> for the hidden variable’s next value), <code>forall_var x: T { ... }</code>, or first-class <code>refines = [abs via State::as_abs hiding guess: Val]</code> to verify prophecy and history refinements — including abstract liveness and fairness — without polluting your concrete <code>State</code>.',
    file: 'prophecy_ag.spock',
    code: `// Circular assume-guarantee (Abadi-Lamport -+->):
fn mutual_contract() -> Temporal {
    guarantees(env_c(), sys_c()) && guarantees(sys_c(), env_c())
}

// Prophecy refinement (Lamport \\EE) without auxiliary fields on State:
fn prophecy_refines() -> Temporal {
    exists_var guess: Val {
        (fn(s: State) { s.out == None })
            && always(fn(s: State, next: State) {
                (s.out == None && next.out == Some(guess) && after(guess) == guess)
                    || (next.out == s.out && after(guess) == guess)
            })
    }
}

model handshake_and_refinement {
    type Val = {v1, v2, v3};
    init = State::init;
    next = State::next;
    properties = [mutual_contract, prophecy_refines];
    refines = [abs_choice via State::as_abs hiding guess: Val];
}`,
    note: 'Checked by spock check (CPU & WebAssembly, Phase 1 & Phase 2), spock prove, and --symbolic; 100+ theorems (0 sorry) in TypedTLA/TemporalOps.lean.',
  },
  {
    id: 'past',
    navLabel: 'Past time',
    tag: 'History rules',
    title: 'Ask what already happened — without threading flag fields everywhere',
    leadHtml:
      'Many real rules depend on history: “every published release was reviewed earlier on this run,” or “the artifact stayed frozen ever since review.” Normally you’d bolt extra boolean flags onto your state and hope no action forgets to update them.',
    howHtml:
      'Past-time operators — <code>once(P)</code>, <code>historically(P)</code>, <code>since(P, Q)</code>, and <code>prev_distinct(P)</code> — let you state those rules directly. Spock compiles a tiny internal monitor behind the scenes so your state stays clean and history can never drift out of sync.',
    file: 'signed_release.spock',
    code: `fn published(self) -> Bool { self.stage == Stage::Published }
fn reviewed(self) -> Bool  { self.stage == Stage::Reviewed }
fn frozen(self) -> Bool    { self.stage == Stage::Frozen }

fn reviewed_before_publish() -> Temporal {
    always(State::published ==> once(State::reviewed))
}

fn frozen_since_review() -> Temporal {
    always(State::published ==> since(State::frozen, State::reviewed))
}`,
    note: 'Checked by spock check (CPU & WebAssembly); proved stutter-invariant in TypedTLA/Past.lean.',
  },
  {
    id: 'bounded',
    navLabel: 'Bounded time',
    tag: 'Step deadlines',
    title: 'Put real step budgets on recovery and handoffs',
    leadHtml:
      '“Eventually” can hide a protocol that takes 40 round-trips when you expected two. Wrapping a temporal property in <code>within(k)</code> turns a vague promise into a concrete deadline: once a lease release is requested, it must finish within two state changes.',
    howHtml:
      '<code>within(k)</code> wraps <code>eventually</code>, <code>leads_to</code>, <code>possibly</code>, <code>inevitably</code>, and <code>possibly_fair</code>. It counts only real state changes — ignoring no-op stuttering steps — and evaluates directly without blowing up your state space with manual counters.',
    file: 'lease_deadline.spock',
    code: `fn lease_releases_quickly() -> Temporal {
    within(2) {
        leads_to(State::release_requested, State::released)
    }
}

fn can_recover_in_one() -> Temporal {
    within(1) { possibly(State::healthy) }
}`,
    note: 'Checked by spock check (CPU & WebAssembly); mechanized in TypedTLA/Bounded.lean.',
  },
  {
    id: 'branching',
    navLabel: 'Branching CTL',
    tag: 'Recoverability',
    title: 'Verify that you can always find a way back out of trouble',
    leadHtml:
      'Linear-time logic only asks what happens on <em>every</em> path, so it literally cannot express “no matter what failures happen, recovery is still possible.” If one bad interleaving wedges your system with no way home, you want to know.',
    howHtml:
      '<code>always(possibly(P))</code> checks that from <em>every</em> reachable state, a path back to <code>P</code> still exists. Together with <code>inevitably(P)</code>, <code>potentially_always(P)</code>, <code>possibly_fair(P)</code>, and <code>possibly_next(P)</code>, you can check escape routes and resetability across the entire state graph.',
    file: 'recovery_routes.spock',
    code: `// Inexpressible in linear-time LTL / TLA+:
// from EVERY reachable state, there is still a path back to Healthy.
fn always_recoverable() -> Temporal {
    always(possibly(State::healthy))
}

// On every progressing path, the transaction eventually settles.
fn must_settle() -> Temporal {
    inevitably(State::settled)
}

// There exists a fair execution that reaches repaired.
fn fair_recovery() -> Temporal {
    possibly_fair(State::repaired)
}`,
    note: 'Checked by spock check (CPU & WebAssembly); stuttering-invariant CTL ∖ X proved in TypedTLA/Branching.lean.',
  },
  {
    id: 'probability',
    navLabel: 'Probability',
    tag: 'Randomness vs. schedulers',
    title: 'Separate real coin flips from adversarial schedulers',
    leadHtml:
      'Randomized backoff and packet retries rely on chance, while network drops and thread interleavings are adversarial. If you model a coin flip with plain nondeterminism, a worst-case scheduler just picks tails forever.',
    howHtml:
      'Use <code>random x in S { ... }</code> for genuine random draws and keep <code>any { ... }</code> for adversarial scheduling. Then <code>almost_surely(eventually(P))</code> checks whether <code>P</code> succeeds with probability 1 under <em>every</em> scheduler — using exact graph analysis with zero floating-point rounding error (alongside <code>positively_exists</code> and <code>positively_all</code>).',
    file: 'retry_delivery.spock',
    code: `action next(self) -> State {
    any {
        {
            require !self.delivered;
            random ack in {false, true} { State { delivered: ack } }
        },
        { require CAN_REFUSE && !self.delivered; self },
        { require self.delivered; self },
    }
}

fn delivery_guaranteed() -> Temporal {
    almost_surely(eventually(fn(s: State) { s.delivered }))
}`,
    note: 'Checked by spock check (CPU & WebAssembly); proved sound in TypedTLA/Probability.lean.',
  },
  {
    id: 'proofs',
    navLabel: 'Proofs & SMT',
    tag: 'Unbounded proofs',
    title: 'Prove it for every N, not just three nodes',
    leadHtml:
      'Model checking explores finite sizes like 3 nodes or 8 messages — fast and great for catching bugs, but what about 10,000? <code>spock prove</code> checks your invariants inductively for <em>every</em> <code>N</code> at once.',
    howHtml:
      'Spock proves that your <code>inductive</code> invariants hold initially and stay true across every action, using a built-in pure-Rust native SMT prover (zero external solver install required; optional <code>--solver z3|cvc5</code> cross-checking) with per-obligation caching. If a step fails, <code>--triage-depth</code> tells you whether you hit a real reachable bug or just need a stronger invariant. You can also check <code>refines</code> mappings or run bounded symbolic search (<code>--symbolic --depth k</code>).',
    file: 'stock_ledger.spock',
    code: `const STOCK: Int;

model conserved_any_n {
    // STOCK stays symbolic — proved for every integer STOCK >= 0.
    assumptions = [STOCK >= 0];
    init = State::init;
    next = State::next;
    invariants = [State::conservation, State::non_negative];
    inductive = [State::conservation, State::non_negative];
}`,
  },
  {
    id: 'reductions',
    navLabel: 'Reductions',
    tag: 'Automatic speedups',
    title: 'Skip redundant interleavings automatically — without missing bugs',
    leadHtml:
      'Checking millions of orderings of completely independent steps wastes time without discovering new bugs. Spock trims away irrelevant work automatically while preserving every safety and deadlock verdict.',
    howHtml:
      '<strong>Cone-of-Influence</strong> drops state fields your invariants never look at (and replays any counterexample back onto the full concrete state), while <strong>Partial-Order Reduction</strong> avoids exploring redundant interleavings of independent actions — both on by default and proved sound in Lean 4. Pass <code>--exact</code> anytime you want raw unreduced state counts.',
    file: 'reductions.sh',
    code: `# Default: COI + POR on (preserves every safety & deadlock verdict)
spock check spec/protocol.spock

# Raw unreduced state counts (1:1 TLC oracle parity)
spock check --exact spec/protocol.spock

# Check on Metal / CUDA GPU (COI active automatically)
spock check --gpu spec/protocol.spock`,
  },
  {
    id: 'engines',
    navLabel: 'Engines & traces',
    tag: 'From spec to production',
    title: 'Run on CPU or GPU — then verify your real code against the spec',
    leadHtml:
      'A clean spec doesn’t help if your real implementation quietly drifts away from it. Spock compiles one typed spec to four targets — parallel Cranelift CPU JIT, Apple Metal & NVIDIA CUDA GPUs, and WebAssembly — and validates live traces straight from your tests.',
    howHtml:
      'Emit action-labeled JSONL events from your app or test suite using <code>vitest-spock</code>, <code>tear-spock</code>, Rust <code>spock_trace</code> (including <code>turmoil</code> deterministic network simulation), <code>tear_spock</code>, or any of 10+ language adapters, then run <code>spock trace</code> to verify every observed execution obeys your model.',
    file: 'cli.sh',
    code: `spock check spec/                              # Parallel Cranelift CPU JIT
spock check --gpu spec/two_phase.spock         # Exact-state Metal / CUDA GPU
spock prove spec/stock_ledger.spock            # Unbounded inductive proof (built-in native SMT)
spock trace spec/stock_ledger.spock run.jsonl  # Validate implementation trace`,
  },
];

interface LogicRow {
  readonly logic: string;
  readonly operators: string;
  readonly engines: string;
  readonly lean: string;
}

const LOGIC_MATRIX: readonly LogicRow[] = [
  {
    logic: 'Safety & invariants',
    operators: 'invariants, step_properties, deadlock, constraint',
    engines: 'check (CPU/WASM), --gpu, prove, --symbolic, trace',
    lean: 'Eval.lean, Inductive.lean, Constraints.lean',
  },
  {
    logic: 'Linear time (LTL + Fairness)',
    operators: 'always, eventually, leads_to, weakly_fair, strongly_fair',
    engines: 'check (CPU/WASM); safety fragment in prove',
    lean: 'Temporal.lean, FairCycle.lean, Tableau.lean',
  },
  {
    logic: 'Assume–guarantee (-+->)',
    operators: 'guarantees(F, G)',
    engines: 'check (CPU/WASM, Phase 1 & Phase 2), prove, --symbolic',
    lean: 'TemporalOps.lean (100+ theorems, 0 sorry)',
  },
  {
    logic: 'Temporal hiding (\\EE / \\AA)',
    operators: 'exists_var, forall_var, after(x), refines ... hiding',
    engines: 'check (CPU/WASM, Phase 1 & Phase 2), prove, --symbolic',
    lean: 'TemporalOps.lean (100+ theorems, 0 sorry)',
  },
  {
    logic: 'Past time (LTL + Past)',
    operators: 'once, historically, since, prev_distinct',
    engines: 'check (CPU/WASM)',
    lean: 'Past.lean',
  },
  {
    logic: 'Step-bounded deadlines',
    operators: 'within(k) { eventually | leads_to | possibly | inevitably }',
    engines: 'check (CPU/WASM)',
    lean: 'Bounded.lean',
  },
  {
    logic: 'Branching time (CTL ∖ X)',
    operators: 'possibly, inevitably, always(possibly), potentially_always, possibly_fair, possibly_next',
    engines: 'check (CPU/WASM)',
    lean: 'Branching.lean',
  },
  {
    logic: 'Qualitative MDP probability',
    operators: 'random x in S, almost_surely, positively_exists, positively_all',
    engines: 'check (CPU/WASM)',
    lean: 'Probability.lean',
  },
  {
    logic: 'Stuttering refinement',
    operators: 'refines AbstractSpec via mapping [hiding x: T]',
    engines: 'check (CPU/WASM), prove, --symbolic',
    lean: 'Refinement.lean, TemporalOps.lean',
  },
  {
    logic: 'Trace conformance',
    operators: 'action-labeled JSONL frontier validation + coverage gates',
    engines: 'spock trace, vitest-spock, tear-spock, spock_trace, tear_spock',
    lean: 'Trace.lean',
  },
];

function renderSection(sec: FeatureSection, idx: number): string {
  const num = String(idx + 1).padStart(2, '0');
  const reversed = idx % 2 === 1;
  const note = sec.note ? `<p class="feat-note">${esc(sec.note)}</p>` : '';
  const copy = `<div class="feat-copy">
    <div class="feat-kicker"><span class="feat-num">${num}</span><span class="feat-tag">${esc(sec.tag)}</span></div>
    <h2 id="feat-${sec.id}">${esc(sec.title)}</h2>
    <p class="feat-summary">${sec.leadHtml}</p>
    <p class="feat-how">${sec.howHtml}</p>
    ${note}
  </div>`;
  const code = `<div class="feat-art">
    <div class="feat-code${reversed ? ' is-tilted-right' : ' is-tilted-left'}">
      <div class="feat-code-bar">
        <span class="pane-file">${esc(sec.file)}</span>
        <button type="button" class="pane-copy" data-copy="${esc(sec.code)}" data-toast="Copied ${esc(sec.file)}">Copy</button>
      </div>
      <pre class="code-body"><code>${highlight(sec.code, sec.file.endsWith('.sh') ? 'sh' : 'spock')}</code></pre>
    </div>
  </div>`;

  return `<section class="feat-section${reversed ? ' is-reversed' : ''}" id="${sec.id}" aria-labelledby="feat-${sec.id}">
  ${reversed ? `${code}\n  ${copy}` : `${copy}\n  ${code}`}
</section>`;
}

export function featuresPage(): string {
  const jumpLinks = SECTIONS.map((s) => `<a class="jump-pill" href="#${s.id}">${esc(s.navLabel)}</a>`).join('');
  const matrixRows = LOGIC_MATRIX.map(
    (r) => `<tr>
      <td><strong>${esc(r.logic)}</strong></td>
      <td><code>${esc(r.operators)}</code></td>
      <td>${esc(r.engines)}</td>
      <td><code>${esc(r.lean)}</code></td>
    </tr>`,
  ).join('\n');

  return pageShell({
    active: 'features',
    title: 'Features & Logics — spock',
    ogUrl: 'https://spocklang.dev/features',
    description:
      'How Spock works, feature by feature — typed actions, LTL liveness, assume–guarantee (-+->), temporal hiding (\\EE/\\AA), past time, step deadlines, branching recoverability, qualitative probability, inductive proofs, GPU search, and live trace conformance.',
    body: [
      pageHero({
        id: 'features-title',
        title: 'Features & Logics',
        ledeHtml:
          'How Spock works, feature by feature — from typed actions and progress checks to unbounded proofs, GPU search, and checking your real production traces.',
        extraHtml: `<nav class="jump-bar" aria-label="Feature sections">${jumpLinks}</nav>`,
      }),
      `<div class="container feat-stack">\n${SECTIONS.map(renderSection).join('\n')}\n</div>`,
      sectionBand({
        labelledBy: 'matrix-heading',
        content: `<div class="subpage-sec-head">
        <h2 id="matrix-heading">Quick reference: logics &amp; engines</h2>
        <p>Where every operator runs and which <a href="/research#lean">Lean 4 module</a> proves it sound.</p>
      </div>
      <div class="table-card cl-table-wrap">
        <table class="logic-table">
          <thead>
            <tr>
              <th>Logic / Capability</th>
              <th>Surface operators</th>
              <th>Checked by</th>
              <th>Lean 4 proof</th>
            </tr>
          </thead>
          <tbody>
            ${matrixRows}
          </tbody>
        </table>
      </div>`,
      }),
      sectionBand({
        labelledBy: 'examples',
        content: `<div class="subpage-sec-head">
        <h2 id="examples">Five questions to ask of a model</h2>
        <p>Run them in the <a class="inline-link" href="/try">browser playground</a> or with the Spock ${EXAMPLES_VERSION} CLI. <a class="inline-link" href="${EXAMPLES_CATALOGUE}">Browse examples →</a></p>
      </div>
      <ul class="preview-examples">
        ${FEATURE_EXAMPLES.map(
          ({ topic, question, file, chapter, chapterTitle }) => `
      <li class="example-card">
        <h3>${esc(topic)}</h3>
        <p>${esc(question)}</p>
        <p class="example-links"><a href="${exampleSource(file)}"><code>${esc(file)}</code></a>
          <span aria-hidden="true"> · </span><a href="${chapter}">${esc(chapterTitle)}</a></p>
      </li>`,
        ).join('')}
      </ul>`,
      }),
      `<section class="subpage-band subpage-cta-band">
    <div class="container subpage-cta-inner">
      <div>
        <h2>Try the logics in your browser or read the book</h2>
        <p>Run specs directly in WebAssembly at <a href="/try">/try</a>, learn step by step in <a href="/book">The Little Checker</a>, or read the formal papers on <a href="/research">/research</a>.</p>
      </div>
      <div class="subpage-cta-links">
        <a class="paper-btn paper-btn-primary" href="/try">Open Playground</a>
        <a class="paper-btn" href="/book">Read the Book</a>
        <a class="paper-btn" href="/research">Read the Papers</a>
      </div>
    </div>
  </section>`,
    ].join('\n\n'),
  });
}
