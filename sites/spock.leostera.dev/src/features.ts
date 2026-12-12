/**
 * /features — Deep-dive reference to Spock's typed temporal logic, branching/past/bounded
 * and qualitative-probabilistic operators, reductions, inductive proofs, GPU/CPU engines,
 * and production trace conformance.
 */
import { esc } from './html.ts';
import { EXAMPLES_CATALOGUE, EXAMPLES_VERSION, FEATURE_EXAMPLES, exampleSource } from './preview.ts';
import { paintCode } from './sessions.ts';
import { pageHero, pageShell, sectionBand } from './ui.ts';

interface FeatureSection {
  readonly id: string;
  readonly navLabel: string;
  readonly badge: string;
  readonly title: string;
  readonly summary: string;
  readonly bullets: readonly string[];
  readonly file: string;
  readonly code: string;
  readonly note?: string;
}

const SECTIONS: readonly FeatureSection[] = [
  {
    id: 'types',
    navLabel: 'Type system',
    badge: 'Static typing',
    title: 'A typed temporal logic with machine & mathematical integers',
    summary:
      'Spock replaces untyped ZFC set theory with a many-sorted algebraic type system. TypeOK is enforced statically at compile time, out-of-domain map lookups and empty choose are explicit evaluation errors (never arbitrary values), and every type carries a deterministic canonical total order.',
    bullets: [
      'Unbounded Int and nonnegative Nat (rejects negatives without clamping), bounded intervals 0..N, and nominal fixed-width u8..u64 / i8..i64 with explicit checked, wrapping_add, saturating_add, and checked shift semantics.',
      'Algebraic struct records, tagged enum sums with exhaustive match, finite Set<T>, Map<K, V>, Seq<T>, tuples, and trait / impl Trait for State with static totality guarantees.',
      'Canonical total order across every value makes choose deterministic and exact-state storage collision-free.',
    ],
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
    badge: 'TLA actions',
    title: 'Nondeterministic actions, quantifiers, and exact-state search',
    summary:
      'Write state transitions as typed actions with require guards, multi-arm any { ... } choices, quantified any x: T { ... } steps, and Boolean exists / all quantifiers. Spock stores exact canonical states — zero lossy fingerprint collisions.',
    bullets: [
      'any { ... } and any p: Proc { ... } branch nondeterministically in actions; exists and all are pure Boolean quantifiers in expressions and invariants.',
      'enabled(Action) tests transition availability directly; symmetry = [Proc] collapses isomorphic orbits canonically; view = ... and constraint / action_constraint bound exploration cleanly.',
      'Deadlock checking is on by default (deadlock = false to opt out for terminating protocols) and every violation returns a shortest-depth counterexample trace.',
    ],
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
    badge: 'Linear time',
    title: 'LTL liveness under weak and strong fairness',
    summary:
      'Verify eventual progress and response properties under explicit fairness assumptions. Spock lowers temporal formulas via an NNF Büchi tableau product and searches for accepting fair cycles with exact Tarjan SCC analysis.',
    bullets: [
      'Operators: always(P), eventually(P), leads_to(P, Q), always(eventually(P)), eventually(always(P)), plus action/step predicates inside always and eventually.',
      'Fairness: weakly_fair(action) (if continuously enabled, must eventually occur) and strongly_fair(action) (if infinitely often enabled, must eventually occur).',
      'Violations produce concrete stem + cycle lasso counterexamples showing exactly how progress stalls.',
    ],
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
    id: 'past',
    navLabel: 'Past time',
    badge: 'History logic',
    title: 'Past-time LTL without manual ghost variables',
    summary:
      'Ask questions about what already happened on the current execution — such as "every published release was reviewed earlier on this same run" — without threading auxiliary history fields through Init and every action in Next.',
    bullets: [
      'Operators: once(P) (held at some earlier state), historically(P) (held at every state so far), since(P, Q) (Q happened and P held ever since), and prev_distinct(P) (held at the immediately preceding distinct state).',
      'Compiled into a compact stutter-idempotent finite-bitmask monitor, proved sound and stutter-invariant in TypedTLA/Past.lean.',
      'Eliminates a whole class of ghost-variable bugs where manual history flags drift out of sync with actions.',
    ],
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
    note: 'Checked by spock check (explicit-state CPU/WASM). Not supported in spock prove or spock trace.',
  },
  {
    id: 'bounded',
    navLabel: 'Bounded time',
    badge: 'Step deadlines',
    title: 'Non-stuttering step bounds with within(k)',
    summary:
      'Express concrete step deadlines ("once a client asks to release its lease, it completes within two state changes") without polluting the state space with manual step-counter fields.',
    bullets: [
      'Syntax: within(k) { eventually(P) }, within(k) { leads_to(P, Q) }, within(k) { possibly(P) }, within(k) { inevitably(P) }, and within(k) { possibly_fair(P) }.',
      'Counts non-stuttering state changes so TLA stuttering steps never trivialize deadlines (proved in TypedTLA/Bounded.lean).',
      'Evaluated with exact k-round dynamic programming and bounded BFS — no manual counter explosion.',
    ],
    file: 'lease_deadline.spock',
    code: `fn lease_releases_quickly() -> Temporal {
    within(2) {
        leads_to(State::release_requested, State::released)
    }
}

fn can_recover_in_one() -> Temporal {
    within(1) { possibly(State::healthy) }
}`,
    note: 'Checked by spock check (explicit-state CPU/WASM).',
  },
  {
    id: 'branching',
    navLabel: 'Branching CTL',
    badge: 'CTL ∖ X',
    title: 'Branching-time properties TLA+ cannot express',
    summary:
      'Linear-time logics (LTL and TLA+) can only quantify over all paths. Spock adds stuttering-bisimulation-invariant CTL ∖ X so you can verify recoverability, resetability, and existential reachability across the full state graph.',
    bullets: [
      'always(possibly(P)) (AG EF — "from every reachable state, recovery is still possible") is mathematically inexpressible in LTL/TLA+.',
      'Full operator suite: possibly(P) (EF), inevitably(P) (AF over progressing paths), potentially_always(P) (EG), possibly_fair(P) (fair EF), and possibly_next(P) (EX over non-stuttering steps).',
      'Fixed-point decision procedures and stuttering bisimulation invariance are mechanized in TypedTLA/Branching.lean.',
    ],
    file: 'recovery_routes.spock',
    code: `// Provably inexpressible in linear-time LTL / TLA+:
// from EVERY reachable state, there still exists a path back to Healthy.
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
    note: 'Checked by spock check (explicit-state CPU/WASM).',
  },
  {
    id: 'probability',
    navLabel: 'Probability',
    badge: 'Qualitative MDP',
    title: 'Qualitative probability: random vs. demonic schedulers',
    summary:
      'Distinguish probabilistic coin flips and retries (random) from adversarial scheduler decisions (any) inside a single Markov Decision Process model — verified with exact, floating-point-free graph algorithms.',
    bullets: [
      'random x in S { ... } declares a uniform positive-probability draw, distinct from demonic any { ... } scheduling.',
      'almost_surely(eventually(P)) holds iff probability is 1 under every scheduler (exact end-component trap check — zero floating-point rounding error).',
      'positively_exists(eventually(P)) and positively_all(eventually(P)) check positive-probability reachability across existential or universal schedulers.',
    ],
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
    note: 'Checked by spock check (explicit-state CPU/WASM) and mechanized in TypedTLA/Probability.lean. Refused cleanly by spock prove and spock trace.',
  },
  {
    id: 'proofs',
    navLabel: 'Proofs & SMT',
    badge: 'Unbounded N',
    title: 'Automatic inductive proofs, refinement, and bounded symbolic search',
    summary:
      'Prove safety invariants and stuttering refinements for every N — not just small finite models — using a pure-Rust EPR/CDCL/RUP prover backed by Z3 and cvc5.',
    bullets: [
      'spock prove checks initiation, consecution, and automatic well-definedness (wd-INV) obligations with 1D/2D total-map inference, interval discharge, and per-VC BLAKE3 caching.',
      'Automatic CTI reachability triage (--triage-depth k) tells you immediately whether a consecution counterexample is a real reachable bug or a missing inductive strengthening lemma.',
      'refines AbstractSpec via mapping verifies stuttering trace refinement; spock check --symbolic --depth k runs bounded SMT search on unbounded Int/Nat specs.',
    ],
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
    badge: 'Mechanized in Lean 4',
    title: 'Sound state-space reductions: COI, POR, and symmetry',
    summary:
      'Spock shrinks state spaces automatically without weakening safety or deadlock verdicts — with both reductions formally proved sound (and non-vacuous) in Lean 4.',
    bullets: [
      'Cone-of-Influence (COI) dead-field projection drops unobserved state fields (and replays counterexamples back onto the full concrete state); enabled by default on both CPU and GPU.',
      'BFS Ample-Set Partial-Order Reduction (POR) exploits disjoint read/write field masks with Peled C1 and C3-BFS provisos; enabled by default on CPU safety/deadlock models.',
      'Pass --exact (or --no-coi / --no-por) anytime you want raw unreduced TLC-exact state counts.',
    ],
    file: 'reductions.sh',
    code: `# Default: COI + POR on (preserves all safety & deadlock verdicts)
spock check spec/protocol.spock

# Raw unreduced state counts (1:1 TLC oracle parity)
spock check --exact spec/protocol.spock

# Check on Metal / CUDA GPU (COI active automatically)
spock check --gpu spec/protocol.spock`,
  },
  {
    id: 'engines',
    navLabel: 'Engines & traces',
    badge: 'End-to-end',
    title: 'CPU JIT, Metal/CUDA GPU, WASM, and live trace conformance',
    summary:
      'One typed IR compiles to four execution targets and connects straight back to your production test suite across 10+ languages.',
    bullets: [
      'CPU: Cranelift JIT native machine code, zero-alloc streaming for maps/subsets, batched work splitting, and BLAKE3 incremental caching.',
      'GPU (--gpu): Apple Metal MSL 3.2 and NVIDIA CUDA with 4 exact-state storage tiers (≤28-bit dense atomic bitmap, ≤52-bit bijective 32-bit quotienting, ≤62-bit inline, paged multi-word slabs) and persistent Metal binary archive caching.',
      'Trace conformance: spock trace checks observed runs from vitest-spock, tear-spock, Rust spock_trace (including turmoil deterministic network simulation), tear_spock, and 10 language demos (Go, pytest, Jest, Ruby, Elixir, Erlang, Gleam, Kotlin, Swift, C#).',
    ],
    file: 'cli.sh',
    code: `spock check spec/                           # CPU Cranelift JIT (parallel BFS)
spock check --gpu spec/two_phase.spock      # Metal / CUDA exact-state GPU
spock prove spec/stock_ledger.spock         # Unbounded inductive proof (EPR + Z3/cvc5)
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
    operators: 'refines AbstractSpec via mapping',
    engines: 'check (CPU/WASM), prove',
    lean: 'Refinement.lean',
  },
  {
    logic: 'Trace conformance',
    operators: 'action-labeled JSONL frontier validation + coverage gates',
    engines: 'spock trace, vitest-spock, tear-spock, spock_trace, tear_spock',
    lean: 'Trace.lean',
  },
];

function renderSection(sec: FeatureSection): string {
  const bullets = sec.bullets.map((b) => `<li>${esc(b)}</li>`).join('');
  const note = sec.note ? `<p class="feat-note">${esc(sec.note)}</p>` : '';
  return `<section class="feat-section" id="${sec.id}" aria-labelledby="feat-${sec.id}">
  <div class="feat-copy">
    <span class="feat-badge">${esc(sec.badge)}</span>
    <h2 id="feat-${sec.id}">${esc(sec.title)}</h2>
    <p class="feat-summary">${esc(sec.summary)}</p>
    <ul class="feat-bullets">${bullets}</ul>
    ${note}
  </div>
  <div class="feat-code">
    <div class="feat-code-bar">
      <span class="pane-file">${esc(sec.file)}</span>
      <button type="button" class="pane-copy" data-copy="${esc(sec.code)}" data-toast="Copied ${esc(sec.file)}">Copy</button>
    </div>
    <pre class="code-body"><code>${paintCode(sec.code)}</code></pre>
  </div>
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
    ogUrl: 'https://spock.leostera.dev/features',
    description:
      'Every logic, operator, reduction, proof engine, and trace checker in spock — typed TLA, LTL, past time, within(k), branching CTL, qualitative MDP probability, GPU search, and SMT proofs.',
    body: [
      pageHero({
        id: 'features-title',
        title: 'Features & Logics',
        ledeHtml:
          'One statically typed language covering linear, past-time, bounded, branching-time, and qualitative-probabilistic verification — backed by Cranelift CPU, Metal/CUDA GPU, SMT proofs, and live trace conformance.',
        extraHtml: `<nav class="jump-bar" aria-label="Feature sections">${jumpLinks}</nav>`,
      }),
      sectionBand({
        labelledBy: 'matrix-heading',
        content: `<div class="subpage-sec-head">
        <h2 id="matrix-heading">Logic &amp; Engine Matrix</h2>
        <p>Exact capability boundaries across Spock's engines and <a href="/research#lean">Lean 4 proofs</a>.</p>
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
      `<div class="container feat-stack">\n${SECTIONS.map(renderSection).join('\n')}\n</div>`,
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
