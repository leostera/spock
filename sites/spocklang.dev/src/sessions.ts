/**
 * The landing page's walkthrough. Every transcript is verbatim `spock 0.11.0` output on
 * `specs/tcommit.spock` (a port of TLA+'s TCommit): first with the abort guard's
 * `self.not_committed()` missing, then fixed, then against two recorded runs.
 */
import { esc } from './html.ts';
import { highlight } from './highlight.ts';

export interface Step {
  id: string;
  name: string;
  /** Punchy editorial heading for the vertical timeline step. */
  heading: string;
  /** What the step does, in concise prose (HTML allowed for inline `<code>`). */
  bodyHtml: string;
  /** Short one-line summary. */
  summary: string;
  /** Terminal window chrome label. */
  chrome: string;
  /** Optional contextual link below the copy. */
  link?: { readonly href: string; readonly label: string };
  text: string;
}

export const STEPS: Step[] = [
  {
    id: 'check',
    name: 'Check',
    heading: 'Explore every reachable state in milliseconds',
    summary: 'explores every reachable state and returns a shortest counterexample.',
    bodyHtml:
      '<code>spock check</code> compiles your typed spec to native machine code or Metal GPU kernels, exhaustively exploring the state graph and returning a shortest counterexample the moment an invariant breaks.',
    chrome: 'specs/tcommit.spock — check',
    link: { href: '/try', label: 'Try it in the playground →' },
    text: `$ spock check specs/tcommit.spock
error: invariant State::consistent is violated
  --> specs/tcommit.spock:47:8
   |
47 |     fn consistent(self) -> Bool {
   |        ^^^^^^^^^^
a shortest behavior to a state that violates it, 6 states:
  1  State::init
       rm_state = {r1 -> Working, r2 -> Working, r3 -> Working}
  2  State::prepare(r1)
       rm_state[r1] = Prepared
  3  State::prepare(r2)
       rm_state[r2] = Prepared
  4  State::prepare(r3)
       rm_state[r3] = Prepared
  5  State::decide(r1)
       rm_state[r1] = Committed
  6  State::decide(r2)
       rm_state[r2] = Aborted
three_rms: 32 distinct states, depth 6 (87 generated in 0.00 s)
🖖 "This design is highly illogical." — Spock`,
  },
  {
    id: 'prove',
    name: 'Prove',
    heading: 'Prove invariants for any N and triage failures',
    summary: 'checks the invariant for any number of resource managers, and triages the failure as a real bug.',
    bodyHtml:
      '<code>spock prove</code> discharges inductive proof obligations across unbounded participants with a built-in pure-Rust EPR + native SMT solver (optional <code>--solver z3|cvc5</code>) — and automatically triages counterexamples to induction so you know whether a bug is real or needs a stronger invariant.',
    chrome: 'specs/tcommit.spock — prove',
    link: { href: '/features#proofs', label: 'Explore unbounded proofs →' },
    text: `$ spock prove specs/tcommit.spock --triage-depth 6
error: State::decide doesn't preserve State::consistent
  --> specs/tcommit.spock:47:8
   |
47 |     fn consistent(self) -> Bool {
   |        ^^^^^^^^^^
counterexample to induction:
  pre-state:
    rm_state = {r1 -> Committed, r2 -> Committed, r3 -> Prepared}
  step: State::decide(r3)
    rm_state[r3] = Aborted
triage: pre-state is reachable in 5 steps (real bug):
  1  State::init
       rm_state = {r1 -> Working, r2 -> Working, r3 -> Working}
  2  State::prepare(r2)
       rm_state[r2] = Prepared
  3  State::prepare(r1)
       rm_state[r1] = Prepared
  4  State::prepare(r3)
       rm_state[r3] = Prepared
  5  State::decide(r2)
       rm_state[r2] = Committed
  6  State::decide(r1)
       rm_state[r1] = Committed
three_rms: failed (17/18 proved, 1 failed in 0.04 s)`,
  },
  {
    id: 'fix',
    name: 'Fix',
    heading: 'Restore the guard and re-verify instantly',
    summary: 'restores the missing guard: the proof goes through and the model has no violations.',
    bodyHtml:
      'Put <code>self.not_committed()</code> back on the abort arm. Content-addressed proof caching and the compiled BFS engine confirm all 5/5 obligations and every reachable state cleanly in milliseconds.',
    chrome: 'specs/tcommit.spock — fix',
    text: `@@ -36,3 +36,3 @@ impl State {
             {
-                require self.rm_state[rm] in {Working, Prepared};
+                require self.rm_state[rm] in {Working, Prepared} && self.not_committed();
                 Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }

$ spock prove specs/tcommit.spock
three_rms: proved 5/5 obligations in 0.00 s 🖖

$ spock check specs/tcommit.spock
three_rms: ok, 34 distinct states, depth 7 (94 generated in 0.00 s) 🖖`,
  },
  {
    id: 'trace',
    name: 'Trace',
    heading: 'Hold real implementations to the same spec',
    summary: 'checks recorded runs of the implementation against the same spec, with coverage.',
    bodyHtml:
      '<code>spock trace</code> validates recorded execution logs against the exact same model with action and field coverage gates — and <code>spock test</code> drives deterministic simulation directly inside Vitest, cargo test, Go, pytest, and WASI.',
    chrome: 'specs/tcommit.spock — trace',
    link: { href: '/benchmarks', label: 'See all benchmarks →' },
    text: `$ spock trace specs/tcommit.spock short.ndjson --require-all-actions
three_rms: ok, a behavior matches all 4 states of short.ndjson (at most 1 candidate state, 16 generated in 0.00 s) 🖖
error: trace coverage failed:
  actions covered 1/2: missing State::decide

$ spock trace specs/tcommit.spock run.ndjson --require-all-actions --require-all-fields
three_rms: ok, a behavior matches all 7 states of run.ndjson (at most 1 candidate state, 25 generated in 0.00 s) 🖖`,
  },
];

export const GPU_RUN = `$ spock check --gpu --model two_rms specs/paxos_commit.spock
spock: checked on Metal GPU (6 words, 6b ints, jit 6.1 ms, bfs 48.7 ms)
two_rms: ok, 1,321,761 distinct states, depth 28 (15,242,979 generated in 0.13 s) 🖖`;

/** Highlights a terminal transcript line by line. */
export function paintTerminal(text: string): string {
  return text
    .split('\n')
    .map((line) => {
      const e = esc(line);
      let html: string;
      if (line.startsWith('$ ')) html = `<span class="p">$</span> <span class="cmd">${esc(line.slice(2))}</span>`;
      else if (line.startsWith('@@')) html = `<span class="d">${e}</span>`;
      else if (line.startsWith('-')) html = `<span class="del">${e}</span>`;
      else if (line.startsWith('+')) html = `<span class="add">${e}</span>`;
      else if (line.startsWith('error:')) html = `<span class="e">error:</span><b>${esc(line.slice(6))}</b>`;
      else if (line.startsWith('triage:')) html = `<span class="t">${e}</span>`;
      else if (line.startsWith('spock: checked on')) html = `<span class="g">${e}</span>`;
      else if (line.startsWith('🖖 "')) html = `<span class="q">${e}</span>`;
      else if (line.includes(' 🖖')) html = `<span class="ok">${e}</span>`;
      else if (/^\s*(-->|\||[0-9]+ \|)/.test(line) || /^\s+\^+$/.test(line)) html = `<span class="d">${e}</span>`;
      else html = e;
      return `<span class="l">${html}</span>`;
    })
    .join('\n');
}

/** Highlights Rust/TypeScript source code. */
export function paintCode(text: string): string {
  return highlight(text, 'rust');
}

/** The book's highlighter (`src/book/render.ts`); its classes are styled by `public/book.css`. */
export function paint(text: string, look: 'terminal' | 'editor'): string {
  if (look === 'editor') {
    return highlight(text, 'spock');
  }
  return text
    .split('\n')
    .map((line) => {
      const escaped = esc(line);
      if (line.startsWith('$ ')) return `<span class="p">$</span> ${esc(line.slice(2))}`;
      if (line.startsWith('error:')) return `<span class="e">error:</span><b>${esc(line.slice(6))}</b>`;
      if (line.startsWith('warning:')) return `<span class="w">warning:</span>${esc(line.slice(8))}`;
      if (line.includes(' 🖖') || line.trimStart().startsWith('✓ ')) return `<span class="ok">${escaped}</span>`;
      if (/^\s*(-->|\||[0-9]+\s+\|)/.test(line)) return `<span class="d">${escaped}</span>`;
      return escaped;
    })
    .join('\n');
}
