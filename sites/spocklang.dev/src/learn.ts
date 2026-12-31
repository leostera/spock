/**
 * /learn — Learning hub for Spock:
 * interactive Playground (/try), agent onboarding (/install.md),
 * and deep language comparisons (/compare/tla, /compare/quint, /compare/lemmascript).
 */
import { INSTALL_GUIDE_PATH } from './onboarding.ts';
import { EXAMPLES_VERSION } from './preview.ts';
import { pageHero, pageShell, sectionBand } from './ui.ts';

export function learnPage(): string {
  return pageShell({
    active: 'learn',
    title: 'Learn — spock',
    ogUrl: 'https://spocklang.dev/learn',
    description:
      'Learn Spock: try the browser playground, onboard your coding agent, and compare Spock with TLA+, Quint, and LemmaScript.',
    body: [
      pageHero({
        id: 'learn-title',
        title: 'Learn Spock',
        ledeHtml:
          'Experiment live in the browser playground, onboard your coding agent, or compare Spock with TLA+, Quint, and LemmaScript.',
      }),
      sectionBand({
        labelledBy: 'start-section',
        content: `<div class="cmp-card-grid">
        <a class="cmp-index-card" href="/try">
          <span class="cmp-index-kicker">Browser Playground · WebAssembly</span>
          <h2 id="start-section">Try Spock in your browser</h2>
          <p>Run real models locally in WebAssembly with instant counterexample traces, live formatting, and shareable links — zero install required.</p>
          <span class="cmp-index-cta">Open playground →</span>
        </a>

        <a class="cmp-index-card" href="${INSTALL_GUIDE_PATH}">
          <span class="cmp-index-kicker">Coding Agents · Spock ${EXAMPLES_VERSION}</span>
          <h2>Agent onboarding guide</h2>
          <p>Point Claude, Codex, OpenCode, or Pi at <code>install.md</code> (or run <code>spock skill</code>) to set up specs, checks, proofs, and trace conformance.</p>
          <span class="cmp-index-cta">Read install.md →</span>
        </a>

        <a class="cmp-index-card" href="/features">
          <span class="cmp-index-kicker">Reference · Logics &amp; Engines</span>
          <h2>Language &amp; features</h2>
          <p>Static types, TLA actions, LTL &amp; branching time, inductive SMT proofs, universal WASI DST, TLA+/Quint migration, and trace validation.</p>
          <span class="cmp-index-cta">Explore features →</span>
        </a>
      </div>`,
      }),
      sectionBand({
        labelledBy: 'guides-section',
        tinted: true,
        content: `<div class="subpage-sec-head">
        <h2 id="guides-section">Focused Markdown guides</h2>
        <p>Progressive-disclosure references for humans and coding agents — served directly as plain Markdown alongside <code>install.md</code>.</p>
      </div>
      <div class="cmp-card-grid">
        <a class="cmp-index-card" href="/syntax.md">
          <span class="cmp-index-kicker">Language · Reference</span>
          <h2>Syntax &amp; tooling</h2>
          <p><code>Nat</code>, <code>exists</code>, <code>fn(...)</code> closures, rooted <code>use</code>, fairness, views, <code>spock fmt</code>, <code>spock.toml</code>, and <code>spock lsp</code>.</p>
          <span class="cmp-index-cta">Read syntax.md →</span>
        </a>

        <a class="cmp-index-card" href="/bug_hunting.md">
          <span class="cmp-index-kicker">Workflow · Verification</span>
          <h2>Spec-driven bug hunting</h2>
          <p>The seven-step bug-hunt loop, consent and proof boundaries, <code>spock test</code> DST/drive harnesses, and <code>spock_trace</code> / <code>vitest-spock</code> instrumentation.</p>
          <span class="cmp-index-cta">Read bug_hunting.md →</span>
        </a>

        <a class="cmp-index-card" href="/daemon.md">
          <span class="cmp-index-kicker">Editor · MCP · Background</span>
          <h2>Daemon &amp; MCP server</h2>
          <p>Run <code>spock daemon</code> and <code>spock mcp</code> for warm background checking, editor integration, and structured agent tool calls.</p>
          <span class="cmp-index-cta">Read daemon.md →</span>
        </a>

        <a class="cmp-index-card" href="/migrate_from_tla.md">
          <span class="cmp-index-kicker">Migration · TLA+</span>
          <h2>Migrating from TLA+</h2>
          <p>Convert <code>.tla</code>/<code>.cfg</code> models with <code>spock migrate</code>, export back with <code>--to tla</code>, and verify TLC state-space parity.</p>
          <span class="cmp-index-cta">Read migrate_from_tla.md →</span>
        </a>

        <a class="cmp-index-card" href="/migrate_from_quint.md">
          <span class="cmp-index-kicker">Migration · Quint</span>
          <h2>Migrating from Quint</h2>
          <p>Translate <code>.qnt</code> specs into Spock with <code>spock migrate</code>, round-trip with <code>--to quint</code>, and map Quint idioms cleanly.</p>
          <span class="cmp-index-cta">Read migrate_from_quint.md →</span>
        </a>

        <a class="cmp-index-card" href="/migration.md">
          <span class="cmp-index-kicker">Upgrades · Releases</span>
          <h2>Release migration notes</h2>
          <p>Upgrade existing <code>.spock</code> suites across releases — closure syntax, <code>Nat</code>, <code>exists</code>, rooted <code>use</code>, and suite grading.</p>
          <span class="cmp-index-cta">Read migration.md →</span>
        </a>

        <a class="cmp-index-card" href="/diff.md">
          <span class="cmp-index-kicker">CLI · Semantic Diff</span>
          <h2>Semantic diff</h2>
          <p>Compare two specs structurally and behaviourally with <code>spock diff</code> — pair mode, git mode, <code>--workers N</code>, isomorphism/bisimulation proofs, and the TLA+/Quint migration cache (<code>--no-cache</code>, <code>SPOCK_TIMINGS=1</code>).</p>
          <span class="cmp-index-cta">Read diff.md →</span>
        </a>
      </div>`,
      }),
      sectionBand({
        labelledBy: 'compare-section',
        content: `<div class="subpage-sec-head">
        <h2 id="compare-section">Coming from another tool?</h2>
        <p>Honest, side-by-side comparisons covering language design, verification engines, logics, and when to choose each tool.</p>
      </div>
      <div class="cmp-card-grid">
        <a class="cmp-index-card" href="/compare/tla">
          <span class="cmp-index-kicker">Language &amp; Ecosystem</span>
          <h2>Spock vs TLA+</h2>
          <p>Covers TLA+ modeling and every checker in its ecosystem — <strong>TLC</strong>, <strong>warpspec</strong>, <strong>everystate</strong>, <strong>manyan</strong>, and <strong>TLAPS</strong>: static types vs <code>TypeOK</code>, <code>UNCHANGED</code> footguns, logics, and measured speed.</p>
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
      </div>`,
      }),
    ].join('\n\n'),
  });
}
