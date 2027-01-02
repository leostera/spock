import { describe, expect, test } from 'bun:test';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { OUT, render } from '../scripts/examples.ts';
import { EXAMPLES } from '../src/try/examples.ts';
import { fastestRun, featuredGroup, heroPlatforms, heroTabs, verifiedTime } from '../../../bench/featured/results.ts';
import { heroBenchChart } from '../src/results.ts';
import { GUIDE_PATHS, SIBLING_GUIDES } from '../src/guides.ts';
import { handle } from '../src/worker.ts';
import { paint } from '../src/sessions.ts';

describe('spocklang.dev worker', () => {
  test('book and playground color exists without matching identifier prefixes', () => {
    expect(paint('exists n: 0..=2 { n == 1 }', 'editor')).toContain('<span class="k">exists</span>');
    const source = readFileSync(resolve(import.meta.dir, '../public/try/play.js'), 'utf8');
    const pattern = source.match(/const KEYWORDS =\n\s*\/(.+)\/g;/)?.[1];
    expect(pattern).toBeDefined();
    const keywords = new RegExp(pattern!, 'g');
    expect('exists'.match(keywords)).toEqual(['exists']);
    expect('exists_in_name'.match(keywords)).toBeNull();
  });
  test('public page metadata uses the canonical origin even on www', async () => {
    for (const path of [
      '/',
      '/try',
      '/learn',
      '/compare',
      '/research',
      '/features',
      '/benchmarks',
      '/changelog',
      '/changelog/v0.21',
      '/changelog/v0.22',
    ]) {
      const res = handle(new Request(`https://www.spocklang.dev${path}`));
      expect(res?.status).toBe(200);
      const html = await res!.text();
      expect(html).toContain(`<meta property="og:url" content="https://spocklang.dev${path}">`);
      expect(html).not.toContain('https://spock.leostera.dev');
    }
  });

  test('serves landing page HTML with strict CSP', async () => {
    const res = handle(new Request('https://spocklang.dev/'));
    expect(res).not.toBeNull();
    expect(res!.status).toBe(200);
    expect(res!.headers.get('content-type')).toContain('text/html');
    expect(res!.headers.get('content-security-policy')).toContain("default-src 'none'");
    const html = await res!.text();
    expect(html).toContain('<h1 id="title">Spock is a <em class="hero-accent">fast</em> formal verification toolkit for agents.</h1>');
    expect(html).toContain('The fastest loop from idea to correct programs');
    expect(html).toContain('How Spock compares');
    expect(html).toContain('LemmaScript');
    expect(html).not.toContain('id="integrations"');
    expect(html).not.toContain('id="speed"');
    expect(html).not.toContain('id="proofs"');
    expect(html).toContain('href="/favicon.svg"');
    expect(html).toContain('src="/spock.svg"');
    expect(html).toContain('src="/logos/vitest.svg"');
    expect(html).toContain('src="/logos/rust.svg"');
    expect(html).toContain('manyan');
    expect(html).toContain('Quint');
    expect(html).toContain('everystate');
    expect(html).toContain('warpspec');
    expect(html).toContain('data-bench-replay');
    expect(html).toContain('href="/book"');
    expect(html).toContain('href="/install">Install</a>');
    expect(html).toContain('data-copy="Fetch and follow the instructions at https://spocklang.dev/install.md to set up spock in this project."');
    expect(html).not.toContain('/llms.txt');
    expect(html).toContain('/paper.pdf');
    expect(html).toContain('/typed-tla.pdf');
  });

  test('serves the install guide as Markdown with npm-first commands and progressive-disclosure links', async () => {
    const res = handle(new Request('https://spocklang.dev/install.md'));
    expect(res).not.toBeNull();
    expect(res!.status).toBe(200);
    expect(res!.headers.get('content-type')).toBe('text/markdown; charset=utf-8');
    expect(res!.headers.get('cache-control')).toBe('public, max-age=300');
    expect(res!.headers.get('x-content-type-options')).toBe('nosniff');
    const txt = await res!.text();
    for (const token of [
      'npm install -g spock-cli@latest',
      'bun add -D spock-cli',
      'install.sh | sh',
      'install.sh | SPOCK_CUDA=1 sh',
      'checked on CUDA GPU',
      'spock-cli@latest',
      'spock skill',
      'spock init',
      'spock spec/',
      'spock check',
      'spock prove',
      'spock test',
      'spock trace',
      'spock fmt',
      'spock lint',
      'spock diff',
      'spock migrate',
      'spock daemon',
      'spock mcp',
      'spock lsp',
      'spock upgrade',
      'Do you want just the setup, or a spec-driven bug hunt?',
    ]) expect(txt).toContain(token);
    expect(txt.indexOf('npm install -g spock-cli@latest')).toBeLessThan(txt.indexOf('install.sh | sh'));
    for (const sibling of SIBLING_GUIDES) {
      expect(txt).toMatch(new RegExp(`\\]\\((?:\\.\\/)?${sibling.filename.replace('.', '\\.')}(?:#[^)]+)?\\)`));
    }
    expect(txt).not.toMatch(/\(v0\.\d+\)/);
    expect(txt).not.toMatch(/\bunreleased main\b|\bon (?:current )?main\b|\bnot yet released\b/i);
  });

  test('serves every Markdown guide with 200, empty HEAD, 405 POST, and sibling links from install.md', async () => {
    const origin = 'https://spocklang.dev';
    expect(GUIDE_PATHS).toEqual([
      '/install.md',
      '/syntax.md',
      '/migrate_from_tla.md',
      '/migrate_from_quint.md',
      '/daemon.md',
      '/bug_hunting.md',
      '/migration.md',
      '/diff.md',
    ]);
    for (const path of GUIDE_PATHS) {
      const get = handle(new Request(origin + path))!;
      expect(get.status).toBe(200);
      expect(get.headers.get('content-type')).toBe('text/markdown; charset=utf-8');
      expect(get.headers.get('cache-control')).toBe('public, max-age=300');
      expect(get.headers.get('x-content-type-options')).toBe('nosniff');
      expect((await get.text()).trim().length).toBeGreaterThan(0);

      const head = handle(new Request(origin + path, { method: 'HEAD' }))!;
      expect(head.status).toBe(200);
      expect(head.headers.get('content-type')).toBe('text/markdown; charset=utf-8');
      expect(await head.text()).toBe('');

      const post = handle(new Request(origin + path, { method: 'POST' }))!;
      expect(post.status).toBe(405);
      expect(post.headers.get('allow')).toBe('GET, HEAD');
    }
    const install = await handle(new Request(`${origin}/install.md`))!.text();
    for (const sibling of SIBLING_GUIDES) {
      expect(install).toContain(sibling.filename);
    }
  });

  test('bug_hunting.md preserves consent boundaries, the 7-step loop, proof limits, and trace instrumentation', async () => {
    const guide = await handle(new Request('https://spocklang.dev/bug_hunting.md'))!.text();
    expect(guide).toMatch(/wait for the answer/i);
    expect(guide).toMatch(/setup only/i);
    expect(guide).toMatch(/opt-in does not authorize production access/i);
    for (const step of [
      'Map the promised behavior',
      'Challenge the design',
      'Drive the real implementation',
      'Turn a discrepancy into a test',
      'Repair and replay',
      'Prove what can be proved',
      'Repeat within the agreed scope',
    ]) expect(guide).toContain(step);
    for (const boundary of [
      'A regression test must fail before the fix and pass after it.',
      "a matching finite prefix alone doesn't establish completion",
      "a proof of the model isn't a proof",
      'obligations as not checked, not passes.',
      'spock trace gen FILE --model NAME',
      'spock test',
      'requireAllFields: true',
      'requireFields',
      'action: "cancel", args: [], state: { free: stock.free, held: stock.held }',
      'spock_trace',
      'vitest-spock',
    ]) expect(guide).toContain(boundary);
    expect(guide).toMatch(/mode\s*=\s*dst/);
    expect(guide).toMatch(/mode\s*=\s*drive/);
    expect(guide).not.toMatch(/\bunreleased main\b|\bon (?:current )?main\b|\bnot yet released\b/i);
  });

  test('syntax.md covers core language features and authoring tooling', async () => {
    const guide = await handle(new Request('https://spocklang.dev/syntax.md'))!.text();
    for (const token of ['Nat', 'exists', 'spock fmt', 'spock.toml', 'spock lsp', '23 tools', 'spock_diff']) {
      expect(guide).toContain(token);
    }
    expect(guide).toMatch(/fn\([^)]*\)/);
    expect(guide).toMatch(/\buse\b/);
    expect(guide).toMatch(/root/i);
    expect(guide).toMatch(/\bany\b/);
    expect(guide).toMatch(/fairness/i);
    expect(guide).toMatch(/\bview\b/i);
  });

  test('migrate_from_tla.md and migrate_from_quint.md cover bidirectional spock migrate workflows', async () => {
    const tla = await handle(new Request('https://spocklang.dev/migrate_from_tla.md'))!.text();
    expect(tla).toContain('spock migrate');
    expect(tla).toContain('--to tla');
    expect(tla).toContain('TypeOK');
    expect(tla).toMatch(/parity|TLC/i);

    const quint = await handle(new Request('https://spocklang.dev/migrate_from_quint.md'))!.text();
    expect(quint).toContain('spock migrate');
    expect(quint).toContain('--to quint');
    expect(quint).toContain('Quint');
    expect(quint).toMatch(/\.qnt/i);
  });

  test('diff.md covers pair, git, and capped semantic diff workflows', async () => {
    const guide = await handle(new Request('https://spocklang.dev/diff.md'))!.text();
    for (const token of [
      'spock diff',
      '--max-states',
      '--workers',
      '--no-cache',
      'SPOCK_TIMINGS=1',
      'SPOCK_NO_CACHE=1',
      'bisimilar',
      'GraphIso.lean',
      'BisimSim.lean',
    ]) expect(guide).toContain(token);
  });

  test('migration.md preserves the 0.13->0.14 and 0.16->0.17 migration facts', async () => {
    const guide = await handle(new Request('https://spocklang.dev/migration.md'))!.text();
    expect(guide).toContain('# Moving from 0.16.0 to 0.17.0');
    expect(guide).toContain('fn(...) { ... }');
    const v14 = guide.indexOf('# Moving from 0.13.0 to 0.14.0');
    expect(v14).toBeGreaterThan(-1);
    const section = guide.slice(v14).replace(/\s+/g, ' ');
    for (const fact of [
      'This guide targets **0.14.0**.',
      'Replace Boolean existential `any` with `exists`',
      '0.13.0: any p: Proc { self.ready[p] }',
      '0.14.0: exists p: Proc { self.ready[p] }',
      'Nondeterministic actions still use `any`.',
      'any p: Proc { self.send(p), self.retry(p) }',
      'Every arm starts from the same state.',
      '`Nat` includes zero.',
      'negative values are errors, not clamps or wrapping conversions.',
      'CPU checks use the existing signed i64 representation and report overflow',
      'SMT uses unbounded naturals.',
      "The default is the nearest containing directory named `spec`, otherwise the entry file's directory.",
      '`--root DIR` overrides module resolution',
      'escaping links and cycles are refused; shared dependencies are allowed.',
      '`--workers N` is one total search/solver budget across the suite',
      "Both suite commands grade each model's `expect`.",
      'Quiet changes presentation only: dots/E, unexpected details, then a summary.',
      'Use `--ignore-expect` in scripts that inspect raw verdicts or require the old exit codes:',
      'one actual report per model with `expected`, `expectation_matched` and `passed`',
      '`spock test` is removed. Run `spock check` with the same arguments',
      'Bare `spock` now runs `spock check`',
      'Proof progress goes to stderr with real phases and obligation counts, never invented state counts',
      'consecution CTIs remain incomplete for an expected violation even if separate triage reaches the pre-state.',
      'Current proof grading recognizes matching initiation failures as reachable violations',
      'Variants use one constructor per line',
      '`spock init [DIR]`',
      '`[check].max_distinct`',
      '`[check].gpu = true`',
      '`spock lsp`',
      'not a published Marketplace package.',
      'Go, pytest, Jest, Vitest, Ruby, Elixir, Erlang, Gleam, Kotlin, C# and Swift',
    ]) expect(section).toContain(fact);
  });

  test('old setup prompts redirect to the read-only install guide', async () => {
    const origin = 'https://spocklang.dev';
    for (const method of ['GET', 'HEAD']) {
      const moved = handle(new Request(origin + '/llms.txt', { method }))!;
      expect(moved.status).toBe(308);
      expect(moved.headers.get('location')).toBe('/install.md');
      expect(await moved.text()).toBe('');
    }
    const head = handle(new Request(origin + '/install.md', { method: 'HEAD' }))!;
    expect(head.status).toBe(200);
    expect(head.headers.get('content-type')).toBe('text/markdown; charset=utf-8');
    expect(await head.text()).toBe('');
    for (const path of ['/install.md', '/llms.txt']) {
      const post = handle(new Request(origin + path, { method: 'POST' }))!;
      expect(post.status).toBe(405);
      expect(post.headers.get('allow')).toBe('GET, HEAD');
    }
  });

  test('serves the playground at /try, which may compile wasm and start a worker', async () => {
    const res = handle(new Request('https://spocklang.dev/try'));
    expect(res!.status).toBe(200);
    const csp = res!.headers.get('content-security-policy')!;
    expect(csp).toContain("script-src 'self' 'wasm-unsafe-eval'");
    expect(csp).toContain("worker-src 'self'");
    expect(csp).toContain("connect-src 'self'");
    expect(csp).not.toContain('unsafe-inline');
    const html = await res!.text();
    expect(html).toContain('<script type="module" src="/try/play.js"></script>');
    // The first example is in the editor before any script runs, escaped.
    const first = EXAMPLES[0]!;
    expect(html).toContain(first.source.slice(0, 60).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;'));
    // The examples' JSON can't close its script element early.
    const json = /<script type="application\/json" id="examples">([^]*?)<\/script>/.exec(html)![1]!;
    expect(JSON.parse(json)).toEqual(EXAMPLES);
    expect(handle(new Request('https://spocklang.dev/try/'))!.status).toBe(301);
    expect(handle(new Request('https://spocklang.dev/try/play.js'))).toBeNull();
    expect(handle(new Request('https://spocklang.dev/try', { method: 'POST' }))!.status).toBe(405);
  });

  test('the landing page links to learn, features, research, benchmarks, changelog, book, and playground', async () => {
    const html = await handle(new Request('https://spocklang.dev/'))!.text();
    expect(html).toContain('href="/learn"');
    expect(html).toContain('href="/features"');
    expect(html).toContain('href="/research"');
    expect(html).toContain('href="/benchmarks"');
    expect(html).toContain('href="/changelog"');
    expect(html).toContain('href="/book"');
    expect(html).toContain('href="/try"');
  });

  test('serves /changelog index and /changelog/:slug release blog posts with strict CSP', async () => {
    const idx = handle(new Request('https://spocklang.dev/changelog'));
    expect(idx?.status).toBe(200);
    expect(idx?.headers.get('content-security-policy')).toContain("default-src 'none'");
    const idxHtml = await idx!.text();
    expect(idxHtml).toContain('<h1 id="changelog-title">Changelog</h1>');
    for (const slug of ['v0.22', 'v0.21', 'v0.20', 'v0.19', 'v0.18', 'v0.17', 'v0.16', 'v0.15', 'v0.14', 'v0.13']) {
      expect(idxHtml).toContain(`id="${slug}"`);
      expect(idxHtml).toContain(`href="/changelog/${slug}"`);
      const postRes = handle(new Request(`https://spocklang.dev/changelog/${slug}`));
      expect(postRes?.status).toBe(200);
      expect(postRes?.headers.get('content-security-policy')).toContain("default-src 'none'");
      const postHtml = await postRes!.text();
      expect(postHtml).toContain('<h1 id="post-title">');
      expect(postHtml).not.toContain('← All releases');
      expect(handle(new Request(`https://spocklang.dev/changelog/${slug}/`))?.status).toBe(301);
      expect(handle(new Request(`https://spocklang.dev/changelog/${slug}.0`))?.status).toBe(301);
    }

    const v22Html = await handle(new Request('https://spocklang.dev/changelog/v0.22'))!.text();
    expect(v22Html).toContain('<h1 id="post-title">Semantic Diffs for Specs</h1>');
    expect(v22Html).toContain('https://spocklang.dev/og/v0.22.png');
    expect(v22Html).toContain('compare/v0.21.0...v0.22.0');
    expect(v22Html).toContain('spock diff');
    expect(v22Html).toContain('verdict: refines_a_b');
    expect(v22Html).not.toContain('\u0000SLOT');

    const v21Html = await handle(new Request('https://spocklang.dev/changelog/v0.21'))!.text();
    expect(v21Html).toContain('<h1 id="post-title">Who broke the contract?</h1>');
    expect(v21Html).toContain('https://spocklang.dev/og/v0.21.png');
    expect(v21Html).toContain('compare/v0.20.0...v0.21.0');
    expect(v21Html).toContain('debit(2, 1)');
    expect(v21Html).not.toContain('\u0000SLOT');

    const v20Html = await handle(new Request('https://spocklang.dev/changelog/v0.20'))!.text();
    expect(v20Html).toContain('<h1 id="post-title">What if both sides break their promises?</h1>');
    expect(idxHtml).toContain('Catch the moment your client and server both break their promises');
    expect(v20Html).not.toContain('\u0000SLOT');
    expect(v20Html).not.toContain('TLC refuses');
    expect(v20Html).not.toContain('choice.spock --model refinement --symbolic');
    for (const needle of [
      'RFD0027',
      'guarantees',
      'exists_var',
      'forall_var',
      'after(',
      'hiding',
      '74 Lean 4 theorems',
      'TypedTLA/TemporalOps.lean',
      'promises.spock --model implication',
      'promises.spock --model contract',
      'choice.spock --model refinement',
      'choice.spock --model hidden_changes',
      'finite, enumerable domains',
      'but not <code>exists_var</code> or <code>refines ... hiding</code>',
      'not an unbounded proof',
      'clauses unchecked',
      'Use the explicit checker for that refinement',
      'Josh Vera',
      'https://github.com/joshvera',
      '#81–#89',
      'i64::MIN',
      'TypeOK',
    ]) expect(v20Html).toContain(needle);

    const v19Html = await handle(new Request('https://spocklang.dev/changelog/v0.19'))!.text();
    for (const needle of [
      'CDCL(T)',
      'proof certificates',
      'Metal GPU LTL liveness engine',
      '46 Lean 4 theorems',
      '--auto-symmetry',
      'RFD0026',
      'spock upgrade',
      '--max-hidden',
      '--require-terminal',
      '--observe-fields',
      'bunkerd',
      'TraceSession',
    ]) expect(v19Html).toContain(needle);
    expect(v19Html.toLowerCase()).not.toContain('spock cloud');
    expect(v19Html.toLowerCase()).not.toContain('p2p mesh');

    const v16Html = await handle(new Request('https://spocklang.dev/changelog/v0.16'))!.text();
    expect(v16Html).toContain(
      '<h1 id="post-title">Faster Metal search, automatic state reduction, and better spec composition</h1>',
    );
    for (const needle of [
      'MTLBinaryArchive',
      'https://x.com/praveenperera',
      'https://github.com/praveenperera/warpspec',
      'TwoPhase (9 RMs)',
      '136 ms',
      'TCommit (14 RMs)',
      '88 ms',
      'EWD426 TokenRing',
      '115 ms',
      'Cone-of-Influence',
      'Partial-Order Reduction',
      'TypedTLA/COI.lean',
      'TypedTLA/POR.lean',
      'data-viz="coi"',
      '/changelog-viz.js',
      'turmoil',
      'tear_spock',
      'tear-spock',
      '--json-out',
      '--exact',
    ]) expect(v16Html).toContain(needle);

    expect(handle(new Request('https://spocklang.dev/changelog/'))?.status).toBe(301);
    expect(handle(new Request('https://spocklang.dev/changelog', { method: 'POST' }))?.status).toBe(405);
    expect(handle(new Request('https://spocklang.dev/changelog/v0.16', { method: 'POST' }))?.status).toBe(405);
    expect(handle(new Request('https://spocklang.dev/changelog/v9.99'))?.status).toBe(404);
  });

  test('serves /learn hub with strict CSP, playground, guide, and /compare links', async () => {
    const res = handle(new Request('https://spocklang.dev/learn'));
    expect(res?.status).toBe(200);
    expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
    const html = await res!.text();
    expect(html).toContain('<h1 id="learn-title">Learn Spock</h1>');
    expect(html.split('<footer')[0]).not.toContain('href="/book"');
    expect(html.split('<footer')[0]).not.toContain('The Little Checker');
    expect(html).toContain('href="/try"');
    expect(html).toContain('href="/install"');
    expect(html).toContain('href="/syntax.md"');
    expect(html).toContain('href="/migrate_from_tla.md"');
    expect(html).toContain('href="/migrate_from_quint.md"');
    expect(html).toContain('href="/daemon.md"');
    expect(html).toContain('href="/bug_hunting.md"');
    expect(html).toContain('href="/migration.md"');
    expect(html).toContain('href="/diff.md"');
    expect(html).toContain('href="/compare/tla"');
    expect(html).toContain('href="/compare/quint"');
    expect(html).toContain('href="/compare/lemmascript"');
    expect(handle(new Request('https://spocklang.dev/learn/'))?.status).toBe(301);
    expect(handle(new Request('https://spocklang.dev/learn', { method: 'POST' }))?.status).toBe(405);
  });

  test('serves /benchmarks with strict CSP and unified rubric x engine matrix', async () => {
    const res = handle(new Request('https://spocklang.dev/benchmarks'));
    expect(res?.status).toBe(200);
    expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
    const html = await res!.text();
    expect(html).toContain('<h1 id="bench-title">Benchmarks</h1>');
    expect(html).toContain('umatrix-facts');
    expect(html).toContain('umatrix-plot-line');
    expect(html).toContain('umatrix-cell-na');
    expect(html).toContain('Live RSS across exploration');
    expect(html).toContain('RTX 2080 Ti');
    expect(html).not.toContain('v0.17');
    expect(html).not.toContain('Back to spock');
    expect(html).toContain('umatrix-row');
    expect(html).toContain('158 Real-Specs Arena');
    const deep = handle(new Request('https://spocklang.dev/benchmarks/arena-158-auto'));
    expect(deep?.status).toBe(200);
    expect(await deep!.text()).toContain('aria-expanded="true"');
    expect(handle(new Request('https://spocklang.dev/benchmarks/'))?.status).toBe(301);
    expect(handle(new Request('https://spocklang.dev/benchmarks', { method: 'POST' }))?.status).toBe(405);
  });

  test('skips removed /bughunt route and enforces identical shared topbar across every page including /try and /book', async () => {
    expect(handle(new Request('https://spocklang.dev/bughunt'))).toBeNull();
    const routes = ['/', '/try', '/learn', '/features', '/benchmarks', '/research', '/changelog', '/compare', '/book'];
    for (const route of routes) {
      const res = handle(new Request(`https://spocklang.dev${route}`));
      expect(res?.status).toBe(200);
      const html = await res!.text();
      expect(html).toContain('<header class="topbar">');
      expect(html).toContain('<a href="/try"');
      expect(html).toContain('<a href="/learn"');
      expect(html).toContain('<a href="/features"');
      expect(html).toContain('<a href="/research"');
      expect(html).toContain('<a href="/benchmarks"');
      expect(html).toContain('<a href="/changelog"');
      expect(html).not.toContain('href="/bughunt"');
    }
  });

  test('serves /compare index and deep comparison pages (/compare/tla, /compare/quint, /compare/lemmascript)', async () => {
    for (const [route, needle] of [
      ['/compare', 'Compare Spock'],
      ['/compare/tla', 'Spock vs TLA+'],
      ['/compare/quint', 'Spock vs Quint'],
      ['/compare/lemmascript', 'Spock vs LemmaScript'],
    ] as const) {
      const res = handle(new Request(`https://spocklang.dev${route}`));
      expect(res?.status).toBe(200);
      expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
      const html = await res!.text();
      expect(html).toContain(needle);
      expect(handle(new Request(`https://spocklang.dev${route}/`))?.status).toBe(301);
      expect(handle(new Request(`https://spocklang.dev${route}`, { method: 'POST' }))?.status).toBe(405);
    }
    expect(handle(new Request('https://spocklang.dev/compare/tlaplus'))?.status).toBe(301);
    expect(handle(new Request('https://spocklang.dev/compare/tlc'))?.status).toBe(301);

    const tlaHtml = await handle(new Request('https://spocklang.dev/compare/tla'))!.text();
    for (const needle of [
      'guarantees',
      '-+-&gt;',
      'exists_var',
      'forall_var',
      'refines ... hiding',
      'Apalache',
      'WarpSpec',
      'Everystate',
      '100+ Lean 4 theorems',
      'TemporalOps.lean',
    ]) expect(tlaHtml).toContain(needle);

    const quintHtml = await handle(new Request('https://spocklang.dev/compare/quint'))!.text();
    for (const needle of ['guarantees', 'exists_var', 'forall_var', '100+ theorems', 'TemporalOps.lean']) {
      expect(quintHtml).toContain(needle);
    }
  });

  test('serves /research with strict CSP, companion papers, BibTeX, and Lean 4 index', async () => {
    const res = handle(new Request('https://spocklang.dev/research'));
    expect(res?.status).toBe(200);
    expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
    const html = await res!.text();
    expect(html).toContain('<h1 id="research-title">Research</h1>');
    expect(html).toContain('/typed-tla.pdf');
    expect(html).toContain('/paper.pdf');
    expect(html).toContain('@techreport{ostera2026typedtla');
    expect(html).toContain('@techreport{ostera2026spock');
    expect(html).toContain('COI.lean');
    expect(html).toContain('POR.lean');
    expect(html).toContain('Probability.lean');
    expect(html).toContain('CompactGraph.lean');
    expect(html).toContain('GraphIso.lean');
    expect(html).toContain('BisimSim.lean');
    expect(html).toContain('LazySets.lean');
    expect(html).toContain('RFD0001–RFD0028');
    expect(handle(new Request('https://spocklang.dev/research/'))?.status).toBe(301);
    expect(handle(new Request('https://spocklang.dev/research', { method: 'POST' }))?.status).toBe(405);
  });

  test('serves /features with strict CSP and all Spock logics and engines', async () => {
    const res = handle(new Request('https://spocklang.dev/features'));
    expect(res?.status).toBe(200);
    expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
    const html = await res!.text();
    expect(html).toContain('<h1 id="features-title">Features &amp; Logics</h1>');
    for (const token of [
      'wrapping_add',
      'weakly_fair',
      'guarantees',
      'exists_var',
      'forall_var',
      'hiding',
      'TemporalOps.lean',
      '100+ theorems',
      'once',
      'within',
      'possibly',
      'almost_surely',
      'inductive',
      'Cone-of-Influence',
      'Partial-Order Reduction',
      'vitest-spock',
      'tear-spock',
      'tear_spock',
      'turmoil',
    ]) expect(html).toContain(token);
    expect(html).toContain('class="feat-section" id="types"');
    expect(html).toContain('class="feat-section is-reversed" id="actions"');
    expect(html).toContain('<span class="feat-num">01</span>');
    expect(html).toContain('<span class="feat-num">10</span>');
    expect(html).toContain('<span class="feat-num">11</span>');
    expect(handle(new Request('https://spocklang.dev/features/'))?.status).toBe(301);
    expect(handle(new Request('https://spocklang.dev/features', { method: 'POST' }))?.status).toBe(405);
  });

  test('release example links lead to source files and book chapters, not playground inputs', async () => {
    const origin = 'https://spocklang.dev';
    const repo = 'https://github.com/leostera/spock';
    const html = await handle(new Request(`${origin}/features`))!.text();
    const guide = await handle(new Request(`${origin}/install.md`))!.text();
    expect(html).toContain('Spock 0.22.0 CLI');
    expect(guide).toContain('## Examples from Spock 0.22.0');
    expect(html).toContain(`href="${repo}/tree/v0.22.0/examples"`);
    expect(guide).toContain(`${repo}/tree/v0.22.0/examples`);

    for (const [file, chapter] of [
      ['recovery_routes.spock', 'paths-and-deadlines'],
      ['lease_deadline.spock', 'paths-and-deadlines'],
      ['signed_release.spock', 'history-at-joins'],
      ['retry_delivery.spock', 'chance-and-schedulers'],
      ['sequence_window.spock', 'machine-arithmetic'],
    ] as const) {
      const source = `${repo}/blob/v0.22.0/examples/${file}`;
      expect(html).toContain(`href="${source}"`);
      expect(guide).toContain(source);
      expect(readFileSync(resolve(import.meta.dir, '../../../examples', file), 'utf8').trim()).not.toBe('');
      expect(html).toContain(`href="/book/${chapter}"`);
      expect(guide).toContain(`${origin}/book/${chapter}`);
      expect(handle(new Request(`${origin}/book/${chapter}`))?.status).toBe(200);
      expect(EXAMPLES.some((example) => example.file.split('/').pop() === file)).toBe(false);
    }
  });

  test("the playground's examples are specs/ as they are now", () => {
    // If this fails, run `bun scripts/examples.ts`.
    expect(readFileSync(OUT, 'utf8')).toBe(render());
    expect(new Set(EXAMPLES.map((e) => e.id)).size).toBe(EXAMPLES.length);
    expect(EXAMPLES[0]!.source).not.toContain('&& self.not_committed();');
  });

  test('all pages share consistent shell, prose column width, strict CSP, and defined CSS tokens', async () => {
    const pages = ['/', '/learn', '/features', '/research', '/benchmarks', '/benchmarks/arena-158-auto', '/compare', '/changelog', '/changelog/v0.22', '/changelog/v0.21', '/changelog/v0.20', '/changelog/v0.19', '/changelog/v0.18', '/changelog/v0.17', '/changelog/v0.16'];
    for (const path of pages) {
      const res = handle(new Request(`https://spocklang.dev${path}`));
      expect(res?.status).toBe(200);
      expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
      const html = await res!.text();
      expect(html).toContain('media="(prefers-color-scheme: dark)"');
      expect(html).toContain('href="/fonts/bricolage.woff2"');
      expect(html).toContain('href="/changelog/v0.22"');
      expect(html).toContain('href="/changelog"');
      expect(html).not.toMatch(/ style=/);
    }
    for (const prosePath of ['/research', '/changelog', '/changelog/v0.22', '/changelog/v0.21', '/changelog/v0.20', '/changelog/v0.19', '/changelog/v0.18', '/changelog/v0.17', '/changelog/v0.16']) {
      const html = await handle(new Request(`https://spocklang.dev${prosePath}`))!.text();
      expect(html).toContain('class="container col-prose"');
    }
    const css = readFileSync(resolve(import.meta.dir, '../public/site.css'), 'utf8');
    const defs = new Set([...css.matchAll(/(--[a-z0-9-]+)\s*:/g)].map((m) => m[1]!));
    const uses = [...new Set([...css.matchAll(/var\((--[a-z0-9-]+)\)/g)].map((m) => m[1]!))];
    expect(uses.filter((v) => !defs.has(v))).toEqual([]);
  });

  test('rejects POST with 405 and delegates static assets to ASSETS', () => {
    const post = handle(new Request('https://spocklang.dev/', { method: 'POST' }));
    expect(post?.status).toBe(405);
    expect(handle(new Request('https://spocklang.dev/site.css'))).toBeNull();
    expect(handle(new Request('https://spocklang.dev/install.sh'))).toBeNull();
  });

  test('install.sh checks SHA256SUMS.txt and targets leostera/spock', () => {
    const script = readFileSync(resolve(import.meta.dir, '../public/install.sh'), 'utf8');
    expect(script).toContain('leostera/spock');
    expect(script).toContain('SHA256SUMS.txt');
    expect(script).toContain('x86_64-unknown-linux-musl');
    expect(script).toContain('aarch64-apple-darwin');
  });

  test('all code samples across features, compare, changelog, and book are syntax-highlighted', async () => {
    const cases: readonly [string, readonly string[]][] = [
      ['/features', ['<span class="k">action</span>', '<span class="b">weakly_fair</span>', '<span class="t">u8</span>', '<span class="g">--gpu</span>']],
      ['/compare/tla', ['<span class="k">VARIABLES</span>', '<span class="b">\\in</span>', '<span class="k">action</span>', '<span class="t">RMState</span>']],
      ['/compare/quint', ['<span class="k">action</span>', '<span class="t">Set</span>', '<span class="f">tmCommit</span>']],
      ['/compare/lemmascript', ['<span class="b">//@</span>', '<span class="k">requires</span>', '<span class="k">function</span>', '<span class="k">invariant</span>']],
      ['/changelog/v0.22', ['<span class="k">struct</span>', '<span class="k">action</span>', '<span class="k">model</span>']],
      ['/changelog/v0.21', ['<span class="k">where</span>', '<span class="k">requires</span>', '<span class="k">ensures</span>']],
      ['/changelog/v0.20', ['<span class="f">guarantees</span>', '<span class="f">after</span>', '<span class="b">always</span>', '<span class="k">via</span>']],
      ['/changelog/v0.19', ['<span class="k">actor</span>', '<span class="k">receive</span>', '<span class="k">send_all</span>']],
      ['/changelog/v0.17', ['<span class="k">struct</span>', '<span class="g">#', '<span class="t">Rational</span>']],
      ['/book/2-forks-in-the-road', ['<span class="k">action</span>', '<span class="k">require</span>', '<span class="t">DeskLamp</span>', '<span class="n">0</span>']],
    ];
    for (const [path, needles] of cases) {
      const res = handle(new Request(`https://spocklang.dev${path}`));
      expect(res?.status).toBe(200);
      const html = await res!.text();
      for (const needle of needles) {
        expect(html).toContain(needle);
      }
    }
  });

  test('the homepage and checker table show one best time per tool and model', async () => {
    const html = await handle(new Request('https://spocklang.dev/'))!.text();
    const details = await handle(new Request('https://spocklang.dev/benchmarks'))!.text();
    expect(html).toContain('Best time per tool');
    expect(details).toContain('Apple M4 Pro');
    expect(details).toContain('Threadripper 2990WX');
    expect(details).toContain('<th>sTLA+</th>');
    expect(details).toContain('2026-12-31-checkers.json');
    expect(heroTabs).toHaveLength(4);
    for (const [index, tab] of heroTabs.entries()) {
      const row = featuredGroup.rows[index]!;
      const panel = html.split(`id="hchart-macos-${tab.id}"`)[1]!.split('hero-axis-row')[0]!;
      const drawer = details.split(`data-detail-for="${row.slug}"`)[1]!.split('</tr>')[0]!;
      expect(drawer).toContain(row.reproduceCmd);
      expect(drawer).toContain('Apple M4 Pro');
      expect(panel).not.toMatch(/CPU|GPU|Metal|CUDA/);
      expect(new Set(tab.bars.map((bar) => bar.checker)).size).toBe(8);
      expect(tab.bars).toHaveLength(8);
      expect(panel).toContain('sTLA+');
      expect(panel).toContain('ttla');
      expect(panel).not.toMatch(/NaN|Infinity|null/);
      const times = tab.bars.flatMap((bar) => bar.secs === undefined ? [] : [bar.secs]);
      expect(times.every((t) => Number.isFinite(t) && t > 0)).toBe(true);
      expect(times).toEqual([...times].sort((a, b) => a - b));
      expect([...panel.matchAll(/data-secs="([^"]+)"/g)].map((m) => Number(m[1]))).toEqual(times);
      expect(row.telemetry.bars.map((bar) => bar.secs)).toEqual(times);
      expect(row.stla?.kind).toBe('ok');
      expect(row.ttla?.kind).toBe('ok');
      expect(row.spock.kind).toBe('ok');
    }
  });

  test('hero chart switches between the macOS and Linux measurements without mixing hosts', async () => {
    const html = await handle(new Request('https://spocklang.dev/'))!.text();
    expect(html).toContain('class="hero-platform-switch"');
    expect(html).toContain('id="hchart-platform-macos"');
    expect(html).toContain('id="hchart-platform-linux"');
    expect(html).toContain('role="tablist" aria-label="Benchmark platform"');
    const linuxPanel = html.split('id="hchart-platform-panel-linux"')[1]!.split('hero-chart-foot')[0]!;
    expect(linuxPanel.split('>')[0]).toContain('hidden');
    const macPanel = html.split('id="hchart-platform-panel-macos"')[1]!.split('id="hchart-platform-panel-linux"')[0]!;
    expect(macPanel.split('>')[0]).not.toContain('hidden');
    for (const tab of heroTabs) {
      const macBody = macPanel.split(`id="hchart-macos-${tab.id}"`)[1]!.split('hero-axis-row')[0]!;
      const linuxBody = linuxPanel.split(`id="hchart-linux-${tab.id}"`)[1]!.split('hero-axis-row')[0]!;
      expect(macBody).toContain('data-bench-row');
      expect(linuxBody).toContain('data-bench-row');
      expect(macBody).not.toBe(linuxBody);
    }
    const css = readFileSync(resolve(import.meta.dir, '../public/site.css'), 'utf8');
    expect(css).toContain('.hero-platform-switch');
    expect(css).toContain('.hero-platform-btn');
    const js = readFileSync(resolve(import.meta.dir, '../public/site.js'), 'utf8');
    expect(js).toContain('.hero-platform-panel');
    // The generic tablist controller must scope to a tablist's own tabs, not nested ones.
    expect(js).toContain(`tab.closest('[role="tablist"]') === list`);
  });

  test('benchmark regions have distinct names and one disclosure per host-specific drawer', async () => {
    const html = await handle(new Request('https://spocklang.dev/benchmarks/linux-two-phase-9'))!.text();
    const regions = [...html.matchAll(/class="umatrix-wrap" role="region" aria-label="([^"]+)" tabindex="0"/g)];
    expect(new Set(regions.map(m => m[1])).size).toBe(6);
    expect(html.match(/class="umatrix-cue"/g)).toHaveLength(6);
    expect(html).not.toMatch(/<tr [^>]*(tabindex|aria-expanded|role="button")/);
    const controls = [...html.matchAll(/<button type="button" class="umatrix-disclosure" aria-expanded="(true|false)" aria-controls="([^"]+)"/g)];
    const drawers = [...html.matchAll(/class="umatrix-detail-row" id="([^"]+)"/g)].map(m => m[1]);
    expect(controls.map(m => m[2])).toEqual(drawers);
    expect(new Set(drawers).size).toBe(drawers.length);
    expect(controls.filter(m => m[1] === 'true').map(m => m[2])).toEqual(['detail-linux-two-phase-9']);
    expect(html).toContain('id="detail-two-phase-9" data-detail-for="two-phase-9" hidden');
    expect(html).toContain('id="detail-linux-two-phase-9" data-detail-for="linux-two-phase-9">');
  });

  test('the cold-cache table on /benchmarks agrees with its JSON source', async () => {
    const details = await handle(new Request('https://spocklang.dev/benchmarks'))!.text();
    const cold = JSON.parse(readFileSync(resolve(import.meta.dir, '../../../bench/results/2027-01-01-spock-cold-cache.json'), 'utf8')) as {
      platforms: Record<string, {
        label: string;
        cold_s: Record<string, number>;
        warm_s: Record<string, number>;
        no_daemon_s?: Record<string, number>;
        fastest_other?: Record<string, { tool: string; secs: number }>;
      }>;
    };
    const section = details.split('id="cold-cache"')[1]!.split('</table>')[0]!;
    expect(section).toContain('Spock cold cache vs warm cache');
    expect(section).toContain('2027-01-01-spock-cold-cache.json');
    const fmt = (s: number): string => (s < 0.01 ? `${(s * 1000).toFixed(1)} ms` : s < 1 ? `${Math.round(s * 1000)} ms` : s < 10 ? `${s.toFixed(2)} s` : `${s.toFixed(1)} s`);
    for (const [platformId, p] of Object.entries(cold.platforms)) {
      expect(section).toContain(`${p.label} cold`);
      expect(section).toContain(`${p.label} warm`);
      for (const [key, secs] of Object.entries(p.cold_s)) {
        expect(section).toContain(fmt(secs));
        expect(p.warm_s[key]).toBeDefined();
        expect(section).toContain(fmt(p.warm_s[key]!));
      }
      expect(platformId).toBeTruthy();
    }
    // Where a cold start is slower than the fastest other tool, the page says so with the
    // same-host numbers instead of leaving the reader to spot it across two tables.
    for (const p of Object.values(cold.platforms)) {
      for (const [key, coldSecs] of Object.entries(p.cold_s)) {
        const other = p.fastest_other?.[key];
        if (!other || coldSecs < other.secs) continue;
        expect(section).toContain(fmt(coldSecs));
        expect(section).toContain(other.tool);
        expect(section).toContain(fmt(other.secs));
      }
    }
    // A cold kernel cache on an already-running GPU worker is not a first launch on a fresh
    // machine, so the host that reused a worker must be named.
    for (const p of Object.values(cold.platforms)) {
      if ((p as { cold_resident_worker?: boolean }).cold_resident_worker) {
        expect(section).toContain(`On ${p.label} the timed cold launches reuse an already-running GPU worker`);
      }
    }
    expect(section).toContain('not a cold-driver measurement');
    expect(section).toContain('ttla used CPU fallback because Metal was unavailable');
    expect(section).not.toContain('fresh machine');
    const withNoDaemon = Object.values(cold.platforms).filter((p) => p.no_daemon_s);
    expect(withNoDaemon.length).toBeGreaterThan(0);
    for (const p of withNoDaemon) {
      expect(section).toContain(`${p.label} cold, no worker`);
      for (const secs of Object.values(p.no_daemon_s!)) expect(section).toContain(fmt(secs));
    }
    for (const p of Object.values(cold.platforms)) {
      const first = (p as { first_launch_s?: number }).first_launch_s;
      if (first === undefined) continue;
      expect(section).toContain(`Starting the worker on TwoPhase (9 RMs): ${p.label} ${fmt(first)}`);
    }
  });

  test('every cold-cache cell is the fastest of its own samples', async () => {
    // The page says "the fastest of three cold samples is shown", so each cell must be the
    // minimum of the samples kept beside it — including the first-launch cell, which used to
    // be a hand-typed number and drifted from the raw trials.
    const cold = JSON.parse(readFileSync(resolve(import.meta.dir, '../../../bench/results/2027-01-01-spock-cold-cache.json'), 'utf8')) as {
      versions: { spock: string };
      platforms: Record<string, {
        label: string;
        spock_sha256_16: string;
        spock_version?: string;
        commit?: string;
        cold_s: Record<string, number>;
        cold_samples_s: Record<string, number[]>;
        warm_s: Record<string, number>;
        warm_samples_s: Record<string, number[]>;
        no_daemon_s?: Record<string, number>;
        no_daemon_samples_s?: Record<string, number[]>;
        first_launch_s?: number;
        first_launch_samples_s?: number[];
      }>;
    };
    const pairs = [
      ['cold_s', 'cold_samples_s'],
      ['warm_s', 'warm_samples_s'],
      ['no_daemon_s', 'no_daemon_samples_s'],
    ] as const;
    for (const [platformId, p] of Object.entries(cold.platforms)) {
      for (const [cellKey, samplesKey] of pairs) {
        const cells = p[cellKey];
        if (!cells) continue;
        const samples = p[samplesKey]!;
        for (const [key, secs] of Object.entries(cells)) {
          const kept = samples[key]!;
          expect(kept.length).toBe(3);
          expect(secs).toBe(Math.min(...kept));
        }
      }
      if (p.first_launch_s !== undefined) {
        const kept = p.first_launch_samples_s;
        expect(kept).toBeDefined();
        expect(kept!.length).toBe(3);
        expect(p.first_launch_s).toBe(Math.min(...kept!));
      }
      // The snapshot names the binary it measured, and the commit only when it is known.
      expect(p.spock_sha256_16).toMatch(/^[0-9a-f]{16}$/);
      if (p.commit) expect(p.commit).toMatch(/^[0-9a-f]{8}$/);
      expect(platformId).toBeTruthy();
    }
    // The release version is only claimed once the tag exists: an unreleased build says so.
    // When the hosts ran different builds the top-level field names both, so a dev build
    // can never read as the release. A main build that reports the previous version is
    // labelled `<reported>+<commit> (pre-v0.22.0)` rather than as the release.
    const release = /^0\.22\.0(-dev)? \([0-9a-f]{8}\)$/;
    const preRelease = /^0\.21\.0\+[0-9a-f]{8} \(pre-v0\.22\.0\)$/;
    for (const part of cold.versions.spock.split('; ')) {
      const build = part.replace(/ on (macOS|Linux)$/, '');
      expect(release.test(build) || preRelease.test(build), build).toBe(true);
    }
    for (const p of Object.values(cold.platforms)) {
      if (p.spock_version) expect(cold.versions.spock).toContain(p.spock_version);
    }
  });

  test('only complete samples with matching generated and distinct counts can win', () => {
    const counts = { generated: 200, distinct: 90 };
    const time = (seconds: number[]) => verifiedTime({ ...counts, seconds }, counts);
    expect(time([3, 1, 2])).toEqual({ kind: 'ok', secs: 1 });
    expect(time([15])).toEqual({ kind: 'ok', secs: 15 });
    for (const samples of [[], [1], [0, 1, 2], [1, 2], [2, 1, NaN], [Infinity]]) {
      expect(time(samples).kind).toBe('err');
    }
    for (const wrong of [{ distinct: 91 }, { generated: 201 }]) {
      expect(verifiedTime({ ...counts, ...wrong, seconds: [20] }, counts).kind).toBe('err');
    }
    expect(verifiedTime({ status: 'timeout' }, counts).kind).toBe('err');
  });

  test('choose the fastest valid launch across configurations regardless of their order', () => {
    const counts = { generated: 200, distinct: 90 };
    const first = { ...counts, seconds: [0.8, 0.9, 0.7] };
    const second = { ...counts, seconds: [1.2, 0.6, 1.1] };
    const mismatch = { ...first, distinct: 91, seconds: [0.1, 0.2, 0.3] };
    const timeout = { status: 'timeout' };
    const best = { kind: 'ok', secs: 0.6 } as const;
    expect(fastestRun([first, second], counts)).toEqual({ cell: best, index: 1 });
    expect(fastestRun([second, first], counts)).toEqual({ cell: best, index: 0 });
    expect(fastestRun([timeout, mismatch, second, undefined], counts)).toEqual({ cell: best, index: 2 });
    expect(fastestRun([timeout, undefined], counts).cell).toEqual({ kind: 'err', label: '>120 s' });
    expect(fastestRun([undefined], counts).cell.kind).toBe('na');
  });

  test('a missing result never enters the benchmark scale, ranking or replay', () => {
    const tab = { id: 'tokenring', label: 'Ring', title: 'Token Ring', states: '823,543 states' };
    // Earlier matrix snapshots serialized Number('error') as null.
    const untimed = [
      { checker: 'Quint', kind: 'other' as const, status: 'error' },
      ...[null, 'error', 0, -1, NaN, Infinity].map((secs) => ({ checker: 'invalid', kind: 'other' as const, secs: secs as number })),
    ];
    const html = heroBenchChart([{ ...tab, bars: [
      { checker: 'other', kind: 'other', secs: 0.25 },
      { checker: 'spock', kind: 'spock', secs: 0.5 },
      ...untimed,
    ] }]);
    expect(html.match(/data-secs="[^"]*"/g)).toEqual(['data-secs="0.25"', 'data-secs="0.5"']);
    expect(html).toContain('>error</span>');
    expect(html).not.toMatch(/NaN|Infinity|null/);
    expect(html.match(/data-bar-badge/g)).toHaveLength(1);
    const empty = heroBenchChart([{ ...tab, bars: untimed }]);
    expect(empty).toContain('data-bench-replay disabled');
    expect(empty).not.toMatch(/data-bench-row|NaN|Infinity|null/);
  });

  test('landing hero benchmark replay runs 1:1 for 4s then time-warps remaining work into 2s', async () => {
    const html = await handle(new Request('https://spocklang.dev/'))!.text();
    expect(html).toContain('data-bench-warp');
    const js = readFileSync(resolve(import.meta.dir, '../public/site.js'), 'utf8');
    const fnMatch = js.match(/const HERO_REALTIME_SECS[\s\S]*?function benchSimState[\s\S]*?\n\}/);
    expect(fnMatch).not.toBeNull();
    const benchSimState = new Function(`${fnMatch![0]}; return benchSimState;`)() as (
      wallSecs: number,
      totalSecs: number,
    ) => { simSecs: number; speed: number };

    // Short run stays 1:1 real time
    expect(benchSimState(3.5, 5)).toEqual({ simSecs: 3.5, speed: 1 });
    // Long 50 s run stays 1:1 through 4 s, smoothly accelerates after 4 s, and finishes at 6 s
    expect(benchSimState(0.5, 50)).toEqual({ simSecs: 0.5, speed: 1 });
    expect(benchSimState(4.0, 50)).toEqual({ simSecs: 4.0, speed: 1 });
    const mid = benchSimState(5.0, 50);
    expect(mid.simSecs).toBeGreaterThan(5);
    expect(mid.simSecs).toBeLessThan(50);
    expect(mid.speed).toBeGreaterThan(10);
    const end = benchSimState(6.0, 50);
    expect(end.simSecs).toBe(50);
  });
});
