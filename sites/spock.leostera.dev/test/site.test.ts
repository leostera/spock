import { describe, expect, test } from 'bun:test';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { OUT, render } from '../scripts/examples.ts';
import { EXAMPLES } from '../src/try/examples.ts';
import { handle } from '../src/worker.ts';
import { paint } from '../src/sessions.ts';

describe('spock.leostera.dev worker', () => {
  test('book and playground color exists without matching identifier prefixes', () => {
    expect(paint('exists n: 0..=2 { n == 1 }', 'editor')).toContain('<span class="k">exists</span>');
    const source = readFileSync(resolve(import.meta.dir, '../public/try/play.js'), 'utf8');
    const pattern = source.match(/const KEYWORDS =\n\s*\/(.+)\/g;/)?.[1];
    expect(pattern).toBeDefined();
    const keywords = new RegExp(pattern!, 'g');
    expect('exists'.match(keywords)).toEqual(['exists']);
    expect('exists_in_name'.match(keywords)).toBeNull();
  });
  test('serves landing page HTML with strict CSP', async () => {
    const res = handle(new Request('https://spock.leostera.dev/'));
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
    expect(html).toContain('tla-ts');
    expect(html).toContain('Quint');
    expect(html).toContain('everystate');
    expect(html).toContain('warpspec');
    expect(html).toContain('data-bench-replay');
    expect(html).toContain('href="/book"');
    expect(html).toContain('href="/install.md">install.md</a>');
    expect(html).toContain('data-copy="Fetch and follow the instructions at https://spock.leostera.dev/install.md to set up spock in this project."');
    expect(html).not.toContain('/llms.txt');
    expect(html).toContain('/paper.pdf');
    expect(html).toContain('/typed-tla.pdf');
  });

  test('serves the install guide as Markdown', async () => {
    const res = handle(new Request('https://spock.leostera.dev/install.md'));
    expect(res).not.toBeNull();
    expect(res!.status).toBe(200);
    expect(res!.headers.get('content-type')).toBe('text/markdown; charset=utf-8');
    expect(res!.headers.get('x-content-type-options')).toBe('nosniff');
    const txt = await res!.text();
    expect(txt).toContain('spock skill');
    expect(txt).toContain('spock_trace');
    expect(txt).toContain('vitest-spock');
    // The example reads the post-state from the system rather than scripting the expected trace.
    expect(txt).toContain('action: "cancel", args: [], state: { free: stock.free, held: stock.held }');
    expect(txt).toContain('requireAllFields: true');
    expect(txt).toContain('requireFields');
    // Agents install or upgrade to the latest release, never keep whatever is installed.
    expect(txt).toContain('releases/latest');
    expect(txt).toContain('install.sh | sh');
    expect(txt).toContain('spock-cli@latest');
    expect(txt).not.toMatch(/\(v0\.\d+\)/);
  });

  test('project onboarding uses spec/ with bare and explicit commands', async () => {
    const guide = await handle(new Request('https://spock.leostera.dev/install.md'))!.text();
    const workflow = guide.slice(guide.indexOf('## Workflow in a project'));
    expect(workflow).toContain('spec/<protocol>.spock');
    for (const command of [
      'spock spec/',
      'spock check spec/protocol.spock --model small',
      'spock check --gpu spec/protocol.spock --model large',
      'spock prove spec/protocol.spock --model any_n --triage-depth 6',
      'spock check spec/protocol.spock --model any_n --symbolic --depth 8',
    ]) expect(workflow).toContain(command);
    expect(workflow).not.toContain('specs/');
    expect(workflow).toContain('Bare `spock` is `spock check` with the same arguments and defaults to `./spec`');
    expect(workflow).toContain('each model\'s `expect`');
  });

  test('the install guide covers 0.14.0 and preserves the 0.13.0 migration boundary', async () => {
    const guide = await handle(new Request('https://spock.leostera.dev/install.md'))!.text();
    const release = guide.indexOf('## New in Spock 0.14.0');
    expect(release).toBeGreaterThan(guide.indexOf('## Keep verifying'));
    expect(guide).not.toContain('unreleased');
    expect(guide).toContain('In 0.14.0 these grade each model\'s `expect`');
    const section = guide.slice(release).replace(/\s+/g, ' ');
    for (const fact of [
      'These features shipped in 0.14.0.',
      'https://github.com/leostera/spock/blob/main/docs/migration.md',
      '`exists x: T { .. }` is the Boolean "there is" quantifier.',
      '0.14.0 rejects it in a `Bool` expression',
      '`any p: Proc { self.a(p), self.b(p) }` takes either step for each `p`',
      '0.13.0 has no `exists`',
      'including zero',
      'a negative value is an error, never clamped or wrapped',
      'checked signed 64-bit integer, so overflow is an error',
      '`spock prove` and `--symbolic` treat it as unbounded',
      '`--root DIR` if given, else the entry file\'s nearest ancestor directory named `spec`, else the entry file\'s own directory',
      'import cycles are errors',
      'one total `--workers N` budget',
      'Each model is graded against its `expect`, `ok` by default.',
      '`--quiet` prints `.` or `E` per model',
      '`--ignore-expect` gives raw actual-outcome exits',
      'one report per model as JSON lines, with `expected`, `expectation_matched` and `passed`',
      '`spock test` is removed: run `spock check` with the same arguments.',
      'Bare `spock` is `spock check` with the same arguments.',
      'It counts obligations, never states',
      'A consecution CTI never matches `expect = invariant(..)`',
      'A matching initiation failure is a reachable violation',
      'variants are vertical',
      '`spock init [DIR]`',
      '`[check].max_distinct`',
      '`[check].gpu = true`',
      '`spock lsp`',
      'not on the Marketplace',
      'Go, pytest, Jest, Ruby, Elixir, Erlang, Gleam, Kotlin, C# and Swift',
      'unpublished examples, not new integration packages',
    ]) expect(section).toContain(fact);
    expect(guide).toContain('spock generate FILE --model NAME --json');
    expect(guide).toContain('without searching');
  });

  test('setup asks before starting a spec-driven bug hunt and preserves proof boundaries', async () => {
    const guide = await handle(new Request('https://spock.leostera.dev/install.md'))!.text();
    const consent = guide.indexOf('## Choose how far to go');
    const workflow = guide.indexOf('## Workflow in a project');
    expect(consent).toBeGreaterThan(guide.indexOf('## Learn the language'));
    expect(workflow).toBeGreaterThan(consent);
    expect(guide).toContain('Do you want just the setup, or a spec-driven bug hunt?');
    expect(guide).toContain('wait for the answer');
    expect(guide).toContain('If the user wants **setup only**, stop');
    expect(guide).toContain('The opt-in does not authorize production access');
    for (const step of [
      'Map the promised behavior', 'Challenge the design', 'Drive the real implementation',
      'Turn a discrepancy into a test', 'Repair and replay', 'Prove what can be proved',
      'Repeat within the agreed scope',
    ]) expect(guide).toContain(step);
    expect(guide).toContain('A regression test must fail before the fix and pass after it.');
    expect(guide).toContain("a matching finite prefix alone doesn't establish completion");
    expect(guide).toContain("a proof of the model isn't a proof");
    expect(guide).toContain('obligations as not checked, not passes.');
  });

  test('old setup prompts redirect to the read-only install guide', async () => {
    const origin = 'https://spock.leostera.dev';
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
    const res = handle(new Request('https://spock.leostera.dev/try'));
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
    expect(handle(new Request('https://spock.leostera.dev/try/'))!.status).toBe(301);
    expect(handle(new Request('https://spock.leostera.dev/try/play.js'))).toBeNull();
    expect(handle(new Request('https://spock.leostera.dev/try', { method: 'POST' }))!.status).toBe(405);
  });

  test('the landing page links to learn, features, research, benchmarks, changelog, book, and playground', async () => {
    const html = await handle(new Request('https://spock.leostera.dev/'))!.text();
    expect(html).toContain('href="/learn"');
    expect(html).toContain('href="/features"');
    expect(html).toContain('href="/research"');
    expect(html).toContain('href="/benchmarks"');
    expect(html).toContain('href="/changelog"');
    expect(html).toContain('href="/book"');
    expect(html).toContain('href="/try"');
  });

  test('serves /changelog index and /changelog/:slug release blog posts with strict CSP', async () => {
    const idx = handle(new Request('https://spock.leostera.dev/changelog'));
    expect(idx?.status).toBe(200);
    expect(idx?.headers.get('content-security-policy')).toContain("default-src 'none'");
    const idxHtml = await idx!.text();
    expect(idxHtml).toContain('<h1 id="changelog-title">Changelog</h1>');
    for (const slug of ['v0.16', 'v0.15', 'v0.14', 'v0.13']) {
      expect(idxHtml).toContain(`id="${slug}"`);
      expect(idxHtml).toContain(`href="/changelog/${slug}"`);
      const postRes = handle(new Request(`https://spock.leostera.dev/changelog/${slug}`));
      expect(postRes?.status).toBe(200);
      expect(postRes?.headers.get('content-security-policy')).toContain("default-src 'none'");
      const postHtml = await postRes!.text();
      expect(postHtml).toContain('<h1 id="post-title">');
      expect(postHtml).not.toContain('← All releases');
      expect(handle(new Request(`https://spock.leostera.dev/changelog/${slug}/`))?.status).toBe(301);
      expect(handle(new Request(`https://spock.leostera.dev/changelog/${slug}.0`))?.status).toBe(301);
    }

    const v16Html = await handle(new Request('https://spock.leostera.dev/changelog/v0.16'))!.text();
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

    expect(handle(new Request('https://spock.leostera.dev/changelog/'))?.status).toBe(301);
    expect(handle(new Request('https://spock.leostera.dev/changelog', { method: 'POST' }))?.status).toBe(405);
    expect(handle(new Request('https://spock.leostera.dev/changelog/v0.16', { method: 'POST' }))?.status).toBe(405);
    expect(handle(new Request('https://spock.leostera.dev/changelog/v9.99'))?.status).toBe(404);
  });

  test('serves /learn hub with strict CSP, The Little Checker, and /compare links', async () => {
    const res = handle(new Request('https://spock.leostera.dev/learn'));
    expect(res?.status).toBe(200);
    expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
    const html = await res!.text();
    expect(html).toContain('<h1 id="learn-title">Learn Spock</h1>');
    expect(html).toContain('href="/book"');
    expect(html).toContain('href="/compare/tla"');
    expect(html).toContain('href="/compare/quint"');
    expect(html).toContain('href="/compare/lemmascript"');
    expect(handle(new Request('https://spock.leostera.dev/learn/'))?.status).toBe(301);
    expect(handle(new Request('https://spock.leostera.dev/learn', { method: 'POST' }))?.status).toBe(405);
  });

  test('serves /benchmarks with strict CSP and unified rubric x engine matrix', async () => {
    const res = handle(new Request('https://spock.leostera.dev/benchmarks'));
    expect(res?.status).toBe(200);
    expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
    const html = await res!.text();
    expect(html).toContain('<h1 id="bench-title">Benchmarks</h1>');
    expect(html).toContain('bm-ok');
    expect(html).toContain('bm-na');
    expect(html).not.toContain('2080 Ti');
    expect(html).not.toContain('Back to spock');
    expect(handle(new Request('https://spock.leostera.dev/benchmarks/'))?.status).toBe(301);
    expect(handle(new Request('https://spock.leostera.dev/benchmarks', { method: 'POST' }))?.status).toBe(405);
  });

  test('serves /compare index and deep comparison pages (/compare/tla, /compare/quint, /compare/lemmascript)', async () => {
    for (const [route, needle] of [
      ['/compare', 'Compare Spock'],
      ['/compare/tla', 'Spock vs TLA+'],
      ['/compare/quint', 'Spock vs Quint'],
      ['/compare/lemmascript', 'Spock vs LemmaScript'],
    ] as const) {
      const res = handle(new Request(`https://spock.leostera.dev${route}`));
      expect(res?.status).toBe(200);
      expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
      const html = await res!.text();
      expect(html).toContain(needle);
      expect(handle(new Request(`https://spock.leostera.dev${route}/`))?.status).toBe(301);
      expect(handle(new Request(`https://spock.leostera.dev${route}`, { method: 'POST' }))?.status).toBe(405);
    }
    expect(handle(new Request('https://spock.leostera.dev/compare/tlaplus'))?.status).toBe(301);
    expect(handle(new Request('https://spock.leostera.dev/compare/tlc'))?.status).toBe(301);
  });

  test('serves /research with strict CSP, companion papers, BibTeX, and Lean 4 index', async () => {
    const res = handle(new Request('https://spock.leostera.dev/research'));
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
    expect(handle(new Request('https://spock.leostera.dev/research/'))?.status).toBe(301);
    expect(handle(new Request('https://spock.leostera.dev/research', { method: 'POST' }))?.status).toBe(405);
  });

  test('serves /features with strict CSP and all Spock logics and engines', async () => {
    const res = handle(new Request('https://spock.leostera.dev/features'));
    expect(res?.status).toBe(200);
    expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
    const html = await res!.text();
    expect(html).toContain('<h1 id="features-title">Features &amp; Logics</h1>');
    for (const token of [
      'wrapping_add',
      'weakly_fair',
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
    expect(handle(new Request('https://spock.leostera.dev/features/'))?.status).toBe(301);
    expect(handle(new Request('https://spock.leostera.dev/features', { method: 'POST' }))?.status).toBe(405);
  });

  test('release example links lead to source files and book chapters, not playground inputs', async () => {
    const origin = 'https://spock.leostera.dev';
    const repo = 'https://github.com/leostera/spock';
    const html = await handle(new Request(`${origin}/features`))!.text();
    const guide = await handle(new Request(`${origin}/install.md`))!.text();
    expect(html).toContain('Spock 0.17.0 CLI');
    expect(guide).toContain('## Examples from Spock 0.17.0');
    expect(html).toContain(`href="${repo}/tree/v0.17.0/examples"`);
    expect(guide).toContain(`${repo}/tree/v0.17.0/examples`);

    for (const [file, chapter] of [
      ['recovery_routes.spock', 'paths-and-deadlines'],
      ['lease_deadline.spock', 'paths-and-deadlines'],
      ['signed_release.spock', 'history-at-joins'],
      ['retry_delivery.spock', 'chance-and-schedulers'],
      ['sequence_window.spock', 'machine-arithmetic'],
    ] as const) {
      const source = `${repo}/blob/v0.17.0/examples/${file}`;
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
    const pages = ['/', '/learn', '/features', '/research', '/benchmarks', '/compare', '/changelog', '/changelog/v0.17', '/changelog/v0.16'];
    for (const path of pages) {
      const res = handle(new Request(`https://spock.leostera.dev${path}`));
      expect(res?.status).toBe(200);
      expect(res?.headers.get('content-security-policy')).toContain("default-src 'none'");
      const html = await res!.text();
      expect(html).toContain('media="(prefers-color-scheme: dark)"');
      expect(html).toContain('href="/fonts/bricolage.woff2"');
      expect(html).toContain('href="/changelog/v0.17"');
      expect(html).toContain('href="/changelog"');
      expect(html).not.toMatch(/ style=/);
    }
    for (const prosePath of ['/research', '/changelog', '/changelog/v0.17', '/changelog/v0.16']) {
      const html = await handle(new Request(`https://spock.leostera.dev${prosePath}`))!.text();
      expect(html).toContain('class="container col-prose"');
    }
    const css = readFileSync(resolve(import.meta.dir, '../public/site.css'), 'utf8');
    const defs = new Set([...css.matchAll(/(--[a-z0-9-]+)\s*:/g)].map((m) => m[1]!));
    const uses = [...new Set([...css.matchAll(/var\((--[a-z0-9-]+)\)/g)].map((m) => m[1]!))];
    expect(uses.filter((v) => !defs.has(v))).toEqual([]);
  });

  test('rejects POST with 405 and delegates static assets to ASSETS', () => {
    const post = handle(new Request('https://spock.leostera.dev/', { method: 'POST' }));
    expect(post?.status).toBe(405);
    expect(handle(new Request('https://spock.leostera.dev/site.css'))).toBeNull();
    expect(handle(new Request('https://spock.leostera.dev/install.sh'))).toBeNull();
  });

  test('install.sh checks SHA256SUMS.txt and targets leostera/spock', () => {
    const script = readFileSync(resolve(import.meta.dir, '../public/install.sh'), 'utf8');
    expect(script).toContain('leostera/spock');
    expect(script).toContain('SHA256SUMS.txt');
    expect(script).toContain('x86_64-unknown-linux-musl');
    expect(script).toContain('aarch64-apple-darwin');
  });
});
