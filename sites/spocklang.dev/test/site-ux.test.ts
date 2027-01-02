import { describe, expect, test } from 'bun:test';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import matrix from '../../../bench/results/matrix.json';
import { FEATURE_EXAMPLES, EXAMPLES_VERSION } from '../src/preview.ts';
import { onboardPrompt, onboarding } from '../src/onboarding.ts';
import { renderBarPanel } from '../src/benchmarks.ts';
import { heroBenchChart } from '../src/results.ts';
import { ASSET_REV } from '../src/ui.ts';
import { handle } from '../src/worker.ts';

const get = (path: string, method = 'GET') => handle(new Request('https://spocklang.dev' + path, { method }))!;

describe('responsive site', () => {
  test('every HTML page declares a canonical URL and a social card', async () => {
    for (const path of ['/', '/benchmarks', '/compare', '/compare/tla', '/install', '/learn', '/features', '/research', '/changelog', '/changelog/v0.22', '/book', '/book/1-lamps-and-boxes', '/try']) {
      const res = get(path);
      expect(res.status).toBe(200);
      const html = await res.text();
      const canonical = html.match(/<link rel="canonical" href="([^"]+)">/);
      expect(canonical?.[1]).toBe('https://spocklang.dev' + path);
      expect(html).toContain(`<meta property="og:url" content="https://spocklang.dev${path}">`);
      const image = html.match(/<meta property="og:image" content="([^"]+)">/);
      expect(image?.[1]).toBe('https://spocklang.dev/og/v0.22.png');
      expect(html).toContain('<meta name="twitter:card" content="summary_large_image">');
    }
  });

  test('sitemap.xml lists every served page once and nothing that redirects', async () => {
    const res = get('/sitemap.xml');
    expect(res.status).toBe(200);
    expect(res.headers.get('content-type')).toContain('application/xml');
    const xml = await res.text();
    expect(xml.startsWith('<?xml version="1.0" encoding="UTF-8"?>')).toBe(true);
    const locs = [...xml.matchAll(/<loc>https:\/\/spocklang\.dev([^<]*)<\/loc>/g)].map((m) => m[1]!);
    expect(new Set(locs).size).toBe(locs.length);
    for (const path of ['/', '/benchmarks', '/benchmarks/linux-two-phase-9', '/compare/tla', '/install', '/changelog/v0.22', '/book', '/try', '/syntax.md']) {
      expect(locs).toContain(path);
    }
    expect(locs).not.toContain('/sitemap.xml');
    for (const path of locs) {
      const page = get(path);
      expect([200, 200]).toContain(page?.status ?? 0);
    }
    expect(get('/sitemap.xml', 'HEAD').status).toBe(200);
    expect(get('/sitemap.xml', 'POST').status).toBe(405);
  });

  test('scroll, contrast and touch regressions stay fixed in the stylesheets', () => {
    const css = readFileSync(resolve(import.meta.dir, '../public/site.css'), 'utf8');
    // A tiled document-sized gradient made Chrome re-raster every scroll frame.
    expect(css).toMatch(/body \{[^}]*background-repeat: no-repeat;/);
    expect(css).toContain('--ink-3: #5b6e74;');
    expect(css).not.toContain('#b45309');
    expect(css).toContain('.umatrix-cell-err { color: #f0a35e; }');
    expect(css).toContain('.cmp-no .cmp-sym { color: var(--ink-3);');
    // Light teal fills carry dark ink in dark mode (7.2:1 instead of 2.5:1).
    expect(css).toMatch(/@media \(prefers-color-scheme: dark\) \{[^}]*\.guide-num \{ color: #04181d; \}/);
    expect(css).toMatch(/\.umatrix-seg-btn \{[^}]*min-height: 36px;/);
    expect(css).toMatch(/\.umatrix-seg-btn \{ min-height: 44px; min-width: 44px;/);
    const book = readFileSync(resolve(import.meta.dir, '../public/book.css'), 'utf8');
    expect(book).toContain('--ink-3: #6b7375;');
    expect(book).toContain('--ink-3: #8a9698;');
  });

  test('human install links open a viewport-aware guide, while tools retain the same Markdown', async () => {
    for (const path of ['/', '/learn', '/book', '/changelog/v0.18', '/changelog/v0.19', '/changelog/v0.20']) {
      const html = await get(path).text();
      expect(html).toContain('href="/install"');
      expect(html).not.toContain('href="/install.md"');
    }
    expect(await get('/').text()).toContain(onboardPrompt);
    const page = get('/install');
    expect(page.status).toBe(200);
    expect(page.headers.get('content-type')).toContain('text/html');
    expect(page.headers.get('content-security-policy')).toContain("script-src 'self'");
    const html = await page.text();
    expect(html).toContain('width=device-width');
    expect(html).toContain('<h1>Install Spock</h1>');
    expect(html).toContain('href="/install.md"');
    expect(html).toContain('npm install -g spock-cli@latest');
    expect(html).toContain('install.sh | sh');
    expect(html).toContain('href="/bug_hunting.md"');
    expect(html).toContain('Examples from Spock ' + EXAMPLES_VERSION);
    for (const { file, chapter } of FEATURE_EXAMPLES) {
      expect(html).toContain(file);
      expect(html).toContain('href="' + chapter + '"');
    }
    expect(html).not.toMatch(/<style| style=|<script(?! src=)/);
    expect(await get('/install.md').text()).toBe(onboarding);
    expect(get('/install/').headers.get('location')).toBe('https://spocklang.dev/install');
    expect(get('/install', 'HEAD').status).toBe(200);
    expect(await get('/install', 'HEAD').text()).toBe('');
    expect(get('/install', 'POST').status).toBe(405);
  });

  test('every page shell ships the same nav disclosure and versioned controls', async () => {
    for (const path of ['/', '/book', '/try', '/install', '/features', '/compare/tla']) {
      const html = await get(path).text();
      expect(html).toContain('aria-expanded="false" aria-controls="primary-nav"');
      expect(html).toContain('id="primary-nav" aria-label="Primary"');
      expect(html).toContain('/site.js?v=' + ASSET_REV);
      expect(html).toContain('/site.css?v=' + ASSET_REV);
      const nav = html.split('id="primary-nav"')[1]!.split('</nav>')[0]!;
      for (const path of ['/try', '/learn', '/features', '/research', '/benchmarks', '/changelog']) {
        expect(nav).toContain('href="' + path + '"');
      }
    }
  });

  test('the plot is linear from zero, so a bar is as long as its time is big', () => {
    const times = [0.12896, 0.187121, 0.22605, 62.791035];
    const html = heroBenchChart([{
      id: 'sample', label: 'Sample', title: 'Sample', states: '100',
      bars: times.map((secs, i) => ({ checker: 'tool' + i, kind: 'other', secs })),
    }]);
    // The axis runs from 0 to a round number just past the slowest tool: 62.79 s -> 80 s.
    expect(html).toContain('data-axis-max="80"');
    expect(html).toContain('Time per tool, from zero · shorter is faster');
    // The footer keeps each word of a spaced version label whole, so compare the rendered text.
    expect(html.replace(/<[^>]+>/g, '')).toContain('Measured on Spock v' + matrix.version);
    const positions = [...html.matchAll(/cx="([\d.]+)%"/g)].map((match) => Number(match[1]));
    expect(positions).toEqual(times.map((secs) => Number(((secs / 80) * 100).toFixed(2))));
    // Every tool has its own position, and the slowest sits at the far end of the track.
    expect(new Set(positions).size).toBe(4);
    expect(Math.max(...positions)).toBeGreaterThan(75);
    // The quarter marks read as whole durations, not logarithms.
    expect(html).toContain('>0</text>');
    expect(html).toContain('>20 s</text>');
    expect(html).toContain('>40 s</text>');
    expect(html).toContain('>60 s</text>');
    expect(html).toContain('>80 s</text>');
    expect(html).not.toMatch(/Log scale|10×/);
    for (const label of ['129 ms', '187 ms', '226 ms', '62.8 s']) {
      expect(html).toContain('<span data-bar-val>' + label + '</span>');
    }
    expect(html).not.toMatch(/ style=|<script/);
  });

  test('the hero card leads with a claim and a vs-Spock ratio column computed from the bars', () => {
    const tab = { id: 'sample', label: 'Sample', title: 'Sample', states: '100 states' };
    const bars = [
      { checker: 'spock', kind: 'spock' as const, secs: 0.1 },
      { checker: 'rival', kind: 'other' as const, secs: 0.15 },
      { checker: 'ttla', kind: 'other' as const, secs: 0.2 },
      { checker: 'slow', kind: 'other' as const, secs: 2 },
    ];
    const html = heroBenchChart([{ ...tab, bars }]);
    // Claim: fastest time, count, margin over the nearest rival and over the slowest tool.
    expect(html).toContain('Spock fastest of 4 · 1.50× ahead of rival · 20× ahead of slow');
    // Exactly one row is badged fastest; every other row reports its ratio to Spock.
    expect(html.match(/data-bar-badge/g)).toHaveLength(1);
    expect(html).toContain('<span class="hero-bar-ratio is-fastest" data-bar-badge>fastest</span>');
    for (const ratio of ['1.50×', '2.00×', '20×']) {
      expect(html).toContain('<span class="hero-bar-ratio">' + ratio + '</span>');
    }
    expect(html).toContain('<span class="hero-bar-ratio">vs Spock</span>');
    // Rows keep the source order, so the fastest tool leads and the scale stays readable.
    const order = [...html.matchAll(/data-bench-row data-secs="([\d.]+)"/g)].map((m) => m[1]);
    expect(order).toEqual(['0.1', '0.15', '0.2', '2']);
    // No inline styles: the strict CSP allows classes and SVG attributes only.
    expect(html).not.toMatch(/ style=|<script/);
  });

  test('an added eighth tool updates the claim count and the ratio column without markup changes', () => {
    const tab = { id: 'sample', label: 'Sample', title: 'Sample', states: '100 states' };
    const seven = [
      { checker: 'spock', kind: 'spock' as const, secs: 0.1 },
      { checker: 'rival', kind: 'other' as const, secs: 0.15 },
      ...['b', 'c', 'd', 'e', 'f'].map((n, i) => ({ checker: n, kind: 'other' as const, secs: 0.2 * (i + 2) })),
    ];
    const eight = [...seven, { checker: 'ttla', kind: 'other' as const, secs: 0.11 }];
    const before = heroBenchChart([{ ...tab, bars: seven }]);
    const after = heroBenchChart([{ ...tab, bars: eight }]);
    expect(before).toContain('Spock fastest of 7 · 1.50× ahead of rival');
    // ttla becomes the nearest rival and its ratio row appears; the slowest tool is unchanged.
    expect(after).toContain('Spock fastest of 8 · 1.10× ahead of ttla');
    expect(after).toContain('<span class="hero-bar-ratio">1.10×</span>');
    expect(after.match(/data-bar-badge/g)).toHaveLength(1);
    expect(after.match(/data-bench-row /g)).toHaveLength(8);
  });

  test('drawer bar panels share one linear scale from zero, with a dot for every tool', async () => {
    // Linux TwoPhase is the widest spread in the matrix: 72 ms against 58.1 s. The scale still
    // starts at zero, so the bars compare honestly; the dot keeps the fastest tool visible.
    const html = await get('/benchmarks/linux-two-phase-9').text();
    const drawer = html.split('data-detail-for="linux-two-phase-9"')[1]!.split('</tr>')[0]!;
    const secs = [...drawer.matchAll(/data-bar-secs="([\d.]+)"/g)].map((m) => Number(m[1]));
    expect(secs).toHaveLength(8);
    const positions = [...drawer.matchAll(/class="umatrix-bar-dot[^"]*" cx="([\d.]+)%"/g)].map((m) => Number(m[1]));
    expect(positions).toHaveLength(8);
    // 58.1 s rounds up to an 80 s axis, so 72 ms is 0.09% of the track and 58.1 s is 72.6%.
    expect(positions).toEqual(secs.map((s) => Number(((s / 80) * 100).toFixed(2))));
    expect(Math.max(...positions)).toBeCloseTo(72.64, 1);
    expect(new Set(positions).size).toBe(8);
    expect(drawer).toContain('Time per tool, from zero · shorter is faster');
    expect(drawer).toContain('>0</text>');
    expect(drawer).toContain('>20 s</text>');
    expect(drawer).toContain('>80 s</text>');
    expect(drawer).not.toMatch(/Log scale|10×/);
    // The row keeps its original hooks and the measured numbers it always printed.
    expect(drawer).toContain('umatrix-bar-label">spock</span>');
    expect(drawer).toContain('umatrix-bar-val">72 ms</span>');
    expect(drawer).toContain('umatrix-bar-ratio is-ours">best</span>');
    expect(drawer).not.toMatch(/ style=|<script/);
  });

  test('a zero or missing duration keeps its row in the drawer panel but draws no mark', () => {
    const html = renderBarPanel('Guard', [
      { label: 'spock', secs: 0.1, ours: true, ratioLabel: 'best' },
      { label: 'broken', secs: 0, ratioLabel: '—' },
      { label: 'slow', secs: 10, ratioLabel: '100×' },
    ]);
    // The axis is built from the positive times only, so a zero never divides by itself.
    expect(html).toContain('data-bar-secs="0.1"');
    expect(html).toContain('data-bar-secs="10"');
    expect(html).not.toContain('data-bar-secs="0"');
    expect(html.match(/umatrix-bar-dot/g)).toHaveLength(2);
    expect(html).toContain('umatrix-bar-label">broken</span>');
    expect(html).toContain('umatrix-bar-val">0.0 ms</span>');
    expect(html).toContain('Time per tool, from zero · shorter is faster');
    expect(html).not.toMatch(/NaN|Infinity| style=|<script/);
  });

  test('when Spock is not the fastest tool the claim says so and the winner takes the badge', () => {
    const tab = { id: 'sample', label: 'Sample', title: 'Sample', states: '100 states' };
    const html = heroBenchChart([{ ...tab, bars: [
      { checker: 'rival', kind: 'other' as const, secs: 0.2 },
      { checker: 'spock', kind: 'spock' as const, secs: 0.5 },
    ] }]);
    expect(html).toContain('rival fastest of 2 · Spock 500 ms (2.50× behind)');
    // One badge, on the winner — and never the teal "ours" styling, since Spock lost.
    expect(html.match(/data-bar-badge/g)).toHaveLength(1);
    expect(html).toContain('<span class="hero-bar-ratio" data-bar-badge>fastest</span>');
    expect(html).not.toContain('is-fastest');
    // Spock's own row reads 1.00× against itself, because the column is "vs Spock".
    expect(html).toContain('<span class="hero-bar-ratio">1.00×</span>');
  });
});
