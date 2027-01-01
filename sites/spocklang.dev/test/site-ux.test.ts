import { describe, expect, test } from 'bun:test';
import matrix from '../../../bench/results/matrix.json';
import { FEATURE_EXAMPLES, EXAMPLES_VERSION } from '../src/preview.ts';
import { onboardPrompt, onboarding } from '../src/onboarding.ts';
import { heroBenchChart } from '../src/results.ts';
import { ASSET_REV } from '../src/ui.ts';
import { handle } from '../src/worker.ts';

const get = (path: string, method = 'GET') => handle(new Request('https://spocklang.dev' + path, { method }))!;

describe('responsive site', () => {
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

  test('different measured times have distinct log positions, not minimum-width bars', () => {
    const times = [0.12896, 0.187121, 0.22605, 62.791035];
    const html = heroBenchChart([{
      id: 'sample', label: 'Sample', title: 'Sample', states: '100',
      bars: times.map((secs, i) => ({ checker: 'tool' + i, kind: 'other', secs })),
    }]);
    expect(html).toContain('Log scale');
    expect(html).toContain('Measured on Spock v' + matrix.version);
    const positions = [...html.matchAll(/cx="([\d.]+)%"/g)].map((match) => Number(match[1]));
    expect(positions).toEqual(times.map((secs) => Number(((Math.log10(secs) + 1) * 100 / 3).toFixed(2))));
    for (const label of ['129 ms', '187 ms', '226 ms', '62.8 s']) {
      expect(html).toContain('<span data-bar-val>' + label + '</span>');
    }
    expect(html).not.toMatch(/ style=|<script/);
  });
});
