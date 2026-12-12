import { describe, expect, test } from 'bun:test';
import { existsSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath, URL } from 'node:url';
import { CHAPTERS, qaCount } from '../src/book/chapters/index.ts';
import { inline } from '../src/book/render.ts';
import type { VerifiedCheck } from '../src/book/types.ts';
import { handle } from '../src/worker.ts';

function resolveSpockBin(): string | null {
  const candidates = [
    process.env.SPOCK_BIN,
    join(homedir(), '.cargo', 'bin', 'spock'),
  ].filter((x): x is string => Boolean(x));
  for (const c of candidates) {
    if (existsSync(c)) return c;
  }
  return null;
}

describe('The Little Checker — structure and routing', () => {
  test('all 12 chapters satisfy Socratic invariants', () => {
    expect(CHAPTERS.length).toBe(12);
    const slugs = new Set<string>();

    for (const [i, ch] of CHAPTERS.entries()) {
      expect(ch.number).toBe(i + 1);
      expect(slugs.has(ch.slug)).toBe(false);
      slugs.add(ch.slug);
      // The first eight chapters teach the core course; the remaining four are shorter labs.
      expect(qaCount(ch)).toBeGreaterThanOrEqual(ch.number <= 8 ? 50 : 5);
      const laws = ch.blocks.filter((b) => b.kind === 'law');
      expect(laws.length).toBeGreaterThanOrEqual(1);
      expect(laws.length).toBeLessThanOrEqual(2);

      const frameIds = new Set<string>();
      for (const b of ch.blocks) {
        if (b.kind !== 'qa') continue;
        expect(frameIds.has(b.id)).toBe(false);
        frameIds.add(b.id);
        expect(b.q.length).toBeGreaterThan(0);
        expect(b.a.length).toBeGreaterThan(0);
        // Pure Socratic discipline: left column only asks questions, right column only answers.
        expect(b.q.join(' ')).toContain('?');
        expect(b.a.join(' ')).not.toContain('?');
        const prose = [...b.q, ...b.a].join(' ');
        expect(prose).not.toMatch(/TLA\+|untyped|TypeOK|UNCHANGED|\b(?:NO|No|Yes)!/);
      }
    }
  });

  test('inline formatting escapes HTML, keeps `*` literal in code, and allows bold around code', () => {
    expect(inline('Check `a * b < c` and **bold `x`** + *em*')).toBe(
      'Check <code>a * b &lt; c</code> and <strong>bold <code>x</code></strong> + <em>em</em>',
    );
  });

  test('landing page links to /book', async () => {
    const res = handle(new Request('https://spock.leostera.dev/'));
    expect(res?.status).toBe(200);
    const html = await res!.text();
    expect(html).toContain('href="/book"');
    expect(html).toContain('The Little Checker');
  });

  test('GET /book serves the cover, Preface for humans + agents, and all 12 chapters with strict CSP', async () => {
    const res = handle(new Request('https://spock.leostera.dev/book'));
    expect(res).not.toBeNull();
    expect(res!.status).toBe(200);
    expect(res!.headers.get('content-type')).toContain('text/html');
    expect(res!.headers.get('content-security-policy')).toContain("script-src 'self'");
    const html = await res!.text();
    expect(html).toContain('<h1>The Little Checker</h1>');
    expect(html).toContain('<div class="draft-ribbon"><span>DRAFT</span></div>');
    expect(html).toContain('humans');
    expect(html).toContain('agents');
    expect(html).toContain('Contents');
    // Book commands and linked sources target the same release.
    expect(html).toContain('Spock 0.17.0');
    expect(html).toContain('href="https://github.com/leostera/spock/blob/v0.17.0/docs/migration.md"');
    expect(html).toContain('<code>spock init</code>');
    expect(html).toContain('ten test-runner demos');
    expect(html).not.toContain('v0.12');
    for (const ch of CHAPTERS) {
      expect(html).toContain(`/book/${ch.slug}`);
      expect(html).toContain(ch.title);
    }
    expect(html).not.toMatch(/\sstyle="/);
    expect(html).not.toMatch(/<script(?![^>]*\bsrc=)/);
  });

  test('GET /book/:slug serves every chapter cleanly as readable Socratic Q&A', async () => {
    for (const ch of CHAPTERS) {
      const res = handle(new Request(`https://spock.leostera.dev/book/${ch.slug}`));
      expect(res?.status).toBe(200);
      const html = await res!.text();
      expect(html).toContain(`<h1 class="chapter-title">${ch.number}. ${ch.title}</h1>`);
      expect(html).toContain('<div class="draft-ribbon"><span>DRAFT</span></div>');
      expect(html).toContain('/book.css');
      expect(html).toContain('/book.js');
      expect(html).not.toMatch(/\sstyle="/);
      expect(html).not.toContain('**');
      expect(html).not.toContain('is-locked');
      for (const block of ch.blocks) {
        if (block.kind !== 'example') continue;
        expect(html).toContain(`href="https://github.com/leostera/spock/blob/v0.17.0/${block.filename}"`);
        for (const { model } of block.checks) {
          expect(html).toContain(`--model ${model}`);
        }
      }
    }

    const slashRedirect = handle(new Request('https://spock.leostera.dev/book/'));
    expect(slashRedirect?.status).toBe(301);
    expect(slashRedirect?.headers.get('location')).toBe('/book');

    const chSlashRedirect = handle(
      new Request(`https://spock.leostera.dev/book/${CHAPTERS[0]!.slug}/`),
    );
    expect(chSlashRedirect?.status).toBe(301);
    expect(chSlashRedirect?.headers.get('location')).toBe(`/book/${CHAPTERS[0]!.slug}`);

    const missing = handle(new Request('https://spock.leostera.dev/book/no-such-chapter'));
    expect(missing?.status).toBe(404);

    const post = handle(new Request('https://spock.leostera.dev/book', { method: 'POST' }));
    expect(post?.status).toBe(405);

    expect(handle(new Request('https://spock.leostera.dev/book.css'))).toBeNull();
    expect(handle(new Request('https://spock.leostera.dev/book.js'))).toBeNull();
  });
});

describe('The Little Checker — executable verification against the matching CLI', () => {
  const spockBin = resolveSpockBin();
  const repoRoot = fileURLToPath(new URL('../../../', import.meta.url));

  for (const ch of CHAPTERS) {
    const canonical = ch.blocks.flatMap<VerifiedCheck>((block) =>
      block.kind === 'example'
        ? block.checks.map((check) => ({
            command: 'check',
            specFile: join(repoRoot, block.filename),
            model: check.model,
            expectExit: check.expectExit,
            expectContains: [check.expectContains],
          }))
        : [],
    );
    const checks = [...ch.checks, ...canonical];
    test(`Chapter ${ch.number} (${ch.slug}): ${checks.length} live spock checks`, () => {
      expect(checks.length).toBeGreaterThan(0);
      if (!spockBin) {
        throw new Error('spock binary not found (set SPOCK_BIN or install ~/.cargo/bin/spock)');
      }

      const dir = mkdtempSync(join(tmpdir(), `little-checker-ch${ch.number}-`));
      try {
        for (const f of ch.files) {
          writeFileSync(join(dir, f.filename), f.content, 'utf8');
        }

        for (const chk of checks) {
          const args: string[] = [chk.command, chk.specFile];
          if (chk.command === 'trace') {
            if (!chk.traceFile) throw new Error(`Missing traceFile for ${chk.specFile}`);
            args.push(chk.traceFile);
          }
          if (chk.model) {
            args.push('--model', chk.model);
          }
          if (chk.command === 'check' || chk.command === 'prove') {
            args.push('--no-cache');
            // Most checks assert actual engine verdicts, not a regression model's expect; graded
            // ones assert what a reader's plain command reports and exits with.
            if (!chk.graded) args.push('--ignore-expect');
          }
          if (chk.command === 'check') {
            args.push('--workers', '1');
          }
          if (chk.extraArgs) {
            args.push(...chk.extraArgs);
          }

          const proc = Bun.spawnSync([spockBin, ...args], {
            cwd: dir,
            timeout: 5_000,
            killSignal: 'SIGKILL',
            stdout: 'pipe',
            stderr: 'pipe',
          });
          const combined = `${proc.stdout.toString()}\n${proc.stderr.toString()}`;
          if (proc.exitCode !== chk.expectExit) {
            throw new Error(
              `Chapter ${ch.number} failed: spock ${args.join(' ')}\n` +
                `Expected exit ${chk.expectExit}, got ${proc.exitCode}\nOutput:\n${combined}`,
            );
          }
          for (const needle of chk.expectContains) {
            expect(combined).toContain(needle);
          }
        }
      } finally {
        rmSync(dir, { recursive: true, force: true });
      }
    });
  }
});
