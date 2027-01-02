/**
 * Measure how fast the site loads and how fast the benchmark page reacts to a click.
 *
 *   bun perf/run.ts --target live=https://spocklang.dev --target local=http://127.0.0.1:8898
 *
 * For each target it runs Lighthouse in Chrome twice:
 *   - a navigation load of / and /benchmarks, scored by Lighthouse;
 *   - a Lighthouse user flow on /benchmarks that switches a section tab, opens a row
 *     drawer and replays the hero card, reporting one timespan per interaction.
 *
 * Numbers are written to perf/results/<timestamp>.json after every sample, so an
 * interrupted run still leaves usable data. Nothing is published from this file.
 */
import { readFileSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { hostname } from 'node:os';
import { execFileSync } from 'node:child_process';
import { startFlow } from 'lighthouse';
import puppeteer from 'puppeteer-core';
import type { PerfRun, ReplaySample, Sample } from './schema.ts';

interface Target {
  readonly label: string;
  readonly origin: string;
}

const parseTargets = (argv: readonly string[]): Target[] => {
  const targets: Target[] = [];
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i]!;
    if (arg === '--target' && argv[i + 1]) {
      const [label, origin] = argv[i + 1]!.split('=');
      if (label && origin) targets.push({ label, origin });
    }
  }
  return targets;
};

const flag = (argv: readonly string[], name: string, fallback: string): string => {
  const i = argv.indexOf(name);
  return i >= 0 && argv[i + 1] ? argv[i + 1]! : fallback;
};

const CHROME = flag(process.argv.slice(2), '--chrome', '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome');
const runs = Number(flag(process.argv.slice(2), '--runs', '3'));
const targets = parseTargets(process.argv.slice(2));

if (targets.length === 0) {
  console.error('usage: bun perf/run.ts --target label=origin [--target label=origin] [--runs 3]');
  process.exit(2);
}

const git = (args: readonly string[]): string => {
  try {
    return execFileSync('git', args, { encoding: 'utf8' }).trim();
  } catch {
    return '';
  }
};

const num = (lhr: any, id: string): number | null => {
  const value = lhr?.audits?.[id]?.numericValue;
  return typeof value === 'number' && Number.isFinite(value) ? Number(value.toFixed(1)) : null;
};

const longTasks = (lhr: any): number =>
  Array.isArray(lhr?.audits?.['long-tasks']?.details?.items) ? lhr.audits['long-tasks'].details.items.length : 0;

const sampleFrom = (scenario: string, mode: Sample['mode'], formFactor: Sample['formFactor'], lhr: any): Sample => ({
  scenario,
  mode,
  formFactor,
  score: typeof lhr?.categories?.performance?.score === 'number' ? lhr.categories.performance.score : null,
  fcpMs: num(lhr, 'first-contentful-paint'),
  lcpMs: num(lhr, 'largest-contentful-paint'),
  tbtMs: num(lhr, 'total-blocking-time'),
  cls: num(lhr, 'cumulative-layout-shift'),
  inpMs: num(lhr, 'interaction-to-next-paint'),
  speedIndexMs: num(lhr, 'speed-index'),
  longTasks: longTasks(lhr),
});

const settingsFor = (formFactor: Sample['formFactor']) =>
  formFactor === 'desktop'
    ? { formFactor: 'desktop' as const, screenEmulation: { disabled: true }, throttlingMethod: 'simulate' as const }
    : { formFactor: 'mobile' as const, throttlingMethod: 'simulate' as const };

const sleep = (ms: number) => new Promise((resolve) => setTimeout(resolve, ms));

/** One Lighthouse navigation of one page. */
async function navigate(browser: any, url: string, formFactor: Sample['formFactor'], scenario: string): Promise<Sample> {
  const page = await browser.newPage();
  try {
    const flow = await startFlow(page, {
      name: scenario,
      configContext: { settingsOverrides: settingsFor(formFactor) },
    });
    await flow.navigate(url);
    const result = await flow.createFlowResult();
    return sampleFrom(scenario, 'navigation', formFactor, result.steps[0]!.lhr);
  } finally {
    await page.close();
  }
}

/**
 * The benchmark page as a person uses it: switch a section tab, open a row drawer, and
 * watch the hero replay. Each interaction is its own Lighthouse timespan.
 */
async function benchmarkFlow(
  browser: any,
  origin: string,
  formFactor: Sample['formFactor'],
  replays: ReplaySample[],
): Promise<Sample[]> {
  const page = await browser.newPage();
  const samples: Sample[] = [];
  try {
    const flow = await startFlow(page, {
      name: 'benchmarks interaction',
      configContext: { settingsOverrides: settingsFor(formFactor) },
    });
    await flow.navigate(`${origin}/benchmarks`);
    // Lighthouse counts a layout shift inside a timespan even when the person's own click
    // caused it, because it cannot tell the two apart within 500 ms of the window opening.
    // The web-vitals rule is that a shift within 500 ms of an interaction does not count, so
    // measure the window's CLS in the page, where hadRecentInput is available.
    await page.evaluate(() => {
      const state = { cls: 0 };
      (window as any).__perfCls = state;
      new PerformanceObserver((list) => {
        for (const entry of list.getEntries() as any[]) {
          if (!entry.hadRecentInput) state.cls += entry.value;
        }
      }).observe({ type: 'layout-shift', buffered: false });
    });
    const windowCls = async (): Promise<number> => {
      const value = await page.evaluate(() => Number(((window as any).__perfCls?.cls ?? 0).toFixed(4)));
      await page.evaluate(() => {
        if ((window as any).__perfCls) (window as any).__perfCls.cls = 0;
      });
      return value;
    };

    await flow.startTimespan({ name: 'switch section tab' });
    await page.click('button[data-bench-tab="checkers"]');
    await sleep(400);
    await flow.endTimespan();
    const tabCls = await windowCls();
    await flow.startTimespan({ name: 'open row drawer' });
    await page.click('tr.umatrix-row[data-bench-slug="two-phase-9"] .umatrix-disclosure');
    await sleep(600);
    await flow.endTimespan();
    const drawerCls = await windowCls();
    await flow.startTimespan({ name: 'copy drawer link' });
    await page.click('button[data-copy-link]');
    await sleep(400);
    await flow.endTimespan();
    const copyCls = await windowCls();
    const result = await flow.createFlowResult();
    const clsByStep: Record<string, number> = {
      'switch section tab': tabCls,
      'open row drawer': drawerCls,
      'copy drawer link': copyCls,
    };
    for (const step of result.steps) {
      if (step.lhr.gatherMode !== 'timespan') continue;
      const sample = sampleFrom(step.name, 'timespan', formFactor, step.lhr);
      samples.push({ ...sample, cls: clsByStep[step.name] ?? sample.cls });
    }
    // The hero replay is a navigation to / and one click; measured with the browser's own
    // long-animation-frame timing rather than Lighthouse, since it is a 6 s animation.
    const hero = await browser.newPage();
    await hero.goto(`${origin}/`, { waitUntil: 'load' });
    await hero.click('[data-bench-replay]');
    const frames = await hero.evaluate(
      () =>
        new Promise<{ frames: number; over50: number; p50Ms: number; maxMs: number }>((resolve) => {
          const deltas: number[] = [];
          let last = performance.now();
          const stop = last + 6500;
          const tick = (now: number) => {
            deltas.push(now - last);
            last = now;
            if (now < stop) requestAnimationFrame(tick);
            else {
              const sorted = [...deltas].sort((a, b) => a - b);
              resolve({
                frames: deltas.length,
                over50: deltas.filter((d) => d > 50).length,
                p50Ms: Math.round(sorted[Math.floor(sorted.length / 2)] ?? 0),
                maxMs: Math.round(sorted[sorted.length - 1] ?? 0),
              });
            }
          };
          requestAnimationFrame(tick);
        }),
    );
    await hero.close();
    replays.push({ scenario: 'hero replay (6 s)', formFactor, ...frames });
  } finally {
    await page.close();
  }
  return samples;
}

const outDir = join(import.meta.dir, 'results');
mkdirSync(outDir, { recursive: true });
const stamp = new Date().toISOString().replace(/[:.]/g, '-');
const outFile = join(outDir, `${stamp}.json`);

const samples: Sample[] = [];
const replays: ReplaySample[] = [];
const run: PerfRun = {
  schemaVersion: 1,
  generatedAt: new Date().toISOString(),
  commit: git(['rev-parse', '--short', 'HEAD']),
  dirty: git(['status', '--porcelain', '--', 'src', 'public', 'test']) !== '',
  lighthouse: JSON.parse(readFileSync(join(import.meta.dir, '..', 'node_modules', 'lighthouse', 'package.json'), 'utf8')).version,
  chrome: execFileSync(CHROME, ['--version'], { encoding: 'utf8' }).trim(),
  host: hostname(),
  targets,
  config: { runs, formFactors: ['mobile', 'desktop'], pages: ['/', '/benchmarks'] },
  notes:
    'Lighthouse 13 navigation audits and user-flow timespans in real Chrome against each target. ' +
    'A timespan covers the interaction window only: one tab switch, one drawer open, one copy-link click. ' +
    'Its cls is measured in the page, which excludes a shift caused by the click itself (hadRecentInput), ' +
    'so it differs from Lighthouse\'s own timespan CLS, which counts every shift in the window. ' +
    'The replay rows are requestAnimationFrame deltas over the hero card 6 s replay, not Lighthouse.',
  samples,
  replays,
};

const save = () => writeFileSync(outFile, JSON.stringify(run, null, 2) + '\n');

for (let i = 0; i < runs; i++) {
  for (const target of targets) {
    for (const formFactor of ['mobile', 'desktop'] as const) {
      const browser = await puppeteer.launch({
        executablePath: CHROME,
        headless: true,
        args: ['--no-sandbox', '--disable-dev-shm-usage'],
      });
      try {
        for (const path of ['/', '/benchmarks']) {
          const sample = await navigate(browser, `${target.origin}${path}`, formFactor, `${target.label} ${path}`);
          samples.push(sample);
          save();
          console.log(
            `[${i + 1}/${runs}] ${target.label} ${formFactor} ${path} score=${sample.score} lcp=${sample.lcpMs}ms tbt=${sample.tbtMs}ms cls=${sample.cls}`,
          );
        }
        for (const sample of await benchmarkFlow(browser, target.origin, formFactor, replays)) {
          samples.push(sample);
          save();
          console.log(
            `[${i + 1}/${runs}] ${target.label} ${formFactor} ${sample.scenario} inp=${sample.inpMs}ms tbt=${sample.tbtMs}ms cls=${sample.cls} longTasks=${sample.longTasks}`,
          );
        }
        const replay = replays[replays.length - 1];
        if (replay) {
          console.log(
            `[${i + 1}/${runs}] ${target.label} ${formFactor} ${replay.scenario} frames=${replay.frames} p50=${replay.p50Ms}ms max=${replay.maxMs}ms over50=${replay.over50}`,
          );
        }
      } finally {
        await browser.close();
      }
    }
  }
}

console.log(`wrote ${outFile} (${samples.length} samples, ${replays.length} replays)`);
