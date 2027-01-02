/**
 * Print a perf run as a small table: median and worst of each scenario per target and
 * form factor. Absolute numbers, no ratios, so two runs compare side by side.
 *
 *   bun perf/summary.ts perf/results/<file>.json [more.json ...]
 */
import { readFileSync } from 'node:fs';
import type { PerfRun } from './schema.ts';

const median = (values: readonly number[]): number => {
  const sorted = [...values].sort((a, b) => a - b);
  return sorted[Math.floor(sorted.length / 2)] ?? 0;
};

const fmt = (value: number | null, unit = ''): string => (value === null ? '—' : `${value}${unit}`);

for (const path of process.argv.slice(2)) {
  const run = JSON.parse(readFileSync(path, 'utf8')) as PerfRun;
  console.log(`\n${path}`);
  console.log(`  commit ${run.commit}${run.dirty ? ' (dirty)' : ''} · ${run.generatedAt} · lighthouse ${run.lighthouse}`);
  console.log(`  ${run.host} · ${run.chrome}`);

  const groups = new Map<string, typeof run.samples[number][]>();
  for (const sample of run.samples) {
    const target = run.targets.find((t) => sample.scenario.startsWith(t.label + ' '));
    // Interaction windows are named without a target, so keep the label the run used.
    const label = target ? target.label : 'interaction';
    const scenario = target ? sample.scenario.slice(target.label.length + 1) : sample.scenario;
    const key = `${label} | ${sample.formFactor} | ${scenario}`;
    groups.set(key, [...(groups.get(key) ?? []), sample]);
  }

  console.log('  scenario                                        n   score  FCP ms   LCP ms   TBT ms  CLS    INP ms');
  for (const [key, list] of groups) {
    const pick = (f: (s: (typeof list)[number]) => number | null) => list.map(f).filter((v): v is number => v !== null);
    const score = pick((s) => s.score);
    const columns = [
      String(list.length).padStart(3),
      (score.length ? median(score).toFixed(2) : '—').padStart(6),
      fmt(median(pick((s) => s.fcpMs)) || null).padStart(8),
      fmt(median(pick((s) => s.lcpMs)) || null).padStart(8),
      fmt(median(pick((s) => s.tbtMs)), '').padStart(8),
      (pick((s) => s.cls).length ? median(pick((s) => s.cls)).toFixed(3) : '—').padStart(6),
      fmt(median(pick((s) => s.inpMs)) || null).padStart(7),
    ];
    console.log(`  ${key.padEnd(46)} ${columns.join(' ')}`);
  }

  if (run.replays?.length) {
    console.log('  replay                                          n   frames  p50 ms  max ms  over 50 ms');
    const byKey = new Map<string, typeof run.replays[number][]>();
    for (const replay of run.replays) {
      const key = `${replay.formFactor} | ${replay.scenario}`;
      byKey.set(key, [...(byKey.get(key) ?? []), replay]);
    }
    for (const [key, list] of byKey) {
      console.log(
        `  ${key.padEnd(46)} ${String(list.length).padStart(3)}  ${String(median(list.map((r) => r.frames))).padStart(6)}  ${String(median(list.map((r) => r.p50Ms))).padStart(6)}  ${String(Math.max(...list.map((r) => r.maxMs))).padStart(6)}  ${String(Math.max(...list.map((r) => r.over50))).padStart(10)}`,
      );
    }
  }
}
