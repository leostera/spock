#!/usr/bin/env bun
/**
 * Re-run the Spock v0.18 single-worker CPU benchmark suite against a release
 * `spock` binary, update `bench/results/v0.17-vs-v0.18.json`, and regenerate
 * `bench/results/matrix.json` for `sites/spocklang.dev`.
 *
 * Usage:
 *   cargo gc build --release -p spock-cli
 *   bun run bench:v18
 *   bun run bench:v18 --spock ~/.cache/spock/spock-oom-safe --repeats 3
 */

import { readFileSync, writeFileSync, existsSync } from 'node:fs';
import { resolve } from 'node:path';
import { spawnSync } from 'node:child_process';

const REPO_ROOT = resolve(import.meta.dir, '..');
const RESULTS_DIR = resolve(REPO_ROOT, 'bench/results');

const args = process.argv.slice(2);
const arg = (flag: string, fallback: string): string => {
  const i = args.indexOf(flag);
  return i >= 0 && args[i + 1] ? args[i + 1]! : fallback;
};

const spockBin = arg('--spock', resolve(REPO_ROOT, 'target/release/spock'));
const repeats = Number(arg('--repeats', '3'));

if (!existsSync(spockBin)) {
  console.error(`Missing spock binary at ${spockBin}. Run: cargo gc build --release -p spock-cli`);
  process.exit(1);
}

const baseline = JSON.parse(readFileSync(resolve(RESULTS_DIR, 'v0.16-vs-v0.17.json'), 'utf8')) as {
  v017Rev: string;
  cases: { label: string; distinct: number; v017Ms: number }[];
};

const revProc = spawnSync('git', ['rev-parse', '--short', 'HEAD'], { cwd: REPO_ROOT, encoding: 'utf8' });
const rev = (revProc.stdout || 'unknown').trim();

function median(xs: number[]): number {
  const sorted = [...xs].sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 1 ? sorted[mid]! : (sorted[mid - 1]! + sorted[mid]!) / 2;
}

const cases: {
  label: string;
  distinct: number;
  v017Ms: number;
  v018Ms: number;
  ratio: number;
  speedup: number;
}[] = [];

for (const c of baseline.cases) {
  const [specFile, model] = c.label.split(':');
  const specPath = resolve(REPO_ROOT, 'specs', specFile!);
  if (!existsSync(specPath)) continue;
  const cmdArgs = [
    'check',
    specPath,
    ...(model ? ['--model', model] : []),
    '--workers',
    '1',
    '--no-cache',
    '--json',
  ];
  const times: number[] = [];
  let distinct = c.distinct;
  for (let r = 0; r < repeats; r++) {
    const t0 = performance.now();
    const res = spawnSync(spockBin, cmdArgs, { cwd: REPO_ROOT, encoding: 'utf8' });
    const dt = performance.now() - t0;
    if (res.status !== 0) {
      console.error(`Failed ${c.label}: ${res.stderr}`);
      process.exit(1);
    }
    times.push(dt);
    for (const line of res.stdout.split('\n')) {
      if (line.trim().startsWith('{')) {
        const parsed = JSON.parse(line) as { distinct?: number };
        if (typeof parsed.distinct === 'number') distinct = parsed.distinct;
      }
    }
  }
  const med = median(times);
  const ratio = med / c.v017Ms;
  const speedup = c.v017Ms / med;
  cases.push({
    label: c.label,
    distinct,
    v017Ms: Number(c.v017Ms.toFixed(2)),
    v018Ms: Number(med.toFixed(2)),
    ratio: Number(ratio.toFixed(4)),
    speedup: Number(speedup.toFixed(2)),
  });
  console.log(`${c.label.padEnd(36)} v0.17=${c.v017Ms.toFixed(1).padStart(7)}ms  v0.18=${med.toFixed(1).padStart(7)}ms  (${speedup.toFixed(2)}×)`);
}

const gm = Math.exp(cases.reduce((acc, c) => acc + Math.log(c.ratio), 0) / cases.length);
const out = {
  date: new Date().toISOString().slice(0, 10),
  machine: 'Apple M4 Pro (1 worker, --no-cache, median of 3 runs)',
  v017Rev: baseline.v017Rev,
  v018Rev: rev,
  repeats,
  geomeanRatio: Number(gm.toFixed(4)),
  geomeanSpeedup: Number((1 / gm).toFixed(3)),
  cases,
};

writeFileSync(resolve(RESULTS_DIR, 'v0.17-vs-v0.18.json'), JSON.stringify(out, null, 2) + '\n');
console.log(`\nGeomean: ${(1 / gm).toFixed(2)}× faster. Rebuilding matrix.json...`);

const build = spawnSync('bun', [resolve(import.meta.dir, 'build-matrix.ts')], { stdio: 'inherit' });
if (build.status !== 0) process.exit(build.status ?? 1);
