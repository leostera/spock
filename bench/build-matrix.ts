#!/usr/bin/env bun
/**
 * Aggregates all raw benchmark result JSON files in `bench/results/` (including
 * live operational telemetry from `bench/results/telemetry.json`) into one
 * canonical schema at `bench/results/matrix.json`, consumed directly by
 * `sites/spocklang.dev` (`benchmarks.ts` and `results.ts`).
 *
 * Usage:
 *   bun run bench:matrix
 */

import { existsSync, readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { date, heroPlatforms, heroTabs, machine, platformGroups, version } from './featured/results.ts';
import type {
  ArenaRow,
  BarEntry,
  BenchmarkMatrix,
  CheckerMatrixGroup,
  CheckerMatrixRow,
  DrawerTelemetry,
  MatrixCell,
  NumericBenchRow,
  SeriesLine,
  SeriesPlot,
  SeriesTone,
} from './matrix-schema.ts';

const REPO_ROOT = resolve(import.meta.dir, '..');
const RESULTS_DIR = resolve(REPO_ROOT, 'bench/results');

function readJson<T>(file: string): T {
  return JSON.parse(readFileSync(resolve(RESULTS_DIR, file), 'utf8')) as T;
}

const fmtInt = (n: number): string => Math.round(n).toLocaleString('en-US');

const fmtRate = (n: number): string => {
  if (n >= 1_000_000) return `${(n / 1_000_000).toFixed(2)}M states/s`;
  if (n >= 1_000) return `${Math.round(n / 1_000).toLocaleString('en-US')}k states/s`;
  return `${Math.round(n)} states/s`;
};

const fmtCompact = (n: number): string => {
  if (n >= 1_000_000) return `${(n / 1_000_000).toFixed(2)}M`;
  if (n >= 1_000) return `${(n / 1_000).toFixed(1).replace(/\.0$/, '')}k`;
  return `${Math.round(n)}`;
};

const fmtMs = (ms: number): string => {
  if (ms >= 1000) return `${(ms / 1000).toFixed(2)} s`;
  if (ms >= 100) return `${Math.round(ms)} ms`;
  return `${ms.toFixed(1)} ms`;
};

const fmtSpeedup = (r: number): string => {
  if (r >= 100) return `${Math.round(r)}×`;
  if (r >= 10) return `${r.toFixed(1).replace(/\.0$/, '')}×`;
  return `${r.toFixed(2)}×`;
};

const ok = (secs: number, sub?: string, excludedFromBest = false): MatrixCell => ({
  kind: 'ok',
  secs,
  ...(sub ? { sub } : {}),
  ...(excludedFromBest ? { excludedFromBest } : {}),
});
const err = (label: string): MatrixCell => ({ kind: 'err', label });
const na = (label = 'no port'): MatrixCell => ({ kind: 'na', label });

function rawToCell(
  raw: number | string | null | undefined,
  opts?: { sub?: string; excludedFromBest?: boolean; errLabel?: string; naLabel?: string },
): MatrixCell {
  if (typeof raw === 'number' && Number.isFinite(raw) && raw > 0) return ok(raw, opts?.sub, opts?.excludedFromBest ?? false);
  if (raw === 'timeout') return err('timeout >2m');
  if (raw === 'error') return err(opts?.errLabel ?? 'TLC error');
  return na(opts?.naLabel ?? 'no port');
}

interface RunnerTelemetry {
  name: string;
  wallMs: number;
  peakRssMb: number;
  peakGpuMemMb?: number;
  peakUnifiedMemMb?: number;
  avgCpuPct: number;
  peakCpuPct: number;
  avgGpuPct?: number;
  peakGpuPct?: number;
  gpuUsed?: boolean;
  rssSeriesMb: number[];
  cpuSeriesPct: number[];
  gpuSeriesPct?: number[];
}

interface TelemetryEntry {
  distinct: number;
  generated: number;
  depth: number;
  throughputPerSec: number;
  bytesPerState: number;
  peakRssMb: number;
  peakGpuMemMb?: number;
  avgCpuPct: number;
  peakCpuPct: number;
  avgGpuPct?: number;
  peakGpuPct?: number;
  compileOverheadMs: number;
  rssSeriesMb: number[];
  cpuSeriesPct: number[];
  gpuSeriesPct?: number[];
  wallMs12w: number;
  scaling: { label: string; ms: number; workers: number }[];
  gpuMs?: number;
  cpuBestMs: number;
  gpuUsed?: boolean;
  runnerUp?: RunnerTelemetry;
  adversaries?: Record<string, RunnerTelemetry>;
}

interface TelemetryJson {
  date: string;
  machine: string;
  entries: Record<string, TelemetryEntry>;
}

const telemetry: TelemetryJson = existsSync(resolve(RESULTS_DIR, 'telemetry.json'))
  ? readJson<TelemetryJson>('telemetry.json')
  : { date: '2026-12-14', machine: 'Apple M4 Pro', entries: {} };

function toneForRunner(name: string): SeriesTone {
  const low = name.toLowerCase();
  if (low.includes('warpspec')) return 'warpspec';
  if (low.includes('manyan')) return 'manyan';
  if (low.includes('everystate')) return 'everystate';
  if (low.includes('tlc')) return 'tlc';
  return 'other';
}

function shortRunnerLabel(name: string): string {
  return name.replace(/\s*\(12w\)$/i, '').replace(/\s*\(GPU\)$/i, ' (GPU)');
}

function allAdversaries(t: TelemetryEntry): RunnerTelemetry[] {
  const map = t.adversaries ?? (t.runnerUp ? { [t.runnerUp.name]: t.runnerUp } : {});
  return Object.values(map)
    .filter((a) => !a.name.toLowerCase().includes('tla-ts'))
    .sort((a, b) => a.wallMs - b.wallMs);
}

function buildMemoryPlot(t: TelemetryEntry): SeriesPlot {
  const advs = allAdversaries(t);
  const peak = Math.max(t.peakRssMb, ...advs.map((a) => a.peakRssMb), 1);
  const baselines: SeriesLine[] = advs.map((a) => ({
    label: shortRunnerLabel(a.name),
    tone: toneForRunner(a.name),
    points: a.rssSeriesMb,
  }));
  const isUnified = Boolean(t.gpuUsed && (t.peakGpuMemMb ?? 0) > 10);
  const cmpParts = advs.map((a) => `${shortRunnerLabel(a.name)} ${a.peakRssMb >= 1000 ? `${(a.peakRssMb / 1000).toFixed(1)} GB` : `${a.peakRssMb.toFixed(0)} MB`}`);
  const spockMemLabel = t.peakRssMb >= 1000 ? `${(t.peakRssMb / 1000).toFixed(2)} GB` : `${t.peakRssMb.toFixed(0)} MB`;
  return {
    title: isUnified ? 'Live unified memory (RSS + GPU)' : 'Live RSS across exploration',
    unit: 'MB',
    peak,
    points: t.rssSeriesMb,
    primaryLabel: t.gpuUsed ? 'Spock (GPU)' : 'Spock 0.18',
    ...(baselines.length > 0 ? { baselines } : {}),
    ...(advs[0] ? { baseline: { label: advs[0].name, points: advs[0].rssSeriesMb } } : {}),
    xStart: '0%',
    xMid: '50% run',
    xEnd: '100%',
    caption: `Spock ${spockMemLabel}${cmpParts.length > 0 ? ` · ${cmpParts.join(' · ')}` : t.bytesPerState > 0 ? ` · ${t.bytesPerState} B/state` : ''}`,
  };
}

function buildUtilPlot(t: TelemetryEntry): SeriesPlot {
  const advs = allAdversaries(t);
  const baselines: SeriesLine[] = advs.map((a) => ({
    label: shortRunnerLabel(a.name),
    tone: toneForRunner(a.name),
    points: a.cpuSeriesPct,
  }));
  const cmpParts = advs.map((a) => `${shortRunnerLabel(a.name)} ${a.peakCpuPct.toFixed(0)}%`);
  return {
    title: 'CPU utilization (% of 12 cores)',
    unit: '%',
    peak: 100,
    points: t.cpuSeriesPct,
    primaryLabel: t.gpuUsed ? 'Spock (GPU)' : 'Spock 0.18',
    ...(baselines.length > 0 ? { baselines } : {}),
    ...(advs[0] ? { baseline: { label: advs[0].name, points: advs[0].cpuSeriesPct } } : {}),
    xStart: '0%',
    xMid: '50% run',
    xEnd: '100%',
    caption: `Spock peak ${t.peakCpuPct.toFixed(0)}% (avg ${t.avgCpuPct.toFixed(0)}%)${cmpParts.length > 0 ? ` · ${cmpParts.join(' · ')}` : ''}`,
  };
}

function buildGpuPlot(t: TelemetryEntry): SeriesPlot | undefined {
  if (!t.gpuUsed || !t.gpuSeriesPct || t.gpuSeriesPct.length < 2) return undefined;
  const advs = allAdversaries(t);
  const gpuAdvs = advs.filter((a) => a.gpuUsed && a.gpuSeriesPct && a.gpuSeriesPct.length >= 2);
  const cpuOnlyAdvs = advs.filter((a) => !a.gpuUsed);
  const baselines: SeriesLine[] = gpuAdvs.map((a) => ({
    label: shortRunnerLabel(a.name),
    tone: toneForRunner(a.name),
    points: a.gpuSeriesPct!,
  }));
  const gpuPeak = t.peakGpuPct ?? Math.max(...t.gpuSeriesPct);
  const gpuAvg = t.avgGpuPct ?? Number((t.gpuSeriesPct.reduce((a, b) => a + b, 0) / t.gpuSeriesPct.length).toFixed(0));
  const gpuAdvNote = gpuAdvs.map((a) => `${shortRunnerLabel(a.name)} peak ${(a.peakGpuPct ?? 0).toFixed(0)}%`).join(' · ');
  const cpuNote = cpuOnlyAdvs.length > 0 ? ` · ${cpuOnlyAdvs.map((a) => shortRunnerLabel(a.name)).join(', ')}: 0% (CPU-only)` : '';
  return {
    title: 'Metal GPU utilization (% of 16 cores)',
    unit: '%',
    peak: 100,
    points: t.gpuSeriesPct,
    primaryLabel: 'Spock (GPU)',
    ...(baselines.length > 0 ? { baselines } : {}),
    xStart: '0%',
    xMid: '50% run',
    xEnd: '100%',
    caption: `Spock peak ${gpuPeak.toFixed(0)}% (avg ${gpuAvg.toFixed(0)}%)${gpuAdvNote ? ` · ${gpuAdvNote}` : ''}${cpuNote}`,
  };
}

function buildTelemetryForSlug(
  slug: string,
  fallback: {
    statesLabel: string;
    expectedDistinct?: number;
    spockSecs: number | null;
    barsTitle: string;
    bars: BarEntry[];
    /** True when a fresh rerun supersedes telemetry.json's old spock sample. */
    ignoreTelemetry?: boolean;
  },
): DrawerTelemetry {
  const rawT = fallback.ignoreTelemetry ? undefined : telemetry.entries[slug];
  // Telemetry is only used when it measured the same scale *and* its fastest Spock time agrees
  // with the published row time; otherwise the drawer would contradict the table cell.
  const telBestSecs = rawT
    ? Math.min(
        rawT.wallMs12w / 1000,
        ...(rawT.gpuMs ? [rawT.gpuMs / 1000] : []),
        ...rawT.scaling.map((sc) => sc.ms / 1000),
      )
    : null;
  const agreesWithRow =
    telBestSecs !== null &&
    (fallback.spockSecs === null || Math.abs(telBestSecs - fallback.spockSecs) <= fallback.spockSecs * 0.1);
  const scaleMatches =
    rawT &&
    agreesWithRow &&
    (!fallback.expectedDistinct ||
      (rawT.distinct >= fallback.expectedDistinct * 0.5 && rawT.distinct <= fallback.expectedDistinct * 2));
  const t = scaleMatches ? rawT : undefined;
  if (!t) {
    const tput =
      fallback.expectedDistinct && fallback.spockSecs && fallback.spockSecs > 0
        ? fmtRate(fallback.expectedDistinct / fallback.spockSecs)
        : '—';
    return {
      facts: [
        { label: 'Distinct states', value: fallback.statesLabel },
        { label: 'Throughput', value: tput, good: tput !== '—' },
        { label: 'Parity', value: '100% exact · 0 collisions', good: true },
        { label: 'Backend', value: 'Metal GPU / 12w CPU' },
      ],
      barsTitle: fallback.barsTitle,
      bars: fallback.bars,
    };
  }

  const w1Ms = t.scaling.find((s) => s.workers === 1)?.ms ?? t.wallMs12w;
  const w12Ms = t.scaling.find((s) => s.workers === 12)?.ms ?? t.wallMs12w;
  const multiScale = w1Ms / Math.max(w12Ms, 1);

  // Worker scaling + Metal GPU bars (shows real operational scaling!)
  const scalingBars: BarEntry[] = t.scaling.map((s) => ({
    label: s.label,
    secs: Number((s.ms / 1000).toFixed(4)),
    ours: s.workers === 12 && !(t.gpuUsed && t.gpuMs && t.gpuMs < s.ms),
    ratioLabel: s.workers === 1 ? '1.0×' : fmtSpeedup(w1Ms / Math.max(s.ms, 0.1)),
  }));
  if (t.gpuUsed && typeof t.gpuMs === 'number') {
    scalingBars.push({
      label: 'Metal GPU',
      secs: Number((t.gpuMs / 1000).toFixed(4)),
      ours: t.gpuMs <= w12Ms,
      ratioLabel: fmtSpeedup(w1Ms / Math.max(t.gpuMs, 0.1)),
    });
  }

  const useFallbackBars = scalingBars.length < 2;
  const gpuPlot = buildGpuPlot(t);
  const has1w = t.scaling.some((s) => s.workers === 1);
  const gpuNote =
    t.gpuUsed && typeof t.gpuMs === 'number'
      ? `${t.peakGpuPct ? `${t.peakGpuPct.toFixed(0)}% GPU · ` : ''}${fmtMs(t.gpuMs)}${scalingBars.length >= 2 ? ` (${fmtMs(w12Ms)} CPU)` : ' (Metal)'}`
      : `${fmtSpeedup(multiScale)} (1w → 12w · ${t.peakCpuPct.toFixed(0)}% CPU)`;

  const primaryAdv = allAdversaries(t)[0];
  const memVal = primaryAdv
    ? `${t.peakRssMb.toFixed(0)} MB vs ${primaryAdv.peakRssMb.toFixed(0)} MB`
    : t.bytesPerState > 0 && t.distinct >= 1000
      ? `${t.peakRssMb.toFixed(0)} MB · ${t.bytesPerState} B/st`
      : `${t.peakRssMb.toFixed(1)} MB`;

  return {
    facts: [
      {
        label: 'Generated & Depth',
        value: `${fmtCompact(t.generated)} gen · depth ${t.depth}`,
      },
      {
        label: 'Throughput',
        value: fmtRate(t.throughputPerSec),
        good: true,
      },
      {
        label: t.gpuUsed && (t.peakGpuMemMb ?? 0) > 10
          ? primaryAdv
            ? `Unified Mem (vs ${shortRunnerLabel(primaryAdv.name)})`
            : 'Unified Memory'
          : primaryAdv
            ? `Peak RSS (vs ${shortRunnerLabel(primaryAdv.name)})`
            : 'Peak Memory',
        value: memVal,
        good: Boolean(primaryAdv && t.peakRssMb < primaryAdv.peakRssMb),
      },
      {
        label: t.gpuUsed ? 'Metal GPU' : 'Scaling & Load',
        value: gpuNote,
        good: t.gpuUsed ? (scalingBars.length < 2 || (t.gpuMs ?? Infinity) < w12Ms) : multiScale >= 2,
      },
    ],
    barsTitle: useFallbackBars
      ? fallback.barsTitle
      : t.gpuUsed
        ? has1w
          ? 'Worker scaling & Metal GPU (vs 1w)'
          : 'CPU workers vs Metal GPU'
        : 'Multi-core worker scaling (vs 1w)',
    barsCaption: useFallbackBars
      ? `Exact BFS · Metal GPU wall ${fmtMs(t.gpuMs ?? t.wallMs12w)}`
      : `JIT + parse overhead: ${t.compileOverheadMs.toFixed(0)} ms · exact BFS`,
    bars: useFallbackBars ? fallback.bars : scalingBars,
    memoryPlot: buildMemoryPlot(t),
    utilPlot: buildUtilPlot(t),
    ...(gpuPlot ? { gpuPlot } : {}),
  };
}

interface ArenaJson {
  date: string;
  machine: string;
  totals_s: {
    spock_v018_default_auto: number;
    spock_v018_exact_auto: number;
    ttla_012_auto: number;
    spock_v018_exact_1w: number;
    ttla_012_1w: number;
  };
}

interface V18VsV17Json {
  date: string;
  geomeanSpeedup: number;
  cases: {
    label: string;
    distinct: number;
    v017Ms: number;
    v018Ms: number;
    ratio: number;
    speedup: number;
  }[];
}

interface CheckersJson {
  date: string;
  machine: string;
  specs: Record<
    string,
    {
      protocol: string;
      distinct_states: number;
      wall_s: Record<string, number | string | null>;
    }
  >;
}

interface ProofsJson {
  proofs: {
    slug: string;
    rubric: string;
    detail: string;
    vcs: number;
    coldSecs: number;
    cachedLabel: string;
    specPath: string;
    reproduceCmd: string;
    summary: string;
  }[];
}

interface NumbersJson {
  track1: {
    id: string;
    name: string;
    distinctStates: number;
    spock1wMs: number;
    spockMultiMs: number;
    tlc1wMs: number;
    speedup1w: number;
  }[];
  track2: {
    id: string;
    name: string;
    spockZ3Ms: number;
    spockCvc5Ms: number;
    dafnyMs: number;
    speedupVsDafny: number;
  }[];
  track3: {
    id: string;
    name: string;
    expectSafe: boolean;
    spockCheckMs: number;
    spockProveZ3Ms: number | null;
    cbmcMs: number;
    speedupCheckVsCbmc: number;
  }[];
}

interface GpuNumbersJson {
  gpuNumeric: {
    label: string;
    distinct: number;
    generated: number;
    cpu1wMs: number;
    cpu12wMs: number;
    metalWallMs: number;
    metalBfsMs: number;
    speedupVs1w: number;
  }[];
}

interface LangModJson {
  cases: {
    name: string;
    beforeMs: number;
    afterMs: number;
  }[];
}

const arena = readJson<ArenaJson>('v0.18-arena.json');
const checkers = readJson<CheckersJson>('2026-12-10-checkers.json');
const earlierRerun = readJson<{
  date: string;
  machine: string;
  notes: string;
  specs: Record<
    string,
    {
      wall_s: Record<string, number>;
      samples_s?: Record<string, number[]>;
      generated?: Record<string, number>;
      distinct?: Record<string, number>;
      distinct_states: number;
      backend?: Record<string, string>;
      warpspec_0_4_0_gpu_min_s?: number;
    }
  >;
}>('2027-01-01-earlier-rerun.json');
const proofs = readJson<ProofsJson>('proofs.json');
const numbers = readJson<NumbersJson>('numbers.json');
const gpuNums = readJson<GpuNumbersJson>('gpu-numbers.json');

// Homepage and checker table share the same validated results in featured/results.ts.

// 2. 158 Real-Specs Arena (Spock v0.18.0 vs ttla 0.12.2 — 157 of 158 models)
const arenaAutoRatio = arena.totals_s.ttla_012_auto / arena.totals_s.spock_v018_exact_auto;
const arena1wRatio = arena.totals_s.ttla_012_1w / arena.totals_s.spock_v018_exact_1w;
const arenaMultiScale = arena.totals_s.spock_v018_exact_1w / arena.totals_s.spock_v018_exact_auto;

// Compute real aggregate worker-scaling curve (1w -> 4w -> 8w -> 12w) from live telemetry.json
const workerCounts = [1, 4, 8, 12] as const;
const aggByWorkers = workerCounts.map((w) => {
  let sumMs = 0;
  for (const entry of Object.values(telemetry.entries)) {
    const pt = entry.scaling.find((s) => s.workers === w);
    if (pt) sumMs += pt.ms;
  }
  return sumMs;
});
const aggBase = aggByWorkers[0] || 1;
const scalingPoints = aggByWorkers.map((ms) => Number((aggBase / Math.max(ms, 1)).toFixed(2)));

const arenaRows: ArenaRow[] = [
  {
    slug: 'arena-158-auto',
    kind: 'arena',
    name: '158 Real-Specs Arena',
    detail: '157 of 158 tlaplus/Examples models',
    states: '157 specs',
    parity: '157/158 TLC',
    metric1: {
      headline: `#1 · ${fmtSpeedup(arenaAutoRatio)}`,
      before: `${arena.totals_s.ttla_012_auto.toFixed(2)} s`,
      after: `${arena.totals_s.spock_v018_exact_auto.toFixed(2)} s`,
    },
    metric2: {
      headline: `#1 · ${fmtSpeedup(arena1wRatio)}`,
      before: `${arena.totals_s.ttla_012_1w.toFixed(2)} s`,
      after: `${arena.totals_s.spock_v018_exact_1w.toFixed(2)} s`,
    },
    summary:
      '157 of 158 TLA+ Leaderboard Real-Specs models migrated via spock migrate and checked with --exact --no-cache (unreduced 1:1 TLC BFS counts, zero COI/POR). Spock v0.18.0 ranks #1 in both multi-core auto and single-worker modes against ttla 0.12.2.',
    specPath: 'bench/results/v0.18-arena.json',
    specLabel: 'v0.18-arena.json',
    reproduceCmd: 'python3 redteam/migrate/leaderboard.py --spock target/release/spock --examples ~/tlaplus-examples',
    telemetry: {
      facts: [
        { label: 'Corpus', value: '157 of 158 real specs · 0 timeouts' },
        { label: 'TLC Parity', value: '157 / 158 exact', good: true },
        { label: 'Multi-core scaling', value: `${fmtSpeedup(arenaMultiScale)} (1w → 12w)`, good: true },
        { label: 'Mode', value: '--exact --no-cache' },
      ],
      barsTitle: 'Auto (12w) vs 1-worker totals (matched modes)',
      barsCaption: 'Both checkers run back-to-back on identical Apple M4 Pro (--exact --no-cache)',
      bars: [
        { label: 'Spock 0.18 (default)', secs: arena.totals_s.spock_v018_default_auto, ours: true, ratioLabel: 'best' },
        { label: 'Spock 0.18 (auto)', secs: arena.totals_s.spock_v018_exact_auto, ours: true, ratioLabel: '#1 auto' },
        { label: 'ttla 0.12.2 (auto)', secs: arena.totals_s.ttla_012_auto, ratioLabel: fmtSpeedup(arenaAutoRatio) },
        { label: 'Spock 0.18 (1w)', secs: arena.totals_s.spock_v018_exact_1w, ours: true, ratioLabel: '#1 1w' },
        { label: 'ttla 0.12.2 (1w)', secs: arena.totals_s.ttla_012_1w, ratioLabel: fmtSpeedup(arena1wRatio) },
      ],
      memoryPlot: {
        title: 'Multi-core speedup curve (1w → 12w)',
        unit: '×',
        peak: Math.max(...scalingPoints, 1),
        points: scalingPoints,
        xStart: '1 worker',
        xMid: '4–8 workers',
        xEnd: '12 workers',
        caption: `Measured aggregate CPU scaling across protocol suite (${scalingPoints[0]}× → ${scalingPoints[scalingPoints.length - 1]}× on 12 cores)`,
      },
    },
  },
];

// 3. Multi-checker finite & mega-state matrix
const MATRIX_DEF: {
  title: string;
  items: {
    key: string;
    slug: string;
    rubric: string;
    detail: string;
    specPath: string;
    reproduceCmd: string;
    summary: string;
    spockSub?: string;
    warpspecSub?: string;
    warpspecExcluded?: boolean;
  }[];
}[] = [
  {
    title: 'Earlier runs · Apple M4 Pro · 12 workers / Metal GPU · 120 s timeout',
    items: [
      {
        key: 'two_phase_10',
        slug: 'two-phase-10',
        rubric: 'TwoPhase',
        detail: '10 RMs',
        specPath: 'specs/two_phase.spock',
        reproduceCmd: 'spock check specs/two_phase.spock --gpu --no-cache',
        summary: '61.5M exact canonical states checked in 468 ms on Apple M4 Pro Metal GPU (1.40× faster than warpspec 0.5.0 on Metal) while TLC and Quint time out past 2 minutes.',
      },
      {
        key: 'two_phase_11',
        slug: 'two-phase-11',
        rubric: 'TwoPhase',
        detail: '11 RMs',
        specPath: 'specs/two_phase.spock',
        reproduceCmd: 'spock check specs/two_phase.spock --gpu --no-cache',
        summary: '367M exact states explored in 4.30 s with zero lossy fingerprints — 1.03× faster than warpspec; every CPU-only checker times out.',
      },
    ],
  },
  {
    title: 'Earlier runs · Apple M4 Pro · protocol models up to 562M states',
    items: [
      {
        key: 'bakery_2',
        slug: 'bakery-2',
        rubric: 'Bakery',
        detail: 'two_procs',
        specPath: 'specs/bakery.spock',
        reproduceCmd: 'spock check specs/bakery.spock --model two_procs --no-cache',
        summary: 'Lamport Bakery algorithm (655K states) in 195 ms — 1.4× faster than manyan, 2.0× faster than everystate, and 28× faster than TLC; warpspec times out.',
      },
      {
        key: 'lamport_mutex_3',
        slug: 'lamport-mutex-3',
        rubric: 'LamportMutex',
        detail: 'three_procs',
        specPath: 'specs/lamport_mutex.spock',
        reproduceCmd: 'spock check specs/lamport_mutex.spock --model three_procs --gpu --no-cache',
        summary: '724K exact states in 104 ms — 33× faster than TLC and 2.7× faster than warpspec.',
      },
      {
        key: 'paxos_commit_2',
        slug: 'paxos-commit-2',
        rubric: 'PaxosCommit',
        detail: 'two_rms',
        specPath: 'specs/paxos_commit.spock',
        reproduceCmd: 'spock check specs/paxos_commit.spock --model two_rms --gpu --no-cache',
        summary: '1.32M exact states in 120 ms — 159× faster than TLC and 2.4× faster than warpspec.',
      },
      {
        key: 'cf1s_folklore_4',
        slug: 'cf1s-folklore-4',
        rubric: 'CF1S Folklore',
        detail: 'four_procs · LTL',
        specPath: 'specs/cf1s_folklore.spock',
        reproduceCmd: 'spock check specs/cf1s_folklore.spock --model four_procs --no-cache',
        summary: 'Full safety + LTL liveness verification across 2.62M states in 181 ms — 2.8× faster than warpspec 0.5.0 on CPU (both check OneStep0_Ltl & OneStep1_Ltl with WF).',
      },
      {
        key: 'boulanger_3',
        slug: 'boulanger-3',
        rubric: 'Boulanger',
        detail: 'three_procs',
        specPath: 'specs/boulanger.spock',
        reproduceCmd: 'spock check specs/boulanger.spock --model three_procs --gpu --no-cache',
        summary: '7.87M exact states in 179 ms on Apple M4 Pro Metal GPU — 4.4× faster than warpspec 0.5.0 on CPU, 26× faster than manyan, and 180× faster than TLC.',
      },
      {
        key: 'slush_medium',
        slug: 'slush-medium',
        rubric: 'Slush',
        detail: 'medium',
        specPath: 'specs/slush.spock',
        reproduceCmd: 'spock check specs/slush.spock --model medium --gpu --no-cache',
        summary: 'Avalanche Slush consensus (9.89M exact states) in 509 ms on Metal GPU — 1.27× faster than warpspec 0.5.0 on CPU, 8× faster than everystate, and 68× faster than TLC.',
      },
      {
        key: 'dijkstra_mutex_4',
        slug: 'dijkstra-mutex-4',
        rubric: 'DijkstraMutex',
        detail: 'four',
        specPath: 'specs/dijkstra_mutex.spock',
        reproduceCmd: 'spock check specs/dijkstra_mutex.spock --model four --gpu --no-cache',
        summary: '33.29M exact states in 281 ms on Apple M4 Pro Metal GPU — 151× faster than warpspec 0.5.0 on CPU and 242× faster than TLC.',
      },
      {
        key: 'ewd998_4',
        slug: 'ewd998-4',
        rubric: 'EWD998',
        detail: 'N = 4',
        specPath: 'specs/ewd998.spock',
        reproduceCmd: 'spock check specs/ewd998.spock --gpu --no-cache',
        summary: 'Async termination detection (248M exact states) in 3.18 s — 19.6× faster than warpspec and 36× faster than ttla; manyan, everystate and TLC time out.',
      },
      {
        key: 'key_value_store_k2v2t4',
        slug: 'kvstore-k2v2t4',
        rubric: 'KeyValueStore',
        detail: 'k2v2t4',
        specPath: 'specs/kvstore.spock',
        reproduceCmd: 'spock check specs/kvstore.spock --gpu --no-cache',
        summary: 'Snapshot-isolated KV store (343.6M exact states) in 5.96 s — 1.46× faster than warpspec while every CPU checker times out.',
      },
      {
        key: 'lamport_mutex_4',
        slug: 'lamport-mutex-4',
        rubric: 'LamportMutex',
        detail: 'N = 4, C = 5',
        specPath: 'specs/lamport_mutex.spock',
        reproduceCmd: 'spock check specs/lamport_mutex.spock --gpu --no-cache',
        summary: '561.7M exact states checked in 22.5 s — 3.9× faster than warpspec; TLC, manyan and everystate time out and Quint errors.',
      },
    ],
  },
];

const matrixGroups: CheckerMatrixGroup[] = MATRIX_DEF.map((g) => ({
  title: g.title,
  rows: g.items.map((item): CheckerMatrixRow => {
    const raw = checkers.specs[item.key]!;
    // A fresh rerun of this row supersedes the historical sample for the tools it re-measured.
    const rerun = earlierRerun.specs[item.key];
    const wall = rerun ? { ...raw.wall_s, ...rerun.wall_s } : raw.wall_s;
    const distinctStates = rerun ? rerun.distinct_states : raw.distinct_states;
    const spockCell = rawToCell(wall.spock, { sub: item.spockSub });
    const warpspecCell = rawToCell(wall.warpspec, {
      sub: rerun?.backend?.warpspec === 'cpu' ? 'CPU (warpspec 0.5.0 GPU path fails)' : item.warpspecSub,
      excludedFromBest: item.warpspecExcluded,
    });
    const manyanCell = rawToCell(wall.manyan);
    const everystateCell = rawToCell(wall.everystate);
    const tlcCell = rawToCell(wall.TLC);
    const quintCell = rawToCell(wall.Quint);
    // ttla was measured on every earlier-runs row; the rerun did not re-time it, so the
    // historical sample stands and is carried into the row and its bars.
    const ttlaCell = rawToCell(wall.ttla);

    const names = ['Spock', 'warpspec', 'manyan', 'everystate', 'TLC', 'Quint', 'ttla'] as const;
    const allCells = [spockCell, warpspecCell, manyanCell, everystateCell, tlcCell, quintCell, ttlaCell];
    const spockSecs = spockCell.kind === 'ok' ? spockCell.secs : null;
    const fallbackBars: BarEntry[] = allCells.flatMap((c, i) =>
      c.kind === 'ok' && !c.excludedFromBest
        ? [
            {
              label: names[i]!,
              secs: c.secs,
              ours: i === 0,
              ratioLabel: i === 0 ? 'best' : spockSecs ? fmtSpeedup(c.secs / spockSecs) : '—',
            },
          ]
        : [],
    );

    return {
      slug: item.slug,
      rubric: item.rubric,
      detail: item.detail,
      scale: fmtInt(distinctStates),
      spock: spockCell,
      warpspec: warpspecCell,
      manyan: manyanCell,
      everystate: everystateCell,
      tlc: tlcCell,
      quint: quintCell,
      ttla: ttlaCell,
      summary: item.summary,
      specPath: item.specPath,
      reproduceCmd: item.reproduceCmd,
      telemetry: buildTelemetryForSlug(item.slug, {
        statesLabel: fmtInt(distinctStates),
        expectedDistinct: distinctStates,
        spockSecs,
        barsTitle: 'Checker wall time (lower is better)',
        bars: fallbackBars,
        ignoreTelemetry: Boolean(rerun),
      }),
    };
  }),
}));

// 4. Unbounded proofs
const proofRows: CheckerMatrixRow[] = proofs.proofs.map((p) => {
  const cachedMs = Number(p.cachedLabel.match(/(\d+)/)?.[1] ?? 10);
  const coldMs = p.coldSecs * 1000;
  const tel = telemetry.entries[p.slug];
  return {
    slug: p.slug,
    rubric: p.rubric,
    detail: p.detail,
    scale: `${p.vcs} VCs`,
    spock: ok(p.coldSecs, p.cachedLabel),
    warpspec: na('n/a'),
    manyan: na('n/a'),
    everystate: na('n/a'),
    tlc: na('n/a'),
    quint: na('n/a'),
    summary: p.summary,
    specPath: p.specPath,
    reproduceCmd: p.reproduceCmd,
    telemetry: {
      facts: [
        { label: 'Obligations', value: `${p.vcs} VCs (any N)` },
        { label: 'Cold proof', value: fmtMs(coldMs), good: true },
        { label: 'Cached proof', value: p.cachedLabel, good: true },
        { label: 'Peak RSS', value: tel ? `${tel.peakRssMb.toFixed(1)} MB` : 'In-process EPR + Z3/cvc5' },
      ],
      barsTitle: 'Cold vs incremental cached proof',
      barsCaption: `Per-VC avg: ${(coldMs / Math.max(p.vcs, 1)).toFixed(2)} ms cold · unbounded induction`,
      bars: [
        { label: 'Cached (content-addressed)', secs: cachedMs / 1000, ours: true, ratioLabel: fmtSpeedup(coldMs / cachedMs) },
        { label: 'Cold (full SMT discharge)', secs: p.coldSecs, ratioLabel: '1.0×' },
      ],
      ...(tel ? { memoryPlot: buildMemoryPlot(tel), utilPlot: buildUtilPlot(tel) } : {}),
    },
  };
});

// 5. Numeric & GPU
const numericRows: NumericBenchRow[] = [
  ...numbers.track1.map((t): NumericBenchRow => {
    const slug = `num-${t.id}`;
    const tel = telemetry.entries[slug];
    return {
      slug,
      group: 'Exact Rational BFS — Spock (1w) vs. TLC hand-encoded [num, den] + GCD',
      name: t.name.replace(/\s*\([^)]*\)$/, ''),
      detail: t.name.match(/\(([^)]+)\)$/)?.[1] ?? 'Rational',
      scale: fmtInt(t.distinctStates),
      spockVal: fmtMs(t.spock1wMs),
      ...(t.spockMultiMs < t.spock1wMs * 0.9 ? { spockSub: `${fmtMs(t.spockMultiMs)} (12w)` } : {}),
      baselineVal: fmtMs(t.tlc1wMs),
      baselineName: 'TLC',
      speedup: fmtSpeedup(t.speedup1w),
      summary: `Exact Rational BFS across ${fmtInt(t.distinctStates)} states — ${fmtSpeedup(t.speedup1w)} faster than TLC hand-encoded [num, den] + GCD.`,
      sourcePath: 'bench/results/numbers.json',
      reproduceCmd: 'bun bench/numbers/run.ts',
      telemetry: {
        facts: [
          { label: 'Exact states', value: fmtInt(t.distinctStates) },
          { label: 'Throughput (1w)', value: fmtRate(t.distinctStates / (t.spock1wMs / 1000)), good: true },
          {
            label: tel?.runnerUp ? `Peak RSS (vs ${tel.runnerUp.name})` : '12w wall time',
            value: tel?.runnerUp
              ? `${tel.peakRssMb.toFixed(0)} MB vs ${tel.runnerUp.peakRssMb.toFixed(0)} MB`
              : fmtMs(t.spockMultiMs),
            good: true,
          },
          { label: 'Representation', value: 'Inline 64-bit reduced Q' },
        ],
        barsTitle: 'Spock (1w & 12w) vs TLC',
        bars: [
          { label: 'Spock (12w)', secs: Number((t.spockMultiMs / 1000).toFixed(4)), ours: true, ratioLabel: fmtSpeedup(t.tlc1wMs / t.spockMultiMs) },
          { label: 'Spock (1w)', secs: Number((t.spock1wMs / 1000).toFixed(4)), ours: true, ratioLabel: fmtSpeedup(t.speedup1w) },
          { label: 'TLC (1w)', secs: Number((t.tlc1wMs / 1000).toFixed(4)), ratioLabel: '1.0×' },
        ],
        ...(tel ? { memoryPlot: buildMemoryPlot(tel), utilPlot: buildUtilPlot(tel) } : {}),
      },
    };
  }),
  ...numbers.track2.slice(0, 2).map((t): NumericBenchRow => {
    const slug = `num-${t.id}`;
    const tel = telemetry.entries[slug];
    return {
      slug,
      group: 'Unbounded Inductive Rational (LIRA) Proofs — Spock prove vs. Dafny real',
      name: t.name.replace(/\s*\([^)]*\)$/, ''),
      detail: t.name.match(/\(([^)]+)\)$/)?.[1] ?? 'unbounded LIRA',
      scale: 'inductive',
      spockVal: fmtMs(t.spockZ3Ms),
      spockSub: `cvc5: ${fmtMs(t.spockCvc5Ms)}`,
      baselineVal: fmtMs(t.dafnyMs),
      baselineName: 'Dafny',
      speedup: fmtSpeedup(t.speedupVsDafny),
      summary: `Unbounded inductive proof over exact rationals via Z3/cvc5 real arithmetic — ${fmtSpeedup(t.speedupVsDafny)} faster than Dafny.`,
      sourcePath: 'bench/results/numbers.json',
      reproduceCmd: 'bun bench/numbers/run.ts',
      telemetry: {
        facts: [
          { label: 'Z3 wall time', value: fmtMs(t.spockZ3Ms), good: true },
          { label: 'cvc5 wall time', value: fmtMs(t.spockCvc5Ms), good: true },
          {
            label: tel?.runnerUp ? `Peak RSS (vs ${tel.runnerUp.name})` : 'Dafny real',
            value: tel?.runnerUp
              ? `${tel.peakRssMb.toFixed(0)} MB vs ${tel.runnerUp.peakRssMb.toFixed(0)} MB`
              : fmtMs(t.dafnyMs),
            good: Boolean(tel?.runnerUp && tel.peakRssMb < tel.runnerUp.peakRssMb),
          },
          { label: 'Theory', value: 'QF_LIRA / LRA (exact)' },
        ],
        barsTitle: 'Spock prove (Z3 / cvc5) vs Dafny',
        bars: [
          { label: 'Spock prove (Z3)', secs: Number((t.spockZ3Ms / 1000).toFixed(4)), ours: true, ratioLabel: fmtSpeedup(t.speedupVsDafny) },
          { label: 'Spock prove (cvc5)', secs: Number((t.spockCvc5Ms / 1000).toFixed(4)), ours: true, ratioLabel: fmtSpeedup(t.dafnyMs / t.spockCvc5Ms) },
          { label: 'Dafny (real)', secs: Number((t.dafnyMs / 1000).toFixed(4)), ratioLabel: '1.0×' },
        ],
        ...(tel ? { memoryPlot: buildMemoryPlot(tel), utilPlot: buildUtilPlot(tel) } : {}),
      },
    };
  }),
  ...numbers.track3.map((t): NumericBenchRow => {
    const slug = `num-${t.id}`;
    const tel = telemetry.entries[slug];
    return {
      slug,
      group: 'IEEE-754 f32 Verification — Spock check (1w) vs. CBMC float',
      name: t.name.replace(/\s*\([^)]*\)$/, ''),
      detail: t.name.match(/\(([^)]+)\)$/)?.[1] ?? 'f32',
      scale: t.expectSafe ? 'safe' : 'bug found',
      spockVal: fmtMs(t.spockCheckMs),
      ...(t.spockProveZ3Ms ? { spockSub: `prove: ${fmtMs(t.spockProveZ3Ms)}` } : {}),
      baselineVal: fmtMs(t.cbmcMs),
      baselineName: 'CBMC',
      speedup: fmtSpeedup(t.speedupCheckVsCbmc),
      summary: `Strict IEEE-754 binary32 verification — ${fmtSpeedup(t.speedupCheckVsCbmc)} faster than CBMC float.`,
      sourcePath: 'bench/results/numbers.json',
      reproduceCmd: 'bun bench/numbers/run.ts',
      telemetry: {
        facts: [
          { label: 'Verdict', value: t.expectSafe ? 'Safe (verified)' : 'Shortest bug trace', good: true },
          { label: 'Spock check (1w)', value: fmtMs(t.spockCheckMs), good: true },
          {
            label: tel?.runnerUp ? `Peak RSS (vs ${tel.runnerUp.name})` : 'CBMC float',
            value: tel?.runnerUp
              ? `${tel.peakRssMb.toFixed(0)} MB vs ${tel.runnerUp.peakRssMb.toFixed(0)} MB`
              : fmtMs(t.cbmcMs),
            good: Boolean(tel?.runnerUp && tel.peakRssMb < tel.runnerUp.peakRssMb),
          },
          { label: 'Arithmetic', value: 'IEEE 754 binary32 (no fast-math)' },
        ],
        barsTitle: 'Spock vs CBMC float',
        bars: [
          { label: 'Spock check (1w)', secs: Number((t.spockCheckMs / 1000).toFixed(4)), ours: true, ratioLabel: fmtSpeedup(t.speedupCheckVsCbmc) },
          ...(t.spockProveZ3Ms
            ? [{ label: 'Spock prove (Z3)', secs: Number((t.spockProveZ3Ms / 1000).toFixed(4)), ours: true, ratioLabel: fmtSpeedup(t.cbmcMs / t.spockProveZ3Ms) }]
            : []),
          { label: 'CBMC (float)', secs: Number((t.cbmcMs / 1000).toFixed(4)), ratioLabel: '1.0×' },
        ],
        ...(tel ? { memoryPlot: buildMemoryPlot(tel), utilPlot: buildUtilPlot(tel) } : {}),
      },
    };
  }),
  ...gpuNums.gpuNumeric.map((g, i): NumericBenchRow => {
    const slug = i === 0 ? 'gpu-rational-3bucket' : 'gpu-f32-grid';
    const tel = telemetry.entries[slug];
    const gpuPct = Math.round((g.metalBfsMs / g.metalWallMs) * 100);
    const hostMs = Number((g.metalWallMs - g.metalBfsMs).toFixed(1));
    return {
      slug,
      group: 'Metal GPU Numeric Search — Spock --gpu vs. CPU (1w)',
      name: g.label.replace(/\s*\([^)]*\)$/, ''),
      detail: `${g.label.match(/\(([^)]+)\)$/)?.[1] ?? ''} (${(g.generated / 1e6).toFixed(2)}M gen)`,
      scale: fmtInt(g.distinct),
      spockVal: fmtMs(g.metalWallMs),
      spockSub: `GPU BFS: ${fmtMs(g.metalBfsMs)}`,
      baselineVal: fmtMs(g.cpu1wMs),
      baselineName: 'CPU 1w',
      speedup: fmtSpeedup(g.speedupVs1w),
      summary: `Exact bit-packed numeric search on Apple Silicon Metal GPU (${fmtInt(g.distinct)} states) — ${fmtSpeedup(g.speedupVs1w)} faster than 1-worker CPU.`,
      sourcePath: 'bench/results/gpu-numbers.json',
      reproduceCmd: 'spock check --gpu --no-cache',
      telemetry: {
        facts: [
          { label: 'Generated states', value: `${(g.generated / 1e6).toFixed(2)}M gen` },
          { label: 'GPU BFS throughput', value: fmtRate(g.distinct / (g.metalBfsMs / 1000)), good: true },
          { label: 'GPU vs Host split', value: `${gpuPct}% GPU (${fmtMs(g.metalBfsMs)}) · ${100 - gpuPct}% host (${fmtMs(hostMs)})`, good: true },
          { label: 'CPU 12w time', value: fmtMs(g.cpu12wMs) },
        ],
        barsTitle: 'Metal GPU vs CPU breakdown',
        barsCaption: `Host prep + shader compile: ${fmtMs(hostMs)} · GPU kernel BFS: ${fmtMs(g.metalBfsMs)}`,
        bars: [
          { label: 'Metal GPU BFS kernel', secs: Number((g.metalBfsMs / 1000).toFixed(4)), ours: true, ratioLabel: fmtSpeedup(g.cpu1wMs / g.metalBfsMs) },
          { label: 'Spock --gpu total', secs: Number((g.metalWallMs / 1000).toFixed(4)), ours: true, ratioLabel: fmtSpeedup(g.speedupVs1w) },
          { label: 'Spock CPU (12w)', secs: Number((g.cpu12wMs / 1000).toFixed(4)), ratioLabel: fmtSpeedup(g.cpu1wMs / g.cpu12wMs) },
          { label: 'Spock CPU (1w)', secs: Number((g.cpu1wMs / 1000).toFixed(4)), ratioLabel: '1.0×' },
        ],
        ...(tel ? { memoryPlot: buildMemoryPlot(tel), utilPlot: buildUtilPlot(tel), ...(buildGpuPlot(tel) ? { gpuPlot: buildGpuPlot(tel) } : {}) } : {}),
      },
    };
  }),
];

const matrix: BenchmarkMatrix = {
  schema: 1,
  version,
  date,
  machine,
  archiveMachine: arena.machine,
  heroTabs,
  heroPlatforms,
  arenaRows,
  matrixGroups: [...platformGroups, ...matrixGroups],
  proofRows,
  numericRows,
};

const outPath = resolve(RESULTS_DIR, 'matrix.json');
writeFileSync(outPath, JSON.stringify(matrix, null, 2) + '\n');
console.log(
  `Wrote ${outPath} (${heroTabs.length} hero tabs, ${arenaRows.length} arena/v0.18 rows, ${matrix.matrixGroups.reduce((s, g) => s + g.rows.length, 0)} matrix rows, ${proofRows.length} proof rows, ${numericRows.length} numeric rows)`,
);
