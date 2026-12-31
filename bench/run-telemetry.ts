#!/usr/bin/env bun
/**
 * Master live operational telemetry recorder for EVERY benchmark row on `spocklang.dev/benchmarks`:
 *   - All 16 Model Checker Matrix rows (Spock 1w/4w/8w/12w/GPU + ALL installed adversaries:
 *     warpspec, everystate, manyan, ttla, TLC)
 *   - All 5 Unbounded Inductive Proof rows (cold vs cached live RSS + CPU %)
 *   - All 8 Numeric & SMT rows (Spock vs TLC, Dafny, CBMC — live RSS + CPU % for both)
 *   - Both Metal GPU Numeric rows (Spock --gpu vs Spock CPU 12w/1w — live RSS + CPU/GPU)
 *
 * Writes `bench/results/telemetry.json` and immediately rebuilds `bench/results/matrix.json`.
 *
 * Usage:
 *   bun run bench:telemetry
 *   bun run bench:telemetry --only two-phase-9,paxos-commit-2   # run a subset & merge
 */

import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';
import {
  discoverTools,
  MACHINE_CORES,
  sampleCommand,
  toRunnerTelemetry,
  type RunnerTelemetry,
  type SampledProc,
} from './lib/sampler.ts';
import { TLA_RAT_MODULE, TRACK1_CASES, TRACK2_CASES, TRACK3_CASES } from './numbers/run.ts';

const REPO_ROOT = resolve(import.meta.dir, '..');
const RESULTS_DIR = resolve(REPO_ROOT, 'bench/results');
const OUT_PATH = resolve(RESULTS_DIR, 'telemetry.json');

const args = process.argv.slice(2);
const arg = (flag: string): string | undefined => {
  const i = args.indexOf(flag);
  return i >= 0 && args[i + 1] ? args[i + 1] : undefined;
};

const onlySet = arg('--only') ? new Set(arg('--only')!.split(',').map((s) => s.trim())) : null;
const shouldRun = (slug: string) => !onlySet || onlySet.has(slug);

const tools = discoverTools(REPO_ROOT, arg('--spock'));
if (!existsSync(tools.spock)) {
  console.error(`Missing spock binary at ${tools.spock}.`);
  process.exit(1);
}

console.log('Discovered tools:', {
  spock: tools.spock,
  everystate: tools.everystate ?? 'absent',
  warpspec: tools.warpspec ?? 'absent',
  manyan: tools.manyan ?? 'absent',
  tlc: tools.java && tools.tlcJar ? 'ready' : 'absent',
  dafny: tools.dafny ?? 'absent',
  cbmc: tools.cbmc ?? 'absent',
});

export interface TelemetryEntry {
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

const existing: Record<string, TelemetryEntry> =
  onlySet && existsSync(OUT_PATH)
    ? ((JSON.parse(readFileSync(OUT_PATH, 'utf8')) as { entries?: Record<string, TelemetryEntry> }).entries ?? {})
    : {};
const bySlug: Record<string, TelemetryEntry> = { ...existing };

const work = mkdtempSync(join(tmpdir(), 'spock-telemetry-'));

function writeScaledSpock(baseRel: string, fileName: string, appendModel: string): string {
  const src = readFileSync(resolve(REPO_ROOT, baseRel), 'utf8');
  const out = join(work, fileName);
  writeFileSync(out, `${src}\n\n${appendModel}\n`);
  return out;
}

function writeScaledCfg(name: string, content: string): string {
  const out = join(work, name);
  writeFileSync(out, content);
  return out;
}

async function runSpockCheck(
  specPath: string,
  model: string | undefined,
  extraArgs: string[],
  timeoutMs = 90_000,
): Promise<SampledProc | null> {
  return sampleCommand(
    tools.spock,
    ['check', '--root', resolve(REPO_ROOT, 'specs'), specPath, ...(model ? ['--model', model] : []), '--no-cache', '--json', ...extraArgs],
    { cwd: REPO_ROOT, timeoutMs, parseSpockJson: true, sampleGpu: extraArgs.includes('--gpu') },
  );
}

async function runTlaAdversaries(
  tlaRel: string | undefined,
  cfgPathOrRel: string | undefined,
  opts: { timeoutMs?: number; skipAdversaries?: boolean; onlyWarpspec?: boolean } = {},
): Promise<Record<string, RunnerTelemetry>> {
  const out: Record<string, RunnerTelemetry> = {};
  if (opts.skipAdversaries || !tlaRel || !cfgPathOrRel || !tools.examplesDir) return out;
  const tlaPath = resolve(tools.examplesDir, tlaRel);
  const cfgPath = cfgPathOrRel.startsWith('/') ? cfgPathOrRel : resolve(tools.examplesDir, cfgPathOrRel);
  if (!existsSync(tlaPath) || !existsSync(cfgPath)) return out;
  const timeoutMs = opts.timeoutMs ?? 45_000;
  const specDir = dirname(tlaPath);

  const tlaLib = [tools.tlapmLibDir, tools.tlcCommunityDir, specDir, tools.tlapsShimDir].filter(Boolean).join(':');

  // 1. warpspec (auto Metal GPU / 12-core Cranelift JIT)
  if (tools.warpspec) {
    const r = await sampleCommand(tools.warpspec, ['check', '--threads', 'auto', tlaPath, cfgPath], {
      cwd: specDir,
      timeoutMs,
      sampleGpu: true,
    });
    if (r) {
      const label = r.gpuUsed ? 'warpspec (GPU)' : 'warpspec';
      out[label] = toRunnerTelemetry(label, r);
    }
  }

  if (opts.onlyWarpspec) return out;

  // 2. manyan (12w PGO + -jit -lncheck final)
  if (tools.manyan) {
    const r = await sampleCommand(
      tools.manyan,
      ['-workers', String(MACHINE_CORES), '-jit', '-lncheck', 'final', `-DTLA-Library=${tlaLib}`, '-config', cfgPath, tlaPath],
      {
        cwd: specDir,
        timeoutMs,
        env: { TLA_LIBRARY: tlaLib },
      },
    );
    if (r) out['manyan (12w)'] = toRunnerTelemetry('manyan (12w)', r);
  }

  // 3. everystate (12w fat-LTO -lncheck final)
  if (tools.everystate) {
    const r = await sampleCommand(
      tools.everystate,
      ['-workers', String(MACHINE_CORES), '-lncheck', 'final', `-DTLA-Library=${tlaLib}`, '-config', cfgPath, tlaPath],
      {
        cwd: specDir,
        timeoutMs,
        env: { TLA_LIBRARY: tlaLib },
      },
    );
    if (r) out['everystate (12w)'] = toRunnerTelemetry('everystate (12w)', r);
  }

  // 4. TLC (12w) with CommunityModules + TLAPM library
  if (tools.java && tools.tlcJar) {
    const metaDir = join(work, `tlc-${Date.now()}-${Math.random().toString(36).slice(2, 6)}`);
    mkdirSync(metaDir, { recursive: true });
    const cp = [tools.tlcJar, tools.tlcCommunityJar, tools.tlapmLibDir, tools.tlapsShimDir].filter(Boolean).join(':');
    const r = await sampleCommand(
      tools.java,
      [
        '-XX:+UseParallelGC',
        '-Xmx16g',
        `-DTLA-Library=${tlaLib}`,
        '-cp',
        cp,
        'tlc2.TLC',
        '-workers',
        String(MACHINE_CORES),
        '-lncheck',
        'final',
        '-cleanup',
        '-metadir',
        metaDir,
        '-config',
        cfgPath,
        tlaPath,
      ],
      { cwd: specDir, timeoutMs },
    );
    rmSync(metaDir, { recursive: true, force: true });
    if (r) out['TLC (12w)'] = toRunnerTelemetry('TLC (12w)', r);
  }

  return out;
}

function pickFastestRunner(advs: Record<string, RunnerTelemetry>): RunnerTelemetry | undefined {
  const list = Object.values(advs);
  if (list.length === 0) return undefined;
  list.sort((a, b) => a.wallMs - b.wallMs);
  return list[0];
}

// ── Group A & B & C: All 16 Model Checker Matrix Rows ────────────────────────
interface MatrixTarget {
  slug: string;
  specPath: string;
  model?: string;
  tryGpu?: boolean;
  gpuOnly?: boolean;
  tla?: string;
  cfg?: string;
  timeoutMs?: number;
  skipAdversaries?: boolean;
  onlyWarpspec?: boolean;
}

const twoPhase9 = writeScaledSpock(
  'specs/two_phase.spock',
  'two_phase_9.spock',
  'model nine_rms { type RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9}; init = State::init; next = State::next; invariants = [State::consistent]; }',
);
const twoPhase10 = writeScaledSpock(
  'specs/two_phase.spock',
  'two_phase_10.spock',
  'model ten_rms { type RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10}; init = State::init; next = State::next; invariants = [State::consistent]; }',
);
const twoPhase11 = writeScaledSpock(
  'specs/two_phase.spock',
  'two_phase_11.spock',
  'model eleven_rms { type RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}; init = State::init; next = State::next; invariants = [State::consistent]; }',
);
const tcommit14 = writeScaledSpock(
  'specs/tcommit.spock',
  'tcommit_14.spock',
  'model fourteen_rms { type RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14}; init = State::init; next = State::next; invariants = [State::consistent]; deadlock = false; }',
);
const rw4 = writeScaledSpock(
  'specs/readers_writers.spock',
  'readers_writers_4.spock',
  'model four { const NUM_ACTORS = 4; init = State::init; next = State::next; invariants = [State::safety]; deadlock = false; }',
);
const ewd998_4 = writeScaledSpock(
  'specs/ewd998.spock',
  'ewd998_4.spock',
  'model four_safety { const N = 4; spec = main; assumptions = [n_assumption]; invariants = [State::termination_detection, State::inv, State::type_ok]; constraints = [State::state_constraint]; deadlock = false; }',
);
const tokenRing7 = writeScaledSpock(
  'specs/token_ring.spock',
  'token_ring_7.spock',
  'model seven { const N = 7; const M = 7; init = State::init; next = State::next; assumptions = [n_assumption, m_assumption, nm_assumption]; fairness = [weakly_fair(State::next)]; properties = [State::stab]; deadlock = false; }',
);
const kvK2v2t4 = writeScaledSpock(
  'specs/key_value_store.spock',
  'kvstore_k2v2t4.spock',
  'model k2v2t4 { type Key = {k1, k2}; type Val = {v1, v2}; type TxId = {t1, t2, t3, t4}; init = State::init; next = State::next; invariants = [State::tx_lifecycle]; }',
);
const lamport4 = writeScaledSpock(
  'specs/lamport_mutex.spock',
  'lamport_mutex_4.spock',
  readFileSync(resolve(REPO_ROOT, 'redteam/gpu/models/lamport_mutex_four.model'), 'utf8'),
);

const twoPhase9Cfg = writeScaledCfg(
  'TwoPhase9.cfg',
  'INIT TPInit\nNEXT TPNext\nINVARIANT TPTypeOK\nCONSTANTS\n  RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9}\n',
);
const twoPhase10Cfg = writeScaledCfg(
  'TwoPhase10.cfg',
  'INIT TPInit\nNEXT TPNext\nINVARIANT TPTypeOK\nCONSTANTS\n  RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10}\n',
);
const twoPhase11Cfg = writeScaledCfg(
  'TwoPhase11.cfg',
  'INIT TPInit\nNEXT TPNext\nINVARIANT TPTypeOK\nCONSTANTS\n  RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}\n',
);
const tcommit14Cfg = writeScaledCfg(
  'TCommit14.cfg',
  'INIT TCInit\nNEXT TCNext\nINVARIANT TCConsistent\nCONSTANTS\n  RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14}\n',
);
const rw4Cfg = writeScaledCfg(
  'RW4.cfg',
  'SPECIFICATION Spec\nINVARIANT Safety\nCONSTANTS\n  NumActors = 4\n',
);
const tokenRing7Cfg = writeScaledCfg(
  'TokenRing7.cfg',
  'SPECIFICATION Spec\nINVARIANT TypeOK\nPROPERTIES Stab\nCHECK_DEADLOCK FALSE\nCONSTANTS\n  N = 7\n  M = 7\n',
);

function saveCheckpoint(): void {
  const out = {
    date: new Date().toISOString().slice(0, 10),
    machine: `Apple M4 Pro (${MACHINE_CORES} workers, 16-core Metal GPU, 48 GB RAM)`,
    tools: {
      everystate: Boolean(tools.everystate),
      warpspec: Boolean(tools.warpspec),
      manyan: Boolean(tools.manyan),
      tlc: Boolean(tools.java && tools.tlcJar),
      dafny: Boolean(tools.dafny),
      cbmc: Boolean(tools.cbmc),
    },
    entries: bySlug,
  };
  writeFileSync(OUT_PATH, JSON.stringify(out, null, 2) + '\n');
}

const MATRIX_TARGETS: MatrixTarget[] = [
  { slug: 'two-phase-9', specPath: twoPhase9, model: 'nine_rms', tryGpu: true, tla: 'specifications/transaction_commit/TwoPhase.tla', cfg: twoPhase9Cfg, timeoutMs: 75_000 },
  { slug: 'two-phase-10', specPath: twoPhase10, model: 'ten_rms', tryGpu: true, gpuOnly: true, tla: 'specifications/transaction_commit/TwoPhase.tla', cfg: twoPhase10Cfg, timeoutMs: 25_000, onlyWarpspec: true },
  { slug: 'two-phase-11', specPath: twoPhase11, model: 'eleven_rms', tryGpu: true, gpuOnly: true, tla: 'specifications/transaction_commit/TwoPhase.tla', cfg: twoPhase11Cfg, timeoutMs: 30_000, onlyWarpspec: true },
  { slug: 'tcommit-14', specPath: tcommit14, model: 'fourteen_rms', tryGpu: true, tla: 'specifications/transaction_commit/TCommit.tla', cfg: tcommit14Cfg, timeoutMs: 75_000 },
  { slug: 'readers-writers-4', specPath: rw4, model: 'four', tryGpu: true, tla: 'specifications/ReadersWriters/MC.tla', cfg: rw4Cfg, timeoutMs: 30_000 },
  { slug: 'ewd426-7', specPath: tokenRing7, model: 'seven', tryGpu: true, tla: 'specifications/ewd426/TokenRing.tla', cfg: tokenRing7Cfg, timeoutMs: 25_000 },
  { slug: 'bakery-2', specPath: resolve(REPO_ROOT, 'specs/bakery.spock'), model: 'two_procs', tla: 'specifications/Bakery-Boulangerie/MCBakery.tla', cfg: 'specifications/Bakery-Boulangerie/MCBakery.cfg', timeoutMs: 25_000 },
  { slug: 'lamport-mutex-3', specPath: resolve(REPO_ROOT, 'specs/lamport_mutex.spock'), model: 'three_procs', tryGpu: true, tla: 'specifications/lamport_mutex/MCLamportMutex.tla', cfg: 'specifications/lamport_mutex/MCLamportMutex.cfg', timeoutMs: 25_000 },
  { slug: 'paxos-commit-2', specPath: resolve(REPO_ROOT, 'specs/paxos_commit.spock'), model: 'two_rms', tryGpu: true, tla: 'specifications/transaction_commit/PaxosCommit.tla', cfg: 'specifications/transaction_commit/PaxosCommit.cfg', timeoutMs: 40_000 },
  { slug: 'cf1s-folklore-4', specPath: resolve(REPO_ROOT, 'specs/cf1s_folklore.spock'), model: 'four_procs', tryGpu: true, tla: 'specifications/cf1s-folklore/cf1s_folklore.tla', cfg: 'specifications/cf1s-folklore/cf1s_folklore.cfg', timeoutMs: 40_000 },
  { slug: 'boulanger-3', specPath: resolve(REPO_ROOT, 'specs/boulanger.spock'), model: 'three_procs', tryGpu: true, tla: 'specifications/Bakery-Boulangerie/MCBoulanger.tla', cfg: 'specifications/Bakery-Boulangerie/MCBoulanger.cfg', timeoutMs: 50_000 },
  { slug: 'slush-medium', specPath: resolve(REPO_ROOT, 'specs/slush.spock'), model: 'medium', tryGpu: true, tla: 'specifications/SlushProtocol/Slush.tla', cfg: 'specifications/SlushProtocol/SlushMedium.cfg', timeoutMs: 50_000 },
  { slug: 'dijkstra-mutex-4', specPath: resolve(REPO_ROOT, 'specs/dijkstra_mutex.spock'), model: 'four', tryGpu: true, tla: 'specifications/dijkstra-mutex/DijkstraMutex.toolbox/Safety-4-processors/MC.tla', cfg: 'specifications/dijkstra-mutex/DijkstraMutex.toolbox/Safety-4-processors/MC.cfg', timeoutMs: 65_000 },
  { slug: 'ewd998-4', specPath: ewd998_4, model: 'four_safety', tryGpu: true, gpuOnly: true, skipAdversaries: true },
  { slug: 'kvstore-k2v2t4', specPath: kvK2v2t4, model: 'k2v2t4', tryGpu: true, gpuOnly: true, skipAdversaries: true },
  { slug: 'lamport-mutex-4', specPath: lamport4, model: 'four_procs', tryGpu: true, gpuOnly: true, skipAdversaries: true },
];

try {
  console.log('\n=== 1. Model Checker Matrix (16 rows) ===');
  for (const t of MATRIX_TARGETS) {
    if (!shouldRun(t.slug)) continue;
    process.stdout.write(`  [${t.slug}] `);

    const rGpu = t.tryGpu ? await runSpockCheck(t.specPath, t.model, ['--gpu'], 60_000) : null;
    const r12 = t.gpuOnly ? null : await runSpockCheck(t.specPath, t.model, ['--workers', '12'], 20_000);
    const r8 = t.gpuOnly || !r12 || r12.wallMs > 8_000 ? null : await runSpockCheck(t.specPath, t.model, ['--workers', '8'], 20_000);
    const r4 = t.gpuOnly || !r12 || r12.wallMs > 5_000 ? null : await runSpockCheck(t.specPath, t.model, ['--workers', '4'], 20_000);
    const r1 = t.gpuOnly || !r12 || r12.wallMs > 3_500 ? null : await runSpockCheck(t.specPath, t.model, ['--workers', '1'], 25_000);
    const advs = await runTlaAdversaries(t.tla, t.cfg, {
      timeoutMs: t.timeoutMs,
      skipAdversaries: t.skipAdversaries,
      onlyWarpspec: t.onlyWarpspec,
    });

    const primary = (rGpu && rGpu.gpuUsed ? rGpu : null) ?? r12 ?? r1;
    if (!primary) {
      console.log('skipped');
      continue;
    }

    const cpuRuns = [r1, r4, r8, r12].filter(Boolean) as SampledProc[];
    const cpuBest = cpuRuns.length > 0 ? Math.min(...cpuRuns.map((r) => r.wallMs)) : primary.wallMs;
    const gpuWon = Boolean(rGpu && rGpu.gpuUsed && (cpuRuns.length === 0 || rGpu.wallMs <= cpuBest * 1.15));
    const bestRun = gpuWon && rGpu ? rGpu : (r12 ?? primary);
    const plotRun = bestRun;
    const useUnified = plotRun.gpuUsed && plotRun.peakGpuMemMb > 10;
    const plotPeakMemMb = useUnified ? plotRun.peakUnifiedMemMb : plotRun.peakRssMb;
    const plotMemSeries = useUnified ? plotRun.unifiedMemSeriesMb : plotRun.rssSeriesMb;
    const throughput = Math.round(primary.distinct / Math.max(bestRun.wallMs / 1000, 0.001));
    const bytesPerState =
      primary.distinct > 0 ? Math.round((plotPeakMemMb * 1024 * 1024) / primary.distinct) : 0;
    const compileOverheadMs = Math.max(0, Number((bestRun.wallMs - bestRun.engineSecs * 1000).toFixed(1)));

    const scaling: { label: string; ms: number; workers: number }[] = [];
    if (r1) scaling.push({ label: '1 worker', ms: r1.wallMs, workers: 1 });
    if (r4) scaling.push({ label: '4 workers', ms: r4.wallMs, workers: 4 });
    if (r8) scaling.push({ label: '8 workers', ms: r8.wallMs, workers: 8 });
    if (r12) scaling.push({ label: '12 workers', ms: r12.wallMs, workers: 12 });

    const runnerUp = pickFastestRunner(advs);
    bySlug[t.slug] = {
      distinct: primary.distinct,
      generated: primary.generated,
      depth: primary.depth,
      throughputPerSec: throughput,
      bytesPerState,
      peakRssMb: plotPeakMemMb,
      ...(plotRun.gpuUsed ? { peakGpuMemMb: plotRun.peakGpuMemMb } : {}),
      avgCpuPct: plotRun.avgCpuPct,
      peakCpuPct: plotRun.peakCpuPct,
      ...(rGpu && rGpu.gpuUsed && rGpu.gpuSeriesPct.length > 0
        ? {
            avgGpuPct: rGpu.avgGpuPct,
            peakGpuPct: rGpu.peakGpuPct,
            gpuSeriesPct: rGpu.gpuSeriesPct,
          }
        : {}),
      compileOverheadMs,
      rssSeriesMb: plotMemSeries,
      cpuSeriesPct: plotRun.cpuSeriesPct,
      wallMs12w: r12?.wallMs ?? plotRun.wallMs,
      scaling,
      cpuBestMs: cpuBest,
      ...(rGpu && rGpu.gpuUsed ? { gpuMs: rGpu.wallMs, gpuUsed: true } : {}),
      ...(runnerUp ? { runnerUp } : {}),
      ...(Object.keys(advs).length > 0 ? { adversaries: advs } : {}),
    };

    const advSummary = Object.values(advs)
      .map((a) => `${a.name}=${a.wallMs}ms/${a.peakRssMb}MB${a.peakGpuPct ? `/${a.peakGpuPct}%gpu` : ''}`)
      .join(', ');
    console.log(
      `ok (states=${primary.distinct.toLocaleString()}, spock=${bestRun.wallMs}ms/${plotPeakMemMb}MB/${plotRun.peakCpuPct}%cpu${rGpu?.gpuUsed ? `/${rGpu.peakGpuPct}%gpu` : ''}${advSummary ? ` | ${advSummary}` : ''})`,
    );
    saveCheckpoint();
  }

  // ── Group D: All 5 Unbounded Inductive Proofs ──────────────────────────────
  console.log('\n=== 2. Unbounded Inductive Proofs (5 rows) ===');
  const PROOF_TARGETS = [
    { slug: 'proof-tcommit', spec: 'specs/tcommit.spock' },
    { slug: 'proof-simple', spec: 'specs/simple.spock' },
    { slug: 'proof-lockhs', spec: 'specs/lock_hs.spock' },
    { slug: 'proof-crdt', spec: 'specs/crdt.spock' },
    { slug: 'proof-bakery', spec: 'specs/bakery.spock' },
  ];
  for (const p of PROOF_TARGETS) {
    if (!shouldRun(p.slug)) continue;
    const specPath = resolve(REPO_ROOT, p.spec);
    if (!existsSync(specPath)) continue;
    process.stdout.write(`  [${p.slug}] `);
    const cold = await sampleCommand(tools.spock, ['prove', specPath, '--no-cache', '--ignore-expect'], {
      cwd: REPO_ROOT,
      timeoutMs: 30_000,
      acceptExitCodes: [0, 1],
    });
    // Warm up cache once, then sample cached proof
    await sampleCommand(tools.spock, ['prove', specPath, '--ignore-expect'], {
      cwd: REPO_ROOT,
      timeoutMs: 30_000,
      acceptExitCodes: [0, 1],
    });
    const cached = await sampleCommand(tools.spock, ['prove', specPath, '--ignore-expect'], {
      cwd: REPO_ROOT,
      timeoutMs: 30_000,
      acceptExitCodes: [0, 1],
    });
    if (!cold) {
      console.log('skipped');
      continue;
    }
    bySlug[p.slug] = {
      distinct: 0,
      generated: 0,
      depth: 0,
      throughputPerSec: 0,
      bytesPerState: 0,
      peakRssMb: cold.peakRssMb,
      avgCpuPct: cold.avgCpuPct,
      peakCpuPct: cold.peakCpuPct,
      compileOverheadMs: 0,
      rssSeriesMb: cold.rssSeriesMb,
      cpuSeriesPct: cold.cpuSeriesPct,
      wallMs12w: cold.wallMs,
      scaling: [
        ...(cached ? [{ label: 'Cached proof', ms: cached.wallMs, workers: 1 }] : []),
        { label: 'Cold proof (--no-cache)', ms: cold.wallMs, workers: 12 },
      ],
      cpuBestMs: cached?.wallMs ?? cold.wallMs,
    };
    console.log(`ok (cold=${cold.wallMs}ms/${cold.peakRssMb}MB, cached=${cached?.wallMs ?? '-'}ms)`);
    saveCheckpoint();
  }

  // ── Group E: All 8 Numeric & SMT Rows (Track 1/2/3 from bench/numbers/run.ts) ──
  console.log('\n=== 3. Numeric & SMT Verification (8 rows) ===');
  for (const c of TRACK1_CASES) {
    const slug = `num-${c.id}`;
    if (!shouldRun(slug)) continue;
    process.stdout.write(`  [${slug}] `);
    const dir = join(work, slug);
    mkdirSync(dir, { recursive: true });
    const spockFile = join(dir, 'model.spock');
    writeFileSync(spockFile, c.spock);
    writeFileSync(join(dir, 'Rat.tla'), TLA_RAT_MODULE);
    writeFileSync(join(dir, `${c.tlaName}.tla`), c.tla);
    writeFileSync(join(dir, `${c.tlaName}.cfg`), c.cfg);

    const r1 = await sampleCommand(tools.spock, ['check', '--no-cache', '--workers', '1', '--json', 'model.spock'], {
      cwd: dir,
      parseSpockJson: true,
    });
    const r12 = await sampleCommand(tools.spock, ['check', '--no-cache', '--workers', '12', '--json', 'model.spock'], {
      cwd: dir,
      parseSpockJson: true,
    });
    const advs: Record<string, RunnerTelemetry> = {};
    if (tools.java && tools.tlcJar) {
      const tlc = await sampleCommand(
        tools.java,
        ['-XX:+UseParallelGC', '-cp', tools.tlcJar, 'tlc2.TLC', '-deadlock', '-cleanup', '-workers', String(MACHINE_CORES), '-config', `${c.tlaName}.cfg`, `${c.tlaName}.tla`],
        { cwd: dir, timeoutMs: 45_000 },
      );
      if (tlc) advs['TLC (12w)'] = toRunnerTelemetry('TLC (12w)', tlc);
    }
    const primary = r12 ?? r1;
    if (!primary) {
      console.log('skipped');
      continue;
    }
    const runnerUp = pickFastestRunner(advs);
    bySlug[slug] = {
      distinct: primary.distinct,
      generated: primary.generated,
      depth: primary.depth,
      throughputPerSec: Math.round(primary.distinct / Math.max(primary.wallMs / 1000, 0.001)),
      bytesPerState: primary.distinct > 0 ? Math.round((primary.peakRssMb * 1024 * 1024) / primary.distinct) : 0,
      peakRssMb: primary.peakRssMb,
      avgCpuPct: primary.avgCpuPct,
      peakCpuPct: primary.peakCpuPct,
      compileOverheadMs: 0,
      rssSeriesMb: primary.rssSeriesMb,
      cpuSeriesPct: primary.cpuSeriesPct,
      wallMs12w: primary.wallMs,
      scaling: [
        ...(r1 ? [{ label: 'Spock (1w)', ms: r1.wallMs, workers: 1 }] : []),
        ...(r12 ? [{ label: 'Spock (12w)', ms: r12.wallMs, workers: 12 }] : []),
      ],
      cpuBestMs: primary.wallMs,
      ...(runnerUp ? { runnerUp } : {}),
      ...(Object.keys(advs).length > 0 ? { adversaries: advs } : {}),
    };
    console.log(`ok (spock=${primary.wallMs}ms/${primary.peakRssMb}MB${runnerUp ? ` | ${runnerUp.name}=${runnerUp.wallMs}ms/${runnerUp.peakRssMb}MB` : ''})`);
    saveCheckpoint();
  }

  for (const c of TRACK2_CASES.slice(0, 2)) {
    const slug = `num-${c.id}`;
    if (!shouldRun(slug)) continue;
    process.stdout.write(`  [${slug}] `);
    const dir = join(work, slug);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, 'model.spock'), c.spock);
    writeFileSync(join(dir, 'model.dfy'), c.dafny);

    const spZ3 = await sampleCommand(tools.spock, ['prove', '--no-cache', '--solver', 'z3', 'model.spock'], { cwd: dir });
    const spCvc5 = await sampleCommand(tools.spock, ['prove', '--no-cache', '--solver', 'cvc5', 'model.spock'], { cwd: dir });
    const advs: Record<string, RunnerTelemetry> = {};
    if (tools.dafny) {
      const dfy = await sampleCommand(tools.dafny, ['verify', 'model.dfy'], { cwd: dir, timeoutMs: 45_000 });
      if (dfy) advs['Dafny'] = toRunnerTelemetry('Dafny', dfy);
    }
    const primary = spZ3 ?? spCvc5;
    if (!primary) {
      console.log('skipped');
      continue;
    }
    const runnerUp = pickFastestRunner(advs);
    bySlug[slug] = {
      distinct: 0,
      generated: 0,
      depth: 0,
      throughputPerSec: 0,
      bytesPerState: 0,
      peakRssMb: primary.peakRssMb,
      avgCpuPct: primary.avgCpuPct,
      peakCpuPct: primary.peakCpuPct,
      compileOverheadMs: 0,
      rssSeriesMb: primary.rssSeriesMb,
      cpuSeriesPct: primary.cpuSeriesPct,
      wallMs12w: primary.wallMs,
      scaling: [
        ...(spZ3 ? [{ label: 'Spock prove (Z3)', ms: spZ3.wallMs, workers: 1 }] : []),
        ...(spCvc5 ? [{ label: 'Spock prove (cvc5)', ms: spCvc5.wallMs, workers: 1 }] : []),
      ],
      cpuBestMs: primary.wallMs,
      ...(runnerUp ? { runnerUp } : {}),
      ...(Object.keys(advs).length > 0 ? { adversaries: advs } : {}),
    };
    console.log(`ok (spock=${primary.wallMs}ms/${primary.peakRssMb}MB${runnerUp ? ` | Dafny=${runnerUp.wallMs}ms/${runnerUp.peakRssMb}MB` : ''})`);
    saveCheckpoint();
  }

  for (const c of TRACK3_CASES) {
    const slug = `num-${c.id}`;
    if (!shouldRun(slug)) continue;
    process.stdout.write(`  [${slug}] `);
    const dir = join(work, slug);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, 'model.spock'), c.spock);
    writeFileSync(join(dir, 'model.c'), c.c);

    const spCheck = await sampleCommand(tools.spock, ['check', '--no-cache', '--workers', '1', 'model.spock'], {
      cwd: dir,
      acceptExitCodes: c.expectSafe ? [0] : [0, 1],
    });
    const advs: Record<string, RunnerTelemetry> = {};
    if (tools.cbmc) {
      const cbmc = await sampleCommand(tools.cbmc, ['model.c'], {
        cwd: dir,
        timeoutMs: 45_000,
        acceptExitCodes: c.expectSafe ? [0] : [10],
      });
      if (cbmc) advs['CBMC'] = toRunnerTelemetry('CBMC', cbmc);
    }
    if (!spCheck) {
      console.log('skipped');
      continue;
    }
    const runnerUp = pickFastestRunner(advs);
    bySlug[slug] = {
      distinct: 0,
      generated: 0,
      depth: 0,
      throughputPerSec: 0,
      bytesPerState: 0,
      peakRssMb: spCheck.peakRssMb,
      avgCpuPct: spCheck.avgCpuPct,
      peakCpuPct: spCheck.peakCpuPct,
      compileOverheadMs: 0,
      rssSeriesMb: spCheck.rssSeriesMb,
      cpuSeriesPct: spCheck.cpuSeriesPct,
      wallMs12w: spCheck.wallMs,
      scaling: [{ label: 'Spock check (1w)', ms: spCheck.wallMs, workers: 1 }],
      cpuBestMs: spCheck.wallMs,
      ...(runnerUp ? { runnerUp } : {}),
      ...(Object.keys(advs).length > 0 ? { adversaries: advs } : {}),
    };
    console.log(`ok (spock=${spCheck.wallMs}ms/${spCheck.peakRssMb}MB${runnerUp ? ` | CBMC=${runnerUp.wallMs}ms/${runnerUp.peakRssMb}MB` : ''})`);
    saveCheckpoint();
  }

  // ── Group F: Metal GPU Numeric Search (2 rows) ─────────────────────────────
  console.log('\n=== 4. Metal GPU Numeric Search (2 rows) ===');
  const GPU_NUM_SPECS: { slug: string; source: string }[] = [
    {
      slug: 'gpu-rational-3bucket',
      source: `const SA: Rational = Rational::new(5, 3);
const SB: Rational = Rational::new(7, 4);
const SC: Rational = Rational::new(3, 5);
const MA: Rational = Rational::new(80, 3);
const MB: Rational = Rational::new(112, 4);
const MC: Rational = Rational::new(48, 5);
struct State { a: Rational, b: Rational, c: Rational }
impl State {
    action init() -> State { State { a: 0.0, b: 0.0, c: 0.0 } }
    action next(self) -> State {
        any {
            { require self.a < MA; Self { ..self, a: self.a + SA } },
            { require self.a >= SA; Self { ..self, a: self.a - SA } },
            { require self.b < MB; Self { ..self, b: self.b + SB } },
            { require self.b >= SB; Self { ..self, b: self.b - SB } },
            { require self.c < MC; Self { ..self, c: self.c + SC } },
            { require self.c >= SC; Self { ..self, c: self.c - SC } },
        }
    }
    fn safe(self) -> Bool { self.a >= 0.0 && self.b >= 0.0 && self.c >= 0.0 }
}
model m { init = State::init; next = State::next; invariants = [State::safe]; deadlock = false; }`,
    },
    {
      slug: 'gpu-f32-grid',
      source: `struct State { x: f32, y: f32, z: f32 }
impl State {
    action init() -> State { State { x: 0.0_f32, y: 0.0_f32, z: 0.0_f32 } }
    action next(self) -> State {
        any {
            { require self.x < 40.0_f32; Self { ..self, x: self.x + 0.5_f32 } },
            { require self.x > 0.0_f32; Self { ..self, x: self.x - 0.5_f32 } },
            { require self.y < 40.0_f32; Self { ..self, y: self.y + 0.5_f32 } },
            { require self.y > 0.0_f32; Self { ..self, y: self.y - 0.5_f32 } },
            { require self.z < 40.0_f32; Self { ..self, z: self.z + 0.5_f32 } },
            { require self.z > 0.0_f32; Self { ..self, z: self.z - 0.5_f32 } },
        }
    }
    fn safe(self) -> Bool { self.x >= 0.0_f32 && self.y >= 0.0_f32 && self.z >= 0.0_f32 }
}
model m { init = State::init; next = State::next; invariants = [State::safe]; deadlock = false; }`,
    },
  ];
  for (const g of GPU_NUM_SPECS) {
    if (!shouldRun(g.slug)) continue;
    process.stdout.write(`  [${g.slug}] `);
    const f = join(work, `${g.slug}.spock`);
    writeFileSync(f, g.source);
    const rGpu = await runSpockCheck(f, 'm', ['--gpu'], 30_000);
    const r12 = await runSpockCheck(f, 'm', ['--workers', '12'], 30_000);
    const r1 = await runSpockCheck(f, 'm', ['--workers', '1'], 30_000);
    const primary = rGpu ?? r12 ?? r1;
    if (!primary) {
      console.log('skipped');
      continue;
    }
    const advs: Record<string, RunnerTelemetry> = {};
    if (r12) advs['CPU (12w)'] = toRunnerTelemetry('CPU (12w)', r12);
    if (r1) advs['CPU (1w)'] = toRunnerTelemetry('CPU (1w)', r1);
    const useUnified = primary.gpuUsed && primary.peakGpuMemMb > 10;
    const peakMem = useUnified ? primary.peakUnifiedMemMb : primary.peakRssMb;
    bySlug[g.slug] = {
      distinct: primary.distinct,
      generated: primary.generated,
      depth: primary.depth,
      throughputPerSec: Math.round(primary.distinct / Math.max(primary.wallMs / 1000, 0.001)),
      bytesPerState: primary.distinct > 0 ? Math.round((peakMem * 1024 * 1024) / primary.distinct) : 0,
      peakRssMb: peakMem,
      ...(primary.gpuUsed ? { peakGpuMemMb: primary.peakGpuMemMb } : {}),
      avgCpuPct: primary.avgCpuPct,
      peakCpuPct: primary.peakCpuPct,
      ...(rGpu && rGpu.gpuUsed && rGpu.gpuSeriesPct.length > 0
        ? { avgGpuPct: rGpu.avgGpuPct, peakGpuPct: rGpu.peakGpuPct, gpuSeriesPct: rGpu.gpuSeriesPct }
        : {}),
      compileOverheadMs: Math.max(0, Number((primary.wallMs - primary.engineSecs * 1000).toFixed(1))),
      rssSeriesMb: useUnified ? primary.unifiedMemSeriesMb : primary.rssSeriesMb,
      cpuSeriesPct: primary.cpuSeriesPct,
      wallMs12w: r12?.wallMs ?? primary.wallMs,
      scaling: [
        ...(r1 ? [{ label: 'CPU (1w)', ms: r1.wallMs, workers: 1 }] : []),
        ...(r12 ? [{ label: 'CPU (12w)', ms: r12.wallMs, workers: 12 }] : []),
      ],
      cpuBestMs: r12?.wallMs ?? primary.wallMs,
      ...(rGpu?.gpuUsed ? { gpuMs: rGpu.wallMs, gpuUsed: true } : {}),
      ...(r12 ? { runnerUp: toRunnerTelemetry('CPU (12w)', r12) } : {}),
      adversaries: advs,
    };
    console.log(`ok (gpu=${rGpu?.wallMs ?? '-'}ms/${peakMem}MB/${rGpu?.peakGpuPct ?? 0}%gpu | cpu12w=${r12?.wallMs ?? '-'}ms/${r12?.peakRssMb ?? '-'}MB)`);
    saveCheckpoint();
  }
} finally {
  rmSync(work, { recursive: true, force: true });
}

saveCheckpoint();
console.log(`\nWrote ${OUT_PATH} (${Object.keys(bySlug).length} slugs). Rebuilding matrix.json...`);
const build = spawnSync('bun', [resolve(import.meta.dir, 'build-matrix.ts')], { stdio: 'inherit' });
if (build.status !== 0) process.exit(build.status ?? 1);
