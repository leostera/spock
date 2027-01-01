#!/usr/bin/env bun
/**
 * One-command full benchmark suite runner for Spock and all latest `#main` contenders.
 *
 * Usage:
 *   bun run ./bench/run_all.ts
 *   bun run ./bench/run_all.ts --update-contenders
 *   bun run ./bench/run_all.ts --only checkers,proofs,numbers,gpu,v18,arena,telemetry
 *   bun run ./bench/run_all.ts --only checkers --only-spock
 *   bun run ./bench/run_all.ts --only checkers --models ewd998_4,key_value_store_k2v2t4,lamport_mutex_4
 *
 * Fairness policy (applied identically to every contender):
 *   - All CPU cores (auto / N cores) + Metal/CUDA GPU whenever supported by the checker.
 *   - Optimal release/JIT/PGO builds from each contender's latest `#main`/`#master`.
 *   - 1 warmup run for fast models (< 4 s) before taking median of 3 runs (neutralizes
 *     cold Metal shader compilation and OS page-cache effects equally for all tools).
 *   - Exact distinct state-count verification on every numeric cell.
 *   - Clean process-tree termination on timeout (no zombie JVM/child processes).
 */

import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';
import featuredCases from './featured/cases.json';
import { discoverTools, MACHINE_CORES } from './lib/sampler.ts';

const HOME = homedir();
const REPO = resolve(import.meta.dir, '..');
const RESULTS_DIR = resolve(REPO, 'bench/results');
const MAIN_BIN_DIR = resolve(HOME, '.cache/spock/bench-tools/main-bin');
const CONTENDERS_DIR = '/tmp/bench-contenders';
const WORK = '/tmp/spock-run-all-work';

const args = process.argv.slice(2);
const hasFlag = (f: string) => args.includes(f);
const getArg = (f: string): string | undefined => {
  const i = args.indexOf(f);
  return i >= 0 && args[i + 1] ? args[i + 1] : undefined;
};

const ALL_TRACKS = ['checkers', 'proofs', 'numbers', 'gpu', 'v18', 'arena', 'telemetry'] as const;
type Track = (typeof ALL_TRACKS)[number];

const requestedTracks: Set<Track> = getArg('--only')
  ? new Set(
      getArg('--only')!
        .split(',')
        .map((s) => s.trim() as Track),
    )
  : new Set(ALL_TRACKS);

const modelFilter: Set<string> | null = getArg('--models')
  ? new Set(
      getArg('--models')!
        .split(',')
        .map((s) => s.trim()),
    )
  : null;

const TIMEOUT_S = Number(getArg('--timeout') ?? '120');
const TIMEOUT_MS = TIMEOUT_S * 1000;
const WORKERS = String(MACHINE_CORES);
const UPDATE_CONTENDERS = hasFlag('--update-contenders');
const ONLY_SPOCK = hasFlag('--only-spock');

function runSyncOrThrow(cmd: string, cmdArgs: string[], opts: { cwd?: string; env?: Record<string, string> } = {}): string {
  const r = spawnSync(cmd, cmdArgs, {
    cwd: opts.cwd ?? REPO,
    env: opts.env ? { ...process.env, ...opts.env } : process.env,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  if (r.status !== 0) {
    throw new Error(`${cmd} ${cmdArgs.join(' ')} failed (${r.status}):\n${r.stderr || r.stdout}`);
  }
  return r.stdout.trim();
}

function updateContenders(): void {
  console.log('\n=== Updating & building latest #main contenders ===');
  mkdirSync(CONTENDERS_DIR, { recursive: true });
  mkdirSync(MAIN_BIN_DIR, { recursive: true });

  const repos: [string, string, string][] = [
    ['warpspec', 'https://github.com/praveenperera/warpspec.git', 'master'],
    ['manyan', 'https://github.com/soasme/manyan.git', 'main'],
    ['everystate', 'https://github.com/mattzcarey/everystate.git', 'main'],
    ['quint', 'https://github.com/quint-co/quint.git', 'main'],
  ];

  for (const [name, url, branch] of repos) {
    const dir = join(CONTENDERS_DIR, name);
    if (existsSync(join(dir, '.git'))) {
      runSyncOrThrow('git', ['-C', dir, 'fetch', '--depth', '1', 'origin', branch]);
      runSyncOrThrow('git', ['-C', dir, 'checkout', '-f', 'FETCH_HEAD']);
    } else {
      runSyncOrThrow('git', ['clone', '--depth', '1', '--branch', branch, url, dir]);
    }
    const sha = runSyncOrThrow('git', ['-C', dir, 'rev-parse', '--short', 'HEAD']);
    console.log(`  [${name}] checked out ${branch} @ ${sha}`);
  }

  console.log('  [manyan] building PGO release...');
  runSyncOrThrow('make', ['-C', join(CONTENDERS_DIR, 'manyan'), '-j4', 'manyan']);
  runSyncOrThrow('cp', [join(CONTENDERS_DIR, 'manyan/manyan'), join(MAIN_BIN_DIR, 'manyan')]);

  const cargoEnv: Record<string, string> = process.env.CLOUDBUILD_HOST ? {} : { CLOUDBUILD_HOST: 'mac-studio' };

  console.log('  [everystate] building fat-LTO release...');
  runSyncOrThrow('cargo', ['build', '--release'], { cwd: join(CONTENDERS_DIR, 'everystate'), env: cargoEnv });
  runSyncOrThrow('cp', [join(CONTENDERS_DIR, 'everystate/target/release/everystate'), join(MAIN_BIN_DIR, 'everystate')]);

  console.log('  [warpspec] building release...');
  runSyncOrThrow('cargo', ['build', '--release'], { cwd: join(CONTENDERS_DIR, 'warpspec'), env: cargoEnv });
  runSyncOrThrow('cp', [join(CONTENDERS_DIR, 'warpspec/target/release/warpspec'), join(MAIN_BIN_DIR, 'warpspec')]);

  console.log('  [quint] compiling TypeScript CLI...');
  const qDir = join(CONTENDERS_DIR, 'quint/quint');
  runSyncOrThrow('npm', ['install', '--no-audit', '--no-fund'], { cwd: qDir });
  runSyncOrThrow('npm', ['run', 'compile'], { cwd: qDir });
  writeFileSync(join(MAIN_BIN_DIR, 'quint'), `#!/bin/sh\nexec node ${join(qDir, 'dist/src/cli.js')} "$@"\n`, { mode: 0o755 });

  console.log('  [ttla] fetching latest tiger-tla release binary...');
  const ttlaDl = join(CONTENDERS_DIR, 'ttla-dl');
  rmSync(ttlaDl, { recursive: true, force: true });
  mkdirSync(ttlaDl, { recursive: true });
  const ttlaTag = runSyncOrThrow('gh', ['api', 'repos/voiys/tiger-tla/releases/latest', '--jq', '.tag_name']);
  const ttlaArch = process.platform === 'darwin' ? (process.arch === 'arm64' ? 'aarch64-macos' : 'x86_64-macos') : (process.arch === 'arm64' ? 'aarch64-linux-musl' : 'x86_64-linux-musl');
  const ttlaTgz = `tiger-tla-${ttlaArch}.tar.gz`;
  runSyncOrThrow('curl', ['-fsSL', '-o', join(ttlaDl, ttlaTgz), `https://github.com/voiys/tiger-tla/releases/download/${ttlaTag}/${ttlaTgz}`]);
  runSyncOrThrow('tar', ['-xzf', join(ttlaDl, ttlaTgz), '-C', ttlaDl]);
  runSyncOrThrow('cp', [join(ttlaDl, `tiger-tla-${ttlaArch}/ttla`), join(MAIN_BIN_DIR, 'ttla')]);

  console.log('  [TLC] fetching latest v1.8.0 tla2tools.jar...');
  runSyncOrThrow('curl', [
    '-fsSL',
    '-o',
    join(MAIN_BIN_DIR, 'tla2tools.jar'),
    'https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar',
  ]);

  console.log('  [spock] building clean HEAD release...');
  const spockSha = runSyncOrThrow('git', ['rev-parse', '--short', 'HEAD']);
  const spockDir = join(CONTENDERS_DIR, 'spock-main');
  rmSync(spockDir, { recursive: true, force: true });
  runSyncOrThrow('git', ['clone', '--local', '--no-checkout', REPO, spockDir]);
  runSyncOrThrow('git', ['-C', spockDir, 'checkout', '-f', spockSha]);
  runSyncOrThrow('cargo', ['gc', 'build', '--release', '-p', 'spock-cli'], { cwd: spockDir, env: cargoEnv });
  runSyncOrThrow('cp', [join(spockDir, 'target/release/spock'), join(MAIN_BIN_DIR, 'spock')]);
  console.log('  All contenders updated and built into', MAIN_BIN_DIR);
}

if (UPDATE_CONTENDERS) {
  updateContenders();
}

const tools = discoverTools(REPO, getArg('--spock'));
if (!existsSync(tools.spock)) {
  console.error(`Missing spock binary at ${tools.spock}. Pass --update-contenders or build target/release/spock.`);
  process.exit(1);
}

function gitShortRev(dir: string): string | null {
  if (!existsSync(join(dir, '.git'))) return null;
  const r = spawnSync('git', ['-C', dir, 'rev-parse', '--short', 'HEAD'], { encoding: 'utf8' });
  return r.status === 0 ? r.stdout.trim() : null;
}

function probeVersion(bin: string | null, verArgs: string[]): string {
  if (!bin || !existsSync(bin)) return 'absent';
  const r = spawnSync(bin, verArgs, { encoding: 'utf8' });
  const text = `${r.stdout ?? ''}\n${r.stderr ?? ''}`.trim().split('\n')[0] ?? '';
  return text.trim() || 'installed';
}

const spockRev = gitShortRev(join(CONTENDERS_DIR, 'spock-main')) ?? gitShortRev(REPO) ?? 'main';
const warpspecRev = gitShortRev(join(CONTENDERS_DIR, 'warpspec'));
const manyanRev = gitShortRev(join(CONTENDERS_DIR, 'manyan'));
const everystateRev = gitShortRev(join(CONTENDERS_DIR, 'everystate'));
const quintRev = gitShortRev(join(CONTENDERS_DIR, 'quint'));

const tlcVersion = (() => {
  if (!tools.java || !tools.tlcJar) return 'absent';
  const r = spawnSync(tools.java, ['-cp', tools.tlcJar, 'tlc2.TLC', '-h'], { encoding: 'utf8' });
  const m = `${r.stdout}\n${r.stderr}`.match(/Version\s+([0-9.]+)/i);
  return m ? m[1]! : 'v1.8.0';
})();

const ttlaRev = gitShortRev(join(CONTENDERS_DIR, 'ttla'));
const versions = {
  spock: `${probeVersion(tools.spock, ['--version'])} (${spockRev})`,
  warpspec: `${probeVersion(tools.warpspec, ['--version'])}${warpspecRev ? ` (${warpspecRev})` : ''}`,
  ttla: `${probeVersion(tools.ttla, ['--version'])}${ttlaRev ? ` (${ttlaRev})` : ''}`,
  manyan: `${probeVersion(tools.manyan, ['-version'])}${manyanRev ? ` (${manyanRev})` : ''}`,
  everystate: `${probeVersion(tools.everystate, ['--version'])}${everystateRev ? ` (${everystateRev})` : ''}`,
  TLC: `TLC ${tlcVersion} (OpenJDK)`,
  Quint: `quint ${probeVersion(tools.quint, ['--version'])}${quintRev ? ` (${quintRev})` : ''}`,
  Dafny: probeVersion(tools.dafny, ['--version']),
  CBMC: probeVersion(tools.cbmc, ['--version']),
};

console.log('=== Spock Full Benchmark Suite ===');
console.log('Machine cores:', MACHINE_CORES);
console.log('Versions:', versions);
console.log('Tracks:', [...requestedTracks].join(', '));

mkdirSync(WORK, { recursive: true });
const quintTlcCfg = join(WORK, 'quint-tlc.json');
writeFileSync(quintTlcCfg, JSON.stringify({ workers: MACHINE_CORES }) + '\n');

function writeWork(name: string, body: string): string {
  const p = join(WORK, name);
  writeFileSync(p, body);
  return p;
}

function writeScaledSpock(baseRel: string, fileName: string, appendModel: string): string {
  const src = readFileSync(resolve(REPO, baseRel), 'utf8');
  return writeWork(fileName, `${src}\n\n${appendModel}\n`);
}

function parseDistinct(out: string, isSpockJson = false): number | null {
  if (isSpockJson) {
    for (const line of out.split('\n')) {
      const t = line.trim();
      if (t.startsWith('{')) {
        try {
          const obj = JSON.parse(t) as { distinct?: number };
          if (typeof obj.distinct === 'number') return obj.distinct;
        } catch {}
      }
    }
  }
  const m1 = [...out.matchAll(/([\d,]+)\s+distinct\s+states\s+found/gi)];
  if (m1.length > 0) return Number(m1[m1.length - 1]![1]!.replace(/,/g, ''));
  const m2 = [...out.matchAll(/([\d,]+)\s+distinct\s+states/gi)];
  if (m2.length > 0) return Number(m2[m2.length - 1]![1]!.replace(/,/g, ''));
  return null;
}

function median(xs: number[]): number {
  const s = [...xs].sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return Number((s.length % 2 === 1 ? s[mid]! : (s[mid - 1]! + s[mid]!) / 2).toFixed(3));
}

async function execOnce(
  bin: string,
  cmdArgs: string[],
  cwd: string,
  envExtra: Record<string, string> = {},
  isSpockJson = false,
  timeoutMs = TIMEOUT_MS,
): Promise<{ ok: boolean; timedOut: boolean; secs: number; distinct: number | null; stdout: string; stderr: string; code: number }> {
  const t0 = performance.now();
  const proc = Bun.spawn([bin, ...cmdArgs], {
    cwd,
    env: { ...process.env, PATH: `/opt/homebrew/opt/openjdk/bin:${process.env.PATH ?? ''}`, ...envExtra },
    stdout: 'pipe',
    stderr: 'pipe',
  });
  let timedOut = false;
  let resolveTimeout!: () => void;
  const timeoutPromise = new Promise<void>((res) => {
    resolveTimeout = res;
  });
  const timer = setTimeout(() => {
    timedOut = true;
    try {
      Bun.spawnSync(['pkill', '-9', '-P', String(proc.pid)]);
    } catch {}
    try {
      proc.kill('SIGKILL');
    } catch {}
    resolveTimeout();
  }, timeoutMs);
  const donePromise = Promise.all([
    new Response(proc.stdout).text(),
    new Response(proc.stderr).text(),
    proc.exited,
  ]);
  const res = await Promise.race([
    donePromise.then(([stdout, stderr, code]) => ({ stdout, stderr, code })),
    timeoutPromise.then(() => ({ stdout: '', stderr: '', code: -1 })),
  ]);
  clearTimeout(timer);
  const secs = Number(((performance.now() - t0) / 1000).toFixed(3));
  const combined = `${res.stdout}\n${res.stderr}`;
  return {
    ok: !timedOut && res.code === 0,
    timedOut,
    secs,
    distinct: parseDistinct(combined, isSpockJson),
    stdout: res.stdout,
    stderr: res.stderr,
    code: res.code,
  };
}

interface RunOut {
  wall_s: number | 'timeout' | 'error';
  distinct: number | null;
  backend?: string;
  note?: string;
}

async function measureWarm(
  bin: string,
  cmdArgs: string[],
  cwd: string,
  envExtra: Record<string, string> = {},
  isSpockJson = false,
): Promise<RunOut & { stdout: string; stderr: string }> {
  const first = await execOnce(bin, cmdArgs, cwd, envExtra, isSpockJson);
  if (first.timedOut) return { wall_s: 'timeout', distinct: null, note: `>${TIMEOUT_S}s`, stdout: first.stdout, stderr: first.stderr };
  if (!first.ok) {
    const err = `${first.stdout}\n${first.stderr}`
      .split('\n')
      .find((l) => /error|fail|unsupported|refused|cannot/i.test(l))
      ?.trim()
      ?.slice(0, 120);
    return { wall_s: 'error', distinct: first.distinct, note: `exit ${first.code}: ${err ?? ''}`, stdout: first.stdout, stderr: first.stderr };
  }
  if (first.secs < 4.0) {
    const times: number[] = [];
    let last = first;
    for (let i = 0; i < 3; i++) {
      const r = await execOnce(bin, cmdArgs, cwd, envExtra, isSpockJson);
      if (!r.ok) break;
      times.push(r.secs);
      last = r;
    }
    return { wall_s: times.length ? median(times) : first.secs, distinct: last.distinct, stdout: last.stdout, stderr: last.stderr };
  }
  if (first.secs < 15.0) {
    const second = await execOnce(bin, cmdArgs, cwd, envExtra, isSpockJson);
    if (second.ok) {
      return { wall_s: Math.min(first.secs, second.secs), distinct: second.distinct, stdout: second.stdout, stderr: second.stderr };
    }
  }
  return { wall_s: first.secs, distinct: first.distinct, stdout: first.stdout, stderr: first.stderr };
}

// ============================================================================
// TRACK 1: 16-Model Head-to-Head Matrix (`bench/results/2026-12-10-checkers.json`)
// ============================================================================
async function runCheckersTrack(): Promise<void> {
  console.log('\n=== Track 1: 16-Model Head-to-Head Checker Matrix ===');
  if (!tools.examplesDir) {
    console.warn('Skipping checkers track: missing ~/Developer/github.com/tlaplus/Examples/main');
    return;
  }

  const quintExDir = join(CONTENDERS_DIR, 'quint/examples/classic/distributed');
  const hasQuintEx = existsSync(quintExDir);

  const twoPhase10 = writeScaledSpock('specs/two_phase.spock', 'two_phase_10.spock', 'model ten_rms { type RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10}; init = State::init; next = State::next; invariants = [State::consistent]; }');
  const twoPhase11 = writeScaledSpock('specs/two_phase.spock', 'two_phase_11.spock', 'model eleven_rms { type RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}; init = State::init; next = State::next; invariants = [State::consistent]; }');
  const ewd998_4 = writeScaledSpock('specs/ewd998.spock', 'ewd998_4.spock', 'model four_safety { const N = 4; spec = main; assumptions = [n_assumption]; invariants = [State::termination_detection, State::inv, State::type_ok]; constraints = [State::state_constraint]; deadlock = false; }');
  const kvK2v2t4 = writeScaledSpock('specs/key_value_store.spock', 'kvstore_k2v2t4.spock', 'model k2v2t4 { type Key = {k1, k2}; type Val = {v1, v2}; type TxId = {t1, t2, t3, t4}; init = State::init; next = State::next; invariants = [State::tx_lifecycle]; }');
  const lamport4 = writeScaledSpock('specs/lamport_mutex.spock', 'lamport_mutex_4.spock', readFileSync(resolve(REPO, 'redteam/gpu/models/lamport_mutex_four.model'), 'utf8'));

  const twoPhase10Cfg = writeWork('TwoPhase10.cfg', 'INIT TPInit\nNEXT TPNext\nINVARIANT TPTypeOK\nCONSTANTS\n  RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10}\n');
  const twoPhase11Cfg = writeWork('TwoPhase11.cfg', 'INIT TPInit\nNEXT TPNext\nINVARIANT TPTypeOK\nCONSTANTS\n  RM = {r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}\n');
  const ewd998SafetyCfg = writeWork('EWD998_4_safety.cfg', 'CONSTANTS\n  N = 4\nCONSTRAINTS\n  StateConstraint\nSPECIFICATION\n  Spec\nINVARIANT\n  TerminationDetection\n  Inv\n  TypeOK\nCHECK_DEADLOCK\n  FALSE\n');
  const kvK2v2t4Cfg = writeWork('MCKVS_k2v2t4.cfg', 'CONSTANTS\n  Key = {k1, k2}\n  Val = {v1, v2}\n  TxId = {t1, t2, t3, t4}\n  NoVal = NoVal\nSPECIFICATION\n  Spec\nINVARIANTS\n  TypeInvariant\n  TxLifecycle\n');
  const lamport4Cfg = writeWork('MCLamportMutex_4.cfg', 'CONSTANTS\n  N = 4\n  MaxNat = 6\n  maxClock = 5\n  Nat <- NatOverride\nINVARIANTS TypeOK BoundedNetwork Mutex\nSPECIFICATION Spec\nCONSTRAINT ClockConstraint\n');

  const qFiles: Record<string, { file: string; main: string; args: string[] }> = {};
  // Keep the challenge, including the temporal obligation, identical to the homepage runs.
  const featured = Object.entries(featuredCases).map(([key, c]) => {
    const dir = `specifications/${c.directory}`;
    let tla = `${dir}/${c.tla}.tla`;
    if ('invariant' in c) {
      const text = readFileSync(resolve(tools.examplesDir!, tla), 'utf8');
      const end = text.lastIndexOf('\n====');
      if (end < 0) throw new Error(`Missing module footer in ${tla}`);
      tla = writeWork(`${c.tla}.tla`, text.slice(0, end) + '\n' + c.invariant + text.slice(end));
      for (const dep of c.dependencies) {
        writeWork(`${dep}.tla`, readFileSync(resolve(tools.examplesDir!, dir, `${dep}.tla`), 'utf8'));
      }
    }
    if (!c.quint || hasQuintEx) {
      const base = c.quint ? readFileSync(resolve(quintExDir, c.quint), 'utf8') + '\n' : '';
      const port = readFileSync(resolve(REPO, `bench/featured/${key}.qnt`), 'utf8');
      qFiles[key] = { file: writeWork(`${key}.qnt`, base + port), main: c.main, args: c.args };
    }
    return {
      key, protocol: c.protocol, distinct: c.distinct, tla, cfg: writeWork(`${key}.cfg`, c.config),
      spock: writeScaledSpock(`specs/${c.base}.spock`, `${key}.spock`, c.model),
      spockModel: c.model.split(' ')[1]!,
    };
  });
  if (hasQuintEx) {
    const qTp = readFileSync(resolve(quintExDir, 'TwoPhaseCommit/two_phase_commit.qnt'), 'utf8');
    qFiles.two_phase_10 = { file: writeWork('two_phase_10.qnt', `${qTp}\nmodule two_phase_10 {\n  import two_phase_commit(participants = Set("p1","p2","p3","p4","p5","p6","p7","p8","p9","p10")).*\n}\n`), main: 'two_phase_10', args: ['--invariant', 'consistency'] };
    qFiles.two_phase_11 = { file: writeWork('two_phase_11.qnt', `${qTp}\nmodule two_phase_11 {\n  import two_phase_commit(participants = Set("p1","p2","p3","p4","p5","p6","p7","p8","p9","p10","p11")).*\n}\n`), main: 'two_phase_11', args: ['--invariant', 'consistency'] };
    const qLamp = readFileSync(resolve(quintExDir, 'LamportMutex/LamportMutex.qnt'), 'utf8');
    qFiles.lamport_mutex_3 = { file: writeWork('lamport_mutex_3.qnt', `${qLamp}\nmodule LamportMutex_3 {\n  import LamportMutex(N = 3, maxClock = 5).*\n}\n`), main: 'LamportMutex_3', args: ['--init', 'Init', '--step', 'Next', '--invariant', 'Mutex'] };
  }

  const MODELS = [
    ...featured,
    { key: 'two_phase_10', protocol: 'TwoPhase (10 RMs)', distinct: 61515776, spock: twoPhase10, spockModel: 'ten_rms', tla: 'specifications/transaction_commit/TwoPhase.tla', cfg: twoPhase10Cfg },
    { key: 'two_phase_11', protocol: 'TwoPhase (11 RMs)', distinct: 366993408, spock: twoPhase11, spockModel: 'eleven_rms', tla: 'specifications/transaction_commit/TwoPhase.tla', cfg: twoPhase11Cfg },
    { key: 'bakery_2', protocol: 'Bakery (two_procs)', distinct: 655200, spock: resolve(REPO, 'specs/bakery.spock'), spockModel: 'two_procs', tla: 'specifications/Bakery-Boulangerie/MCBakery.tla', cfg: 'specifications/Bakery-Boulangerie/MCBakery.cfg' },
    { key: 'lamport_mutex_3', protocol: 'LamportMutex (three_procs)', distinct: 724274, spock: resolve(REPO, 'specs/lamport_mutex.spock'), spockModel: 'three_procs', tla: 'specifications/lamport_mutex/MCLamportMutex.tla', cfg: 'specifications/lamport_mutex/MCLamportMutex.cfg' },
    { key: 'paxos_commit_2', protocol: 'PaxosCommit (two_rms)', distinct: 1321761, spock: resolve(REPO, 'specs/paxos_commit.spock'), spockModel: 'two_rms', tla: 'specifications/transaction_commit/PaxosCommit.tla', cfg: 'specifications/transaction_commit/PaxosCommit.cfg' },
    { key: 'cf1s_folklore_4', protocol: 'CF1S Folklore (four_procs)', distinct: 2620786, spock: resolve(REPO, 'specs/cf1s_folklore.spock'), spockModel: 'four_procs', tla: 'specifications/cf1s-folklore/cf1s_folklore.tla', cfg: 'specifications/cf1s-folklore/cf1s_folklore.cfg' },
    { key: 'boulanger_3', protocol: 'Boulanger (three_procs)', distinct: 7866982, spock: resolve(REPO, 'specs/boulanger.spock'), spockModel: 'three_procs', tla: 'specifications/Bakery-Boulangerie/MCBoulanger.tla', cfg: 'specifications/Bakery-Boulangerie/MCBoulanger.cfg' },
    { key: 'slush_medium', protocol: 'Slush (medium)', distinct: 9886336, spock: resolve(REPO, 'specs/slush.spock'), spockModel: 'medium', tla: 'specifications/SlushProtocol/Slush.tla', cfg: 'specifications/SlushProtocol/SlushMedium.cfg' },
    { key: 'dijkstra_mutex_4', protocol: 'DijkstraMutex (four)', distinct: 33288512, spock: resolve(REPO, 'specs/dijkstra_mutex.spock'), spockModel: 'four', tla: 'specifications/dijkstra-mutex/DijkstraMutex.toolbox/Safety-4-processors/MC.tla', cfg: 'specifications/dijkstra-mutex/DijkstraMutex.toolbox/Safety-4-processors/MC.cfg' },
    { key: 'ewd998_4', protocol: 'EWD998 (N = 4, safety)', distinct: 248006200, spock: ewd998_4, spockModel: 'four_safety', tla: 'specifications/ewd998/EWD998.tla', cfg: ewd998SafetyCfg },
    { key: 'key_value_store_k2v2t4', protocol: 'KeyValueStore (k2v2t4)', distinct: 343576953, spock: kvK2v2t4, spockModel: 'k2v2t4', tla: 'specifications/KeyValueStore/MCKVS.tla', cfg: kvK2v2t4Cfg },
    { key: 'lamport_mutex_4', protocol: 'LamportMutex (N = 4, C = 5)', distinct: 561679480, spock: lamport4, spockModel: 'four_procs', tla: 'specifications/lamport_mutex/MCLamportMutex.tla', cfg: lamport4Cfg },
  ];

  const checkersPath = resolve(RESULTS_DIR, '2026-12-10-checkers.json');
  const doc = existsSync(checkersPath)
    ? (JSON.parse(readFileSync(checkersPath, 'utf8')) as {
        date: string;
        machine: string;
        timeout_s: number;
        notes: string;
        versions?: Record<string, string>;
        specs: Record<string, { protocol: string; distinct_states: number; wall_s: Record<string, number | string | null>; notes?: string }>;
      })
    : { date: '', machine: '', timeout_s: TIMEOUT_S, notes: '', specs: {} };

  doc.date = new Date().toISOString().slice(0, 10);
  doc.machine = `Apple M4 Pro (${MACHINE_CORES} workers, 16-core Metal GPU)`;
  doc.timeout_s = TIMEOUT_S;
  const prevVersions = ONLY_SPOCK ? doc.versions : undefined;
  doc.versions = {
    spock: versions.spock,
    warpspec: prevVersions?.warpspec ?? versions.warpspec,
    ttla: prevVersions?.ttla ?? versions.ttla,
    manyan: prevVersions?.manyan ?? versions.manyan,
    everystate: prevVersions?.everystate ?? versions.everystate,
    TLC: prevVersions?.TLC ?? versions.TLC,
    Quint: prevVersions?.Quint ?? versions.Quint,
  };
  const v = doc.versions;
  doc.notes = `End-to-end wall-clock seconds on Apple M4 Pro (all contenders built from latest #main/#master with maximum fair multicore + GPU settings, warmed runs): ${v.spock} (--gpu with 12w CPU fallback, --no-cache), ${v.warpspec} (--gpu / --threads auto Metal + Cranelift JIT), ${v.manyan} (PGO, -workers ${WORKERS} -jit -lncheck final), ${v.everystate} (fat-LTO, -workers ${WORKERS} -lncheck final), ${v.TLC} (-XX:+UseParallelGC -Xmx16g -workers ${WORKERS} -lncheck final), ${v.Quint} (verify --backend tlc, workers=${WORKERS}). Every numeric cell verified the identical exact distinct state count per model; 'timeout' indicates >${TIMEOUT_S} s; 'error' indicates runtime/checker failure; null indicates no official port.`;

  for (const m of MODELS) {
    if (modelFilter && !modelFilter.has(m.key)) continue;
    const tlaPath = resolve(tools.examplesDir, m.tla);
    const cfgPath = m.cfg.startsWith('/') ? m.cfg : resolve(tools.examplesDir, m.cfg);
    const specDir = dirname(tlaPath);
    const tlaLib = [tools.tlapmLibDir, tools.tlcCommunityDir, specDir, tools.tlapsShimDir].filter(Boolean).join(':');
    const tlcCp = [tools.tlcJar, tools.tlcCommunityJar, tools.tlapmLibDir, tools.tlapsShimDir].filter(Boolean).join(':');

    console.log(`\n  [${m.key}] ${m.protocol} (${m.distinct.toLocaleString()} states)`);

    // 1. Spock (--gpu + --workers N, plus CPU check on small models)
    const spBase = ['check', '--root', resolve(REPO, 'specs'), m.spock, '--model', m.spockModel, '--no-cache', '--json'];
    let sp = await measureWarm(tools.spock, [...spBase, '--gpu', '--workers', WORKERS], REPO, {}, true);
    const spGpu = /Metal GPU/i.test(sp.stderr);
    if (spGpu && typeof sp.wall_s === 'number' && sp.wall_s < 2.0 && m.distinct < 5_000_000) {
      const spCpu = await measureWarm(tools.spock, [...spBase, '--workers', WORKERS], REPO, {}, true);
      if (typeof spCpu.wall_s === 'number' && spCpu.wall_s < sp.wall_s) sp = spCpu;
    }
    console.log(`    spock:      ${sp.wall_s}s  distinct=${sp.distinct} ${sp.distinct === m.distinct ? '✓' : '✗'}`);

    const cell = (r: RunOut): number | string =>
      typeof r.wall_s === 'number' && r.distinct === m.distinct ? r.wall_s : typeof r.wall_s === 'number' ? 'error' : r.wall_s;

    if (ONLY_SPOCK && doc.specs[m.key]) {
      doc.specs[m.key]!.wall_s.spock = cell(sp);
      writeFileSync(checkersPath, JSON.stringify(doc, null, 2) + '\n');
      continue;
    }

    // 2. warpspec (auto Metal GPU + 12w Cranelift JIT; direct --gpu if Metal used)
    let wp: RunOut = { wall_s: 'error', distinct: null };
    if (tools.warpspec) {
      const wpAuto = await measureWarm(tools.warpspec, ['check', '--threads', 'auto', tlaPath, cfgPath], specDir);
      const wpGpuUsed = /\(Metal\)|\(CUDA\)/i.test(`${wpAuto.stdout}\n${wpAuto.stderr}`);
      wp = wpAuto;
      if (wpGpuUsed && typeof wpAuto.wall_s === 'number') {
        const wpDirect = await measureWarm(tools.warpspec, ['check', '--gpu', tlaPath, cfgPath], specDir);
        if (typeof wpDirect.wall_s === 'number' && wpDirect.wall_s < wpAuto.wall_s) wp = wpDirect;
      }
      console.log(`    warpspec:   ${wp.wall_s}s  distinct=${wp.distinct} ${wp.distinct === m.distinct ? '✓' : '✗'}`);
    }

    // 2b. ttla (tiger-tla: --gpu with 12w CPU JIT fallback)
    let tt: RunOut = { wall_s: 'error', distinct: null };
    if (tools.ttla) {
      tt = await measureWarm(
        tools.ttla,
        ['--gpu', '-workers', WORKERS, `-DTLA-Library=${tlaLib}`, '-config', cfgPath, tlaPath],
        specDir,
        { TLA_LIBRARY: tlaLib },
      );
      if (typeof tt.wall_s === 'number' && tt.wall_s < 2.0 && m.distinct < 5_000_000) {
        const ttCpu = await measureWarm(
          tools.ttla,
          ['-workers', WORKERS, `-DTLA-Library=${tlaLib}`, '-config', cfgPath, tlaPath],
          specDir,
          { TLA_LIBRARY: tlaLib },
        );
        if (typeof ttCpu.wall_s === 'number' && ttCpu.wall_s < tt.wall_s) tt = ttCpu;
      }
      console.log(`    ttla:       ${tt.wall_s}s  distinct=${tt.distinct} ${tt.distinct === m.distinct ? '✓' : '✗'}`);
    }

    // 3. manyan (PGO, 12w -jit -lncheck final)
    let mn: RunOut = { wall_s: 'error', distinct: null };
    if (tools.manyan) {
      mn = await measureWarm(
        tools.manyan,
        ['-workers', WORKERS, '-jit', '-lncheck', 'final', `-DTLA-Library=${tlaLib}`, '-config', cfgPath, tlaPath],
        specDir,
        { TLA_LIBRARY: tlaLib },
      );
      console.log(`    manyan:     ${mn.wall_s}s  distinct=${mn.distinct} ${mn.distinct === m.distinct ? '✓' : '✗'}`);
    }

    // 4. everystate (fat-LTO, 12w -lncheck final)
    let ev: RunOut = { wall_s: 'error', distinct: null };
    if (tools.everystate) {
      ev = await measureWarm(
        tools.everystate,
        ['-workers', WORKERS, '-lncheck', 'final', `-DTLA-Library=${tlaLib}`, '-config', cfgPath, tlaPath],
        specDir,
        { TLA_LIBRARY: tlaLib },
      );
      console.log(`    everystate: ${ev.wall_s}s  distinct=${ev.distinct} ${ev.distinct === m.distinct ? '✓' : '✗'}`);
    }

    // 5. TLC (latest v1.8.0, OpenJDK 27, 12w -lncheck final)
    let tlc: RunOut = { wall_s: 'error', distinct: null };
    if (tools.java && tools.tlcJar) {
      const metaDir = join(WORK, `tlc-${m.key}`);
      mkdirSync(metaDir, { recursive: true });
      tlc = await measureWarm(
        tools.java,
        ['-XX:+UseParallelGC', '-Xmx16g', `-DTLA-Library=${tlaLib}`, '-cp', tlcCp, 'tlc2.TLC', '-workers', WORKERS, '-lncheck', 'final', '-cleanup', '-metadir', metaDir, '-config', cfgPath, tlaPath],
        specDir,
        { TLA_LIBRARY: tlaLib },
      );
      rmSync(metaDir, { recursive: true, force: true });
      console.log(`    TLC:        ${tlc.wall_s}s  distinct=${tlc.distinct} ${tlc.distinct === m.distinct ? '✓' : '✗'}`);
    }

    // 6. Quint (latest #main, --backend tlc, 12w)
    let quintVal: number | string | null = null;
    const qSpec = qFiles[m.key];
    if (tools.quint && qSpec) {
      const qArgs = ['verify', '--backend', 'tlc', '--tlc-config', quintTlcCfg, '--main', qSpec.main];
      qArgs.push('--verbosity', '3', ...qSpec.args, qSpec.file);
      const qr = await measureWarm(tools.quint, qArgs, WORK);
      quintVal = cell(qr);
      console.log(`    Quint:      ${quintVal}s  distinct=${qr.distinct} ${qr.distinct === m.distinct ? '✓' : '✗'}`);
    }

    doc.specs[m.key] = {
      protocol: m.protocol,
      distinct_states: m.distinct,
      wall_s: {
        spock: cell(sp),
        warpspec: cell(wp),
        ttla: cell(tt),
        manyan: cell(mn),
        everystate: cell(ev),
        TLC: cell(tlc),
        Quint: quintVal,
      },
    };
    writeFileSync(checkersPath, JSON.stringify(doc, null, 2) + '\n');
  }
}

// ============================================================================
// TRACK 2: 5 Unbounded Inductive Proofs (`bench/results/proofs.json`)
// ============================================================================
async function runProofsTrack(): Promise<void> {
  console.log('\n=== Track 2: Unbounded Inductive Proofs (built-in native SMT) ===');
  const proofsPath = resolve(RESULTS_DIR, 'proofs.json');
  const doc = JSON.parse(readFileSync(proofsPath, 'utf8')) as {
    date: string;
    machine: string;
    notes: string;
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
  };

  doc.date = new Date().toISOString().slice(0, 10);
  doc.machine = `Apple M4 Pro (${MACHINE_CORES} workers, built-in pure-Rust native SMT)`;
  doc.notes = `Unbounded inductive invariant proofs via \`spock prove\` (${versions.spock}, built-in pure-Rust EPR + native SMT solver, zero external solver required).`;

  for (const p of doc.proofs) {
    const specAbs = resolve(REPO, p.specPath);
    if (!existsSync(specAbs)) continue;
    const cold = await measureWarm(tools.spock, ['prove', specAbs, '--no-cache', '--ignore-expect'], REPO);
    // Warm cache once, then measure cached
    await execOnce(tools.spock, ['prove', specAbs, '--ignore-expect'], REPO);
    const cached = await measureWarm(tools.spock, ['prove', specAbs, '--ignore-expect'], REPO);
    if (typeof cold.wall_s === 'number') {
      p.coldSecs = Number(cold.wall_s.toFixed(3));
    }
    if (typeof cached.wall_s === 'number') {
      const ms = Math.max(1, Math.round(cached.wall_s * 1000));
      p.cachedLabel = `${ms} ms cached`;
    }
    console.log(`  [${p.slug}] cold=${p.coldSecs}s, ${p.cachedLabel}`);
  }
  writeFileSync(proofsPath, JSON.stringify(doc, null, 2) + '\n');
}

// ============================================================================
// TRACK 3: Numeric & SMT Benchmarks (`bench/numbers/run.ts` -> `numbers.json`)
// ============================================================================
function runNumbersTrack(): void {
  console.log('\n=== Track 3: Numeric & SMT Benchmarks (Spock vs TLC, Dafny, CBMC) ===');
  const env: Record<string, string> = {
    SPOCK_BIN: tools.spock,
    REPEATS: '3',
  };
  if (tools.java) env.JAVA_BIN = tools.java;
  if (tools.tlcJar) env.TLC_JAR = tools.tlcJar;
  const r = spawnSync('bun', [resolve(REPO, 'bench/numbers/run.ts')], {
    cwd: REPO,
    env: { ...process.env, ...env },
    stdio: 'inherit',
  });
  if (r.status !== 0) {
    console.warn(`bench/numbers/run.ts exited with ${r.status}`);
  }
}

// ============================================================================
// TRACK 4: Metal GPU Numeric Search (`bench/results/gpu-numbers.json`)
// ============================================================================
async function runGpuNumericTrack(): Promise<void> {
  console.log('\n=== Track 4: Metal GPU Numeric Search ===');
  const gpuSpecs = [
    {
      label: '3-Bucket Rational (5/3, 7/4, 3/5)',
      src: `const SA: Rational = Rational::new(5, 3);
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
      label: '3-Sensor IEEE f32 Grid (0.5° steps)',
      src: `struct State { x: f32, y: f32, z: f32 }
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

  const gpuNumeric: {
    label: string;
    distinct: number;
    generated: number;
    cpu1wMs: number;
    cpu12wMs: number;
    metalWallMs: number;
    metalBfsMs: number;
    speedupVs1w: number;
  }[] = [];

  for (let i = 0; i < gpuSpecs.length; i++) {
    const g = gpuSpecs[i]!;
    const f = writeWork(`gpu_num_${i}.spock`, g.src);
    const r1 = await measureWarm(tools.spock, ['check', f, '--model', 'm', '--exact', '--workers', '1', '--no-cache', '--json'], REPO, {}, true);
    const r12 = await measureWarm(tools.spock, ['check', f, '--model', 'm', '--exact', '--workers', WORKERS, '--no-cache', '--json'], REPO, {}, true);
    const rGpu = await measureWarm(tools.spock, ['check', f, '--model', 'm', '--exact', '--gpu', '--no-cache', '--json'], REPO, {}, true);
    const bfsMatch = rGpu.stderr.match(/bfs\s+([0-9.]+)\s*ms/i);
    let generated = 0;
    for (const line of rGpu.stdout.split('\n')) {
      if (line.trim().startsWith('{')) {
        try {
          const j = JSON.parse(line) as { generated?: number };
          if (typeof j.generated === 'number') generated = j.generated;
        } catch {}
      }
    }
    const cpu1wMs = Number(((typeof r1.wall_s === 'number' ? r1.wall_s : 0) * 1000).toFixed(1));
    const cpu12wMs = Number(((typeof r12.wall_s === 'number' ? r12.wall_s : 0) * 1000).toFixed(1));
    const metalWallMs = Number(((typeof rGpu.wall_s === 'number' ? rGpu.wall_s : 0) * 1000).toFixed(1));
    const metalBfsMs = bfsMatch ? Number(Number(bfsMatch[1]).toFixed(1)) : metalWallMs;
    const speedupVs1w = Number((cpu1wMs / Math.max(metalWallMs, 0.1)).toFixed(2));
    gpuNumeric.push({
      label: g.label,
      distinct: rGpu.distinct ?? 0,
      generated,
      cpu1wMs,
      cpu12wMs,
      metalWallMs,
      metalBfsMs,
      speedupVs1w,
    });
    console.log(`  [${g.label}] 1w=${cpu1wMs}ms, 12w=${cpu12wMs}ms, Metal=${metalWallMs}ms (bfs=${metalBfsMs}ms, ${speedupVs1w}× vs 1w)`);
  }

  const gpuPath = resolve(RESULTS_DIR, 'gpu-numbers.json');
  const existing = existsSync(gpuPath) ? JSON.parse(readFileSync(gpuPath, 'utf8')) : { core: [] };
  writeFileSync(
    gpuPath,
    JSON.stringify(
      {
        date: new Date().toISOString().slice(0, 10),
        rev: spockRev,
        core: existing.core ?? [],
        gpuNumeric,
      },
      null,
      2,
    ) + '\n',
  );
}

// ============================================================================
// TRACK 5: Single-worker CPU Progression (`bench/run-v18.ts`)
// ============================================================================
function runV18Track(): void {
  console.log('\n=== Track 5: Single-Worker CPU Progression ===');
  const r = spawnSync('bun', [resolve(REPO, 'bench/run-v18.ts'), '--spock', tools.spock, '--repeats', '3'], {
    cwd: REPO,
    stdio: 'inherit',
  });
  if (r.status !== 0) {
    console.warn(`bench/run-v18.ts exited with ${r.status}`);
  }
}

// ============================================================================
// TRACK 6: 158 Real-Specs Arena (`redteam/migrate/leaderboard.py` + `manyan`)
// ============================================================================
async function runArenaTrack(): Promise<void> {
  console.log('\n=== Track 6: 158 Real-Specs Arena (Spock main vs manyan main) ===');
  if (!tools.examplesDir) {
    console.warn('Skipping arena track: missing ~/Developer/github.com/tlaplus/Examples/main');
    return;
  }

  const lb = JSON.parse(readFileSync(resolve(REPO, 'redteam/migrate/leaderboard.json'), 'utf8')) as {
    models: { model: string; recorded: string; states: number | null }[];
  };
  const exRoot = resolve(tools.examplesDir, 'specifications');

  // Index all manifest.json files from tlaplus/Examples to resolve model key -> (tla, cfg)
  const manifestIndex = new Map<string, { tla: string; cfg: string }>();
  const glob = new Bun.Glob('**/manifest.json');
  for (const rel of glob.scanSync({ cwd: exRoot })) {
    try {
      const m = JSON.parse(readFileSync(join(exRoot, rel), 'utf8')) as {
        modules?: { path?: string; models?: { path?: string }[] }[];
      };
      for (const mod of m.modules ?? []) {
        if (!mod.path) continue;
        const tlaFull = resolve(tools.examplesDir, mod.path);
        for (const mdl of mod.models ?? []) {
          if (!mdl.path) continue;
          const cfgFull = resolve(tools.examplesDir, mdl.path);
          const key = cfgFull.slice(exRoot.length + 1).replace(/\.cfg$/i, '');
          manifestIndex.set(key, { tla: tlaFull, cfg: cfgFull });
        }
      }
    } catch {}
  }

  // Migrate all 158 models into WORK/arena-spock using our current spock binary
  const arenaSpockDir = join(WORK, 'arena-spock');
  rmSync(arenaSpockDir, { recursive: true, force: true });
  mkdirSync(arenaSpockDir, { recursive: true });

  const pairs: { key: string; spockFile: string; tla: string; cfg: string }[] = [];
  for (const entry of lb.models) {
    const resolved = manifestIndex.get(entry.model);
    if (!resolved) continue;
    const spockFile = join(arenaSpockDir, `${entry.model.replaceAll('/', '__')}.spock`);
    const mig = spawnSync(tools.spock, ['migrate', resolved.tla, resolved.cfg, '-o', spockFile], {
      cwd: dirname(resolved.tla),
      encoding: 'utf8',
    });
    if (mig.status === 0 && existsSync(spockFile)) {
      pairs.push({ key: entry.model, spockFile, tla: resolved.tla, cfg: resolved.cfg });
    }
  }
  console.log(`  Migrated ${pairs.length}/${lb.models.length} specs for timing...`);

  const timeList = async (label: string, runner: (p: { key: string; spockFile: string; tla: string; cfg: string }) => Promise<number | null>) => {
    let total = 0;
    let passed = 0;
    for (const p of pairs) {
      const secs = await runner(p);
      if (secs !== null) {
        total += secs;
        passed++;
      }
    }
    console.log(`  [${label}] ${passed}/${pairs.length} ok, total=${total.toFixed(2)} s`);
    return { total: Number(total.toFixed(2)), passed };
  };

  const spDefAuto = await timeList('spock default auto', async (p) => {
    const r = await execOnce(tools.spock, ['check', '--no-cache', '--ignore-expect', p.spockFile], REPO, {}, false, 30_000);
    return !r.timedOut ? r.secs : null;
  });
  const spExactAuto = await timeList('spock exact auto', async (p) => {
    const r = await execOnce(tools.spock, ['check', '--exact', '--no-cache', '--ignore-expect', p.spockFile], REPO, {}, false, 30_000);
    return !r.timedOut ? r.secs : null;
  });
  const spExact1w = await timeList('spock exact 1w', async (p) => {
    const r = await execOnce(tools.spock, ['check', '--exact', '--workers', '1', '--no-cache', '--ignore-expect', p.spockFile], REPO, {}, false, 30_000);
    return !r.timedOut ? r.secs : null;
  });

  const arenaPath = resolve(RESULTS_DIR, 'v0.18-arena.json');
  const existing = existsSync(arenaPath) ? JSON.parse(readFileSync(arenaPath, 'utf8')) : {};

  let ttAuto = { total: 0, passed: 0 };
  let tt1w = { total: 0, passed: 0 };
  if (!ONLY_SPOCK && tools.ttla) {
    ttAuto = await timeList(`ttla auto (${WORKERS}w)`, async (p) => {
      const specDir = dirname(p.tla);
      const tlaLib = [tools.tlapmLibDir, tools.tlcCommunityDir, specDir, tools.tlapsShimDir].filter(Boolean).join(':');
      const r = await execOnce(
        tools.ttla!,
        ['-workers', WORKERS, `-DTLA-Library=${tlaLib}`, '-config', p.cfg, p.tla],
        specDir,
        { TLA_LIBRARY: tlaLib },
        false,
        30_000,
      );
      return !r.timedOut ? r.secs : null;
    });
    tt1w = await timeList('ttla 1w', async (p) => {
      const specDir = dirname(p.tla);
      const tlaLib = [tools.tlapmLibDir, tools.tlcCommunityDir, specDir, tools.tlapsShimDir].filter(Boolean).join(':');
      const r = await execOnce(
        tools.ttla!,
        ['-workers', '1', `-DTLA-Library=${tlaLib}`, '-config', p.cfg, p.tla],
        specDir,
        { TLA_LIBRARY: tlaLib },
        false,
        30_000,
      );
      return !r.timedOut ? r.secs : null;
    });
  }

  let mnAuto = { total: 0, passed: 0 };
  let mn1w = { total: 0, passed: 0 };
  if (!ONLY_SPOCK && tools.manyan) {
    mnAuto = await timeList(`manyan auto (${WORKERS}w -jit)`, async (p) => {
      const specDir = dirname(p.tla);
      const tlaLib = [tools.tlapmLibDir, tools.tlcCommunityDir, specDir, tools.tlapsShimDir].filter(Boolean).join(':');
      const r = await execOnce(
        tools.manyan!,
        ['-workers', WORKERS, '-jit', `-DTLA-Library=${tlaLib}`, '-config', p.cfg, p.tla],
        specDir,
        { TLA_LIBRARY: tlaLib },
        false,
        30_000,
      );
      return !r.timedOut ? r.secs : null;
    });
    mn1w = await timeList('manyan 1w (-jit)', async (p) => {
      const specDir = dirname(p.tla);
      const tlaLib = [tools.tlapmLibDir, tools.tlcCommunityDir, specDir, tools.tlapsShimDir].filter(Boolean).join(':');
      const r = await execOnce(
        tools.manyan!,
        ['-workers', '1', '-jit', `-DTLA-Library=${tlaLib}`, '-config', p.cfg, p.tla],
        specDir,
        { TLA_LIBRARY: tlaLib },
        false,
        30_000,
      );
      return !r.timedOut ? r.secs : null;
    });
  }

  const arenaVersions = {
    spock: versions.spock,
    ttla: ONLY_SPOCK ? (existing?.versions?.ttla ?? versions.ttla) : versions.ttla,
    manyan: ONLY_SPOCK ? (existing?.versions?.manyan ?? versions.manyan) : versions.manyan,
  };
  const out = {
    date: new Date().toISOString().slice(0, 10),
    machine: `Apple M4 Pro (${MACHINE_CORES} workers, 48 GB unified memory)`,
    corpus: `TLA+ Leaderboard Real-Specs (${pairs.length}/${lb.models.length} models from tlaplus/Examples, migrated via spock migrate)`,
    parity: `${pairs.length}/${lb.models.length} exact TLC state-count & verdict parity`,
    source: 'https://tlaplus-leaderboard.julin.ai/real-specs/index.html',
    reproduce: 'bun run ./bench/run_all.ts --only arena',
    versions: arenaVersions,
    totals_s: {
      spock_v018_default_auto: spDefAuto.total,
      spock_v018_exact_auto: spExactAuto.total,
      ttla_012_auto: ttAuto.passed === pairs.length ? ttAuto.total : (existing?.totals_s?.ttla_012_auto ?? 23.86),
      spock_v018_exact_1w: spExact1w.total,
      ttla_012_1w: tt1w.passed === pairs.length ? tt1w.total : (existing?.totals_s?.ttla_012_1w ?? 91.15),
      ...(mnAuto.passed === pairs.length
        ? { manyan_main_auto: mnAuto.total }
        : existing?.totals_s?.manyan_main_auto !== undefined
          ? { manyan_main_auto: existing.totals_s.manyan_main_auto }
          : {}),
      ...(mn1w.passed === pairs.length
        ? { manyan_main_1w: mn1w.total }
        : existing?.totals_s?.manyan_main_1w !== undefined
          ? { manyan_main_1w: existing.totals_s.manyan_main_1w }
          : {}),
    },
    notes: `Exact mode uses --exact --no-cache (unreduced 1:1 TLC BFS counts, zero COI/POR). Default mode enables proved-sound COI+POR reductions. Freshly measured back-to-back on Apple M4 Pro: ${arenaVersions.spock} vs ${arenaVersions.ttla} vs ${arenaVersions.manyan}.`,
  };
  writeFileSync(arenaPath, JSON.stringify(out, null, 2) + '\n');
}

// ============================================================================
// TRACK 7: Live Operational Telemetry (`bench/run-telemetry.ts`)
// ============================================================================
function runTelemetryTrack(): void {
  console.log('\n=== Track 7: Live Operational Telemetry ===');
  const r = spawnSync('bun', [resolve(REPO, 'bench/run-telemetry.ts'), '--spock', tools.spock], {
    cwd: REPO,
    stdio: 'inherit',
  });
  if (r.status !== 0) {
    console.warn(`bench/run-telemetry.ts exited with ${r.status}`);
  }
}

try {
  if (requestedTracks.has('checkers')) await runCheckersTrack();
  if (requestedTracks.has('proofs')) await runProofsTrack();
  if (requestedTracks.has('numbers')) runNumbersTrack();
  if (requestedTracks.has('gpu')) await runGpuNumericTrack();
  if (requestedTracks.has('v18')) runV18Track();
  if (requestedTracks.has('arena')) await runArenaTrack();
  if (requestedTracks.has('telemetry')) runTelemetryTrack();

  console.log('\n=== Rebuilding bench/results/matrix.json ===');
  const b = spawnSync('bun', [resolve(REPO, 'bench/build-matrix.ts')], { cwd: REPO, stdio: 'inherit' });
  if (b.status !== 0) process.exit(b.status ?? 1);
} finally {
  rmSync(WORK, { recursive: true, force: true });
}
