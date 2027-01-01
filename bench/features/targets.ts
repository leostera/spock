import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { createServer } from 'node:net';
import { basename, join, resolve } from 'node:path';
import type { FeatureCase, Target } from './case.ts';

export const LIMITS = { timeoutMs: 30_000, rssMiB: 2048, outputBytes: 4 << 20 };
export const STATE_CAP = 70_000;
export const APALACHE = '0.63.0';
const flag = (name: string) => {
  if (!process.env[name]) throw Error(`set ${name} (see bench/README.md)`);
  return resolve(process.env[name]!);
};
export const sha256 = (s: string | Buffer) => createHash('sha256').update(s).digest('hex');

export function toolchain(ports: string[]) {
  const spock = flag('SPOCK_BIN');
  const nusmv = ports.includes('nusmv') ? flag('NUSMV_BIN') : '';
  const prism = ports.includes('prism') ? flag('PRISM_BIN') : '';
  const quint = ports.includes('quint') ? flag('QUINT_BIN') : '';
  const quintHome = quint ? flag('QUINT_HOME') : '';
  const javaHome = prism || quint ? flag('JAVA_HOME') : '';
  if (quint && !existsSync(join(quintHome, `apalache-dist-${APALACHE}/apalache/lib/apalache.jar`))) {
    throw Error('install the pinned Apalache distribution into QUINT_HOME *before* benchmarking');
  }
  const binaries = Object.fromEntries(Object.entries({ spock, nusmv, prism, quint }).filter(([, p]) => p)
    .map(([k, p]) => [k, { file: basename(p), sha256: sha256(readFileSync(p)) }]));
  return { spock, nusmv, prism, quint, quintHome, javaHome, binaries };
}
export type Tools = ReturnType<typeof toolchain>;
export interface Command { bin: string; args: string[]; cwd: string; env: NodeJS.ProcessEnv }

/** A fresh directory per case. All tools use it; solutions and caches are never inputs. */
export function materialize(c: FeatureCase, root: string): string {
  const dir = join(root, c.id);
  mkdirSync(dir);
  writeFileSync(join(dir, 'model.spock'), c.spock);
  switch (c.other.tool) {
    case 'nusmv': writeFileSync(join(dir, 'model.smv'), c.other.smv); break;
    case 'prism':
      writeFileSync(join(dir, 'model.prism'), c.other.mdp);
      writeFileSync(join(dir, 'question.props'), c.other.query);
      break;
    case 'quint':
      writeFileSync(join(dir, 'byte.qnt'), c.other.quint);
      writeFileSync(join(dir, 'tlc.json'), JSON.stringify({ workers: 1, maxHeap: '-Xmx512m', stackSize: '-Xss8m' }));
      break;
  }
  return dir;
}

async function localPort(): Promise<number> {
  // Do not attach a timed run to another user's already-warm Apalache server.
  const server = createServer();
  await new Promise<void>((ok, fail) => server.once('error', fail).listen(0, '127.0.0.1', ok));
  const address = server.address();
  await new Promise<void>((ok, fail) => server.close(e => e ? fail(e) : ok()));
  if (!address || typeof address === 'string') throw Error('no TCP port');
  return address.port;
}

export async function command(c: FeatureCase, target: Target, cwd: string, tools: Tools): Promise<Command> {
  // Keep machine/user overrides (including SPOCK_VM=0) out of individual runs.
  const env: NodeJS.ProcessEnv = { PATH: process.env.PATH, HOME: cwd, TMPDIR: cwd, LANG: 'C', LC_ALL: 'C' };
  if (target === 'jit' || target === 'vm') {
    if (target === 'vm') env.SPOCK_VM = '1';
    return { bin: tools.spock, args: ['check', 'model.spock', '--model', c.model, '--workers', '1',
      '--no-cache', '--max-distinct', String(STATE_CAP), '--json'], cwd, env };
  }
  if (target === 'nusmv') return { bin: tools.nusmv, args: ['model.smv'], cwd, env };
  env.JAVA_HOME = tools.javaHome;
  env.PATH = join(tools.javaHome, 'bin') + ':' + env.PATH;
  env.JAVA_TOOL_OPTIONS = '-XX:ActiveProcessorCount=1 -XX:-UsePerfData -Duser.home=.';
  if (target === 'prism') {
    env.PRISM_JAVA = join(tools.javaHome, 'bin/java');
    return { bin: tools.prism, args: ['model.prism', 'question.props', '-explicit', '-javamaxmem', '512m'], cwd, env };
  }
  if (c.other.tool !== 'quint') throw Error('no Quint port');
  env.QUINT_HOME = tools.quintHome;
  env.JVM_ARGS = '-Xmx512m'; // Apalache translator, separately from TLC's own JVM
  const port = await localPort();
  return { bin: tools.quint, args: ['verify', 'byte.qnt', '--backend=tlc', '--apalache-version=' + APALACHE,
    '--server-endpoint=localhost:' + port, '--tlc-config=tlc.json', '--invariant=' + c.other.invariant, '--verbosity=3'], cwd, env };
}
