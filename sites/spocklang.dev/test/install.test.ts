import { expect, test } from 'bun:test';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const installer = resolve(import.meta.dir, '../public/install.sh');
const targets: Record<string, string> = {
  'darwin/arm64': 'aarch64-apple-darwin',
  'darwin/x64': 'x86_64-apple-darwin',
  'linux/arm64': 'aarch64-unknown-linux-musl',
  'linux/x64': 'x86_64-unknown-linux-musl',
};
const target = targets[`${process.platform}/${process.arch}`];

const cases = [
  { name: 'bare positional version, PATH entry present', args: ['0.13.0'], release: 'download/v0.13.0', path: 'alias', hint: false },
  { name: 'bare environment version, only a similarly named PATH entry', version: '0.13.0', release: 'download/v0.13.0', path: 'other', hint: true },
  { name: 'already tagged version', args: ['v0.13.0'], release: 'download/v0.13.0', path: 'exact', hint: false },
  { name: 'custom tag passes through unchanged', args: ['nightly-2026'], release: 'download/nightly-2026', path: 'exact', hint: false },
  { name: 'latest by default, PATH has no install directory', release: 'latest/download', path: 'none', hint: true },
] as const;

for (const scenario of cases) {
  test.skipIf(!target)(`installer: ${scenario.name}`, () => {
    const root = mkdtempSync(join(tmpdir(), 'spock-installer-'));
    try {
      const downloads = join(root, 'releases');
      const release = join(downloads, scenario.release);
      const archive = `spock-${target}.tar.gz`;
      const payload = '#!/bin/sh\nprintf "spock 0.13.0\\n"\n';
      mkdirSync(release, { recursive: true });
      writeFileSync(join(root, 'spock'), payload);
      const packed = Bun.spawnSync(['tar', '-czf', join(release, archive), '-C', root, 'spock']);
      expect(packed.exitCode).toBe(0);
      const hash = createHash('sha256').update(readFileSync(join(release, archive))).digest('hex');
      writeFileSync(join(release, 'SHA256SUMS.txt'), `${hash}  ${archive}\n`);

      const dir = join(root, 'chosen bin');
      mkdirSync(dir);
      symlinkSync(dir, join(root, 'bin alias'));
      const entry = { alias: 'bin alias/', exact: dir, other: `${dir}-other`, none: '' }[scenario.path];
      const result = Bun.spawnSync(['/bin/sh', installer, ...('args' in scenario ? scenario.args : [])], {
        cwd: root,
        env: {
          HOME: root,
          TMPDIR: root,
          PATH: entry ? `${entry}:/usr/bin:/bin` : '/usr/bin:/bin',
          SPOCK_DOWNLOAD_URL: pathToFileURL(downloads).href,
          SPOCK_INSTALL_DIR: dir,
          ...('version' in scenario ? { SPOCK_VERSION: scenario.version } : {}),
        },
      });
      expect(result.stderr.toString()).toBe('');
      expect(result.exitCode).toBe(0);
      expect(result.stdout.toString()).toContain(`Installed spock 0.13.0 to ${join(dir, 'spock')}`);
      expect(result.stdout.toString().includes(`Add ${dir} to your PATH`)).toBe(scenario.hint);
      expect(readFileSync(join(dir, 'spock'), 'utf8')).toBe(payload);
    } finally {
      rmSync(root, { recursive: true, force: true });
    }
  });
}

// Use the same release tag for both targets. A CUDA request must never pick up
// the portable archive, even when only the latter was published.
const cudaCases = [
  { name: 'x64', os: 'Linux', arch: 'x86_64', target: 'x86_64-unknown-linux-gnu' },
  { name: 'arm64', os: 'Linux', arch: 'aarch64', target: 'aarch64-unknown-linux-gnu' },
  { name: 'arm64 alias', os: 'Linux', arch: 'arm64', target: 'aarch64-unknown-linux-gnu' },
  { name: 'another spock takes precedence on PATH', path: 'other' },
  { name: 'a symlink to the installed binary on PATH', path: 'alias' },
  { name: 'unsupported OS', os: 'Darwin', arch: 'arm64', error: 'requires Linux' },
  { name: 'invalid option', cuda: 'yes', error: 'must be 0 or 1' },
  { name: 'missing GNU archive', omit: true, error: 'x86_64-unknown-linux-gnu' },
  { name: 'bad digest', corrupt: true, error: 'SHA-256' },
  { name: 'missing glibc loader', payload: 'exit 127', error: 'cannot run' },
  { name: 'wrong version', payload: 'echo spock 0.20.0', error: 'expected v0.22.0' },
];

for (const scenario of cudaCases) {
  test.skipIf(process.platform === 'win32')(`CUDA installer: ${scenario.name}`, () => {
    const root = mkdtempSync(join(tmpdir(), 'spock-cuda-installer-'));
    try {
      const downloads = join(root, 'releases');
      const release = join(downloads, 'download/v0.22.0');
      mkdirSync(release, { recursive: true });
      writeFileSync(join(root, 'uname'), `#!/bin/sh
case "$1" in
  -s) echo ${scenario.os ?? 'Linux'} ;;
  -m) echo ${scenario.arch ?? 'x86_64'} ;;
esac
`, { mode: 0o755 });

      const dir = join(root, 'chosen bin');
      mkdirSync(dir);
      const installed = join(dir, 'spock');
      writeFileSync(installed, 'previous');
      const first = join(root, 'other');
      mkdirSync(first);
      const selected = join(first, 'spock');
      if (scenario.path === 'other') writeFileSync(selected, '#!/bin/sh\nexit 1\n', { mode: 0o755 });
      if (scenario.path === 'alias') symlinkSync(installed, selected);
      const payload = `#!/bin/sh\n${scenario.payload ?? 'echo spock 0.22.0'}\n`;
      writeFileSync(join(root, 'spock'), payload);
      const target = scenario.omit ? 'x86_64-unknown-linux-musl' : scenario.target ?? 'x86_64-unknown-linux-gnu';
      const archive = `spock-${target}.tar.gz`;
      expect(Bun.spawnSync(['tar', '-czf', join(release, archive), '-C', root, 'spock']).exitCode).toBe(0);
      const hash = createHash('sha256').update(readFileSync(join(release, archive))).digest('hex');
      writeFileSync(join(release, 'SHA256SUMS.txt'), `${scenario.corrupt ? '0'.repeat(64) : hash}  ${archive}\n`);

      const result = Bun.spawnSync(['/bin/sh', installer, '0.22.0', dir], {
        env: {
          HOME: root, TMPDIR: root, PATH: `${first}:${dir}:${root}:/usr/bin:/bin`,
          SPOCK_CUDA: scenario.cuda ?? '1', SPOCK_DOWNLOAD_URL: pathToFileURL(downloads).href,
        },
      });
      if (scenario.error) {
        expect(result.exitCode).not.toBe(0);
        expect(result.stderr.toString()).toContain(scenario.error);
        expect(readFileSync(installed, 'utf8')).toBe('previous');
      } else {
        expect(result.exitCode).toBe(0);
        expect(readFileSync(installed, 'utf8')).toBe(payload);
        if (scenario.path === 'other') {
          expect(result.stderr.toString()).toContain(`PATH selects ${selected}`);
          expect(result.stderr.toString()).toContain(`"${installed}" with --gpu`);
        } else {
          expect(result.stderr.toString()).toBe('');
        }
      }
    } finally {
      rmSync(root, { recursive: true, force: true });
    }
  });
}
