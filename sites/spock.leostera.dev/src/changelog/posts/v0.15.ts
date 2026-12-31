import type { ReleasePost } from '../types.ts';

export const V0_15: ReleasePost = {
  slug: 'v0.15',
  version: '0.15.0',
  tag: 'v0.15.0',
  prevTag: 'v0.14.0',
  date: '2026-12-10',
  dateLabel: 'Dec. 10, 2026',
  title: 'Fixing the npm wrapper fork loop and complete release archives',
  summary:
    'A focused maintenance release that fixes recursive self-invocation in the npm spock-cli wrapper, switches vitest-spock to path-only binary lookup, and ensures every platform archive is published intact.',
  ogImage: 'https://spocklang.dev/og/v0.15.png',
  intro: [
    'Spock 0.15.0 is a packaging and reliability release with no language or CLI behavior changes. It fixes a nasty process-spawning loop when running Spock through npm and makes sure every platform gets complete prebuilt archives on GitHub.',
  ],
  installCmd: 'npm install -D spock-cli@0.15.0',
  sections: [
    {
      id: 'wrapper',
      heading: 'No more runaway process loops in npm projects',
      blocks: [
        {
          kind: 'p',
          text: 'In JavaScript and TypeScript repositories, it is natural to point `SPOCK_BIN` at `node_modules/.bin/spock`. Previously, the `spock-cli` wrapper script also read `SPOCK_BIN` to decide which binary to run — so invoking `spock` ran itself in an infinite fork loop. `vitest-spock` compounded the issue by probing candidate binaries with `--version` timeouts that killed only the parent process.',
        },
        {
          kind: 'bullets',
          items: [
            '**Direct execution:** The `spock-cli` wrapper now always launches its bundled native binary and ignores `SPOCK_BIN`.',
            '**Zero-spawn lookup in `vitest-spock`:** Binary discovery checks `spockBin`, `SPOCK_BIN`, `spock-cli`’s vendored binary, and `PATH` purely by filesystem path without spawning probe commands.',
          ],
        },
      ],
    },
    {
      id: 'archives',
      heading: 'Complete, verified release archives',
      blocks: [
        {
          kind: 'p',
          text: 'During the 0.14.0 release, GitHub published the release tag before every platform tarball finished uploading. Automated tag releases now upload every archive onto a draft and verify the full manifest before publishing, shipping every 0.14.0 feature with complete Linux and macOS binaries.',
        },
      ],
    },
  ],
};
