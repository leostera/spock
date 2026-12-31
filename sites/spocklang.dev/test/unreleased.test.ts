/**
 * The install guide's Spock 0.14.0 section, run against a matching native binary:
 * every behavior it states about `exists`/`any`, `Nat`, rooted `use`, suite grading and proof
 * progress is checked here on small specs, so the guide can't drift from the CLI it describes.
 */
import { afterAll, describe, expect, test } from 'bun:test';
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { dirname, join } from 'node:path';

function spockBin(): string {
  const bin = [process.env.SPOCK_BIN, join(homedir(), '.cargo', 'bin', 'spock')].find(
    (c): c is string => Boolean(c) && existsSync(c!),
  );
  if (!bin) throw new Error('spock binary not found (set SPOCK_BIN or install ~/.cargo/bin/spock)');
  return bin;
}

const root = mkdtempSync(join(tmpdir(), 'spock-release-guide-'));
afterAll(() => rmSync(root, { recursive: true, force: true }));

/** Writes `files` under a fresh project directory and returns it. */
function project(name: string, files: Record<string, string>): string {
  const dir = join(root, name);
  for (const [path, content] of Object.entries(files)) {
    mkdirSync(dirname(join(dir, path)), { recursive: true });
    writeFileSync(join(dir, path), content, 'utf8');
  }
  return dir;
}

interface Run {
  exit: number | null;
  stdout: string;
  stderr: string;
  out: string;
}

function spock(cwd: string, ...args: string[]): Run {
  const proc = Bun.spawnSync([spockBin(), ...args, '--no-cache'], {
    cwd,
    env: { ...process.env, NO_COLOR: '1' },
    timeout: 10_000,
    killSignal: 'SIGKILL',
    stdout: 'pipe',
    stderr: 'pipe',
  });
  const stdout = proc.stdout.toString();
  const stderr = proc.stderr.toString();
  return { exit: proc.exitCode, stdout, stderr, out: `${stdout}\n${stderr}` };
}

const LIGHTS = (next: string, extra = '') => `type P = | A | B

struct State {
    on: Map<P, Bool>,
}

impl State {
    action init() -> State {
        State { on: { p -> false for p: P } }
    }

    action up(self, p: P) -> State {
        require !self.on[p];
        Self { on: self.on.update(p, true) }
    }

    action down(self, p: P) -> State {
        require self.on[p];
        Self { on: self.on.update(p, false) }
    }

    action next(self) -> State {
        ${next}
    }

    fn not_all_on(self) -> Bool {
        ${extra || '!(all p: P { self.on[p] })'}
    }
}

model lights {
    init = State::init;
    next = State::next;
    invariants = [State::not_all_on];
    expect = invariant(State::not_all_on);
}
`;

describe('install guide: Spock 0.14.0 features', () => {
  test('`exists` asks a Boolean question; `any` is rejected there and lists flat arms in actions', () => {
    const dir = project('choice', {
      'flat.spock': LIGHTS('any p: P { self.up(p), self.down(p) }'),
      'nested.spock': LIGHTS('any p: P { any { self.up(p), self.down(p) } }'),
      'exists.spock': LIGHTS('any p: P { self.up(p), self.down(p) }', '!(exists p: P { self.on[p] }) || exists p: P { !self.on[p] }'),
      'any_bool.spock': LIGHTS('any p: P { self.up(p), self.down(p) }', 'exists p: P { !self.on[p] } || any p: P { !self.on[p] }'),
    });
    const flat = spock(dir, 'check', 'flat.spock');
    const nested = spock(dir, 'check', 'nested.spock');
    expect(flat.exit).toBe(0);
    expect(nested.exit).toBe(0);
    const counts = (r: Run) => /lights: (\d+ distinct states, depth \d+ \(\d+ generated)/.exec(r.out)?.[1];
    expect(counts(flat)).toBeDefined();
    expect(counts(flat)).toBe(counts(nested)!);
    expect(spock(dir, 'check', 'exists.spock').out).toContain('ok    exists.spock lights (invariant(State::not_all_on))');
    const rejected = spock(dir, 'check', 'any_bool.spock');
    expect(rejected.exit).toBe(150);
    expect(rejected.out).toContain('`any` chooses steps, in an action; for a Boolean quantifier write `exists x: T { .. }`');
  });

  test('a `Nat` includes zero, and a negative one is an error in check and prove, never clamped', () => {
    const dir = project('nat', {
      'stock.spock': `const N: Nat;

struct State {
    free: Nat,
}

impl State {
    action init() -> State {
        State { free: N }
    }

    action take(self) -> State {
        Self { free: self.free - 1 }
    }

    fn bounded(self) -> Bool {
        self.free <= N
    }
}

model zero {
    const N = 0;
    init = State::init;
    next = State::take;
    invariants = [State::bounded];
    deadlock = false;
}
`,
    });
    const check = spock(dir, 'check', 'stock.spock', '--ignore-expect');
    expect(check.exit).toBe(150);
    expect(check.out).toContain('-1 is not a Nat: a Nat is never negative');
    expect(check.out).toContain('free = 0');
    const prove = spock(dir, 'prove', 'stock.spock');
    expect(prove.exit).toBe(1);
    expect(prove.out).toContain('negative Nat');
  });

  const SUITE = {
    'spec/bank.spock': `use lib::ledger;

struct State {
    n: 0..=2,
}

impl State {
    action init() -> State {
        State { n: 0 }
    }

    action next(self) -> State {
        require self.n < ledger::cap();
        Self { n: self.n + 1 }
    }

    fn small(self) -> Bool {
        self.n < 2
    }
}

model fine {
    init = State::init;
    next = State::next;
    deadlock = false;
}

model known_bug {
    ..fine;
    invariants = [State::small];
    expect = invariant(State::small);
}

model surprise {
    ..fine;
    invariants = [State::small];
}
`,
    // A module path is from the root, not from the file that names it: this is spec/money.spock.
    'spec/lib/ledger.spock': `use money;

fn cap() -> Int {
    money::MAX
}
`,
    'spec/money.spock': `const MAX: Int = 2;
`,
  };

  test('`use` resolves from one root: the containing spec directory, else the entry directory, else --root', () => {
    const dir = project('rooted', {
      ...SUITE,
      'cycle/a.spock': 'use b;\n',
      'cycle/b.spock': 'use a;\n\nmodel m {\n    init = State::init;\n}\n',
      'escape/main.spock': 'use ../spec/money;\n',
    });
    const suite = spock(dir, 'check', '--model', 'fine');
    expect(suite.exit).toBe(0);
    expect(suite.out).toContain('ok    spec/bank.spock fine (ok)');
    // --root changes only where `use` resolves: lib::ledger is not under spec/lib.
    const wrongRoot = spock(dir, 'check', 'spec/bank.spock', '--model', 'fine', '--root', 'spec/lib');
    expect(wrongRoot.exit).toBe(150);
    expect(wrongRoot.out).toContain('spec/lib/lib/ledger.spock');
    const cycle = spock(dir, 'check', 'cycle/b.spock');
    expect(cycle.exit).toBe(150);
    expect(cycle.out).toContain('`use b` closes a cycle: b -> a -> b');
    const escape = spock(dir, 'check', 'escape/main.spock');
    expect(escape.exit).toBe(150);
  });

  test('check, bare spock and prove grade expectations; quiet, raw and JSON modes report the same answers', () => {
    const dir = project('suite', { ...SUITE, 'empty/.keep': '' });

    const full = spock(dir, 'check');
    expect(full.exit).toBe(1);
    // Full output keeps the counterexample a model expects.
    expect(full.out).toContain('known_bug: 3 distinct states');
    expect(full.out).toContain('ok    spec/bank.spock known_bug (invariant(State::small))');
    expect(full.out).toContain('FAIL  spec/bank.spock surprise: expected ok, got invariant(State::small)');
    expect(full.out).toContain('3 models: 2 passed, 1 failed');

    const quiet = spock(dir, 'check', '--quiet');
    expect(quiet.exit).toBe(1);
    expect(quiet.stdout.split('\n')[0]!.split('').sort().join('')).toBe('..E');
    expect(quiet.out).not.toContain('known_bug: 3 distinct states');
    expect(quiet.out).toContain('FAIL  spec/bank.spock surprise');

    expect(spock(dir, 'check', '--model', 'surprise', '--ignore-expect').exit).toBe(12);
    expect(spock(dir, 'check', '--model', 'known_bug', '--ignore-expect').exit).toBe(12);
    // Bare `spock` is `spock check` with the same arguments; `spock test` runs `test` blocks.
    expect(spock(dir).exit).toBe(1);
    expect(spock(dir, '--filter', 'bank.spock known').exit).toBe(0);
    const listed = Bun.spawnSync([spockBin(), 'test', '--list', '--json'], {
      cwd: dir,
      stdout: 'pipe',
      stderr: 'pipe',
    });
    expect(listed.exitCode).toBe(0);
    expect(JSON.parse(new TextDecoder().decode(listed.stdout))).toEqual([]);
    expect(spock(dir, 'check', 'empty').exit).toBe(150);

    const lines = spock(dir, 'check', '--json').stdout.trim().split('\n').map((l) => JSON.parse(l));
    expect(lines.map((r) => [r.model, r.expected, r.expectation_matched, r.passed])).toEqual([
      ['fine', 'ok', true, true],
      ['known_bug', 'invariant(State::small)', true, true],
      ['surprise', 'ok', false, false],
    ]);
    expect(lines[1].outcome).toEqual({ kind: 'invariant', name: 'State::small' });

    const bare = spock(dir, '--json').stdout.trim().split('\n').map((l) => JSON.parse(l));
    expect(bare.map((r) => [r.model, r.passed])).toEqual(lines.map((r) => [r.model, r.passed]));
  });

  test('proof progress names the model and phase on stderr, and quiet and JSON modes turn it off', () => {
    const dir = project('progress', SUITE);
    const prove = spock(dir, 'prove', '--model', 'fine');
    expect(prove.exit).toBe(0);
    expect(prove.stderr).toContain('proving spec/bank.spock fine: preparing');
    expect(prove.stdout).toContain('fine: proved 2/2 obligations');
    expect(prove.out).not.toMatch(/states? explored/);
    expect(spock(dir, 'prove', '--model', 'fine', '--quiet').out).not.toContain('proving ');
    const json = spock(dir, 'prove', '--model', 'fine', '--json');
    expect(json.out).not.toContain('proving ');
    expect(JSON.parse(json.stdout).passed).toBe(true);
  });
});
