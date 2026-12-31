// What the playground's Worker posts of a report (public/try/report.js): a long counterexample
// is clipped to its first and last lines, and its trace stays in the Worker.
import { describe, expect, test } from 'bun:test';

import { HEAD, MAX_CHARS, TAIL, brief, clip } from '../public/try/report.js';

const lines = (n) => Array.from({ length: n }, (_, i) => `line ${i + 1}`).join('\n');
const marker = /^ {2}… ([\d,]+) (lines|characters) not shown here: `spock check` on your machine prints them all …$/;

describe('a report for the page', () => {
  test('a text that fits is left as it is, but for its trailing blank', () => {
    expect(clip('m: ok, 2 distinct states 🖖\n')).toBe('m: ok, 2 distinct states 🖖');
    expect(clip('')).toBe('');
    expect(clip(lines(HEAD + TAIL))).toBe(lines(HEAD + TAIL));
    expect(clip(`${lines(10)}\n\n\n`)).toBe(lines(10));
  });

  test('a long text keeps its first and last lines, and says how many it left out', () => {
    for (const extra of [1, 2, 196_000]) {
      const all = lines(HEAD + TAIL + extra).split('\n');
      const got = clip(`${all.join('\n')}\n`).split('\n');
      expect(got.length).toBe(HEAD + TAIL + 1);
      expect(got.slice(0, HEAD)).toEqual(all.slice(0, HEAD));
      expect(got.slice(HEAD + 1)).toEqual(all.slice(-TAIL));
      const [, n, what] = marker.exec(got[HEAD]);
      expect(what).toBe('lines');
      expect(Number(n.replaceAll(',', ''))).toBe(extra);
    }
  });

  test('lines too long to keep are cut by characters, at a line where one is near', () => {
    // Few lines, each long: a state whose values are big sets.
    const long = Array.from({ length: 40 }, (_, i) => `${i} ${'x'.repeat(100_000)}`).join('\n');
    const got = clip(long);
    expect(got.length).toBeLessThan(MAX_CHARS + 200);
    const at = got.split('\n').findIndex((l) => marker.test(l));
    expect(at).toBeGreaterThan(0);
    expect(got.startsWith('0 xxx')).toBe(true);
    expect(got.endsWith('x')).toBe(true);
    // Every kept line is one of the original's, whole.
    const original = new Set(long.split('\n'));
    for (const [i, l] of got.split('\n').entries()) if (i !== at) expect(original.has(l)).toBe(true);

    // One line longer than everything kept: cut inside it, and never inside a surrogate pair.
    const one = clip('🖖'.repeat(MAX_CHARS));
    expect(one.length).toBeLessThan(MAX_CHARS + 200);
    expect(one.isWellFormed()).toBe(true);
    expect(marker.test(one.split('\n')[1])).toBe(true);
  });

  test('the trace stays behind: the page gets the verdict, the counts and the text', () => {
    const report = {
      version: 1,
      spec: 's.spock',
      model: 'm',
      outcome: { kind: 'invariant', name: 'State::inv' },
      distinct: 3,
      generated: 4,
      depth: 3,
      seconds: 0.25,
      unchecked: [],
      trace: [{ action: null, args: [], state: { a: 0 } }, { action: 'State::next', args: [], state: { a: 1 } }],
      text: 'error: invariant State::inv is violated\n',
    };
    expect(brief(report)).toEqual({
      model: 'm',
      outcome: { kind: 'invariant', name: 'State::inv' },
      distinct: 3,
      generated: 4,
      depth: 3,
      seconds: 0.25,
      states: 2,
      text: 'error: invariant State::inv is violated',
    });
    // A report without a text or a trace, as a spec error's might be.
    expect(brief({ outcome: { kind: 'error', message: 'x' }, distinct: 0, generated: 0, depth: 0, seconds: 0 })).toEqual({
      model: null,
      outcome: { kind: 'error', message: 'x' },
      distinct: 0,
      generated: 0,
      depth: 0,
      seconds: 0,
      states: 0,
      text: '',
    });
  });
});
