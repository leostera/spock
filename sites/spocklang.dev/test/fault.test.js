// How the playground words a check that gave no report (public/try/fault.js): spock's own
// error for a full memory isn't called a trap, and a trap isn't called a full memory.
import { describe, expect, test } from 'bun:test';
import { readFileSync } from 'node:fs';

import { explain } from '../public/try/fault.js';

const repo = new URL('../../../', import.meta.url);
const read = (path) => readFileSync(new URL(path, repo), 'utf8');

// What the module and spock.js say, read from their sources: the page tells the endings apart
// by these words, so a change to them must fail here.
const bindings = read('crates/spock_wasm/js/spock.js');
/** The string a `const` of spock.js is: its quoted pieces, joined. */
const constant = (name) => {
  const at = bindings.indexOf(`const ${name} =`);
  const pieces = bindings.slice(at, bindings.indexOf(';', at)).matchAll(/"([^"]*)"/g);
  return [...pieces].map((piece) => piece[1]).join('');
};
const OUT_OF_STACK = constant('OUT_OF_STACK');
const memoryStart = constant('OUT_OF_MEMORY');
// The module's message, a Rust literal whose line ends in a `\`, which skips to the next word.
const thrown = /"(spock ran out of memory(?:[^"\\]|\\.)*)"/s.exec(read('crates/spock_wasm/src/allocator.rs'));
const OUT_OF_MEMORY = (thrown?.[1] ?? '').replace(/\\\n\s*/g, '');
const SMALLER = 'install spock and run `spock check`, which has the whole machine.';

describe('a check that gave no report', () => {
  test('the words the page looks for are the module’s and spock.js’s', () => {
    expect(memoryStart).toBe('spock ran out of memory');
    expect(OUT_OF_MEMORY).toBe(
      'spock ran out of memory: in wasm a check can use 2 GiB, and this one needs more, so it stopped, and the next call gets a new instance (RFD0011)',
    );
    expect(OUT_OF_STACK.startsWith("spock ran out of the JavaScript engine's stack: ")).toBe(true);
    expect(OUT_OF_STACK.endsWith('(RFD0011).')).toBe(true);
  });

  test('spock’s error for a full memory is shown as spock says it, with what to try', () => {
    const { kind, lines } = explain({ name: 'RangeError', message: OUT_OF_MEMORY });
    expect(kind).toBe('memory');
    expect(lines).toEqual([`error: ${OUT_OF_MEMORY}`, `Stop at fewer states, or ${SMALLER}`]);
    expect(lines.join('\n')).not.toContain('trap');
  });

  test('a browser’s own error for running out of memory reads the same', () => {
    for (const [name, message] of [
      ['RangeError', 'Out of memory'],
      ['RangeError', 'Array buffer allocation failed'],
      ['RangeError', 'WebAssembly.Memory(): could not allocate memory'],
      ['InternalError', 'out of memory'],
    ]) {
      expect(explain({ name, message })).toEqual({
        kind: 'memory',
        lines: [`error: ${message}`, `Stop at fewer states, or ${SMALLER}`],
      });
    }
  });

  test('the engine’s stack running out is spock.js’s error, as it is', () => {
    expect(explain({ name: 'RangeError', message: OUT_OF_STACK })).toEqual({
      kind: 'stack',
      lines: [`error: ${OUT_OF_STACK}`],
    });
  });

  test('a trap is called a trap, and not a full memory', () => {
    for (const [name, message] of [
      ['RuntimeError', 'unreachable'],
      ['RuntimeError', 'unreachable executed'],
      ['RuntimeError', 'memory access out of bounds'],
      ['RuntimeError', 'Unreachable code should not be executed (evaluating \'wasm.check(a, b)\')'],
      // A Worker's error event has the name in its message.
      ['Error', 'Uncaught RuntimeError: unreachable'],
    ]) {
      const { kind, lines } = explain({ name, message });
      expect(kind).toBe('trap');
      expect(lines).toEqual([
        `error: spock stopped with a WebAssembly trap (${message})`,
        `A check too big for this tab can end this way: stop at fewer states, or ${SMALLER}`,
        'On a small spec it is a bug in spock: https://github.com/leostera/spock/issues',
      ]);
    }
  });

  test('any other error is shown as it is', () => {
    for (const [name, message] of [
      ['Error', 'the report couldn’t be shown: x'],
      ['Error', 'the Worker stopped'],
      ['RangeError', 'Invalid string length'],
      ['SpockError', 'the options must be a string, not a number'],
      ['TypeError', 'undefined is not an object'],
    ]) {
      expect(explain({ name, message })).toEqual({ kind: 'error', lines: [`error: ${message}`] });
    }
  });
});
