// What the page says of a check that gave no report. Its Worker posts what spock.js threw
// (worker.js), and this tells the endings apart and words the report pane's lines:
//
// - `memory`: spock's memory is full. The module stops at 2 GiB and throws its own error,
//   which spock.js makes a RangeError that starts "spock ran out of memory" (RFD0011). A
//   browser's own error for running out of memory reads the same here.
// - `stack`: the JavaScript engine's stack ran out, spock.js's RangeError that says so: the
//   spec nests deeper than this browser's Workers can check.
// - `trap`: a WebAssembly trap, a RuntimeError. Memory and the stack have errors of their
//   own, so it is a bug in spock, or an allocation too big for the module to even ask for.
// - `error`: anything else, shown as it is.

/** What to try when a check doesn't fit in the tab. */
const SMALLER = 'install spock and run `spock check`, which has the whole machine.';

/** How a check that threw an error named `name`, saying `message`, ended. */
function ending({ name, message }) {
  if (name === 'RangeError' && message.startsWith('spock ran out of memory')) return 'memory';
  if (name === 'RangeError' && message.includes("JavaScript engine's stack")) return 'stack';
  if (name === 'RuntimeError' || /\bunreachable\b|memory access out of bounds/i.test(message)) return 'trap';
  if (/out of memory|allocation failed|could not allocate/i.test(message)) return 'memory';
  return 'error';
}

/** The ending of such a check, and the lines that say so in the report pane. */
export function explain({ name, message }) {
  const kind = ending({ name, message });
  if (kind === 'memory') return { kind, lines: [`error: ${message}`, `Stop at fewer states, or ${SMALLER}`] };
  if (kind === 'trap') {
    return {
      kind,
      lines: [
        `error: spock stopped with a WebAssembly trap (${message})`,
        `A check too big for this tab can end this way: stop at fewer states, or ${SMALLER}`,
        'On a small spec it is a bug in spock: https://github.com/leostera/spock/issues',
      ],
    };
  }
  return { kind, lines: [`error: ${message}`] };
}
