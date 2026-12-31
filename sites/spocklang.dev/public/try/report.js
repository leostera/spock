// What of a report the playground's page gets from its Worker: the verdict, the counts, and
// the text `spock check` prints, clipped. A counterexample can have a million states: its
// trace as JSON is of no use to the page, which shows the text, and the text of one takes the
// page minutes to paint. So the Worker posts neither whole.

/** The lines kept from the start and from the end of a long text. */
export const HEAD = 3000;
export const TAIL = 1000;

/** The most characters kept, whatever the lines: a state's values can make one line long. */
export const MAX_CHARS = 1 << 20;

/** What the page shows of `report`, as spock.js's `check` returns it with `text: true`. */
export function brief(report) {
  return {
    model: report.model ?? null,
    outcome: report.outcome,
    distinct: report.distinct,
    generated: report.generated,
    depth: report.depth,
    seconds: report.seconds,
    states: Array.isArray(report.trace) ? report.trace.length : 0,
    text: clip(String(report.text ?? '')),
  };
}

/**
 * `text` without its trailing blank, or its first HEAD and last TAIL lines around a line that
 * says how many it leaves out, and at most about MAX_CHARS characters of that. The lines left
 * out are whole, and from the middle: a behavior's first states and its last, with the summary
 * under them, are what one reads.
 */
export function clip(text) {
  return clipChars(clipLines(text.trimEnd()));
}

function clipLines(text) {
  // Where line HEAD + 1 starts.
  let head = 0;
  for (let i = 0; i < HEAD; i++) {
    const end = text.indexOf('\n', head);
    if (end < 0) return text;
    head = end + 1;
  }
  // The newline before the last TAIL lines.
  let tail = text.length;
  for (let i = 0; i < TAIL; i++) {
    tail = text.lastIndexOf('\n', tail - 1);
    if (tail < head) return text;
  }
  let left = 1;
  for (let at = text.indexOf('\n', head); at >= 0 && at < tail; at = text.indexOf('\n', at + 1)) left++;
  return `${text.slice(0, head)}${omitted(left, 'lines')}${text.slice(tail)}`;
}

function clipChars(text) {
  if (text.length <= MAX_CHARS) return text;
  // Three quarters from the start and a quarter from the end, cut at a line's end where one is
  // near, and never inside a surrogate pair.
  let head = (MAX_CHARS / 4) * 3;
  const line = text.lastIndexOf('\n', head);
  if (line > head / 2) head = line;
  else if (isLowSurrogate(text, head)) head--;
  let tail = text.length - MAX_CHARS / 4;
  const next = text.indexOf('\n', tail);
  if (next >= 0 && next - tail < MAX_CHARS / 8) tail = next;
  else if (isLowSurrogate(text, tail)) tail++;
  const sep = text[head - 1] === '\n' || head === 0 ? '' : '\n';
  return `${text.slice(0, head)}${sep}${omitted(tail - head, 'characters')}${text[tail] === '\n' ? '' : '\n'}${text.slice(tail)}`;
}

const isLowSurrogate = (text, at) => (text.charCodeAt(at) & 0xfc00) === 0xdc00;

const omitted = (n, what) =>
  `  … ${n.toLocaleString('en-US')} ${what} not shown here: \`spock check\` on your machine prints them all …`;
