// The playground: an editor for a spec, and the report spock gives it, from spock's wasm build
// in a Worker (worker.js). The page compiles the module once, as it loads, and gives it to each
// Worker it starts; Cancel terminates the Worker and starts another, which only instantiates.
// A link carries a spec in its hash, compressed (link.js); the editor keeps a draft in
// localStorage.
import { explain } from './fault.js';
import { pack, unpack } from './link.js';
import { applyFormat, createFormatter, forgetFormatUndo, undoFormat } from './format.js';

const $ = (id) => document.getElementById(id);
const source = $('source');
const paint = document.querySelector('.paint code');
const paintPre = document.querySelector('.paint');
const gutter = document.querySelector('.gutter');
const output = $('output');
const status = $('status');
const said = $('say');
const clock = $('clock');
const runButton = $('run');
const cancelButton = $('cancel');
const shareButton = $('share');
const formatButton = $('format');
const formatStatus = $('format-status');
const exampleSelect = $('example');
const modelSelect = $('model');
const limitSelect = $('limit');
const fileName = $('file');
const blurb = $('blurb');
const keptButton = $('kept');

const EXAMPLES = JSON.parse($('examples').textContent);
const WASM = '/try/pkg/spock_wasm_bg.wasm';
const DRAFT = 'spock-try-draft';
/** The draft a link's spec took the editor from, until it is asked for back. */
const KEPT = 'spock-try-draft-kept';
const MAC = /Mac|iPhone|iPad/.test(navigator.platform);
$('run-key').textContent = MAC ? '⌘ ↵' : 'Ctrl ↵';

/** The spec in the editor: which file it is and the example it started as, if any. */
let current = { file: EXAMPLES[0].file, example: EXAMPLES[0] };

/** The text of the spec a link put in the editor, or that Share made a link of. */
let linked = null;
let reported = null;

// ── The checker ─────────────────────────────────────────────────────────────────────────────

/** spock's module, compiled once; null where this browser can't compile it on the page. */
const compiled = (
  WebAssembly.compileStreaming
    ? WebAssembly.compileStreaming(fetch(WASM))
    : fetch(WASM).then((r) => r.arrayBuffer()).then((b) => WebAssembly.compile(b))
).catch(() => null);

let worker = null;
/** Resolves once the Worker has spock; rejects with why it couldn't. */
let ready = null;
/** The check under way: its id, start, model and the timer that shows its time. */
let running = null;
let nextId = 1;

function start() {
  const w = new Worker('/try/worker.js', { type: 'module' });
  worker = w;
  ready = new Promise((resolve, reject) => {
    w.onmessage = ({ data }) => {
      if (data.type === 'ready') resolve();
      else if (data.type === 'failed') reject(new Error(data.message));
    };
    w.onerror = (event) => {
      event.preventDefault();
      reject(new Error(event.message || 'its Worker failed to start'));
    };
    compiled.then((module) => {
      try {
        w.postMessage({ type: 'init', module });
      } catch {
        // A browser that can't send a compiled module to a Worker: it fetches its own.
        w.postMessage({ type: 'init', module: null });
      }
    });
  });
  ready.catch(() => {});
}

start();
ready.then(
  () => {
    runButton.disabled = false;
    // Unless the page has something to say already, such as a link it couldn't read.
    if (!running && !status.className) say(`Ready. ${MAC ? '⌘' : 'Ctrl'} ↵ checks the model.`);
  },
  (error) => say(`Couldn’t start spock in this browser: ${error.message}`, 'fault'),
);

async function check() {
  if (running) stop(false);
  const id = nextId++;
  const model = modelSelect.value || undefined;
  const text = source.value;
  running = { id, started: performance.now(), model, timer: 0 };
  cancelButton.hidden = false;
  say(`Checking ${model ?? 'the spec'}…`);
  // The time ticks outside the live region, so a screen reader announces only the start and the end.
  const tick = () => {
    if (running?.id === id) clock.textContent = seconds(performance.now() - running.started);
  };
  tick();
  running.timer = setInterval(tick, 100);
  try {
    await ready;
  } catch (error) {
    finish(id);
    say(`Couldn’t start spock in this browser: ${error.message}`, 'fault');
    // The next Check tries again, with a new Worker: the failure may have been the network's.
    worker.terminate();
    start();
    return;
  }
  if (running?.id !== id) return;
  const w = worker;
  w.onmessage = ({ data }) => {
    if (data.id !== id || running?.id !== id) return;
    finish(id);
    if (data.type !== 'report') return crashed(data);
    try {
      show(data.report, data.ms, text);
    } catch (error) {
      // The check is over either way: never leave the page saying it is checking.
      crashed({ name: 'Error', message: `the report couldn’t be shown: ${error.message}`, ms: data.ms });
    }
  };
  w.onerror = (event) => {
    event.preventDefault();
    if (running?.id !== id) return;
    finish(id);
    crashed({ name: 'Error', message: event.message || 'the Worker stopped', ms: 0 });
  };
  w.postMessage({
    type: 'check',
    id,
    source: text,
    options: { path: current.file, model, maxDistinct: Number(limitSelect.value) },
  });
}

/** Ends the check under way, by ending its Worker: spock can't be stopped from outside. */
function stop(cancelled = true) {
  if (!running) return;
  const took = performance.now() - running.started;
  const id = running.id;
  worker.terminate();
  finish(id);
  start();
  if (cancelled) say(`Cancelled after ${seconds(took)}.`);
}

function finish(id) {
  if (running?.id !== id) return;
  clearInterval(running.timer);
  running = null;
  cancelButton.hidden = true;
}

/**
 * Shows how a check that gave no report ended (fault.js), and starts a new Worker: the old
 * one's memory goes with it, which is everything the check had allocated.
 */
function crashed({ name, message, ms }) {
  const { kind, lines } = explain({ name, message });
  output.innerHTML = paintReport(lines.join('\n'));
  if (kind === 'memory') say(`✗ spock ran out of memory in this tab after ${seconds(ms)}`, 'fault');
  else if (kind === 'stack') say('✗ the spec nests deeper than this browser can check', 'fault');
  else say(`✗ spock stopped after ${seconds(ms)}`, 'fault');
  mark(null);
  worker.terminate();
  start();
}

// ── Reports ─────────────────────────────────────────────────────────────────────────────────

/**
 * Shows a report as the Worker posts it (report.js's `brief`): what `spock check` prints, from
 * spock itself, with the middle of a very long behavior left out.
 */
function show(report, ms, checked) {
  reported = checked;
  const text = report.text;
  output.innerHTML = paintReport(text);
  output.scrollTop = 0;
  const kind = report.outcome?.kind;
  const states = `${count(report.distinct)} distinct state${report.distinct === 1 ? '' : 's'}`;
  if (kind === 'ok') say(`✓ ${report.model}: ok · ${states} · depth ${report.depth} · ${seconds(ms)}`, 'ok');
  else if (kind === 'error') say(`✗ ${firstLine(report.outcome.message)}`, 'fault');
  else say(`✗ ${headline(report)} · ${states} · ${seconds(ms)}`, 'fault');
  // Where the report is under the spec, bring it into view.
  if (matchMedia('(max-width: 860px)').matches) document.querySelector('.report').scrollIntoView({ behavior: 'smooth' });
  const at = /-->\s+(.+?):(\d+):(\d+)/.exec(text);
  mark(at && at[1] === current.file && checked === source.value ? Number(at[2]) : null);
}

function headline({ outcome }) {
  switch (outcome.kind) {
    case 'invariant': return `invariant ${outcome.name} is violated`;
    case 'step_property': return `step property ${outcome.name} is violated`;
    case 'property': return `temporal property ${outcome.name} is violated`;
    case 'assumption': return `assumption ${outcome.name} is false`;
    case 'deadlock': return 'deadlock';
    default: return outcome.kind;
  }
}

/** A report's text, highlighted as the landing page's terminals are, with its locations as links. */
function paintReport(text) {
  return text
    .split('\n')
    .map((line) => {
      const e = esc(line);
      const loc = /^(\s*)--> (.+?):(\d+):(\d+)$/.exec(line);
      if (loc)
        return `<span class="d">${esc(loc[1])}--> </span><a class="loc" href="#" data-line="${loc[3]}" data-column="${loc[4]}">${esc(`${loc[2]}:${loc[3]}:${loc[4]}`)}</a>`;
      if (line.startsWith('error:')) return `<span class="e">error:</span><b>${esc(line.slice(6))}</b>`;
      if (line.startsWith('warning:')) return `<span class="w">warning:</span>${esc(line.slice(8))}`;
      if (line.startsWith('🖖 "')) return `<span class="q">${e}</span>`;
      if (line.includes(' 🖖')) return `<span class="ok">${e}</span>`;
      if (/^\s*(\||[0-9]+ \|)/.test(line) || /^\s+\^+$/.test(line)) return `<span class="d">${e}</span>`;
      if (line.startsWith('  … ')) return `<span class="n">${e}</span>`;
      if (/^\s+[0-9]+ {2}\S/.test(line) || /^\s+back to /.test(line)) return `<span class="st">${e}</span>`;
      return e;
    })
    .join('\n');
}

output.addEventListener('click', (event) => {
  const link = event.target.closest('a.loc');
  if (!link) return;
  event.preventDefault();
  if (reported !== source.value) {
    if (!running) say('Source changed; check again before jumping to this location.');
    return;
  }
  jump(Number(link.dataset.line), Number(link.dataset.column));
});

// ── The editor ──────────────────────────────────────────────────────────────────────────────

const KEYWORDS =
  /\b(use|const|type|enum|struct|actor|trait|impl|fn|action|spec|test|model|let|require|invariant|any|all|exists|choose|random|as|in|if|else|match|receive|send|send_all|for|self|Self|true|false|via|where|extends|expect)\b/g;

const BUILTINS = new Set([
  'always', 'eventually', 'leads_to', 'weakly_fair', 'strongly_fair',
  'possibly', 'possibly_next', 'possibly_fair', 'inevitably', 'potentially_always',
  'once', 'historically', 'since', 'previously', 'weak_previously', 'prev_distinct',
  'within', 'almost_surely', 'positively', 'enabled', 'one_of', 'subsets', 'maps',
  'Some', 'None', 'Ok', 'Err',
]);

const TYPES = new Set([
  'Int', 'Nat', 'Bool', 'String', 'Char', 'Rational', 'Set', 'Map', 'Seq',
  'Option', 'Result', 'Temporal', 'Fairness',
  'u8', 'u16', 'u32', 'u64', 'i8', 'i16', 'i32', 'i64',
  'f8', 'f16', 'f32', 'f64',
]);

const KW_SET = new Set([
  'use', 'const', 'type', 'enum', 'struct', 'actor', 'trait', 'impl', 'fn', 'action',
  'spec', 'test', 'model', 'let', 'require', 'invariant', 'any', 'all', 'exists',
  'choose', 'random', 'as', 'in', 'if', 'else', 'match', 'receive', 'send', 'send_all',
  'for', 'self', 'Self', 'true', 'false', 'via', 'where', 'extends', 'expect',
]);

const SPOCK_OPS = ['==>', '..=', '::', '->', '..', '==', '!=', '<=', '>=', '&&', '||', '?'];

function paintSpockLine(line) {
  let out = '';
  let i = 0;
  let prev = '';
  while (i < line.length) {
    const ch = line[i];
    if (ch === '/' && line[i + 1] === '/') {
      out += `<span class="c">${esc(line.slice(i))}</span>`;
      break;
    }
    if (ch === '"' || ch === "'") {
      let j = i + 1;
      while (j < line.length) {
        if (line[j] === '\\') { j += 2; continue; }
        if (line[j] === ch) { j++; break; }
        j++;
      }
      out += `<span class="s">${esc(line.slice(i, j))}</span>`;
      prev = '';
      i = j;
      continue;
    }
    if (ch === '#' && /[A-Za-z_]/.test(line[i + 1] ?? '')) {
      let j = i + 2;
      while (j < line.length && /[A-Za-z0-9_]/.test(line[j])) j++;
      out += `<span class="g">${esc(line.slice(i, j))}</span>`;
      prev = '';
      i = j;
      continue;
    }
    if (ch >= '0' && ch <= '9') {
      let j = i;
      if (ch === '0' && (line[j + 1] === 'x' || line[j + 1] === 'X' || line[j + 1] === 'b' || line[j + 1] === 'B')) {
        j += 2;
        while (j < line.length && /[0-9a-fA-F_]/.test(line[j])) j++;
      } else {
        while (j < line.length && ((line[j] >= '0' && line[j] <= '9') || line[j] === '_')) j++;
        if (line[j] === '.' && line[j + 1] !== '.' && line[j + 1] >= '0' && line[j + 1] <= '9') {
          j++;
          while (j < line.length && ((line[j] >= '0' && line[j] <= '9') || line[j] === '_')) j++;
        }
      }
      if (j < line.length && /[A-Za-z_]/.test(line[j])) {
        let k = j;
        while (k < line.length && /[A-Za-z0-9_]/.test(line[k])) k++;
        if (/^(?:[ui](?:8|16|32|64)|f(?:8|16|32|64)|r)$/.test(line.slice(j, k))) j = k;
      }
      out += `<span class="n">${esc(line.slice(i, j))}</span>`;
      prev = '';
      i = j;
      continue;
    }
    if (/[A-Za-z_]/.test(ch)) {
      let j = i + 1;
      while (j < line.length && /[A-Za-z0-9_]/.test(line[j])) j++;
      const word = line.slice(i, j);
      let k = j;
      while (k < line.length && (line[k] === ' ' || line[k] === '\t')) k++;
      if (KW_SET.has(word)) out += `<span class="k">${esc(word)}</span>`;
      else if (BUILTINS.has(word)) out += `<span class="b">${esc(word)}</span>`;
      else if (TYPES.has(word) || (word[0] >= 'A' && word[0] <= 'Z' && word.length > 1)) out += `<span class="t">${esc(word)}</span>`;
      else if (prev === 'fn' || prev === 'action' || prev === 'invariant' || line[k] === '(') out += `<span class="f">${esc(word)}</span>`;
      else out += esc(word);
      prev = word;
      i = j;
      continue;
    }
    const op = SPOCK_OPS.find((o) => line.startsWith(o, i));
    if (op) {
      out += `<span class="o">${esc(op)}</span>`;
      prev = '';
      i += op.length;
      continue;
    }
    out += esc(ch);
    if (ch !== ' ' && ch !== '\t') prev = '';
    i++;
  }
  return out;
}

/** The line spock pointed at, marked until the spec changes. */
let marked = null;
let revision = 0;
let needsFormat = false;
let composing = false;
let applyingFormat = false;
let formatRequest = 0;
let manualFormats = 0;
const formatSource = createFormatter(compiled);

async function formatEditor({ manual = false } = {}) {
  if (composing || (!manual && !needsFormat)) return;
  const text = source.value;
  const version = revision;
  const request = ++formatRequest;
  if (manual) {
    manualFormats++;
    formatButton.setAttribute('aria-busy', 'true');
  }
  try {
    const formatted = await formatSource(text);
    // A reply belongs to one buffer revision. Returning to the editor while an automatic
    // request runs also cancels its edit, so typing and selection never race its reply.
    if (composing || request !== formatRequest || revision !== version || source.value !== text) return;
    if (!manual && document.activeElement === source) return;
    applyingFormat = true;
    // Safari does not focus buttons on click; an explicit Format still returns to the editor.
    const focusEditor = manual && [source, formatButton, document.body].includes(document.activeElement);
    try { applyFormat(source, formatted, focusEditor); }
    finally { applyingFormat = false; }
    needsFormat = false;
    scrolled();
    if (manual) {
      if (focusEditor) source.focus({ preventScroll: true });
      formatStatus.textContent = formatted === text ? 'Already formatted' : 'Formatted';
    }
  } catch (error) {
    // Incomplete syntax is normal while editing. Only an explicit Format asks for feedback.
    if (manual && revision === version && request === formatRequest) {
      formatStatus.textContent = `Cannot format: ${firstLine(error.message)}`;
    }
  } finally {
    if (manual && --manualFormats === 0) formatButton.removeAttribute('aria-busy');
  }
}

source.addEventListener('compositionstart', () => { composing = true; });
source.addEventListener('compositionend', () => { composing = false; });
source.addEventListener('blur', () => {
  if (!applyingFormat) void formatEditor();
});
formatButton.addEventListener('click', () => { void formatEditor({ manual: true }); });

const HIGHLIGHT_MAX_CHARS = 65536;
const HIGHLIGHT_MAX_LINES = 2000;

function repaint() {
  const text = source.value;
  const lines = text.split('\n');
  const highlight = text.length <= HIGHLIGHT_MAX_CHARS && lines.length <= HIGHLIGHT_MAX_LINES;
  paint.innerHTML =
    lines
      .map((line, i) => {
        const html = highlight ? paintSpockLine(line) : esc(line);
        return i + 1 === marked ? `<span class="hit">${html || ' '}</span>` : html;
      })
      .join('\n') + '\n';
  let numbers = '';
  for (let i = 1; i <= lines.length; i++) numbers += i === marked ? `<b>${i}</b>\n` : `${i}\n`;
  gutter.innerHTML = numbers;
  scrolled();
}

function scrolled() {
  paintPre.scrollTop = source.scrollTop;
  paintPre.scrollLeft = source.scrollLeft;
  gutter.scrollTop = source.scrollTop;
}

function mark(line) {
  marked = line;
  repaint();
}

function jump(line, column) {
  const lines = source.value.split('\n');
  let at = 0;
  for (let i = 0; i < line - 1 && i < lines.length; i++) at += lines[i].length + 1;
  at += Math.max(0, column - 1);
  source.focus();
  source.setSelectionRange(at, at);
  const height = parseFloat(getComputedStyle(source).lineHeight) || 20;
  source.scrollTop = Math.max(0, (line - 1) * height - source.clientHeight / 3);
  scrolled();
}

/** Types `text` at the caret, keeping the editor's undo history where the browser can. */
function type(text) {
  if (!document.execCommand('insertText', false, text)) {
    source.setRangeText(text, source.selectionStart, source.selectionEnd, 'end');
    source.dispatchEvent(new Event('input'));
  }
}

/** After Escape, Tab leaves the editor instead of indenting, as in other code editors. */
let escaped = false;

function formatHistory(event, redo) {
  applyingFormat = true;
  try {
    if (!undoFormat(source, redo)) return false;
    event.preventDefault();
    scrolled();
    return true;
  } finally { applyingFormat = false; }
}

source.addEventListener('beforeinput', (event) => {
  if (composing || event.isComposing) return;
  if (event.inputType === 'historyUndo' || event.inputType === 'historyRedo') {
    formatHistory(event, event.inputType === 'historyRedo');
  }
});

source.addEventListener('keydown', (event) => {
  if (composing || event.isComposing) return;
  if ((event.metaKey || event.ctrlKey) && !event.altKey && event.key.toLowerCase() === 'z') {
    if (formatHistory(event, event.shiftKey)) return;
  }
  if (event.key === 'Escape') {
    escaped = true;
    return;
  }
  if (event.key === 'Tab' && !escaped && !event.metaKey && !event.ctrlKey && !event.altKey) {
    event.preventDefault();
    indent(event.shiftKey);
  } else if (event.key === 'Enter' && !event.metaKey && !event.ctrlKey && !event.shiftKey && !event.altKey) {
    event.preventDefault();
    const before = source.value.slice(0, source.selectionStart);
    const line = before.slice(before.lastIndexOf('\n') + 1);
    const lead = /^\s*/.exec(line)[0];
    type(`\n${lead}${/[{([]\s*$/.test(line) ? '    ' : ''}`);
  }
  escaped = false;
});

/** Indents the lines of the selection by four spaces, or at a caret types them; with Shift, dedents. */
function indent(out) {
  const { selectionStart: from, selectionEnd: to, value: text } = source;
  if (!out && from === to) return type('    ');
  const first = text.lastIndexOf('\n', from - 1) + 1;
  const last = to > from && text[to - 1] === '\n' ? to - 1 : to;
  const block = text.slice(first, last);
  const changed = block
    .split('\n')
    .map((l) => (out ? l.replace(/^ {1,4}/, '') : `    ${l}`))
    .join('\n');
  source.setSelectionRange(first, last);
  type(changed);
  source.setSelectionRange(first, first + changed.length);
}

source.addEventListener('scroll', scrolled);

let edited = 0;
source.addEventListener('input', () => {
  revision++;
  if (!applyingFormat) forgetFormatUndo(source);
  needsFormat = true;
  formatStatus.textContent = '';
  // The link in the address is of the spec before this edit: a reload would bring that back
  // over the draft. Without it, a reload brings the draft.
  if (location.hash.length > 1) history.replaceState(null, '', location.pathname);
  marked = null;
  repaint();
  clearTimeout(edited);
  edited = setTimeout(() => {
    models();
    save();
  }, 250);
});

// ── Examples, models, drafts and links ──────────────────────────────────────────────────────

/** Fills the model picker from the spec's `model` items, keeping the choice where it can. */
function models(prefer) {
  const names = [...source.value.matchAll(/^[ \t]*model[ \t]+([A-Za-z_][A-Za-z0-9_]*)/gm)].map((m) => m[1]);
  const keep = prefer ?? modelSelect.value;
  modelSelect.replaceChildren(
    ...(names.length ? names : ['']).map((name) => {
      const option = document.createElement('option');
      option.value = name;
      option.textContent = name || 'no model';
      return option;
    }),
  );
  modelSelect.disabled = names.length === 0;
  modelSelect.value = names.includes(keep) ? keep : names.includes(current.example?.model) ? current.example.model : names[0] ?? '';
}

function load({ text, file, model, example }) {
  // A check under way is of the spec this replaces: its report would land under the new one.
  if (running) stop(false);
  current = { file, example };
  forgetFormatUndo(source);
  revision++;
  needsFormat = false;
  formatStatus.textContent = '';
  source.value = text;
  source.scrollTop = 0;
  source.scrollLeft = 0;
  fileName.textContent = file;
  blurb.textContent = example?.blurb ?? '';
  exampleSelect.value = example?.id ?? '';
  linked = null;
  marked = null;
  repaint();
  models(model);
}

/**
 * Whether the editor holds a spec that is nowhere else: not an example's text, nor a link's.
 * Replacing one asks first.
 */
function unsaved() {
  const text = source.value;
  return text.trim() !== '' && text !== linked && !EXAMPLES.some((e) => e.source === text);
}

exampleSelect.addEventListener('change', () => {
  const example = EXAMPLES.find((e) => e.id === exampleSelect.value);
  if (!example || (unsaved() && !confirm(`Replace your spec with the ${example.title} example?`))) {
    exampleSelect.value = current.example?.id ?? '';
    return;
  }
  load({ text: example.source, file: example.file, model: example.model, example });
  save();
  history.replaceState(null, '', location.pathname);
  output.innerHTML = '';
  if (!running) say(`${example.title}. ${MAC ? '⌘' : 'Ctrl'} ↵ checks ${example.model}.`);
});

modelSelect.addEventListener('change', save);

function save() {
  try {
    localStorage.setItem(
      DRAFT,
      JSON.stringify({ text: source.value, file: current.file, model: modelSelect.value, example: current.example?.id }),
    );
  } catch {
    // Private windows may refuse storage; the draft is a convenience.
  }
}

/** The draft stored under `key`, if there is one. */
function stored(key) {
  try {
    const draft = JSON.parse(localStorage.getItem(key) ?? 'null');
    return draft && typeof draft.text === 'string' ? draft : null;
  } catch {
    return null;
  }
}

/** Puts a stored draft in the editor. */
function openDraft(draft) {
  const example = EXAMPLES.find((e) => e.id === draft.example);
  const file = /^[\w.-]{1,64}\.spock$/.test(draft.file ?? '') ? draft.file : 'spec.spock';
  load({ text: draft.text, file, model: draft.model, example });
}

function restore() {
  const draft = stored(DRAFT);
  if (draft) openDraft(draft);
  return draft !== null;
}

/**
 * Keeps the stored draft that a link's spec, now in the editor, is about to take the place of:
 * the first edit of the link's spec saves over it. Not one that is an example's text or the
 * link's own, which lose nothing.
 */
function keep() {
  const draft = stored(DRAFT);
  if (!draft || draft.text.trim() === '' || draft.text === source.value) return;
  if (EXAMPLES.some((e) => e.source === draft.text)) return;
  try {
    localStorage.setItem(KEPT, JSON.stringify(draft));
  } catch {
    // As in save.
  }
}

keptButton.addEventListener('click', () => {
  const draft = stored(KEPT);
  if (draft && unsaved() && !confirm('Replace this spec with your draft?')) return;
  keptButton.hidden = true;
  if (!draft) return;
  openDraft(draft);
  blurb.textContent = 'Your draft.';
  try {
    localStorage.removeItem(KEPT);
  } catch {
    // As in save.
  }
  save();
  history.replaceState(null, '', location.pathname);
  output.innerHTML = '';
  if (!running) say(`Your draft. ${MAC ? '⌘' : 'Ctrl'} ↵ checks ${modelSelect.value || 'it'}.`);
});

/**
 * A link to the spec as it is: an example by name, or the text compressed into the hash. None
 * for a spec bigger than a link carries.
 */
async function link() {
  const params = new URLSearchParams();
  const example = current.example;
  if (example && source.value === example.source) params.set('example', example.id);
  else {
    const packed = await pack(source.value);
    if (packed === null) return null;
    params.set('file', current.file);
    params.set('spec', packed);
  }
  if (modelSelect.value && modelSelect.value !== example?.model) params.set('model', modelSelect.value);
  return `${location.origin}${location.pathname}#${params}`;
}

async function fromLink() {
  const params = new URLSearchParams(location.hash.slice(1));
  const example = EXAMPLES.find((e) => e.id === params.get('example'));
  if (example) {
    load({ text: example.source, file: example.file, model: params.get('model') ?? example.model, example });
    return true;
  }
  const spec = params.get('spec');
  if (!spec) return false;
  try {
    const text = await unpack(spec);
    const file = /^[\w.-]{1,64}\.spock$/.test(params.get('file') ?? '') ? params.get('file') : 'spec.spock';
    load({ text, file, model: params.get('model') ?? undefined, example: null });
    linked = text;
    blurb.textContent = 'From a shared link.';
    return true;
  } catch {
    say('✗ That link’s spec couldn’t be read.', 'fault');
    return false;
  }
}

shareButton.addEventListener('click', async () => {
  await formatEditor();
  const version = revision;
  const url = await link();
  if (version !== revision) return;
  if (url === null) {
    shareButton.textContent = 'Too big to share';
    setTimeout(() => (shareButton.textContent = 'Share'), 2000);
    return;
  }
  history.replaceState(null, '', url);
  linked = source.value;
  let copied = false;
  try {
    await navigator.clipboard.writeText(url);
    copied = true;
  } catch {
    // The address bar has the link either way.
  }
  shareButton.textContent = copied ? 'Link copied' : 'Link in address bar';
  setTimeout(() => (shareButton.textContent = 'Share'), 2000);
});

// Another link opened in this tab: its spec replaces this one, and this one's report goes.
window.addEventListener('hashchange', async () => {
  if (location.hash.length < 2) return;
  if (unsaved() && !confirm('Replace your spec with the one from the link?')) {
    // The address would name a spec the editor doesn't hold.
    history.replaceState(null, '', location.pathname);
    return;
  }
  if (!(await fromLink())) return;
  output.innerHTML = '';
  if (!running) say(`Loaded from the link. ${MAC ? '⌘' : 'Ctrl'} ↵ checks ${modelSelect.value || 'it'}.`);
});

// ── Keys and start ──────────────────────────────────────────────────────────────────────────

runButton.addEventListener('click', check);
cancelButton.addEventListener('click', () => stop());
document.addEventListener('keydown', (event) => {
  if (composing || event.isComposing) return;
  if (event.code === 'KeyF' && event.altKey && event.shiftKey && !event.metaKey && !event.ctrlKey) {
    event.preventDefault();
    void formatEditor({ manual: true });
  } else if (event.key === 'Enter' && (event.metaKey || event.ctrlKey)) {
    event.preventDefault();
    if (!runButton.disabled) check();
  } else if (event.key === 'Escape' && running) {
    event.preventDefault();
    stop();
  }
});

function say(text, tone = '') {
  said.textContent = text;
  clock.textContent = '';
  status.className = tone;
}

const count = (n) => Number(n).toLocaleString('en-US');
const seconds = (ms) => (ms < 1000 ? `${Math.round(ms)} ms` : `${(ms / 1000).toFixed(ms < 10_000 ? 2 : 1)} s`);
const firstLine = (s) => String(s).split('\n')[0];

function esc(s) {
  return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
}

if (await fromLink()) keep();
else if (!restore()) {
  repaint();
  models(EXAMPLES[0].model);
}
keptButton.hidden = stored(KEPT) === null;

fetch('/try/pkg/build.json')
  .then((r) => (r.ok ? r.json() : null))
  .then((build) => {
    if (!build?.version) return;
    document.title = `spock ${build.version} playground`;
    const version = $('version');
    if (version) version.textContent = `spock ${build.version}`;
  })
  .catch(() => {});
