import { describe, expect, test } from 'bun:test';
import { applyFormat, createFormatter, forgetFormatUndo, formatEdit, undoFormat } from '../public/try/format.js';

const turn = () => new Promise((resolve) => setTimeout(resolve, 0));

class Worker {
  messages = [];
  terminated = false;
  postMessage(message) {
    this.messages.push(message);
    if (message.type === 'init') queueMicrotask(() => this.reply({ type: 'ready' }));
  }
  reply(data) { this.onmessage({ data }); }
  terminate() { this.terminated = true; }
}

function setup(timeout = 1000) {
  const workers = [];
  const format = createFormatter(Promise.resolve(null), () => {
    const worker = new Worker();
    workers.push(worker);
    return worker;
  }, timeout);
  return { format, workers };
}

describe('playground formatter', () => {
  test('uses an independent authoring Worker and coalesces duplicate source requests', async () => {
    const { format, workers } = setup();
    const first = format('const A:Int=1;');
    expect(format('const A:Int=1;')).toBe(first);
    await turn();
    expect(workers.length).toBe(1);
    expect(workers[0].messages.map((m) => m.type)).toEqual(['init', 'format']);
    const request = workers[0].messages[1];
    workers[0].reply({ type: 'formatted', id: request.id, source: 'const A: Int = 1;\n' });
    expect(await first).toBe('const A: Int = 1;\n');
    expect(workers[0].terminated).toBe(false);
  });

  test('a syntax failure keeps the authoring instance usable', async () => {
    const { format, workers } = setup();
    const bad = format('fn {');
    const failure = bad.catch((error) => error);
    await turn();
    const worker = workers[0];
    worker.reply({ type: 'error', id: worker.messages[1].id, name: 'SpockError', message: 'expected a name' });
    expect(await failure).toMatchObject({ name: 'SpockError', message: 'expected a name' });
    const good = format('');
    await turn();
    worker.reply({ type: 'formatted', id: worker.messages[2].id, source: '' });
    expect(await good).toBe('');
    expect(workers.length).toBe(1);
  });

  test('a crash rejects pending work, then a fresh authoring Worker can answer', async () => {
    const { format, workers } = setup();
    const pending = format('old');
    const failure = pending.catch((error) => error);
    await turn();
    const old = workers[0];
    old.onerror({ preventDefault() {}, message: 'crashed' });
    expect((await failure).message).toBe('crashed');
    expect(old.terminated).toBe(true);
    const next = format('new');
    await turn();
    old.reply({ type: 'formatted', id: 2, source: 'stale' });
    const fresh = workers[1];
    fresh.reply({ type: 'formatted', id: fresh.messages[1].id, source: 'new\n' });
    expect(await next).toBe('new\n');
  });

  test('a stalled formatter is bounded and can be restarted without touching the checker', async () => {
    const { format, workers } = setup(20);
    await expect(format('stalled')).rejects.toThrow('Formatting timed out');
    expect(workers[0].terminated).toBe(true);
    const next = format('next');
    await turn();
    const worker = workers[1];
    worker.reply({ type: 'formatted', id: worker.messages[1].id, source: 'next\n' });
    expect(await next).toBe('next\n');
  });

  test('a format edit has its own undo/redo boundary and automatic formatting restores focus', () => {
    const doc = {};
    const control = { focus() { doc.activeElement = control; } };
    doc.activeElement = control;
    const editor = {
      value: 'const A:Int=1;', ownerDocument: doc,
      selectionStart: 8, selectionEnd: 8, selectionDirection: 'none',
      scrollTop: 42, scrollLeft: 3,
      focus() { doc.activeElement = editor; },
      blur() { doc.activeElement = null; },
      setSelectionRange(from, to, direction = 'none') {
        this.selectionStart = from; this.selectionEnd = to; this.selectionDirection = direction;
      },
      setRangeText(text, from, to) { this.value = this.value.slice(0, from) + text + this.value.slice(to); },
      dispatchEvent() {},
    };
    const formatted = 'const A: Int = 1;\n';
    expect(applyFormat(editor, formatted)).toBe(true);
    expect(editor.value).toBe(formatted);
    expect(doc.activeElement).toBe(control);
    expect(editor.scrollTop).toBe(42);
    expect(undoFormat(editor)).toBe(true);
    expect(editor.value).toBe('const A:Int=1;');
    expect(undoFormat(editor, true)).toBe(true);
    expect(editor.value).toBe(formatted);
    forgetFormatUndo(editor);
    expect(undoFormat(editor)).toBe(false);
  });

  test('the minimal edit retains unchanged prefixes, suffixes and valid selections', () => {
    const before = '// 🙂\nconst A:Int=1;\nconst B: Int = 2;\n';
    const after = '// 🙂\nconst A: Int = 1;\nconst B: Int = 2;\n';
    const edit = formatEdit(before, after);
    expect(before.slice(0, edit.from) + edit.text + before.slice(edit.to)).toBe(after);
    expect(edit.map(3)).toBe(3);
    expect(edit.map(before.indexOf('const B'))).toBe(after.indexOf('const B'));
    expect(edit.map(before.length)).toBe(after.length);
    for (let offset = 0; offset <= before.length; offset++) {
      expect(edit.map(offset)).toBeGreaterThanOrEqual(0);
      expect(edit.map(offset)).toBeLessThanOrEqual(after.length);
    }
  });
});
