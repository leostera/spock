// Authoring gets its own Worker: a long model check cannot hold formatting in its queue.
// Both Workers share the page's compiled WebAssembly.Module, never an instance or memory.
export function createFormatter(compiled, makeWorker = () => new Worker('/try/worker.js', { type: 'module' }), timeout = 10_000) {
  let active = null;
  let nextId = 1;

  function start() {
    const worker = makeWorker();
    let resolveReady;
    let rejectReady;
    const ready = new Promise((resolve, reject) => { resolveReady = resolve; rejectReady = reject; });
    ready.catch(() => {});
    const state = { worker, ready, pending: new Map(), sources: new Map() };
    active = state;
    worker.onmessage = ({ data }) => {
      if (active !== state) return;
      if (data.type === 'ready') return resolveReady();
      if (data.type === 'failed') return fail(new Error(data.message));
      const pending = state.pending.get(data.id);
      if (!pending) return;
      state.pending.delete(data.id);
      state.sources.delete(pending.source);
      clearTimeout(pending.timer);
      if (data.type === 'formatted' && typeof data.source === 'string') pending.resolve(data.source);
      else {
        const error = new Error(data.message || 'The formatter returned no source.');
        error.name = data.name || 'Error';
        pending.reject(error);
      }
    };
    worker.onerror = (event) => {
      event.preventDefault();
      fail(new Error(event.message || 'The formatting Worker stopped.'));
    };
    function fail(error) {
      if (active !== state) return;
      active = null;
      worker.terminate();
      rejectReady(error);
      for (const pending of state.pending.values()) {
        clearTimeout(pending.timer);
        pending.reject(error);
      }
      state.pending.clear();
      state.sources.clear();
    }
    state.fail = fail;
    compiled.then((module) => {
      if (active !== state) return;
      try { worker.postMessage({ type: 'init', module }); }
      catch {
        try { worker.postMessage({ type: 'init', module: null }); }
        catch (error) { fail(error); }
      }
    }, fail);
    return state;
  }

  return function format(source) {
    const state = active ?? start();
    if (state.sources.has(source)) return state.sources.get(source);
    const id = nextId++;
    const result = new Promise((resolve, reject) => {
      const timer = setTimeout(() => state.fail(new Error('Formatting timed out. Try Format again.')), timeout);
      state.pending.set(id, { source, resolve, reject, timer });
      state.ready.then(() => {
        if (active !== state || !state.pending.has(id)) return;
        try { state.worker.postMessage({ type: 'format', id, source }); }
        catch (error) { state.fail(error); }
      }, () => {});
    });
    state.sources.set(source, result);
    return result;
  };
}

/** The smallest single replacement, keeping unchanged text outside the edit. */
export function formatEdit(before, after) {
  let from = 0;
  while (from < before.length && from < after.length && before[from] === after[from]) from++;
  let to = before.length;
  let end = after.length;
  while (to > from && end > from && before[to - 1] === after[end - 1]) { to--; end--; }
  const text = after.slice(from, end);
  const map = (offset) => offset <= from ? offset : offset >= to ? offset + end - to : from + Math.min(offset - from, text.length);
  return { from, to, text, map };
}

// Native textarea undo can merge typing and insertText in WebKit. Keep an explicit format
// boundary until the next non-format input, without replacing the editor's ordinary history.
const undo = new WeakMap();

export function forgetFormatUndo(editor) { undo.delete(editor); }

export function undoFormat(editor, redo = false) {
  const entry = undo.get(editor);
  if (!entry || entry.formatted === redo) return false;
  const expected = entry.formatted ? entry.after : entry.before;
  if (editor.value !== expected) { undo.delete(editor); return false; }
  const text = redo ? entry.after : entry.before;
  const selection = redo ? entry.formattedSelection : entry.selection;
  const scroll = [editor.scrollTop, editor.scrollLeft];
  editor.setRangeText(text, 0, editor.value.length, 'preserve');
  editor.setSelectionRange(...selection);
  editor.scrollTop = scroll[0];
  editor.scrollLeft = scroll[1];
  entry.formatted = redo;
  editor.dispatchEvent(new Event('input', { bubbles: true }));
  return true;
}

/** Apply one format edit. Automatic formatting restores the clicked control. */
export function applyFormat(editor, after, focusEditor = false) {
  const before = editor.value;
  if (before === after) return false;
  const { from, to, text, map } = formatEdit(before, after);
  const doc = editor.ownerDocument;
  const focused = doc.activeElement;
  const originalSelection = [editor.selectionStart, editor.selectionEnd, editor.selectionDirection];
  const selection = [map(editor.selectionStart), map(editor.selectionEnd), editor.selectionDirection];
  const scroll = [editor.scrollTop, editor.scrollLeft];
  editor.focus({ preventScroll: true });
  editor.setSelectionRange(from, to);
  let inserted = false;
  try { inserted = typeof doc.execCommand === 'function' && doc.execCommand('insertText', false, text); }
  catch { /* Fall back where the browser no longer supports undoable textarea edits. */ }
  if (!inserted) editor.setRangeText(text, from, to, 'end');
  editor.setSelectionRange(...selection);
  editor.scrollTop = scroll[0];
  editor.scrollLeft = scroll[1];
  if (!focusEditor && focused !== editor) {
    focused?.focus({ preventScroll: true });
    if (doc.activeElement === editor) editor.blur();
  }
  undo.set(editor, { before, after, selection: originalSelection, formattedSelection: selection, formatted: true });
  editor.dispatchEvent(new Event('input', { bubbles: true }));
  return true;
}
