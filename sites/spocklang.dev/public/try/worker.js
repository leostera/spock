// The playground's checker: spock's wasm build, in a module Worker so a long check never
// blocks the page and Cancel can end it by terminating the Worker. The page compiles the
// module once and sends it with `init`; a Worker that gets none fetches it itself.
//
//   page → worker  { type: 'init', module: WebAssembly.Module | null }
//   worker → page  { type: 'ready' } or { type: 'failed', message }
//   page → worker  { type: 'format', id, source }
//   worker → page  { type: 'formatted', id, source } or { type: 'error', id, name, message }
//   page → worker  { type: 'check', id, source, options }
//   worker → page  { type: 'report', id, report, ms } or { type: 'error', id, name, message, ms }
//
// The report posted is report.js's `brief`: the verdict, the counts and the clipped text. The
// trace as JSON stays here.
import init, { check, format, initSync } from './pkg/spock.js';
import { brief } from './report.js';

self.onmessage = async ({ data }) => {
  if (data.type === 'init') {
    try {
      if (data.module) initSync({ module: data.module });
      else await init({ module_or_path: new URL('./pkg/spock_wasm_bg.wasm', import.meta.url) });
      self.postMessage({ type: 'ready' });
    } catch (error) {
      self.postMessage({ type: 'failed', message: String(error?.message ?? error) });
    }
    return;
  }
  if (data.type !== 'check' && data.type !== 'format') return;
  const started = performance.now();
  try {
    if (data.type === 'format') {
      self.postMessage({ type: 'formatted', id: data.id, source: format(data.source) });
      return;
    }
    const report = brief(check(data.source, { ...data.options, text: true }));
    self.postMessage({ type: 'report', id: data.id, report, ms: performance.now() - started });
  } catch (error) {
    self.postMessage({
      type: 'error',
      id: data.id,
      name: String(error?.name ?? 'Error'),
      message: String(error?.message ?? error),
      ms: performance.now() - started,
    });
  }
};

