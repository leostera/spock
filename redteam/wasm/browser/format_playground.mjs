#!/usr/bin/env node
// Real playground formatting in a browser, with the production Worker and wasm module.
// Build crates/spock_wasm and copy pkg into the site's public/try/pkg first.
// Usage: PLAYWRIGHT_CORE=/path/to/playwright-core node format_playground.mjs [chromium|webkit]
import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import { createRequire } from 'node:module';
import { mkdirSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { once } from 'node:events';

const require = createRequire(import.meta.url);
const engines = require(process.env.PLAYWRIGHT_CORE || 'playwright-core');
const root = resolve(dirname(fileURLToPath(import.meta.url)), '../../..');
const site = resolve(root, 'sites/spocklang.dev');
const server = spawn('bun', ['--eval', `
  const { handle } = await import(${JSON.stringify(pathToFileURL(resolve(site, 'src/worker.ts')).href)});
  const base = ${JSON.stringify(resolve(site, 'public'))};
  const server = Bun.serve({ hostname: '127.0.0.1', port: 0, async fetch(request) {
    const page = handle(request);
    if (page) return page;
    const path = new URL(request.url).pathname;
    if (path.includes('..')) return new Response('', {status:400});
    const file = Bun.file(base + path);
    return await file.exists() ? new Response(file) : new Response('', {status:404});
  }});
  console.log(server.port);
`], { stdio: ['ignore', 'pipe', 'pipe'] });
let stderr = '';
server.stderr.on('data', (chunk) => { stderr += chunk; });
let browser;
try {
  const [chunk] = await Promise.race([
    once(server.stdout, 'data'),
    once(server, 'exit').then(() => { throw new Error(stderr); }),
  ]);
  const port = Number(String(chunk).trim());
  assert.ok(port > 0, stderr);
  const engine = process.argv[2] || 'chromium';
  browser = await engines[engine].launch({ headless: true });
  const page = await browser.newPage({ viewport: { width: 1200, height: 800 } });
  await page.addInitScript(() => {
    window.sent = [];
    window.workers = [];
    window.formatDelay = 0;
    window.reportDelay = 0;
    const Native = window.Worker;
    window.Worker = class extends Native {
      constructor(...args) { super(...args); this.workerId = window.workers.length; window.workers.push({ terminated: false }); }
      postMessage(data) { window.sent.push({ worker: this.workerId, type: data.type }); super.postMessage(data); }
      terminate() { window.workers[this.workerId].terminated = true; super.terminate(); }
      set onmessage(handler) {
        super.onmessage = (event) => {
          const delay = event.data.type === 'formatted' ? window.formatDelay : event.data.type === 'report' ? window.reportDelay : 0;
          if (delay) setTimeout(() => handler(event), delay);
          else handler(event);
        };
      }
    };
  });
  await page.goto(`http://127.0.0.1:${port}/try`);
  await page.waitForFunction(() => !document.getElementById('run').disabled);
  const editor = page.locator('#source');
  const raw = 'const A:Int=1;const B:Int=2;type Phase=|Idle|Busy;fn pick(x:Bool)->Int{if x{A}else{B}}';
  const cli = spawnSync(process.env.SPOCK_BIN || 'spock', ['fmt', '-'], { input: raw, encoding: 'utf8' });
  assert.equal(cli.status, 0, cli.stderr);
  const formatted = cli.stdout;
  await editor.fill(raw);
  await page.locator('#limit').focus();
  await page.waitForFunction((text) => document.getElementById('source').value === text, formatted);
  assert.equal(await page.evaluate(() => document.activeElement.id), 'limit', 'autoformat must not steal focus');
  assert.equal(await page.evaluate(() => window.sent.filter((m) => m.type === 'check').length), 0, 'formatting must not check models');
  assert.equal(await page.evaluate(() => window.workers.length), 2, 'formatting is independent of the checker Worker');
  await page.waitForFunction((text) => JSON.parse(localStorage.getItem('spock-try-draft'))?.text === text, formatted);

  await editor.fill(raw);
  await page.locator('#format').click();
  await page.waitForFunction((text) => document.getElementById('source').value === text, formatted);
  assert.equal(await page.evaluate(() => document.activeElement.id), 'source');
  await editor.press('ControlOrMeta+z');
  await page.waitForFunction((text) => document.getElementById('source').value === text, raw);
  assert.equal(await editor.inputValue(), raw, 'one undo restores the source before formatting');
  await page.waitForTimeout(300);
  assert.equal(await editor.inputValue(), raw, 'typing or undo does not immediately reformat');
  await editor.press('ControlOrMeta+Shift+z');
  await page.waitForFunction((text) => document.getElementById('source').value === text, formatted);
  await editor.press('ControlOrMeta+z');
  await page.waitForFunction((text) => document.getElementById('source').value === text, raw);
  await editor.press('Alt+Shift+f');
  await page.waitForFunction((text) => document.getElementById('source').value === text, formatted);

  const incomplete = 'fn incomplete(';
  await editor.fill(incomplete);
  await page.locator('#limit').focus();
  await page.waitForTimeout(120);
  assert.equal(await editor.inputValue(), incomplete);
  assert.equal(await page.locator('#format-status').textContent(), '');
  await page.locator('#format').click();
  await page.waitForFunction(() => document.getElementById('format-status').textContent.startsWith('Cannot format:'));
  assert.equal(await editor.inputValue(), incomplete);

  await page.evaluate(() => { window.formatDelay = 180; });
  const count = await page.evaluate(() => window.sent.length);
  await editor.fill('const Old:Int=1;');
  await page.locator('#limit').focus();
  await page.waitForFunction((count) => window.sent.slice(count).some((m) => m.type === 'format'), count);
  await editor.fill('const New:Int=2;');
  await editor.fill('const Old:Int=1;');
  await page.waitForTimeout(250);
  assert.equal(await editor.inputValue(), 'const Old:Int=1;', 'a stale format cannot overwrite newer edits, even an A-to-B-to-A edit');
  assert.equal(await page.evaluate(() => document.activeElement.id), 'source');
  const pendingCount = await page.evaluate(() => window.sent.length);
  await editor.fill(raw);
  await editor.press('Alt+Shift+f');
  await page.waitForFunction((count) => window.sent.slice(count).some((m) => m.type === 'format'), pendingCount);
  await editor.evaluate((element) => element.dispatchEvent(new CompositionEvent('compositionstart')));
  await page.waitForTimeout(250);
  assert.equal(await editor.inputValue(), raw, 'a pending request cannot rewrite IME composition');
  await editor.evaluate((element) => element.dispatchEvent(new CompositionEvent('compositionend')));
  await page.evaluate(() => { window.formatDelay = 0; });
  await page.locator('#share').click();
  await page.waitForFunction(() => location.hash.includes('spec='));
  const shared = await page.evaluate(async () => {
    const { unpack } = await import('/try/link.js');
    return unpack(new URLSearchParams(location.hash.slice(1)).get('spec'));
  });
  assert.equal(shared, formatted, 'Share reproduces the formatted draft, not a stale pre-format snapshot');

  const model = 'struct State{x:0..=1}impl State{action init()->State{State{x:0}}action next(self)->State{Self{x:1-self.x}}fn safe(self)->Bool{self.x<=1}}model m{init=State::init;next=State::next;invariants=[State::safe];}';
  await editor.fill(model);
  await page.waitForTimeout(300);
  await page.evaluate(() => { window.reportDelay = 1000; });
  await editor.press('ControlOrMeta+Enter');
  await page.waitForFunction(() => !document.getElementById('cancel').hidden);
  await page.locator('#limit').focus();
  await page.waitForFunction(() => document.getElementById('source').value.includes('struct State {\n'));
  assert.equal(await page.locator('#cancel').isVisible(), true, 'formatting must not cancel a check');
  const authoring = await page.evaluate(() => window.sent.find((m) => m.type === 'format').worker);
  await page.locator('#cancel').click();
  assert.equal(await page.evaluate((id) => window.workers[id].terminated, authoring), false, 'cancelling a check leaves formatting alive');
  await page.waitForTimeout(1100);
  assert.equal(await page.locator('#cancel').isVisible(), false);

  await page.setViewportSize({ width: 390, height: 844 });
  assert.equal(await page.locator('#format').isVisible(), true);
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
  if (process.env.SCREENSHOT_DIR) {
    mkdirSync(process.env.SCREENSHOT_DIR, { recursive: true });
    await page.screenshot({ path: resolve(process.env.SCREENSHOT_DIR, `format-${engine}-narrow.png`) });
    await page.setViewportSize({ width: 1200, height: 800 });
    await page.screenshot({ path: resolve(process.env.SCREENSHOT_DIR, `format-${engine}-wide.png`) });
  }
  console.log(JSON.stringify({ browser: engine, nativeParity: true, automatic: true, undo: true, shortcut: true, syntaxRefusal: true, staleReply: true, imeComposition: true, shareSnapshot: true, independentWorker: true, narrowLayout: true }));
} finally {
  if (browser) await browser.close();
  server.kill('SIGTERM');
}
