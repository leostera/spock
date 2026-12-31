#!/usr/bin/env node
// Links within /try's caps (1 MiB, 20,000 lines; link.js) that still cost the page: how long the
// tab's main thread is busy opening each, then after one keystroke, and its memory on the way.
// Cases: ws-20k, ws-10k (spaces, so models()'s /^\s*model/gm scans across lines: 7.3 s to open
// and 6.8 s a keystroke in WebKit at 3c4d623), wsx-20k (the same with a ';' ending each line,
// what's left being repaint's cost), nl-20k, kw-20k (20,000 lines of `if ` x 17: a keystroke took
// 6.7 minutes in Firefox, 3.4 s and 3.6 GB in Chromium), maxbomb (the largest deflate bomb under
// MAX_PACKED: refused, but Chromium inflated ~1 GB first).
// usage: node try_links.mjs [--url URL] [--browsers chromium,webkit,firefox] [--cases a,b] [--out FILE]
// Needs playwright-core, as try_sweep.mjs does.
import { createRequire } from "node:module";
import { join } from "node:path";
import { spawnSync } from "node:child_process";
import { appendFileSync } from "node:fs";
import { deflateRawSync } from "node:zlib";
import { pathToFileURL } from "node:url";

const args = Object.fromEntries(process.argv.slice(2).reduce((a, x, i, all) => (x.startsWith("--") ? [...a, [x.slice(2), all[i + 1]]] : a), []));
const pwPath = process.env.PLAYWRIGHT_CORE || createRequire(join(process.cwd(), "noop.js")).resolve("playwright-core");
const pwm = await import(pathToFileURL(pwPath).href);
const pw = pwm.default ?? pwm;
const URL0 = args.url || "https://spocklang.dev/try";
const out = args.out || "try_links.jsonl";
const b64u = (buf) => Buffer.from(buf).toString("base64").replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const packD = (text) => "d" + b64u(deflateRawSync(Buffer.from(text, "utf8"), { level: 9 }));
const MAX_PACKED = Math.ceil((1048576 * 4) / 3) + 4;

const valid = `struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action step(self) -> State { require self.x < 3; Self { x: self.x + 1 } }
    fn inv(self) -> Bool { self.x < 3 }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; }
`;
const lines = (n, line) => Array.from({ length: n }, () => line).join("\n");
// The biggest deflate bomb that fits MAX_PACKED.
function maxBomb() {
  let mb = 1000;
  for (;;) {
    const p = "d" + b64u(deflateRawSync(Buffer.concat([Buffer.alloc(mb * 1024 * 1024, 0x20), Buffer.from(valid)]), { level: 9 }));
    if (p.length <= MAX_PACKED) return [p, mb];
    mb -= 25;
  }
}
const cases = {
  // models()'s /^\s*model\s+.../gm: \s* crosses lines, so each line start scans the rest.
  "ws-20k": () => valid + lines(19992, " ".repeat(51)),
  "ws-10k": () => valid + lines(9992, " ".repeat(51)),
  "nl-20k": () => valid + "\n".repeat(19992),
  // The same bytes and lines as ws-20k, but a ';' ends each line, so \s* can't cross lines:
  // what's left is repaint's cost.
  "wsx-20k": () => valid + lines(19992, " ".repeat(50) + ";"),
  // repaint(): a span per keyword.
  "kw-20k": () => valid + lines(19992, "if ".repeat(17)),
  "maxbomb": null,
};
let MAXB = null;
const pick = args.cases ? args.cases.split(",") : Object.keys(cases);

function treeRss(pid) {
  if (!pid) return null;
  const ps = spawnSync("ps", ["-A", "-o", "pid=,ppid=,rss="], { encoding: "utf8" }).stdout.trim().split("\n").map((l) => l.trim().split(/\s+/).map(Number));
  const kids = new Map();
  for (const [p, pp] of ps) kids.set(pp, [...(kids.get(pp) || []), p]);
  const seen = new Set([pid]);
  const stack = [pid];
  while (stack.length) for (const k of kids.get(stack.pop()) || []) if (!seen.has(k)) { seen.add(k); stack.push(k); }
  return Math.round(ps.filter(([p]) => seen.has(p)).reduce((s, [, , r]) => s + r, 0) / 1024);
}
const log = (o) => { console.log(JSON.stringify(o)); appendFileSync(out, JSON.stringify(o) + "\n"); };

for (const name of (args.browsers || "chromium,webkit,firefox").split(",")) {
  for (const k of pick) {
    let hash, mb = null, len;
    if (k === "maxbomb") { MAXB ??= maxBomb(); const [p, m] = MAXB; hash = "file=spec.spock&spec=" + p; mb = m; len = null; }
    else { const t = cases[k](); len = t.length; hash = "file=spec.spock&spec=" + packD(t); }
    const browser = await pw[name].launch({ headless: true });
    const kids = spawnSync("pgrep", ["-P", String(process.pid)], { encoding: "utf8" }).stdout.split("\n").filter(Boolean).map(Number);
    const pid = kids.length ? Math.max(...kids) : null;
    const context = await browser.newContext();
    const page = await context.newPage();
    page.on("dialog", (d) => d.accept().catch(() => {}));
    let crashed = false;
    page.on("crash", () => { crashed = true; });
    const errors = [];
    page.on("pageerror", (e) => errors.push(String(e).slice(0, 160)));
    let peak = 0;
    const sampler = setInterval(() => { const r = treeRss(pid); if (r > peak) peak = r; }, 250);
    const rss0 = treeRss(pid);
    const t0 = Date.now();
    try { await page.goto(URL0 + "#" + hash, { waitUntil: "load", timeout: 120000 }); } catch (e) { errors.push("goto: " + String(e).slice(0, 160)); }
    const tLoad = Date.now() - t0;
    // Settled: the editor holds the link's spec, or the page said it couldn't read it.
    let settled = null, st = null;
    const deadline = Date.now() + 240000;
    while (Date.now() < deadline && !crashed) {
      st = await page.evaluate(() => ({ len: document.getElementById("source").value.length, say: document.getElementById("say").textContent, blurb: document.getElementById("blurb").textContent, model: document.getElementById("model").value })).catch((e) => ({ err: String(e).slice(0, 100) }));
      if (st.err) break;
      if (st.blurb === "From a shared link." || /couldn.t be read/.test(st.say)) { settled = Date.now() - t0; break; }
      await new Promise((r) => setTimeout(r, 100));
    }
    // One keystroke at the end of the spec: input repaints at once, models() runs 250 ms later.
    let keyMs = null;
    if (settled !== null && st?.len > 0) {
      await page.evaluate(() => { const s = document.getElementById("source"); s.focus(); s.setSelectionRange(s.value.length, s.value.length); }).catch(() => {});
      const t1 = Date.now();
      await page.keyboard.type("x").catch(() => {});
      await page.waitForTimeout(300).catch(() => {});
      await page.evaluate(() => 0).catch(() => {});
      // Wait out the debounced models() too: it runs on the main thread after 250 ms.
      await page.waitForTimeout(50).catch(() => {});
      await page.evaluate(() => 0).catch(() => {});
      keyMs = Date.now() - t1;
    }
    clearInterval(sampler);
    log({ browser: name, case: k, spec_chars: len, bomb_mb: mb, hash_chars: hash.length, load_ms: tLoad, settled_ms: settled, key_ms: keyMs, len: st?.len, model: st?.model, say: st?.say, blurb: st?.blurb, crashed, rss_before_mb: rss0, rss_peak_mb: peak, rss_after_mb: treeRss(pid), errors });
    await browser.close().catch(() => {});
  }
}
