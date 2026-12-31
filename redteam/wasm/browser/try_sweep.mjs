#!/usr/bin/env node
// The playground at /try, red-teamed in real browsers through Playwright as a visitor uses it: the
// page, its Worker and the wasm it serves (deployed, or a local mirror: mirror.sh and
// mirror_server.mjs). Groups (--tests):
//   perf       first load: bytes, time to ready, die_hard's time
//   examples   each example against native `check --json`, and its text, at the page's limit
//   hashes     hostile links: unknown, __proto__ and constructor example ids; empty, garbage,
//              truncated and wrong-prefix spec=; the r form; NUL, CRLF, bidi, lone surrogates;
//              odd file= and model=. With --bombs 1 also deflate bombs (10, 100, 400 MB), 2M, 1M
//              and 500k newlines, specs either side of the 1 MiB cap, a 1 MB line and a big r link
//              (--cases picks some)
//   inject     HTML in comments, quoted tokens and errors: it must stay text, with no CSP violation
//   cancel     Cancel during a long check, 30 rapid Ctrl+Enter/Esc cycles, Check during a check
//   loading    Check while spock loads; a wasm that 404s
//   drafts     two tabs editing one draft
//   use        a spec that uses another file
//   exswitch   another example picked during a check: whose report shows?
//   hashrun    the hash changed during a check
//   share      Share's link round trip (CRLF, tab, emoji, RTL, zero-width, combining marks); no
//              request may carry the spec
//   trap       a big check, a trap, the big check again; trap3: four traps in a row, then die_hard,
//              with the Workers made and the memory after each (--p2ay 1: P2-AY's 200M-element
//              comprehension, a trap before 6ebbeb1 and an error since)
//   oom10m     32 wide fields up to the 10M limit
//   live       liveness on 2.5M and 10M states (6 successors each, a violated `eventually`)
//   bigtrace, bigtrace2   a violation 1M, or each of --depths, steps deep: painted, stuck, crashed
//              (--limit 10000000 for depths past the page's default limit)
//   widetrace  counterexamples whose states print long lines (--wide KxPER,...: K steps, each
//              adding PER set elements), against native `check`'s text size
//   mobile     iPhone 15 (WebKit) and Pixel 7 (Chromium) layouts
// One JSON line per case in OUT/results.jsonl. A page that crashes ends its process's remaining
// groups with a FAILED line, so run one group and browser per process where a page may crash.
//
// usage: node try_sweep.mjs [--url https://spocklang.dev/try] [--browsers chromium,webkit,firefox]
//          [--tests perf,examples,...] [--native spock] [--out DIR] [--bombs 1] [--cases a,b]
//          [--depths 65000,300000] [--limit N] [--wide 20x20000] [--p2ay 1]
// Needs playwright-core (`npm i playwright-core`, then `npx playwright-core install webkit firefox
// chromium`): found from the working directory, or at PLAYWRIGHT_CORE.
import { spawnSync } from "node:child_process";
import { appendFileSync, mkdirSync, mkdtempSync, writeFileSync, readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { deflateRawSync } from "node:zlib";
import { pathToFileURL } from "node:url";

const args = Object.fromEntries(process.argv.slice(2).reduce((acc, a, i, all) => {
  if (a.startsWith("--")) acc.push([a.slice(2), all[i + 1]]);
  return acc;
}, []));
const pwPath = process.env.PLAYWRIGHT_CORE || createRequire(join(process.cwd(), "noop.js")).resolve("playwright-core");
const pw = await import(pathToFileURL(pwPath).href);
const { chromium, webkit, firefox, devices } = pw.default ?? pw;
const URL0 = args.url || "https://spocklang.dev/try";
const ORIGIN = new URL(URL0).origin;
const browsers = (args.browsers || "chromium,webkit,firefox").split(",");
const tests = new Set((args.tests || "examples,hashes,inject,cancel,loading,drafts,use,trap,bigtrace,hashrun,share,mobile,perf").split(","));
const native = args.native || process.env.SPOCK || "spock";
const out = args.out || mkdtempSync(join(tmpdir(), "try_sweep."));
mkdirSync(join(out, "specs"), { recursive: true });
const results = join(out, "results.jsonl");
const log = (row) => { appendFileSync(results, JSON.stringify(row) + "\n"); console.log(JSON.stringify(row).slice(0, 500)); };

const b64u = (buf) => Buffer.from(buf).toString("base64").replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const packD = (text) => "d" + b64u(deflateRawSync(Buffer.from(text, "utf8"), { level: 9 }));
const packR = (text) => "r" + b64u(Buffer.from(text, "utf8"));

const INIT = () => {
  const Real = window.Worker;
  window.__msgs = [];
  window.__workers = 0;
  window.__csp = [];
  document.addEventListener("securitypolicyviolation", (e) => window.__csp.push(`${e.violatedDirective} ${e.blockedURI}`));
  window.Worker = class extends Real {
    constructor(...a) {
      super(...a);
      window.__workers++;
      this.addEventListener("message", (e) => {
        const d = e.data;
        if (d && (d.type === "report" || d.type === "error")) window.__msgs.push(d);
      });
    }
  };
};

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

async function launch(name, contextOptions = {}) {
  const engine = { chromium, webkit, firefox }[name];
  const browser = await engine.launch({ headless: true });
  const kids = spawnSync("pgrep", ["-P", String(process.pid)], { encoding: "utf8" }).stdout.split("\n").filter(Boolean).map(Number);
  const pid = kids.length ? Math.max(...kids) : null;
  const context = await browser.newContext(contextOptions);
  await context.addInitScript(INIT);
  return { browser, context, pid };
}

async function openPage(context, hash = "") {
  const page = await context.newPage();
  page.on("dialog", (d) => d.accept().catch(() => {}));
  const seen = { console: [], errors: [], requests: [] };
  page.on("console", (m) => { if (m.type() === "error" || m.type() === "warning") seen.console.push(m.text().slice(0, 300)); });
  page.on("pageerror", (e) => seen.errors.push(String(e).slice(0, 300)));
  page.on("request", (r) => seen.requests.push(r.url()));
  page.seen = seen;
  await page.goto(URL0 + hash, { waitUntil: "load", timeout: 60000 });
  return page;
}

async function ready(page, timeout = 60000) {
  await page.waitForFunction(() => !document.getElementById("run").disabled, null, { timeout });
}

async function setSpec(page, text) {
  await page.evaluate((t) => {
    const s = document.getElementById("source");
    s.value = t;
    s.dispatchEvent(new Event("input"));
  }, text);
  await page.waitForTimeout(400); // the model picker and the draft follow 250 ms after input
}

/** Presses Check and waits for the report or error; returns what the page and the Worker said. */
async function run(page, timeout = 120000) {
  const before = await page.evaluate(() => window.__msgs.length);
  const t0 = Date.now();
  await page.click("#run");
  try {
    await page.waitForFunction((n) => window.__msgs.length > n, before, { timeout });
  } catch {
    return { timeout: true, ms: Date.now() - t0, say: await sayText(page) };
  }
  await page.waitForTimeout(100);
  const r = await page.evaluate(() => ({
    msg: window.__msgs[window.__msgs.length - 1],
    say: document.getElementById("say").textContent,
    output: document.getElementById("output").textContent,
  }));
  return { ...r, ms: Date.now() - t0 };
}

const sayText = (page) => page.evaluate(() => document.getElementById("say").textContent).catch(() => "page gone");
async function alive(page) {
  try {
    return await Promise.race([page.evaluate(() => 1 + 1).then((x) => x === 2), new Promise((r) => setTimeout(() => r(false), 10000))]);
  } catch { return false; }
}

function nativeJson(text, model, maxDistinct) {
  const f = join(out, "specs", `n_${Math.abs(hash(text))}.spock`);
  writeFileSync(f, text);
  const a = ["check", f, "--json", "--no-cache"];
  if (model) a.push("--model", model);
  if (maxDistinct) a.push("--max-distinct", String(maxDistinct));
  const p = spawnSync(native, a, { encoding: "utf8", timeout: 300000 });
  try { return JSON.parse(p.stdout); } catch { return { rc: p.status, stderr: (p.stderr || "").slice(-300) }; }
}
function nativeText(text, model, maxDistinct, file) {
  const dir = join(out, "specs", `t_${Math.abs(hash(text))}`);
  mkdirSync(dir, { recursive: true });
  const f = join(dir, file || "spec.spock");
  writeFileSync(f, text);
  const a = ["check", file || "spec.spock", "--no-cache"];
  if (model) a.push("--model", model);
  if (maxDistinct) a.push("--max-distinct", String(maxDistinct));
  const p = spawnSync(native, a, { encoding: "utf8", timeout: 300000, cwd: dir });
  return (p.stdout || "") + (p.stderr || "");
}
function hash(s) { let h = 0; for (let i = 0; i < s.length; i++) h = (h * 31 + s.charCodeAt(i)) | 0; return h; }
const strip = (r) => { if (!r || typeof r !== "object") return r; const c = structuredClone(r); delete c.seconds; delete c.text; delete c.spec; return JSON.stringify(c, Object.keys(flat(c)).sort()); };
function flat(o, acc = {}) { if (o && typeof o === "object") for (const [k, v] of Object.entries(o)) { acc[k] = 1; flat(v, acc); } return acc; }

const DIE_HARD = readFileSync(new URL("../../../specs/die_hard.spock", import.meta.url), "utf8");
const SPEC = (inv, extra = "") => `struct State { x: 0..=3, y: 0..=3 }
impl State {
    action init() -> State { State { x: 0, y: 0 } }
    action inc_x(self) -> State { require self.x < 3; Self { ..self, x: self.x + 1 } }
    action inc_y(self) -> State { require self.y < 3; Self { ..self, y: self.y + 1 } }
    action next(self) -> State { any { self.inc_x(), self.inc_y() } }
    fn inv(self) -> Bool { ${inv} }
${extra}}
model m { init = State::init; next = State::next; invariants = [State::inv]; deadlock = false; }
`;
// Past the module's 2 GiB after 6ebbeb1: each set is within the limit, and every one a loop builds
// is kept (RFD0004). A union, since b051e19 counts a bare range's length from its bounds.
const TRAPSPEC = `struct State { x: 0..=3, big: 0..=1073741823 }
impl State {
    action init() -> State { State { x: 0, big: 16777216 } }
    action step(self) -> State { require self.x < 3; Self { ..self, x: self.x + 1 } }
    fn inv(self) -> Bool { self.x < 2 || all y in 0..=(self.x + 60) { ((y..=(y + self.big - 1)) | {0}).len() > 0 } }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }
`;
const P2AY = `struct State { x: 0..=3, big: 0..=1073741823 }
impl State {
    action init() -> State { State { x: 0, big: 200000000 } }
    action step(self) -> State { require self.x < 3; Self { ..self, x: self.x + 1 } }
    fn setof(self) -> Bool { self.x < 2 || ({ y for y in self.x..=self.big }).len() > 0 }
}
model setof { init = State::init; next = State::step; invariants = [State::setof]; deadlock = false; }
`;
const LIVE = (na, nb) => `struct State { a: 0..=${na - 1}, b: 0..=${nb - 1} }
impl State {
    action init() -> State { State { a: 0, b: 0 } }
    action ia(self) -> State { Self { ..self, a: (self.a + 1) % ${na} } }
    action ib(self) -> State { Self { ..self, b: (self.b + 1) % ${nb} } }
    action da(self) -> State { Self { ..self, a: (self.a + ${na - 1}) % ${na} } }
    action db(self) -> State { Self { ..self, b: (self.b + ${nb - 1}) % ${nb} } }
    action ja(self) -> State { Self { ..self, a: (self.a + 7) % ${na} } }
    action jb(self) -> State { Self { ..self, b: (self.b + 13) % ${nb} } }
    action next(self) -> State { any { self.ia(), self.ib(), self.da(), self.db(), self.ja(), self.jb() } }
    fn reaches_one() -> Temporal { eventually(|s: State| s.a == 1 && s.b == 1) }
}
model m {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::ia), weakly_fair(State::ib)];
    properties = [State::reaches_one];
    deadlock = false;
}
`;
const LINEAR = (n) => `struct State { a: 0..=${n} }
impl State {
    action init() -> State { State { a: 0 } }
    action step(self) -> State { require self.a < ${n}; Self { a: self.a + 1 } }
}
model m { init = State::init; next = State::step; deadlock = false; }
`;

for (const name of browsers) {
  const { browser, context: first, pid } = await launch(name);
  let context = first;
  const fresh = async () => {
    context = await browser.newContext();
    await context.addInitScript(INIT);
    return context;
  };
  try {
    if (tests.has("perf")) {
      const t0 = Date.now();
      const page = await openPage(context);
      const bytes = await page.evaluate(() => performance.getEntriesByType("resource").reduce((s, e) => s + (e.transferSize || e.encodedBodySize || 0), 0)
        + (performance.getEntriesByType("navigation")[0]?.transferSize || 0));
      await ready(page);
      const readyMs = Date.now() - t0;
      await setSpec(page, DIE_HARD);
      const r = await run(page);
      log({ browser: name, test: "perf", ready_ms: readyMs, first_load_bytes: bytes, die_hard_ms: r.ms, die_hard: r.say,
        wasm: (await page.evaluate(() => performance.getEntriesByType("resource").filter((e) => e.name.endsWith(".wasm")).map((e) => [e.transferSize, e.encodedBodySize, e.decodedBodySize, Math.round(e.duration)]))),
        console: page.seen.console, errors: page.seen.errors, csp: await page.evaluate(() => window.__csp) });
      await page.close();
    }

    if (tests.has("examples")) {
      await fresh();
      const page = await openPage(context);
      await ready(page);
      const examples = await page.evaluate(() => JSON.parse(document.getElementById("examples").textContent));
      for (const ex of examples) {
        await page.selectOption("#example", ex.id).catch(() => {});
        await page.waitForTimeout(300);
        const r = await run(page, 180000);
        const limit = Number(await page.evaluate(() => document.getElementById("limit").value));
        const nat = nativeJson(ex.source, ex.model, limit);
        const wasm = r.msg?.report;
        // Since 3c4d623 the Worker posts report.js's brief (verdict, counts, clipped text), not the
        // report: compare what it keeps, and the text below.
        const isBrief = wasm && typeof wasm.text === "string" && !("trace" in wasm);
        const keep = (o) => JSON.stringify({ model: o?.model, kind: o?.outcome?.kind, name: o?.outcome?.name ?? null,
          distinct: o?.distinct, generated: o?.generated, depth: o?.depth, states: isBrief ? (o?.states ?? o?.trace?.length ?? 0) : undefined });
        const same = wasm && (isBrief ? keep(wasm) === keep(nat) : strip(wasm) === strip(nat));
        const natText = nativeText(ex.source, ex.model, limit, ex.file);
        const norm = (t) => String(t ?? "").replace(/ generated in [0-9.]+ (ms|s)\)/g, " generated)").replace(/\s+$/g, "").trim();
        const text_same = norm(r.output) === norm(natText);
        if (!text_same) writeFileSync(join(out, "specs", `text_${name}_${ex.id}.diff.json`), JSON.stringify({ page: r.output, cli: natText }));
        log({ browser: name, test: "examples", id: ex.id, model: ex.model, same, text_same, say: r.say, ms: r.ms,
          wasm: same ? undefined : (wasm ? { kind: wasm.outcome?.kind, distinct: wasm.distinct, depth: wasm.depth } : r.msg),
          native: same ? undefined : { kind: nat.outcome?.kind, distinct: nat.distinct, depth: nat.depth, rc: nat.rc } });
      }
      log({ browser: name, test: "examples-console", console: page.seen.console, errors: page.seen.errors, csp: await page.evaluate(() => window.__csp) });
      await page.close();
    }

    if (tests.has("hashes")) {
      await fresh();
      const valid = SPEC("self.x + self.y < 6");
      const bomb = (mb) => packD(" ".repeat(mb * 1024 * 1024) + valid);
      const half = packD(valid);
      const cases = {
        "example-missing": "example=nope",
        "example-proto": "example=__proto__",
        "example-constructor": "example=constructor",
        "spec-empty": "spec=",
        "spec-d-only": "spec=d",
        "spec-garbage": "spec=dAAAAAAAA",
        "spec-bad-prefix": "spec=x" + b64u(Buffer.from(valid)),
        "spec-bad-base64": "spec=d!!!%%%",
        "spec-truncated": "spec=" + half.slice(0, Math.floor(half.length / 2)),
        "spec-r": "spec=" + packR(valid),
        "spec-nul-crlf": "spec=" + packD(valid.replace(/\n/g, "\r\n") + "\u0000\u200f\u202e// \ud800 lone"),
        "file-traversal": "file=" + encodeURIComponent("../../etc/x.spock") + "&spec=" + packD(valid),
        "file-html": "file=" + encodeURIComponent("<img src=x onerror=alert(1)>.spock") + "&spec=" + packD(valid),
        "file-long": "file=" + "a".repeat(200) + ".spock&spec=" + packD(valid),
        "model-missing": "spec=" + packD(valid) + "&model=nope",
        "model-html": "spec=" + packD(valid) + "&model=" + encodeURIComponent("<b id=inj>x</b>"),
        "example-and-spec": "example=die-hard&spec=" + packD(valid),
        "bomb-10mb": "spec=" + bomb(10),
        "bomb-100mb": "spec=" + bomb(100),
        "bomb-400mb": "spec=" + bomb(400),
        "huge-lines-2mb": "spec=" + packD(valid + "\n".repeat(2 * 1024 * 1024)),
        "lines-1m": "spec=" + packD(valid + "\n".repeat(1000000)),
        "lines-500k": "spec=" + packD(valid + "\n".repeat(500000)),
        "under-cap": "spec=" + packD(valid + "// " + "x".repeat(1048576 - valid.length - 8) + "\n"),
        "over-cap": "spec=" + packD(valid + "// " + "x".repeat(1048576 - valid.length + 100) + "\n"),
        "longline-1m": "spec=" + packD("// " + "y".repeat(1000000) + "\n" + valid),
        "r-big": "spec=" + packR(valid + "// " + "z".repeat(1500000) + "\n"),
      };
      for (const [k, h] of Object.entries(cases)) {
        if (/^(bomb|huge|lines|under|over|longline|r-big)/.test(k) && !args.bombs) continue;
        if (args.cases && !args.cases.split(",").includes(k)) continue;
        await fresh();
        const page = await context.newPage();
        page.on("dialog", (d) => d.accept().catch(() => {}));
        page.seen = { console: [], errors: [] };
        page.on("pageerror", (e) => page.seen.errors.push(String(e).slice(0, 200)));
        const t0 = Date.now();
        let crashed = false;
        page.on("crash", () => { crashed = true; });
        const rss0 = treeRss(pid);
        try { await page.goto(URL0 + "#" + h, { waitUntil: "load", timeout: 60000 }); } catch (e) { page.seen.errors.push("goto: " + String(e).slice(0, 200)); }
        let settled = false;
        try { await ready(page, 60000); settled = true; } catch {}
        await page.waitForTimeout(1500).catch(() => { crashed = true; });
        const ok = crashed ? false : await alive(page);
        const st = ok ? await page.evaluate(() => ({
          len: document.getElementById("source").value.length,
          file: document.getElementById("file").textContent,
          model: document.getElementById("model").value,
          say: document.getElementById("say").textContent,
          blurb: document.getElementById("blurb").textContent,
          inj: !!document.getElementById("inj"),
          csp: window.__csp,
        })).catch((e) => ({ err: String(e).slice(0, 100) })) : null;
        let checked = null;
        if (ok && settled && st && st.len > 0 && st.len < 100000) {
          const r = await run(page, 60000).catch((e) => ({ timeout: true, msg: { message: String(e).slice(0, 80) } }));
          checked = r.timeout ? "timeout" : (r.msg?.report?.outcome?.kind ?? r.msg?.message?.slice(0, 120));
        }
        log({ browser: name, test: "hashes", case: k, hash_chars: h.length, alive: ok, crashed, settle_ms: Date.now() - t0, rss_before_mb: rss0, rss_after_mb: treeRss(pid), ...st, checked, errors: page.seen.errors });
        await page.close().catch(() => {});
      }
    }

    if (tests.has("inject")) {
      await fresh();
      const page = await openPage(context);
      await ready(page);
      const specs = {
        "comment-on-error-line": SPEC("self.x < 4 <b id=inj>x</b> // <img id=inj2 src=x onerror=window.__xss=1>"),
        "comment-html": "// <script>window.__xss=2</script><b id=inj>\n" + SPEC("self.x < 4"),
        "error-quotes-token": SPEC("self.x < `<b id=inj>`"),
        "enum-names-in-trace": `enum Mode { Off, On }\nstruct State { m: Mode, x: 0..=1 }\nimpl State {\n    action init() -> State { State { m: Mode::Off, x: 0 } }\n    action step(self) -> State { require self.x < 1; Self { m: Mode::On, x: 1 } }\n    fn inv(self) -> Bool { self.x == 0 }\n}\nmodel m { init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }\n`,
      };
      for (const [k, s] of Object.entries(specs)) {
        await setSpec(page, s);
        const r = await run(page, 60000);
        const st = await page.evaluate(() => ({ inj: !!document.querySelector("#inj, #inj2"), xss: window.__xss ?? null, csp: window.__csp.slice(), html: document.getElementById("output").innerHTML.slice(0, 400) }));
        log({ browser: name, test: "inject", case: k, say: r.say, ...st });
      }
      await page.close();
    }

    if (tests.has("cancel")) {
      await fresh();
      const page = await openPage(context);
      await ready(page);
      await setSpec(page, LINEAR(100000000));
      await page.selectOption("#limit", "10000000");
      await page.click("#run");
      await page.waitForTimeout(1500);
      const rssRun = treeRss(pid);
      await page.click("#cancel");
      const said = await sayText(page);
      await setSpec(page, DIE_HARD);
      const r = await run(page, 60000);
      // Rapid cycles by keyboard: Ctrl/Cmd+Enter then Escape.
      await setSpec(page, LINEAR(100000000));
      const mod = name === "webkit" ? "Meta" : "Control";
      const t0 = Date.now();
      for (let i = 0; i < 30; i++) {
        await page.keyboard.press(`${mod}+Enter`);
        await page.waitForTimeout(30 + (i % 5) * 20);
        await page.keyboard.press("Escape");
      }
      const cyclesMs = Date.now() - t0;
      await setSpec(page, DIE_HARD);
      const r2 = await run(page, 60000);
      // Run pressed twice in a row, then again while running.
      await setSpec(page, LINEAR(3000000));
      await page.click("#run");
      await page.waitForTimeout(200);
      await setSpec(page, DIE_HARD);
      const r3 = await run(page, 60000);
      log({ browser: name, test: "cancel", said_after_cancel: said, rss_running_mb: rssRun, after_cancel: r.say, cycles_ms: cyclesMs,
        after_cycles: r2.say, workers_made: await page.evaluate(() => window.__workers), rss_after_mb: treeRss(pid),
        run_while_running: r3.say, run_while_running_kind: r3.msg?.report?.model });
      await page.close();
    }

    if (tests.has("loading")) {
      await fresh();
      // The module slowed by 6 s: Check and Ctrl+Enter before spock is ready.
      const page = await context.newPage();
      await page.route("**/spock_wasm_bg.wasm", async (route) => { await new Promise((r) => setTimeout(r, 6000)); await route.continue(); });
      await page.goto(URL0, { waitUntil: "domcontentloaded" });
      const early = await page.evaluate(() => ({ disabled: document.getElementById("run").disabled, say: document.getElementById("say").textContent }));
      await page.keyboard.press(name === "webkit" ? "Meta+Enter" : "Control+Enter");
      await page.click("#run", { timeout: 2000, force: true }).catch(() => {});
      await ready(page, 60000);
      await page.waitForTimeout(500);
      const after = await page.evaluate(() => ({ msgs: window.__msgs.length, say: document.getElementById("say").textContent }));
      const r = await run(page, 60000);
      log({ browser: name, test: "loading", early, after, then: r.say });
      await page.unroute("**/spock_wasm_bg.wasm");
      await page.close();
      // The module missing: what the page says.
      const p404 = await context.newPage();
      await p404.route("**/spock_wasm_bg.wasm", (route) => route.fulfill({ status: 404, body: "no" }));
      await p404.goto(URL0, { waitUntil: "load" });
      await p404.waitForTimeout(4000);
      log({ browser: name, test: "loading-404", say: await sayText(p404), disabled: await p404.evaluate(() => document.getElementById("run").disabled) });
      await p404.close();
    }

    if (tests.has("drafts")) {
      await fresh();
      const a = await openPage(context);
      await ready(a);
      await setSpec(a, SPEC("self.x < 4") + "// tab A\n");
      const b = await openPage(context);
      await ready(b);
      const bHas = await b.evaluate(() => document.getElementById("source").value.includes("tab A"));
      await setSpec(b, SPEC("self.y < 4") + "// tab B\n");
      await a.reload({ waitUntil: "load" });
      await ready(a);
      const aHas = await a.evaluate(() => document.getElementById("source").value.slice(-9));
      log({ browser: name, test: "drafts", b_opened_with_a_draft: bHas, a_after_reload: aHas });
      await a.close(); await b.close();
    }

    if (tests.has("use")) {
      await fresh();
      const page = await openPage(context);
      await ready(page);
      for (const [k, s] of Object.entries({
        "use-file": "use other { const N = N; }\n" + SPEC("self.x < 4"),
        "use-self": "use spec { const N = N; }\n" + SPEC("self.x < 4"),
        "use-dotted": "use etc.passwd { const N = N; }\n" + SPEC("self.x < 4"),
      })) {
        await setSpec(page, s);
        const r = await run(page, 60000);
        log({ browser: name, test: "use", case: k, say: r.say, msg: r.msg?.report?.outcome ?? r.msg?.message });
      }
      await page.close();
    }

    if (tests.has("trap")) {
      await fresh();
      // A trap, then whether the same Worker still checks a big model that a fresh one checks.
      const mid = `struct State { a: 0..=3000, b: 0..=999 }
impl State {
    action init() -> State { State { a: 0, b: 0 } }
    action ia(self) -> State { require self.a < 3000; Self { ..self, a: self.a + 1 } }
    action ib(self) -> State { require self.b < 999; Self { ..self, b: self.b + 1 } }
    action next(self) -> State { any { self.ia(), self.ib() } }
}
model m { init = State::init; next = State::next; deadlock = false; }
`;
      const fp = await openPage(context);
      await ready(fp);
      await fp.selectOption("#limit", "10000000");
      await setSpec(fp, mid);
      const f1 = await run(fp, 300000);
      const rssFresh = treeRss(pid);
      await fp.close();
      const page = await openPage(context);
      await ready(page);
      await page.selectOption("#limit", "10000000");
      await setSpec(page, args.p2ay ? P2AY : TRAPSPEC);
      const t = await run(page, 300000);
      const rssTrap = treeRss(pid);
      await setSpec(page, mid);
      const m2 = await run(page, 300000);
      const m3 = await run(page, 300000);
      log({ browser: name, test: "trap", fresh_mid: f1.msg?.report ? `${f1.msg.report.outcome.kind} ${f1.msg.report.distinct}` : (f1.msg?.message ?? "timeout"), fresh_mid_ms: f1.ms, rss_fresh_mb: rssFresh,
        trap: t.msg?.name + ": " + (t.msg?.message ?? "").slice(0, 100), trap_ms: t.ms, trap_output: (t.output || "").slice(0, 200), rss_after_trap_mb: rssTrap,
        mid_after_trap: m2.msg?.report ? `${m2.msg.report.outcome.kind} ${m2.msg.report.distinct}` : (m2.msg?.name + ": " + (m2.msg?.message ?? "timeout")).slice(0, 120), mid_after_trap_ms: m2.ms,
        mid_again: m3.msg?.report ? `${m3.msg.report.outcome.kind} ${m3.msg.report.distinct}` : (m3.msg?.name + ": " + (m3.msg?.message ?? "timeout")).slice(0, 120), rss_end_mb: treeRss(pid) });
      // 10M states that each carry 8 wide fields: the limit, or a trap?
      const wide = `struct State { a: 0..=4095, b: 0..=4095, c: 0..=1000000, d: 0..=1000000, e: 0..=1000000, f: 0..=1000000, g: 0..=1000000, h: 0..=1000000 }
impl State {
    action init() -> State { State { a: 0, b: 0, c: 7, d: 7, e: 7, f: 7, g: 7, h: 7 } }
    action ia(self) -> State { require self.a < 4095; Self { ..self, a: self.a + 1 } }
    action ib(self) -> State { require self.b < 4095; Self { ..self, b: self.b + 1 } }
    action next(self) -> State { any { self.ia(), self.ib() } }
}
model m { init = State::init; next = State::next; deadlock = false; }
`;
      const p2 = await openPage(context);
      await ready(p2);
      await p2.selectOption("#limit", "10000000");
      await setSpec(p2, wide);
      const w = await run(p2, 600000);
      log({ browser: name, test: "trap-10m", got: w.msg?.report ? `${w.msg.report.outcome.kind} ${w.msg.report.distinct} ${w.msg.report.outcome.message ?? ""}`.slice(0, 200) : (w.msg ? `${w.msg.name}: ${w.msg.message}`.slice(0, 200) : "timeout"), ms: w.ms, say: w.say, rss_mb: treeRss(pid) });
      await p2.close();
      await page.close();
    }

    if (tests.has("exswitch")) {
      await fresh();
      // The example changes while a check runs: whose report shows under which spec?
      const page = await openPage(context);
      await ready(page);
      await setSpec(page, LINEAR(3000000));
      const before = await page.evaluate(() => window.__msgs.length);
      await page.click("#run");
      await page.waitForTimeout(300);
      await page.selectOption("#example", "die-hard");
      await page.waitForFunction((n) => window.__msgs.length > n, before, { timeout: 120000 }).catch(() => {});
      await page.waitForTimeout(500);
      const st = await page.evaluate(() => ({ editor_head: document.getElementById("source").value.slice(0, 50), model: document.getElementById("model").value,
        say: document.getElementById("say").textContent, output_head: document.getElementById("output").textContent.slice(0, 100),
        report_model: window.__msgs.at(-1)?.report?.model, report_distinct: window.__msgs.at(-1)?.report?.distinct }));
      log({ browser: name, test: "exswitch", ...st });
      await page.close();
    }

    if (tests.has("trap3")) {
      await fresh();
      // Traps one after another in one tab: is the trapped memory given back, or does the tab die?
      const page = await openPage(context);
      await ready(page);
      await page.selectOption("#limit", "10000000");
      const rows = [{ step: "start", rss: treeRss(pid) }];
      for (let i = 0; i < 4; i++) {
        await setSpec(page, args.p2ay ? P2AY : TRAPSPEC);
        const t = await run(page, 300000).catch((e) => ({ msg: { name: "harness", message: String(e).slice(0, 80) } }));
        rows.push({ step: `trap${i}`, got: t.timeout ? "timeout" : (t.msg?.report ? `report ${t.msg.report.outcome?.kind}: ${t.msg.report.outcome?.message ?? ""}` : `${t.msg?.name}: ${t.msg?.message ?? ""}`).slice(0, 80), say: t.say, ms: t.ms, rss: treeRss(pid),
          workers: await page.evaluate(() => window.__workers).catch(() => "page gone") });
        if (!(await alive(page))) { rows.push({ step: "dead" }); break; }
      }
      await setSpec(page, DIE_HARD);
      const d = await run(page, 60000).catch((e) => ({ msg: { message: String(e).slice(0, 80) } }));
      rows.push({ step: "die_hard", got: d.msg?.report?.outcome?.kind ?? d.msg?.message, rss: treeRss(pid) });
      log({ browser: name, test: "trap3", rows });
      await page.close();
    }

    if (tests.has("oom10m")) {
      await fresh();
      // 32 wide fields up to the 10M limit: the store passes wasm's 4 GiB; the message, and the next check.
      const fields = Array.from({ length: 30 }, (_, i) => `f${i}: 0..=1000000`).join(", ");
      const inits = Array.from({ length: 30 }, (_, i) => `f${i}: 7`).join(", ");
      const spec = `struct State { a: 0..=4095, b: 0..=4095, ${fields} }
impl State {
    action init() -> State { State { a: 0, b: 0, ${inits} } }
    action ia(self) -> State { require self.a < 4095; Self { ..self, a: self.a + 1 } }
    action ib(self) -> State { require self.b < 4095; Self { ..self, b: self.b + 1 } }
    action next(self) -> State { any { self.ia(), self.ib() } }
}
model m { init = State::init; next = State::next; deadlock = false; }
`;
      const page = await openPage(context);
      await ready(page);
      await page.selectOption("#limit", "10000000");
      await setSpec(page, spec);
      const w = await run(page, 600000).catch((e) => ({ msg: { name: "harness", message: String(e).slice(0, 80) } }));
      const rss1 = treeRss(pid);
      const ok = await alive(page);
      let after = null;
      if (ok) { await setSpec(page, DIE_HARD); const d = await run(page, 60000).catch(() => null); after = d?.msg?.report?.outcome?.kind ?? d?.msg?.message ?? null; }
      log({ browser: name, test: "oom10m", got: w.msg?.report ? `${w.msg.report.outcome.kind} ${w.msg.report.distinct} ${w.msg.report.outcome.message ?? ""}`.slice(0, 160) : (w.msg ? `${w.msg.name}: ${w.msg.message}`.slice(0, 160) : "timeout"),
        ms: w.ms, say: w.say, output_head: (w.output || "").slice(0, 160), rss_mb: rss1, alive: ok, die_hard_after: after, rss_end_mb: treeRss(pid) });
      await page.close();
    }

    if (tests.has("live")) {
      for (const [f, na, nb] of [["live_2500k", 2000, 1250], ["live_10m", 4000, 2500]]) {
        await fresh();
        // Liveness on a big model: a report, or a trap?
        const page = await openPage(context);
        await ready(page);
        await page.selectOption("#limit", "10000000");
        await setSpec(page, LIVE(na, nb));
        const w = await run(page, 900000).catch((e) => ({ msg: { name: "harness", message: String(e).slice(0, 80) } }));
        const rss1 = treeRss(pid);
        const ok = await alive(page);
        let after = null;
        if (ok) { await setSpec(page, DIE_HARD); const d = await run(page, 60000).catch(() => null); after = d?.msg?.report?.outcome?.kind ?? d?.msg?.message ?? null; }
        log({ browser: name, test: "live", model: f, got: w.msg?.report ? `${w.msg.report.outcome.kind} ${w.msg.report.distinct}`.slice(0, 160) : (w.msg ? `${w.msg.name}: ${w.msg.message}`.slice(0, 160) : "timeout"),
          ms: w.ms, say: w.say, output_head: (w.output || "").slice(0, 200), rss_mb: rss1, alive: ok, die_hard_after: after });
        await page.close();
      }
    }

    if (tests.has("bigtrace2")) {
      // A violation N steps deep, for each N: what the page shows, how long, what it costs, what it throws.
      for (const n of (args.depths || "1000,10000,100000,300000").split(",").map(Number)) {
        await fresh();
        const page = await openPage(context);
        let crashedAt = null;
        page.on("crash", () => { crashedAt = Date.now(); });
        await ready(page);
        // --limit 10000000 for depths past the page's default 1M.
        if (args.limit) await page.selectOption("#limit", String(args.limit));
        const top = Math.max(2000000, n + 1);
        await setSpec(page, `struct State { a: 0..=${top} }
impl State {
    action init() -> State { State { a: 0 } }
    action step(self) -> State { require self.a < ${top}; Self { a: self.a + 1 } }
    fn inv(self) -> Bool { self.a < ${n} }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }
`);
        const t0 = Date.now();
        const r = await run(page, 600000).catch((e) => ({ harness: String(e).slice(0, 100) }));
        let st = null;
        if (!crashedAt) {
          await page.waitForTimeout(3000).catch(() => {});
          st = await page.evaluate(() => ({ say: document.getElementById("say").textContent.slice(0, 90), out_chars: document.getElementById("output").textContent.length,
            out_lines: document.getElementById("output").textContent.split("\n").length, msg_text_chars: typeof window.__msgs.at(-1)?.report?.text === "string" ? window.__msgs.at(-1).report.text.length : null,
            trace_len: window.__msgs.at(-1)?.report?.trace?.length ?? window.__msgs.at(-1)?.report?.outcome?.trace?.length ?? null })).catch((e) => ({ eval_error: String(e).slice(0, 80) }));
        }
        log({ browser: name, test: "bigtrace2", depth: n, worker_ms: r.msg?.ms ?? null, wall_ms: Date.now() - t0, crashed_after_ms: crashedAt ? crashedAt - t0 : null,
          got: r.msg?.report?.outcome?.kind ?? r.msg?.message ?? r.harness ?? (r.timeout ? "timeout" : null), ...st, page_errors: page.seen.errors.slice(0, 3), rss_mb: treeRss(pid) });
        await page.close().catch(() => {});
      }
    }

    if (tests.has("widetrace")) {
      // A counterexample of K + 1 states whose set grows by PER elements a step: lines of up to
      // K * PER elements, so the page's clip by characters, not lines, is what bounds it.
      for (const kp of (args.wide || "20x20000,40x50000").split(",")) {
        const [k, per] = kp.split("x").map(Number);
        await fresh();
        const page = await openPage(context);
        let crashedAt = null;
        page.on("crash", () => { crashedAt = Date.now(); });
        await ready(page);
        const spec = `struct State { x: 0..=${k}, s: Set<0..=${k * per}> }
impl State {
    action init() -> State { State { x: 0, s: {} } }
    action step(self) -> State { require self.x < ${k}; Self { x: self.x + 1, s: self.s | { y for y in (self.x * ${per})..=(self.x * ${per} + ${per - 1}) } } }
    fn inv(self) -> Bool { self.x < ${k} }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }
`;
        await setSpec(page, spec);
        const t0 = Date.now();
        const r = await run(page, 600000).catch((e) => ({ harness: String(e).slice(0, 100) }));
        let st = null;
        if (!crashedAt) {
          await page.waitForTimeout(2000).catch(() => {});
          st = await page.evaluate(() => {
            const t = document.getElementById("output").textContent;
            return { say: document.getElementById("say").textContent.slice(0, 120), out_chars: t.length, out_lines: t.split("\n").length,
              omitted: t.split("\n").filter((l) => l.startsWith("  … ")).map((l) => l.slice(0, 70)), tail: t.slice(-160) };
          }).catch((e) => ({ eval_error: String(e).slice(0, 80) }));
        }
        const wf = join(out, `wide_${k}x${per}.spock`);
        writeFileSync(wf, spec);
        const nat = spawnSync(native, ["check", "--no-cache", wf], { encoding: "utf8", maxBuffer: 1 << 30 });
        log({ browser: name, test: "widetrace", k, per, worker_ms: r.msg?.ms ?? null, wall_ms: Date.now() - t0, crashed_after_ms: crashedAt ? crashedAt - t0 : null,
          got: r.msg?.report?.outcome?.kind ?? r.msg?.message ?? r.harness ?? (r.timeout ? "timeout" : null), ...st, native_chars: (nat.stdout || "").length, native_rc: nat.status,
          page_errors: page.seen.errors.slice(0, 3), rss_mb: treeRss(pid) });
        await page.close().catch(() => {});
      }
    }

    if (tests.has("bigtrace")) {
      await fresh();
      // A violation 999,999 steps deep: the page prints a trace of a million states.
      const page = await openPage(context);
      await ready(page);
      await setSpec(page, `struct State { a: 0..=2000000 }
impl State {
    action init() -> State { State { a: 0 } }
    action step(self) -> State { require self.a < 2000000; Self { a: self.a + 1 } }
    fn inv(self) -> Bool { self.a < 999999 }
}
model m { init = State::init; next = State::step; invariants = [State::inv]; deadlock = false; }
`);
      const r = await run(page, 600000);
      const t0 = Date.now();
      const resp = await alive(page);
      log({ browser: name, test: "bigtrace", got: r.msg?.report?.outcome?.kind ?? r.msg?.message, depth: r.msg?.report?.depth, ms: r.ms, responsive_after_ms: Date.now() - t0, responsive: resp,
        output_chars: await page.evaluate(() => document.getElementById("output").textContent.length).catch(() => null), output_head: await page.evaluate(() => document.getElementById("output").textContent.slice(0, 300)).catch(() => null), say: r.say, rss_mb: treeRss(pid) });
      await page.close();
    }

    if (tests.has("hashrun")) {
      await fresh();
      // The hash changes while a check runs: whose report shows under which spec?
      const page = await openPage(context);
      await ready(page);
      await setSpec(page, LINEAR(3000000));
      const before = await page.evaluate(() => window.__msgs.length);
      await page.click("#run");
      await page.waitForTimeout(300);
      await page.evaluate(() => { location.hash = "example=die-hard"; });
      await page.waitForFunction((n) => window.__msgs.length > n, before, { timeout: 120000 }).catch(() => {});
      await page.waitForTimeout(300);
      const st = await page.evaluate(() => ({ editor_is_die_hard: document.getElementById("source").value.includes("big"), model: document.getElementById("model").value, say: document.getElementById("say").textContent, report_model: window.__msgs.at(-1)?.report?.model, report_distinct: window.__msgs.at(-1)?.report?.distinct }));
      log({ browser: name, test: "hashrun", ...st });
      await page.close();
    }

    if (tests.has("share")) {
      await fresh();
      const page = await openPage(context);
      await ready(page);
      const text = "// CRLF\r\n// tab\there, emoji 🖖, RTL \u202e, zero-width \u200b, combining e\u0301\n" + SPEC("self.x < 4");
      await setSpec(page, text);
      await page.click("#share");
      await page.waitForTimeout(500);
      const url = page.url();
      const p2 = await context.newPage();
      await p2.goto(url, { waitUntil: "load" });
      await ready(p2);
      await p2.waitForTimeout(500);
      const got = await p2.evaluate(() => document.getElementById("source").value);
      log({ browser: name, test: "share", same: got === text, same_mod_crlf: got === text.replace(/\r\n?/g, "\n"), sent_len: text.length, got_len: got.length, hash_chars: new URL(url).hash.length,
        first_diff: got === text ? null : [...text].findIndex((c, i) => got[i] !== c), requests_with_spec: page.seen.requests.filter((u) => u.includes("spec=")).length });
      await p2.close(); await page.close();
    }
  } catch (e) {
    log({ browser: name, test: "FAILED", error: String(e).slice(0, 500) });
  }
  await browser.close();

  if (tests.has("mobile")) {
    const dev = name === "webkit" ? devices["iPhone 15"] : name === "chromium" ? devices["Pixel 7"] : null;
    if (dev) {
      const { browser: b2, context: c2 } = await launch(name, { ...dev });
      try {
        const page = await openPage(c2);
        await ready(page);
        const vis = await page.evaluate(() => {
          const r = (id) => { const e = document.getElementById(id); const b = e.getBoundingClientRect(); return [Math.round(b.x), Math.round(b.y), Math.round(b.width), Math.round(b.height)]; };
          return { vw: innerWidth, vh: innerHeight, run: r("run"), source: r("source"), output: r("output"), example: r("example"), share: r("share"), scrollW: document.documentElement.scrollWidth };
        });
        await page.tap("#run");
        await page.waitForFunction(() => window.__msgs.length > 0, null, { timeout: 60000 }).catch(() => {});
        await page.waitForTimeout(800);
        const after = await page.evaluate(() => ({ say: document.getElementById("say").textContent, reportTop: Math.round(document.querySelector(".report").getBoundingClientRect().y), scrollY: Math.round(scrollY) }));
        await page.screenshot({ path: join(out, `mobile_${name}.png`), fullPage: false });
        log({ browser: name, test: "mobile", device: dev.userAgent.slice(0, 40), ...vis, ...after, horizontal_overflow: vis.scrollW > vis.vw });
      } catch (e) {
        log({ browser: name, test: "mobile", error: String(e).slice(0, 300) });
      }
      await b2.close();
    }
  }
}
console.log("TRY_SWEEP DONE");
