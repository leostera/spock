#!/usr/bin/env node
// /try's drafts: what the one "kept" slot holds after two links (a draft, link one over it, an
// edit of link one, then link two: at 3c4d623 the first draft is gone), and two tabs editing one
// draft (a reload shows the other tab's edit).
// usage: node try_drafts.mjs [--url URL] [--browsers chromium,webkit,firefox]
// Needs playwright-core, as try_sweep.mjs does.
import { createRequire } from "node:module";
import { join } from "node:path";
import { deflateRawSync } from "node:zlib";
import { pathToFileURL } from "node:url";
const args = Object.fromEntries(process.argv.slice(2).reduce((a, x, i, all) => (x.startsWith("--") ? [...a, [x.slice(2), all[i + 1]]] : a), []));
const pwPath = process.env.PLAYWRIGHT_CORE || createRequire(join(process.cwd(), "noop.js")).resolve("playwright-core");
const pwm = await import(pathToFileURL(pwPath).href);
const pw = pwm.default ?? pwm;
const URL0 = args.url || "https://spocklang.dev/try";
const b64u = (buf) => Buffer.from(buf).toString("base64").replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const spec = (tag) => `// ${tag}\nstruct State { x: 0..=3 }\nimpl State {\n    action init() -> State { State { x: 0 } }\n    action step(self) -> State { require self.x < 3; Self { x: self.x + 1 } }\n    fn inv(self) -> Bool { self.x < 3 }\n}\nmodel m { init = State::init; next = State::step; invariants = [State::inv]; }\n`;
const link = (tag) => `${URL0}#file=spec.spock&spec=d${b64u(deflateRawSync(Buffer.from(spec(tag)), { level: 9 }))}`;
const results = [];
const check = (browser, what, ok, detail = "") => { results.push({ browser, what, ok, detail }); console.log(`${ok ? "PASS" : "FAIL"} ${browser}: ${what}${detail ? " — " + detail : ""}`); };
for (const name of (args.browsers || "chromium,webkit,firefox").split(",")) {
  const browser = await pw[name].launch({ headless: true });
  const context = await browser.newContext();
  const dialogs = [];
  const open = async (url) => {
    const p = await context.newPage();
    p.on("dialog", (d) => { dialogs.push(d.message()); d.accept().catch(() => {}); });
    await p.goto(url, { waitUntil: "load" });
    await p.waitForFunction(() => document.getElementById("source").value.length > 0, null, { timeout: 30000 });
    await p.waitForTimeout(300);
    return p;
  };
  const set = async (p, text) => { await p.evaluate((t) => { const s = document.getElementById("source"); s.value = t; s.dispatchEvent(new Event("input")); }, text); await p.waitForTimeout(500); };
  const src = (p) => p.evaluate(() => document.getElementById("source").value.split("\n")[0]);
  const store = (p) => p.evaluate(() => ({ draft: JSON.parse(localStorage.getItem("spock-try-draft") ?? "null")?.text?.split("\n")[0] ?? null, kept: JSON.parse(localStorage.getItem("spock-try-draft-kept") ?? "null")?.text?.split("\n")[0] ?? null }));
  // 1. A draft of one's own.
  const p1 = await open(URL0);
  await set(p1, spec("mine"));
  check(name, "my edit is the draft", (await store(p1)).draft === "// mine", JSON.stringify(await store(p1)));
  // 2. A link in a new tab keeps it.
  const p2 = await open(link("link one"));
  check(name, "link one keeps my draft", (await src(p2)) === "// link one" && (await store(p2)).kept === "// mine" && (await p2.isVisible("#kept")), JSON.stringify(await store(p2)));
  // 3. An edit of link one's spec becomes the draft.
  await set(p2, spec("link one, edited"));
  check(name, "the edit of link one is the draft, mine still kept", JSON.stringify(await store(p2)) === JSON.stringify({ draft: "// link one, edited", kept: "// mine" }), JSON.stringify(await store(p2)));
  // 4. A second link in a new tab: which draft is kept?
  const p3 = await open(link("link two"));
  const s3 = await store(p3);
  check(name, "after link two, my first draft is still somewhere", s3.kept === "// mine" || s3.draft === "// mine", JSON.stringify(s3));
  // 5. Two tabs: p1 still shows mine; an edit there and one in p3; reload p1.
  await set(p1, spec("mine, edited in tab 1"));
  await set(p3, spec("link two, edited in tab 3"));
  await p1.reload({ waitUntil: "load" });
  await p1.waitForFunction(() => document.getElementById("source").value.length > 0, null, { timeout: 30000 });
  await p1.waitForTimeout(300);
  check(name, "tab 1 reloaded shows tab 1's last edit", (await src(p1)) === "// mine, edited in tab 1", `shows ${await src(p1)}`);
  console.log(`  dialogs: ${JSON.stringify(dialogs)}`);
  await browser.close();
}
