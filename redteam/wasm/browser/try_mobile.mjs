#!/usr/bin/env node
// /try on phones (iPhone 15, iPhone SE, Pixel 7) with "Back to my draft" showing: a draft, then a
// link over it with a long file= name. Prints each layout's boxes and whether the page scrolls
// sideways, and screenshots it into OUT (default .). At 3c4d623 a 30-character name pushed the
// button half off an iPhone's screen, 48 characters entirely.
// usage: [TRY_URL=URL] [FILE=name.spock] [NODRAFT=1] [OUT=dir] node try_mobile.mjs
// Needs playwright-core, as try_sweep.mjs does.
import { createRequire } from "node:module";
import { join } from "node:path";
import { deflateRawSync } from "node:zlib";
import { pathToFileURL } from "node:url";
const pwPath = process.env.PLAYWRIGHT_CORE || createRequire(join(process.cwd(), "noop.js")).resolve("playwright-core");
const pwm = await import(pathToFileURL(pwPath).href);
const pw = pwm.default ?? pwm;
const b64u = (buf) => Buffer.from(buf).toString("base64").replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
const spec = (tag) => `// ${tag}\nstruct State { x: 0..=3 }\nimpl State {\n    action init() -> State { State { x: 0 } }\n    action step(self) -> State { require self.x < 3; Self { x: self.x + 1 } }\n    fn inv(self) -> Bool { self.x < 3 }\n}\nmodel m { init = State::init; next = State::step; invariants = [State::inv]; }\n`;
const URL0 = process.env.TRY_URL || "https://spocklang.dev/try";
const FILE = process.env.FILE || "a_rather_long_file_name_for_a_phone_screen.spock";
const link = `${URL0}#file=${FILE}&spec=d${b64u(deflateRawSync(Buffer.from(spec("theirs"))))}`;
for (const [name, dev] of [["webkit", "iPhone 15"], ["chromium", "Pixel 7"], ["webkit", "iPhone SE"]]) {
  const browser = await pw[name].launch({ headless: true });
  const context = await browser.newContext({ ...pw.devices[dev] });
  const p = await context.newPage();
  p.on("dialog", (d) => d.accept());
  await p.goto(URL0);
  await p.waitForFunction(() => document.getElementById("source").value.length > 0);
  if (!process.env.NODRAFT) {
    await p.evaluate((t) => { const s = document.getElementById("source"); s.value = t; s.dispatchEvent(new Event("input")); }, spec("mine"));
    await p.waitForTimeout(500);
  }
  await p.goto(link);
  await p.reload();
  await p.waitForFunction(() => document.getElementById("blurb").textContent === "From a shared link.", null, { timeout: 20000 }).catch(() => {});
  const box = (id) => p.evaluate((id) => { const r = document.getElementById(id)?.getBoundingClientRect(); return r ? [Math.round(r.x), Math.round(r.y), Math.round(r.width), Math.round(r.height)] : null; }, id);
  const st = await p.evaluate(() => ({ vw: innerWidth, scrollW: document.documentElement.scrollWidth, kept: !document.getElementById("kept").hidden, file: document.getElementById("file").textContent }));
  console.log(dev.padEnd(10), JSON.stringify({ ...st, keptBox: await box("kept"), fileBox: await box("file"), blurbBox: await box("blurb"), overflow: st.scrollW > st.vw }));
  await p.screenshot({ path: join(process.env.OUT || ".", `try_mobile_${dev.replace(/ /g, "_")}.png`) });
  await browser.close();
}
