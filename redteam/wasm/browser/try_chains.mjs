#!/usr/bin/env node
// Chains of each binary operator, n terms, each in a fresh page (a cold Worker): a report, the
// nesting limit, or the JavaScript engine's stack (the page's "nests deeper than this browser can
// check")? At 5bf5b93's module, cold WebKit ran out of stack on 400-term chains of |, &, set -
// and ++, and on 400 to 500 terms of int - (lower.rs sends only + * / % to int_chain).
// usage: TRY_URL=http://127.0.0.1:8772/try node try_chains.mjs [browser=webkit] [sizes=200,400,500] [shapes]
// Needs playwright-core, as try_sweep.mjs does.
import { createRequire } from "node:module";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
const pwPath = process.env.PLAYWRIGHT_CORE || createRequire(join(process.cwd(), "noop.js")).resolve("playwright-core");
const pwm = await import(pathToFileURL(pwPath).href);
const pw = pwm.default ?? pwm;
const only = process.argv[2] ?? "webkit";
const sizes = (process.argv[3] ?? "200,400,500").split(",").map(Number);
const wrap = (inv) => `struct State { x: 0..=1 }\nimpl State {\n  action init() -> State { State { x: 0 } }\n  action next(self) -> State { Self { x: 1 - self.x } }\n  fn inv(self) -> Bool { ${inv} }\n}\nmodel m { init = State::init; next = State::next; invariants = [State::inv]; }\n`;
const shapes = {
  union: (n) => wrap(`({0}${" | {1}".repeat(n)}).len() == 2`),
  inter: (n) => wrap(`({0, 1}${" & {0, 1}".repeat(n)}).len() == 2`),
  setminus: (n) => wrap(`({0, 1}${" - {5}".repeat(n)}).len() == 2`),
  mul: (n) => wrap(`${"self.x * ".repeat(n)}1 >= 0`),
  minus: (n) => wrap(`${"self.x - ".repeat(n)}0 <= 1`),
  div: (n) => wrap(`${"7 / ".repeat(n)}1 >= 0`),
  mod: (n) => wrap(`${"7 % ".repeat(n)}5 >= 0`),
  implies: (n) => wrap(`${"self.x <= 1 ==> ".repeat(n)}true`),
  or_eq: (n) => wrap(`${Array.from({ length: n }, (_, i) => `self.x == ${i % 2}`).join(" || ")}`),
  seq_concat: (n) => wrap(`([0]${" ++ [1]".repeat(n)}).len() > 0`),
};
const browser = await pw[only].launch({ headless: true });
console.log(`== ${only} ${browser.version()} (cold: a fresh page for every cell) ${process.env.TRY_URL || "https://spocklang.dev/try"}`);
const pick = process.argv[4] ? process.argv[4].split(",") : Object.keys(shapes);
for (const [name, make] of Object.entries(shapes).filter(([k]) => pick.includes(k))) {
  const cells = [];
  for (const n of sizes) {
    const context = await browser.newContext();
    const page = await context.newPage();
    page.on("dialog", (d) => d.accept());
    await page.goto(process.env.TRY_URL || "https://spocklang.dev/try");
    await page.waitForFunction(() => /Ready/.test(document.getElementById("status").textContent), null, { timeout: 30000 });
    await page.evaluate((t) => { const s = document.getElementById("source"); s.value = t; s.dispatchEvent(new Event("input")); }, make(n));
    await page.waitForTimeout(300);
    await page.click("#run");
    await page.waitForFunction(() => /✓|✗|Cancelled|stopped/.test(document.getElementById("say").textContent), null, { timeout: 120000 }).catch(() => {});
    const say = await page.evaluate(() => document.getElementById("say").textContent);
    const tag = /✓/.test(say) ? "ok" : /nested deeper than/.test(say) ? "limit" : /nests deeper than this browser/.test(say) ? "STACK" : /out of memory/.test(say) ? "OOM" : `other(${say.slice(0, 60)})`;
    cells.push(`${n}:${tag}`);
    await context.close();
  }
  console.log(name.padEnd(11), cells.join("  "));
}
await browser.close();
