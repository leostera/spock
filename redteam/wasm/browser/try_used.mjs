#!/usr/bin/env node
// The playground's nesting limit against a browser's stack in a Worker that has checked before.
// WebKit's middle tier (BBQ) takes more stack than a fresh Worker's interpreter or the top tier,
// so a spec under the limit that a fresh page checks can run out of stack the second time
// (after 35de9ff7's pw-stack/once.mjs). For each shape: the limit is the smallest n the module
// in --pkg refuses, under node with a raised stack; then, in a fresh page of --url per shape, a
// spec at half the limit, one just under it twice, and one at the limit. Under the limit each
// must give a report, at it the limit's error; "nests deeper than this browser can check" (the
// JavaScript engine's stack) under the limit is a finding.
//   P2-BA: method chains (`.push(0)` x 180, `self.same()` x 170, `.update(0, 1)` x 250) ran out of
//   WebKit 27.2's stack in a used Worker while the limit refused them only from 509 (77cdc5b).
//
// usage: node try_used.mjs --pkg DIR [--url https://spocklang.dev/try]
//          [--browsers webkit,chromium,firefox] [--shapes a,b] [--out DIR]
// DIR has spock.js and spock_wasm_bg.wasm (the web build: `crates/spock_wasm/build.sh`, or the
// site's try/pkg). Needs playwright-core, from the working directory or at PLAYWRIGHT_CORE.
import { spawnSync } from "node:child_process";
import { mkdtempSync, mkdirSync, appendFileSync, readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const args = Object.fromEntries(process.argv.slice(2).reduce((acc, a, i, all) => {
  if (a.startsWith("--")) acc.push([a.slice(2), all[i + 1]]);
  return acc;
}, []));

const range = (n) => [...Array(n).keys()];
const rep = (s, n) => s.repeat(n);
const wrap = ({ types = "", fields = "", fieldsInit = "", init = "0", next = "Self { ..self, x: 1 - self.x }", inv = "true", fns = "" }) =>
  `${types}struct State { x: 0..=1${fields} }\nimpl State {\n  action init() -> State { State { x: ${init}${fieldsInit} } }\n  action next(self) -> State { ${next} }\n${fns}  fn inv(self) -> Bool { ${inv} }\n}\nmodel m { init = State::init; next = State::next; invariants = [State::inv]; }\n`;
const P = "type P = | Pa | Pb\n";
export const SHAPES = {
  // Chains the parser reads in a loop.
  or_chain: (n) => wrap({ inv: ["self.x <= 1", ...range(n - 1).map((i) => `self.x == ${i % 2}`)].join(" || ") }),
  union_chain: (n) => wrap({ inv: `(${range(n).map((i) => `{${i % 2}}`).join(" | ")}).len() <= 2` }),
  push_chain: (n) => wrap({ fields: ", q: Seq<0..=1>", fieldsInit: ", q: []", inv: `self.q${rep(".push(0)", n)}.len() == ${n}` }),
  update_chain: (n) => wrap({ fields: ", m: Map<0..=1, 0..=1>", fieldsInit: ", m: {0 -> 0, 1 -> 0}", inv: `self.m${rep(".update(0, 1)", n)}[0] == 1` }),
  remove_chain: (n) => wrap({ fields: ", m: Map<0..=1, 0..=1>", fieldsInit: ", m: {0 -> 0, 1 -> 0}", inv: `self.m${rep(".remove(0)", n)}.len() <= 2` }),
  method_chain: (n) => wrap({ fns: "  fn same(self) -> State { self }\n", inv: `self${rep(".same()", n)}.x <= 1` }),
  // Nesting by hand.
  paren: (n) => wrap({ init: `${rep("(", n)}0${rep(")", n)}` }),
  if_in_then: (n) => wrap({ init: `${rep("if true { ", n)}0${rep(" } else { 0 }", n)}` }),
  if_in_else: (n) => wrap({ init: `${rep("if false { 1 } else { ", n)}0${rep(" }", n)}` }),
  if_in_cond: (n) => wrap({ inv: `${rep("if ", n)}self.x <= 1${rep(" { true } else { false }", n)}` }),
  match_in_arm: (n) => wrap({ types: P, init: `${rep("match Pa { Pb => 0, Pa => ", n)}0${rep(" }", n)}` }),
  step_match: (n) => wrap({ types: P, next: `${rep("match Pa { Pb => Self { ..self }, Pa => ", n)}Self { ..self, x: 1 - self.x }${rep(" }", n)}` }),
  step_any: (n) => wrap({ next: `${range(n).map((i) => `any v${i} in 0..=0 { `).join("")}Self { ..self, x: 1 - self.x }${rep(" }", n)}` }),
  step_if: (n) => wrap({ next: `${rep("if self.x <= 1 { ", n)}Self { ..self, x: 1 - self.x }${rep(" } else { Self { ..self } }", n)}` }),
  step_block: (n) => wrap({ next: `${rep("{ require self.x <= 1; ", n)}Self { ..self, x: 1 - self.x }${rep(" }", n)}` }),
  all_nest: (n) => wrap({ inv: `${range(n).map((i) => `all q${i} in 0..=0 { `).join("")}self.x <= 1${rep(" }", n)}` }),
  any_nest: (n) => wrap({ inv: `${range(n).map((i) => `any q${i} in 0..=0 { `).join("")}self.x <= 1${rep(" }", n)}` }),
  let_blocks: (n) => wrap({ init: `${range(n).map((i) => `{ let a${i} = `).join("")}0${range(n).map((i) => `; a${n - 1 - i} }`).join("")}` }),
  set_nest: (n) => wrap({ inv: `${rep("{", n)}self.x${rep("}", n)} == ${rep("{", n)}self.x${rep("}", n)}` }),
  map_nest: (n) => wrap({ inv: `${rep("{0 -> ", n)}self.x${rep("}", n)} == ${rep("{0 -> ", n)}self.x${rep("}", n)}` }),
  comp_nest: (n) => wrap({ inv: `${range(n).map((i) => `{ c${i} for c${i} in `).join("")}{self.x}${rep(" }", n)}.len() == 1` }),
  choose_nest: (n) => wrap({ inv: `${range(n).map((i) => `choose c${i} in { `).join("")}self.x${rep(" } { true }", n)} <= 1` }),
  some_nest: (n) => wrap({ inv: `${rep("Some(", n)}self.x${rep(")", n)} == ${rep("Some(", n)}self.x${rep(")", n)}` }),
  update_nest: (n) => wrap({ next: `${rep("Self { ..", n)}self${rep(", x: 1 - self.x }", n)}` }),
  tuple_pattern: (n) => wrap({ inv: `{ let ${range(n).map((i) => `(a${i}, `).join("")}b${rep(")", n)} = ${rep("(0, ", n)}self.x${rep(")", n)}; b <= 1 }` }),
  option_type: (n) => wrap({ fields: `, o: ${rep("Option<", n)}Int${rep(">", n)}`, fieldsInit: ", o: None" }),
  // A deep receiver, then as many postfix links: the parser charges the larger, the lowerer
  // walks both (35de9ff7's residual of P2-BA at b3befe3).
  tuple_components: (n) => wrap({ inv: `${rep("(", n)}self.x${rep(", 0)", n)}${rep(".0", n)} <= 1` }),
  cond_push: (n) => wrap({ inv: `(if ${rep("if ", n)}self.x <= 1${rep(" { true } else { false }", n)} { [0] } else { [1] })${rep(".push(0)", n)}.len() > 0` }),
  paren_push: (n) => wrap({ inv: `${rep("(", n)}[self.x]${rep(")", n)}${rep(".push(0)", n)}.len() > 0` }),
};

// --compute-limits (a child with a raised stack): the smallest n of each shape the module refuses.
if (args["compute-limits"]) {
  const pkg = resolve(args.pkg);
  const { initSync, check } = await import(pathToFileURL(join(pkg, "spock.js")).href);
  initSync({ module: readFileSync(join(pkg, "spock_wasm_bg.wasm")) });
  const kind = (n, make) => {
    try {
      const t = check(make(n), { path: "spec.spock", text: true }).text ?? "";
      return /nested deeper/.test(t) ? "limit" : /: ok/.test(t) ? "ok" : "other";
    } catch (e) {
      return /nested deeper/.test(String(e.message)) ? "limit" : "other";
    }
  };
  const out = {};
  for (const name of args["compute-limits"].split(",")) {
    let [lo, hi] = [1, 2048];
    if (kind(lo, SHAPES[name]) !== "ok" || kind(hi, SHAPES[name]) !== "limit") { out[name] = null; continue; }
    while (hi - lo > 1) {
      const mid = (lo + hi) >> 1;
      if (kind(mid, SHAPES[name]) === "ok") lo = mid; else hi = mid;
    }
    out[name] = hi;
  }
  console.log(JSON.stringify(out));
  process.exit(0);
}

if (!args.pkg) { console.error("usage: node try_used.mjs --pkg DIR [--url URL] [--browsers ..] [--shapes ..] [--out DIR]"); process.exit(2); }
const shapes = args.shapes ? args.shapes.split(",") : Object.keys(SHAPES);
const me = fileURLToPath(import.meta.url);
const child = spawnSync("sh", ["-c", `ulimit -s 65520 2>/dev/null || ulimit -s unlimited 2>/dev/null; exec "${process.execPath}" --stack-size=50000 "${me}" --pkg "${resolve(args.pkg)}" --compute-limits ${shapes.join(",")}`], { encoding: "utf8", maxBuffer: 1 << 20 });
if (child.status !== 0) { console.error("computing the limits failed:", child.stderr.slice(-600)); process.exit(2); }
const limits = JSON.parse(child.stdout.trim().split("\n").pop());
const url = args.url || "https://spocklang.dev/try";
const out = args.out || mkdtempSync(join(tmpdir(), "try_used-"));
mkdirSync(out, { recursive: true });
const pwPath = process.env.PLAYWRIGHT_CORE || createRequire(join(process.cwd(), "noop.js")).resolve("playwright-core");
const pwm = await import(pathToFileURL(pwPath).href);
const pw = pwm.default ?? pwm;
const kindOf = (say, output) => /^✓/.test(say) ? "ok" : /nested deeper/.test(say + output) ? "limit"
  : /JavaScript engine's stack|nests deeper than this browser/.test(say + output) ? "STACK" : `other(${say.slice(0, 60)})`;
let bad = 0;
for (const name of (args.browsers || "webkit,chromium,firefox").split(",")) {
  const browser = await pw[name].launch({ headless: true });
  console.log(`== ${name} ${browser.version()} at ${url}: half the limit, just under it twice, at it; a fresh page a shape`);
  for (const shape of shapes) {
    const L = limits[shape];
    if (!L) { console.log(`${shape.padEnd(14)} no limit under 2048 (or n = 1 isn't ok): skipped`); continue; }
    const context = await browser.newContext();
    const page = await context.newPage();
    page.on("dialog", (d) => d.accept());
    await page.goto(url, { timeout: 60000 });
    await page.waitForSelector("#run:not([disabled])", { timeout: 60000 });
    const check = async (n) => {
      await page.evaluate((t) => { const s = document.getElementById("source"); s.value = t; s.dispatchEvent(new Event("input")); }, SHAPES[shape](n));
      await page.waitForFunction(() => document.getElementById("model").value === "m", null, { timeout: 4000 }).catch(() => {});
      await page.evaluate(() => { document.getElementById("say").textContent = ""; });
      await page.click("#run");
      await page.waitForFunction(() => /✓|✗|Cancelled/.test(document.getElementById("say").textContent), null, { timeout: 120000 }).catch(() => {});
      return kindOf((await page.textContent("#say")).trim(), (await page.textContent("#output")).trim());
    };
    const steps = [[Math.floor((L - 1) / 2), "ok"], [L - 1, "ok"], [L - 1, "ok"], [L, "limit"]];
    const got = [];
    for (const [n, want] of steps) got.push([n, want, await check(n)]);
    const wrong = got.filter(([, want, k]) => k !== want);
    if (wrong.length) bad++;
    appendFileSync(join(out, "results.jsonl"), JSON.stringify({ browser: name, version: browser.version(), url, shape, limit: L, got }) + "\n");
    console.log(`${shape.padEnd(14)} limit ${String(L).padStart(4)}  ${got.map(([n, , k]) => `${n}:${k}`).join("  ")}${wrong.length ? "  WRONG" : ""}`);
    await context.close();
  }
  await browser.close();
}
console.log(`TRY_USED ${bad} shape(s) gave something else; results in ${out}/results.jsonl`);
process.exit(bad ? 1 : 0);
