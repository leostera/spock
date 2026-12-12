#!/usr/bin/env bun
/**
 * Before-vs-After `v0.17` language modernization benchmark (`bench/lang/run.ts`):
 *
 * Compares unmodified real specs in `specs/<name>.spock` against idiomatic `v0.17`
 * rewrites in `bench/lang/modernized/<name>.spock` using:
 *   - HOFs (`Set::{filter, map, any, all}`) with `fn(...) { ... }` closures
 *   - Struct destructuring (`let State { ... } = self;`, `let Msg { clt, rsrc } = m;`)
 *   - `match` guards (`Req(c) if ...`, `E2 if ...`, `Write if ...`)
 *   - Generic `fn<T>` helpers (`update2<K, V>`, `remove_at<T>`)
 *   - Dead `#field` ghost field COI erasure (`readers_writers.spock`)
 *   - Exact `Rational` thresholds (`bcast_byz.spock`)
 *   - Built-in relational `.reachable()` (`reachability_test.spock`)
 *
 * Runs alternating uncached (`--no-cache`) trials after warmup, asserts exact
 * distinct state-count parity on every spec, and writes `bench/results/lang-modernization.json`.
 */

import { spawnSync } from "node:child_process";
import { readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";

const ROOT = resolve(import.meta.dir, "../..");
const SPOCK =
  process.env.SPOCK_BIN ??
  join(process.env.HOME ?? "", ".cache/spock/spock-v0.17-opt");
const REPEATS = Number(process.env.REPEATS ?? "5");

interface Case {
  name: string;
  features: string;
  before: string;
  after: string;
}

const CASES: Case[] = [
  {
    name: "lamport_mutex",
    features: "generic fn, match guards, destructuring, HOFs, dead #ghost COI",
    before: "specs/lamport_mutex.spock",
    after: "bench/lang/modernized/lamport_mutex.spock",
  },
  {
    name: "bakery",
    features: "match guards, destructuring, Set::all",
    before: "specs/bakery.spock",
    after: "bench/lang/modernized/bakery.spock",
  },
  {
    name: "paxos",
    features: "Set::{filter,map,any,all} HOFs, destructuring",
    before: "specs/paxos.spock",
    after: "bench/lang/modernized/paxos.spock",
  },
  {
    name: "allocator_implementation",
    features: "Set::{filter,map,all}, generic fn, destructuring",
    before: "specs/allocator_implementation.spock",
    after: "bench/lang/modernized/allocator_implementation.spock",
  },
  {
    name: "readers_writers",
    features: "Set::{filter,map} HOFs, match guard, destructuring",
    before: "specs/readers_writers.spock",
    after: "bench/lang/modernized/readers_writers.spock",
  },
  {
    name: "bcast_byz",
    features: "Set::{all,any}, destructuring, Rational threshold",
    before: "specs/bcast_byz.spock",
    after: "bench/lang/modernized/bcast_byz.spock",
  },
  {
    name: "reachability_test",
    features: "relational .reachable(), Set::all",
    before: "specs/reachability_test.spock",
    after: "bench/lang/modernized/reachability_test.spock",
  },
];

function run(file: string) {
  const t0 = performance.now();
  const r = spawnSync(
    SPOCK,
    ["check", "--no-cache", "--workers", "1", "--root", join(ROOT, "specs"), file],
    { cwd: ROOT, encoding: "utf8", timeout: 60_000 },
  );
  const ms = performance.now() - t0;
  if (r.status !== 0) {
    throw new Error(`spock failed on ${file} (${r.status}):\n${r.stdout}\n${r.stderr}`);
  }
  const distinct = [...(r.stdout ?? "").matchAll(/([\d,]+)\s+distinct states/g)].reduce(
    (a, m) => a + Number(m[1]!.replaceAll(",", "")),
    0,
  );
  return { ms, distinct };
}

function median(xs: number[]): number {
  const s = [...xs].sort((a, b) => a - b);
  const mid = Math.floor(s.length / 2);
  return s.length % 2 === 1 ? s[mid]! : (s[mid - 1]! + s[mid]!) / 2;
}

function loc(file: string): number {
  return readFileSync(join(ROOT, file), "utf8")
    .split("\n")
    .filter((l) => {
      const t = l.trim();
      return t.length > 0 && !t.startsWith("//");
    }).length;
}

console.log(`=== v0.17 Modernization A/B Benchmark (--no-cache, 1 worker, repeats=${REPEATS}) ===`);
console.log("| Spec | Features Used | Distinct States | Before | After | Ratio (After/Before) | LOC |");
console.log("| --- | --- | ---: | ---: | ---: | ---: | ---: |");

const rows: unknown[] = [];
const nonRelRatios: number[] = [];

for (const c of CASES) {
  // Warmup + exact distinct state parity check
  const w0 = run(c.before);
  const w1 = run(c.after);
  if (w0.distinct !== w1.distinct) {
    throw new Error(`STATE MISMATCH on ${c.name}: before=${w0.distinct} vs after=${w1.distinct}`);
  }

  const bSamples: number[] = [];
  const aSamples: number[] = [];
  for (let i = 0; i < REPEATS; i++) {
    if (i % 2 === 0) {
      bSamples.push(run(c.before).ms);
      aSamples.push(run(c.after).ms);
    } else {
      aSamples.push(run(c.after).ms);
      bSamples.push(run(c.before).ms);
    }
  }

  const bMed = median(bSamples);
  const aMed = median(aSamples);
  const ratio = aMed / bMed;
  if (c.name !== "reachability_test") nonRelRatios.push(ratio);

  const bLoc = loc(c.before);
  const aLoc = loc(c.after);
  const delta = aLoc - bLoc;
  const locStr = `${bLoc}→${aLoc} (${delta >= 0 ? "+" : ""}${delta})`;

  console.log(
    `| ${c.name} | ${c.features} | ${w0.distinct.toLocaleString()} | ${bMed.toFixed(1)} ms | ${aMed.toFixed(1)} ms | **${ratio.toFixed(3)}×** | ${locStr} |`,
  );

  rows.push({
    name: c.name,
    features: c.features,
    distinctStates: w0.distinct,
    beforeMs: bMed,
    afterMs: aMed,
    ratio,
    beforeLoc: bLoc,
    afterLoc: aLoc,
  });
}

const geomean = Math.exp(
  nonRelRatios.reduce((a, x) => a + Math.log(x), 0) / nonRelRatios.length,
);
console.log(`\nGeomean overhead on the 6 algorithmic-equivalent specs (After/Before, 1.000 = zero cost): ${geomean.toFixed(3)}×`);

const outPath = join(ROOT, "bench/results/lang-modernization.json");
writeFileSync(
  outPath,
  JSON.stringify({ repeats: REPEATS, geomeanNonRel: geomean, cases: rows }, null, 2) + "\n",
);
console.log(`Saved results to ${outPath}`);
