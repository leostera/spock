#!/usr/bin/env node
// Export archived Spock Cloud campaign runs from R2 for offline analysis.
//
// Uses the authenticated `cf` CLI (same auth as deployment):
//   node scripts/export-campaign-logs.mjs [--bucket spock-campaign-logs]
//     [--prefix campaigns/] [--out ./campaign-corpus] [--repo owner/repo]
//     [--date YYYY-MM-DD] [--index-only | --manifests-only] [--list-only]
//
// The output tree mirrors the R2 key layout and includes a consolidated
// `corpus.jsonl` (one manifest per campaign) when manifests are downloaded.

import { execFileSync } from "node:child_process";
import { mkdirSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";

function parseArgs(argv) {
  const opts = {
    bucket: process.env.SPOCK_CAMPAIGN_LOGS_BUCKET || "spock-campaign-logs",
    prefix: "campaigns/",
    out: "./campaign-corpus",
    repo: "",
    date: "",
    mode: "all",
    listOnly: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    const next = () => argv[++i];
    if (arg === "--bucket") opts.bucket = next();
    else if (arg === "--prefix") opts.prefix = next();
    else if (arg === "--out") opts.out = next();
    else if (arg === "--repo") opts.repo = next();
    else if (arg === "--date") opts.date = next();
    else if (arg === "--index-only") opts.mode = "index";
    else if (arg === "--manifests-only") opts.mode = "manifests";
    else if (arg === "--list-only") opts.listOnly = true;
    else if (arg === "--help" || arg === "-h") {
      console.log(
        "usage: node scripts/export-campaign-logs.mjs [--bucket NAME] [--prefix PREFIX] [--out DIR] [--repo owner/repo] [--date YYYY-MM-DD] [--index-only|--manifests-only] [--list-only]",
      );
      process.exit(0);
    } else {
      console.error(`unknown argument: ${arg}`);
      process.exit(2);
    }
  }
  if (opts.repo) {
    const [owner, name] = opts.repo.split("/");
    if (!owner || !name) {
      console.error("--repo must be owner/repo");
      process.exit(2);
    }
    opts.prefix = `campaigns/${encodeURIComponent(owner)}/${encodeURIComponent(name)}/`;
    if (opts.date) opts.prefix += `${opts.date}/`;
  } else if (opts.date) {
    opts.prefix = opts.prefix.endsWith("/") ? opts.prefix : `${opts.prefix}/`;
    opts.prefix = opts.prefix.replace(/^campaigns\//, "campaigns/*/");
    // R2 prefixes are literal; wildcard dates require listing campaigns/ and filtering below.
    opts.dateFilter = opts.date;
    opts.prefix = opts.prefix.includes("*") ? "campaigns/" : opts.prefix;
  }
  return opts;
}

function runCf(args, { json = true } = {}) {
  const out = execFileSync("cf", args, {
    encoding: "utf8",
    maxBuffer: 256 * 1024 * 1024,
    stdio: ["ignore", "pipe", "pipe"],
  });
  if (!json) return out;
  const trimmed = out.trim();
  if (!trimmed) return {};
  try {
    return JSON.parse(trimmed);
  } catch {
    return { raw: out };
  }
}

function extractObjects(payload) {
  const candidates = [
    payload?.result?.objects,
    payload?.objects,
    payload?.result,
    payload,
  ];
  for (const c of candidates) {
    if (Array.isArray(c)) return c;
  }
  return [];
}

function listAllObjects(opts) {
  const all = [];
  let cursor;
  for (let page = 0; page < 500; page++) {
    const args = [
      "r2",
      "objects",
      "list",
      "--bucket-name",
      opts.bucket,
      "--prefix",
      opts.prefix,
      "--per-page",
      "1000",
    ];
    if (cursor) args.push("--cursor", cursor);
    const payload = runCf(args);
    const objects = extractObjects(payload);
    all.push(...objects);
    const next =
      payload?.result?.cursor ??
      payload?.result?.next_cursor ??
      payload?.cursor ??
      payload?.next_cursor ??
      null;
    const truncated =
      payload?.result?.truncated ?? payload?.truncated ?? Boolean(next);
    if (!truncated || !next) break;
    cursor = String(next);
  }
  if (opts.dateFilter) {
    return all.filter((o) => String(o.key ?? "").includes(`/${opts.dateFilter}/`));
  }
  return all;
}

function getObjectText(opts, key) {
  const out = runCf(
    ["r2", "objects", "get", "--bucket-name", opts.bucket, key, "--text"],
    { json: false },
  );
  return out;
}

function shouldDownload(key, mode) {
  if (mode === "all") return true;
  if (mode === "manifests") {
    return (
      key.endsWith("/manifest.json") ||
      key.endsWith("/summary.json") ||
      key.startsWith("index/")
    );
  }
  if (mode === "index") {
    return key.startsWith("index/") || key.endsWith("/summary.json") || key.endsWith("/manifest.json");
  }
  return true;
}

function main() {
  const opts = parseArgs(process.argv.slice(2));
  const objects = listAllObjects(opts);
  console.log(`[export] ${objects.length} object(s) under ${opts.prefix} in ${opts.bucket}`);
  if (opts.listOnly) {
    for (const obj of objects) {
      console.log(`${obj.key}\t${obj.size ?? ""}`);
    }
    return;
  }
  const outRoot = resolve(opts.out);
  mkdirSync(outRoot, { recursive: true });
  const manifests = [];
  let downloaded = 0;
  let skipped = 0;
  for (const obj of objects) {
    const key = String(obj.key ?? "");
    if (!key || !shouldDownload(key, opts.mode)) {
      skipped += 1;
      continue;
    }
    const text = getObjectText(opts, key);
    const target = join(outRoot, key);
    mkdirSync(dirname(target), { recursive: true });
    writeFileSync(target, text);
    downloaded += 1;
    if (key.endsWith("/manifest.json")) {
      try {
        manifests.push(JSON.parse(text));
      } catch {
        // ignore malformed manifest
      }
    }
  }
  if (manifests.length > 0) {
    manifests.sort(
      (a, b) =>
        Number(a.started_at ?? 0) - Number(b.started_at ?? 0) ||
        String(a.campaign_id ?? "").localeCompare(String(b.campaign_id ?? "")),
    );
    writeFileSync(
      join(outRoot, "corpus.jsonl"),
      `${manifests.map((m) => JSON.stringify(m)).join("\n")}\n`,
    );
  }
  console.log(
    `[export] wrote ${downloaded} object(s), skipped ${skipped}, manifests ${manifests.length} -> ${outRoot}`,
  );
}

main();
