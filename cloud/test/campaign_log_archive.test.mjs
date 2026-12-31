import assert from "node:assert/strict";
import { describe, it } from "node:test";

import {
  MAX_ARCHIVED_TOOL_RESULT_CHARS,
  campaignArchiveKeys,
  campaignArchiveIdentity,
  resolveCampaignArchiveObjectKey,
} from "../src/campaign_log_archive.ts";
import { CampaignAgentCore } from "../src/campaign_agent.ts";
import { handleMcpRequest } from "../src/mcp.ts";
import { MemoryKeystoneTable, SpockStorage } from "../src/storage.ts";
import { sha256Hex } from "../src/protocol.ts";

function makeFakeR2(options = {}) {
  const store = new Map();
  const fail = { get: false, put: false, list: false, delete: false, ...options.fail };
  const calls = { put: 0, get: 0, list: 0 };
  const bucket = {
    store,
    calls,
    fail,
    async get(key) {
      calls.get += 1;
      if (fail.get) throw new Error("injected R2 get failure");
      const hit = store.get(key);
      if (!hit) return null;
      return {
        key,
        size: hit.bytes.byteLength,
        customMetadata: hit.opts?.customMetadata,
        uploaded: hit.uploaded,
        body: new ReadableStream({
          start(ctrl) {
            ctrl.enqueue(hit.bytes);
            ctrl.close();
          },
        }),
        async arrayBuffer() {
          return hit.bytes.buffer.slice(
            hit.bytes.byteOffset,
            hit.bytes.byteOffset + hit.bytes.byteLength,
          );
        },
        async text() {
          return new TextDecoder().decode(hit.bytes);
        },
      };
    },
    async put(key, value, opts) {
      calls.put += 1;
      if (fail.put) throw new Error("injected R2 put failure");
      let bytes;
      if (typeof value === "string") {
        bytes = new TextEncoder().encode(value);
      } else if (value instanceof Uint8Array) {
        bytes = new Uint8Array(value);
      } else if (value instanceof ArrayBuffer) {
        bytes = new Uint8Array(value);
      } else {
        bytes = new Uint8Array(0);
      }
      store.set(key, { bytes, opts, uploaded: new Date() });
      return { key, size: bytes.byteLength };
    },
    async delete(key) {
      if (fail.delete) throw new Error("injected R2 delete failure");
      if (Array.isArray(key)) {
        for (const k of key) store.delete(k);
      } else {
        store.delete(key);
      }
    },
    async list(listOpts = {}) {
      calls.list += 1;
      if (fail.list) throw new Error("injected R2 list failure");
      const prefix = listOpts.prefix ?? "";
      const all = [...store.keys()]
        .filter((k) => k.startsWith(prefix))
        .sort((a, b) => a.localeCompare(b));
      const start = listOpts.cursor ? Number(listOpts.cursor) : 0;
      const limit = Math.min(1000, Math.max(1, Number(listOpts.limit ?? 1000)));
      const slice = all.slice(start, start + limit);
      const next = start + slice.length;
      return {
        objects: slice.map((key) => {
          const hit = store.get(key);
          return {
            key,
            size: hit.bytes.byteLength,
            uploaded: hit.uploaded,
            customMetadata: hit.opts?.customMetadata,
          };
        }),
        truncated: next < all.length,
        cursor: next < all.length ? String(next) : undefined,
      };
    },
  };
  return bucket;
}

function makeAgentStorage() {
  const kv = new Map();
  let alarmAt = null;
  return {
    kv,
    get alarmAt() {
      return alarmAt;
    },
    async get(k) {
      return kv.get(k);
    },
    async put(k, v) {
      kv.set(k, v);
    },
    async delete(k) {
      return kv.delete(k);
    },
    async setAlarm(t) {
      alarmAt = t;
    },
    async deleteAlarm() {
      alarmAt = null;
    },
  };
}

function makeArchiveCore(bucket, overrides = {}) {
  const store = overrides.store ?? makeAgentStorage();
  let fakeNow = 1_700_000_000_000;
  let turn = 0;
  const seen = { explores: [], finishes: 0 };
  const fakeAi = overrides.ai ?? {
    async run() {
      turn += 1;
      if (turn === 1) {
        return {
          choices: [
            {
              message: {
                content: "Inspecting the parser",
                reasoning_content: "I should probe the parser with a large output.",
                tool_calls: [
                  {
                    id: "call-probe-1",
                    type: "function",
                    function: {
                      name: "run_sandbox_cmd",
                      arguments: JSON.stringify({
                        cmd: "python3 -c 'print(1)'",
                        timeout_sec: 30,
                      }),
                    },
                  },
                ],
              },
            },
          ],
          usage: { prompt_tokens: 120, completion_tokens: 30 },
        };
      }
      if (turn === 2) {
        return {
          choices: [
            {
              message: {
                content: "Campaign complete",
                reasoning_content: "No more probes needed.",
                tool_calls: [
                  {
                    id: "call-finish-1",
                    type: "function",
                    function: {
                      name: "finish_campaign",
                      arguments: JSON.stringify({ summary: "Probed parser; no bug." }),
                    },
                  },
                ],
              },
            },
          ],
          usage: { prompt_tokens: 80, completion_tokens: 20 },
        };
      }
      return {
        choices: [{ message: { content: "unexpected extra turn", tool_calls: [] } }],
        usage: { prompt_tokens: 1, completion_tokens: 1 },
      };
    },
  };
  const tools = {
    explore: async (input) => {
      seen.explores.push(input);
      if (input.action === "run_cmd") {
        return {
          ok: true,
          exit_code: 0,
          stdout: "X".repeat(MAX_ARCHIVED_TOOL_RESULT_CHARS + 5000),
          stderr: "",
        };
      }
      return { ok: true, files: [] };
    },
    runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
    submitAndVerifyFinding: async () => ({
      findingId: "finding-1",
      verified: true,
      status: "verified",
      verifierLogTail: "PASS",
    }),
    syncCampaignRecord: async () => undefined,
    ...(overrides.tools ?? {}),
  };
  const core = new CampaignAgentCore(store, fakeAi, tools, () => (fakeNow += 500), {
    archiveBucket: bucket,
  });
  return { core, store, seen };
}

async function startArchivedCampaign(core, overrides = {}) {
  return core.start({
    campaignId: overrides.campaignId ?? "camp-archive-1",
    repo: overrides.repo ?? "acme/app",
    baseSha: overrides.baseSha ?? "a".repeat(40),
    visibility: "public",
    ecosystem: "python",
    repoArtifactHash: "b".repeat(64),
    budgetUsd: 5,
    durationMs: 600_000,
    maxIterations: 5,
    user: overrides.user ?? "alice",
    startedBy: overrides.user ?? "alice",
    ...(overrides.archiveDate ? { archiveDate: overrides.archiveDate } : {}),
  });
}

describe("Campaign log R2 archive", () => {
  it("writes incremental event/iteration objects, truncates large tool output, and consolidates log.jsonl + manifest.json on completion", async () => {
    const fakeR2 = makeFakeR2();
    const { core } = makeArchiveCore(fakeR2);
    const state = await startArchivedCampaign(core);
    const identity = campaignArchiveIdentity({
      campaignId: state.campaignId,
      user: "alice",
      repo: "acme/app",
      date: state.archiveDate,
    });
    const keys = campaignArchiveKeys(identity);
    assert.equal(
      keys.prefix,
      `campaigns/acme/app/${state.archiveDate}/camp-archive-1`,
      "stable key prefix is campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>",
    );

    // Incremental start: session_start event exists before any iteration/final manifest.
    assert.ok(fakeR2.store.has(`${keys.events_prefix}/00000001.json`));
    assert.equal(fakeR2.store.has(keys.manifest), false);
    const sessionStart = JSON.parse(
      await fakeR2.get(`${keys.events_prefix}/00000001.json`).then((o) => o.text()),
    );
    assert.equal(sessionStart.type, "session_start");
    assert.equal(sessionStart.model, state.model);
    assert.ok(Array.isArray(sessionStart.initial_messages));

    // Step 1 writes incremental events + iteration object before campaign completion.
    await core.step();
    const iter1Key = `${keys.iterations_prefix}/iter-000001.json`;
    assert.ok(fakeR2.store.has(iter1Key), "per-iteration object must be written incrementally");
    assert.equal(fakeR2.store.has(keys.manifest), false, "manifest is only written at finalization");
    const iter1 = JSON.parse(await fakeR2.get(iter1Key).then((o) => o.text()));
    assert.equal(iter1.iteration, 1);
    assert.ok(iter1.events.some((e) => e.type === "assistant"));
    assert.ok(iter1.events.some((e) => e.type === "tool_result"));
    const iter1Types = iter1.events.map((e) => e.type);
    assert.ok(iter1Types.includes("log"), "structured log entries are archived incrementally");

    // Step 2 finishes the campaign and consolidates final objects.
    const final = await core.step();
    assert.equal(final.status, "completed");
    assert.ok(fakeR2.store.has(keys.log), "final log.jsonl must exist");
    assert.ok(fakeR2.store.has(keys.logs), "final logs.json must exist");
    assert.ok(fakeR2.store.has(keys.manifest), "final manifest.json must exist");
    assert.ok(fakeR2.store.has(`${keys.iterations_prefix}/iter-000002.json`));

    const logLines = (await fakeR2.get(keys.log).then((o) => o.text()))
      .trim()
      .split("\n")
      .map((l) => JSON.parse(l));
    assert.ok(logLines.length > 5);
    for (let i = 1; i < logLines.length; i++) {
      assert.ok(logLines[i].seq > logLines[i - 1].seq, "log.jsonl events are ordered by seq");
    }
    const assistant1 = logLines.find((e) => e.type === "assistant" && e.iteration === 1);
    assert.ok(assistant1);
    assert.equal(assistant1.content, "Inspecting the parser");
    assert.equal(assistant1.reasoning, "I should probe the parser with a large output.");
    assert.equal(assistant1.tool_calls[0].name, "run_sandbox_cmd");
    assert.match(assistant1.tool_calls[0].arguments, /python3 -c/);
    assert.equal(assistant1.usage.input_tokens, 120);
    assert.equal(assistant1.usage.output_tokens, 30);

    const toolResult = logLines.find((e) => e.type === "tool_result");
    assert.ok(toolResult);
    assert.equal(toolResult.tool, "run_sandbox_cmd");
    assert.equal(toolResult.truncated, true);
    assert.ok(typeof toolResult.result === "string");
    assert.match(toolResult.result, /truncated \d+ chars; full output stored at/);
    assert.ok(toolResult.full_output_key, "large tool output must have a full blob key");
    assert.ok(fakeR2.store.has(toolResult.full_output_key), "full tool output blob must exist");
    const fullBlob = await fakeR2.get(toolResult.full_output_key).then((o) => o.text());
    assert.ok(fullBlob.length > MAX_ARCHIVED_TOOL_RESULT_CHARS);
    assert.ok(fullBlob.includes("X".repeat(1000)));

    const logEntries = JSON.parse(await fakeR2.get(keys.logs).then((o) => o.text()));
    assert.ok(Array.isArray(logEntries));
    assert.ok(logEntries.some((e) => /Campaign started/.test(e.message)));
    assert.ok(logEntries.some((e) => /Campaign completed/.test(e.message)));

    const manifest = JSON.parse(await fakeR2.get(keys.manifest).then((o) => o.text()));
    assert.equal(manifest.schema_version, 1);
    assert.equal(manifest.campaign_id, "camp-archive-1");
    assert.equal(manifest.user, "alice");
    assert.equal(manifest.repo, "acme/app");
    assert.equal(manifest.commit, "a".repeat(40));
    assert.equal(manifest.base_sha, "a".repeat(40));
    assert.equal(manifest.model, state.model);
    assert.equal(manifest.iterations, 2);
    assert.equal(manifest.input_tokens, 200);
    assert.equal(manifest.output_tokens, 50);
    assert.equal(manifest.total_tokens, 250);
    assert.equal(manifest.status, "completed");
    assert.equal(manifest.outcome, "completed");
    assert.equal(manifest.findings_submitted, 0);
    assert.equal(manifest.findings_verified, 0);
    assert.deepEqual(manifest.finding_ids, []);
    assert.equal(manifest.started_at, state.startedAt);
    assert.ok(manifest.ended_at >= manifest.started_at);
    assert.ok(manifest.finalized_at >= manifest.ended_at);
    assert.equal(manifest.complete, true);
    assert.equal(manifest.keys.log, keys.log);
    assert.equal(manifest.keys.manifest, keys.manifest);
    assert.equal(manifest.event_count, logLines.length);
    assert.equal(manifest.log_entry_count, logEntries.length);
    assert.equal(manifest.model_provider, "cloudflare-workers-ai");
    assert.equal(manifest.prompt_version, state.promptVersion);
    assert.ok(manifest.prompt_hash && manifest.prompt_hash.length >= 16);
    assert.equal(manifest.date, state.archiveDate);
    assert.equal(manifest.campaignId, "camp-archive-1");
    assert.equal(manifest.job_id, "camp-archive-1");
    assert.ok(fakeR2.store.has(keys.summary));
    assert.ok(fakeR2.store.has(keys.artifacts_index));
    assert.ok(fakeR2.store.has(keys.findings_index));
    assert.ok(fakeR2.store.has(keys.fixes_index));
    assert.ok(fakeR2.store.has(keys.index_entry));
    assert.ok(fakeR2.store.has(keys.global_index));
    const summary = JSON.parse(await fakeR2.get(keys.summary).then((o) => o.text()));
    assert.equal(summary.outcome, "completed");
    assert.equal(summary.estimated_cost_usd, manifest.estimated_cost_usd);
    assert.equal(summary.prompt_hash, manifest.prompt_hash);
    const artifacts = JSON.parse(await fakeR2.get(keys.artifacts_index).then((o) => o.text()));
    assert.ok(Array.isArray(artifacts));
    assert.ok(artifacts.some((a) => a.kind === "tool-output" && a.sha256 && a.size > 0));
    assert.equal(manifest.artifacts.length, artifacts.length);
    const globalIndex = await fakeR2.get(keys.global_index).then((o) => o.text());
    assert.match(globalIndex, /camp-archive-1/);
    assert.match(globalIndex, /manifest_key/);
    for (const event of logLines) {
      assert.equal(event.campaignId, "camp-archive-1");
      assert.equal(event.jobId, "camp-archive-1");
      assert.equal(event.repo, "acme/app");
      assert.equal(event.commit, "a".repeat(40));
    }
  });

  it("captures finding ids in the manifest and handles R2 failures without crashing the campaign", async () => {
    const failingR2 = makeFakeR2({
      fail: { get: true, put: true, list: true, delete: true },
    });
    const { core } = makeArchiveCore(failingR2, {
      tools: {
        submitAndVerifyFinding: async () => ({
          findingId: "finding-xyz",
          verified: true,
          status: "verified",
          verifierLogTail: "PASS",
        }),
      },
    });
    const state = await startArchivedCampaign(core, { campaignId: "camp-r2-down" });
    assert.equal(state.status, "running");
    await core.step();
    const final = await core.step();
    assert.equal(final.status, "completed", "R2 errors must not crash or pause the campaign");
    assert.ok((await core.getLogs(50)).some((e) => /Campaign completed/.test(e.message)));

    const okR2 = makeFakeR2();
    let findingTurn = 0;
    const ok = makeArchiveCore(okR2, {
      ai: {
        async run() {
          findingTurn += 1;
          if (findingTurn === 1) {
            return {
              choices: [
                {
                  message: {
                    content: "Submitting a finding",
                    tool_calls: [
                      {
                        id: "call-submit-1",
                        type: "function",
                        function: {
                          name: "submit_finding",
                          arguments: JSON.stringify({
                            bug_slug: "parser-overflow",
                            title: "Parser overflow",
                            severity: "high",
                            repro_cmd: "pytest",
                            repro_patch: "diff --git a/t.py b/t.py",
                            fix_patch: "diff --git a/a.py b/a.py",
                            report_md: "# Bug",
                          }),
                        },
                      },
                    ],
                  },
                },
              ],
              usage: { prompt_tokens: 50, completion_tokens: 20 },
            };
          }
          return {
            choices: [
              {
                message: {
                  content: "Done",
                  tool_calls: [
                    {
                      id: "call-finish-2",
                      type: "function",
                      function: {
                        name: "finish_campaign",
                        arguments: JSON.stringify({ summary: "Verified finding-xyz." }),
                      },
                    },
                  ],
                },
              },
            ],
            usage: { prompt_tokens: 40, completion_tokens: 10 },
          };
        },
      },
      tools: {
        submitAndVerifyFinding: async () => ({
          findingId: "finding-xyz",
          verified: true,
          status: "verified",
          verifierLogTail: "PASS",
        }),
      },
    });
    await ok.core.start({
      campaignId: "camp-finding-1",
      repo: "acme/app",
      baseSha: "c".repeat(40),
      visibility: "public",
      ecosystem: "python",
      repoArtifactHash: "d".repeat(64),
      budgetUsd: 5,
      durationMs: 600_000,
      maxIterations: 5,
      user: "alice",
    });
    await ok.core.step();
    const done = await ok.core.step();
    assert.equal(done.status, "completed");
    const keys = campaignArchiveKeys(
      campaignArchiveIdentity({
        campaignId: "camp-finding-1",
        user: "alice",
        repo: "acme/app",
        date: done.archiveDate,
      }),
    );
    const manifest = JSON.parse(await okR2.get(keys.manifest).then((o) => o.text()));
    assert.equal(manifest.status, "completed");
    assert.equal(manifest.outcome, "completed");
    assert.equal(manifest.findings_submitted, 1);
    assert.equal(manifest.findings_verified, 1);
    assert.deepEqual(manifest.finding_ids, ["finding-xyz"]);
    assert.equal(manifest.findings.length, 1);
    assert.equal(manifest.findings[0].finding_id, "finding-xyz");
    assert.equal(manifest.fixes.length, 1);
    assert.equal(manifest.verifier_results[0].verified, true);
    assert.ok(okR2.store.has(manifest.findings[0].finding_key));
    assert.ok(okR2.store.has(manifest.fixes[0].fix_key));
    const findingObj = JSON.parse(
      await okR2.get(manifest.findings[0].finding_key).then((o) => o.text()),
    );
    assert.equal(findingObj.title, "Parser overflow");
    assert.equal(findingObj.evidence.report_md, "# Bug");
    assert.ok(okR2.store.has(findingObj.patches.repro_patch_key));
    assert.ok(okR2.store.has(findingObj.patches.fix_patch_key));
    assert.ok(okR2.store.has(findingObj.patches.report_key));
    assert.ok(manifest.artifacts.some((a) => a.kind === "patches"));
    assert.ok(manifest.artifacts.some((a) => a.kind === "reports"));
    assert.ok(manifest.artifacts.some((a) => a.kind === "verifier-logs"));
  });

  it("retrieves archived logs via REST and MCP, lists objects/downloads, and enforces ownership", async () => {
    const fakeR2 = makeFakeR2();
    const archiveDate = new Date().toISOString().slice(0, 10);
    const { core } = makeArchiveCore(fakeR2);
    await startArchivedCampaign(core, {
      campaignId: "camp-retrieve-1",
      user: "alice",
      repo: "acme/app",
      archiveDate,
    });
    await core.step();
    const final = await core.step();
    assert.equal(final.status, "completed");

    const tables = {
      artifacts: new MemoryKeystoneTable(),
      jobs: new MemoryKeystoneTable(),
      device_tokens: new MemoryKeystoneTable(),
      snapshots: new MemoryKeystoneTable(),
      config: new MemoryKeystoneTable(),
      campaigns: new MemoryKeystoneTable(),
      findings: new MemoryKeystoneTable(),
    };
    const storage = new SpockStorage({
      artifacts: tables.artifacts,
      jobs: tables.jobs,
      tokens: tables.device_tokens,
      snapshots: tables.snapshots,
      config: tables.config,
      campaigns: tables.campaigns,
      findings: tables.findings,
    });
    await storage.createCampaign({
      id: "camp-retrieve-1",
      repo: "acme/app",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "python",
      durationMs: 600_000,
      budgetUsd: 5,
      user: "alice",
    });
    await storage.updateCampaign("camp-retrieve-1", { status: "completed", spentUsd: 0.1 });

    const mod = await import(`../src/index.ts?archive-test=${Date.now()}_${Math.random()}`).catch(
      async () => {
        const nodeModule = await import("node:module");
        const hooks = nodeModule.registerHooks({
          resolve(specifier, context, nextResolve) {
            if (specifier === "cloudflare:workers") {
              return {
                shortCircuit: true,
                url: "data:text/javascript,export class DurableObject { constructor(ctx, env) { this.ctx = ctx; this.env = env; } } export class WorkerEntrypoint {} export class RpcTarget {}",
              };
            }
            if (specifier === "keystonedb/server") {
              return {
                shortCircuit: true,
                url: `data:text/javascript,${encodeURIComponent(
                  `export class Keystone {}
                   export class KeystoneOutboxDrainerDO {}
                   export class KeystoneRouterDO {}
                   export class KeystoneShardDO {}
                   export class KeystoneTable {
                     constructor(env, table) {
                       this._inner = env && env.__tables && env.__tables[String(table)];
                       if (!this._inner) throw new Error("missing mock KeystoneTable for " + String(table));
                     }
                     get(k) { return this._inner.get(k); }
                     put(k, v, o) { return this._inner.put(k, v, o); }
                     rm(k, o) { return this._inner.rm(k, o); }
                     scan(t, o) { return this._inner.scan(t, o); }
                     stats() { return this._inner.stats(); }
                   }`,
                )}`,
              };
            }
            if (specifier === "keystonedb/client") {
              return {
                shortCircuit: true,
                url: `data:text/javascript,${encodeURIComponent(
                  `export class KeystoneReadCache {
                     constructor(table) { this._table = table; }
                     get(k) { return this._table.get(k); }
                     put(k, v, o) { return this._table.put(k, v, o); }
                     rm(k, o) { return this._table.rm(k, o); }
                   }`,
                )}`,
              };
            }
            return nextResolve(specifier, context);
          },
        });
        try {
          return await import(`../src/index.ts?archive-test=${Date.now()}_${Math.random()}`);
        } finally {
          hooks.deregister();
        }
      },
    );

    const env = { __tables: tables, CAMPAIGN_LOGS: fakeR2, SPOCK_PUBLIC_PORTAL: "1" };
    const fakeExecCtx = { waitUntil() {}, passThroughOnException() {} };

    // REST: default response shape keeps `{ logs }` and adds source/manifest.
    const restRes = await mod.app.fetch(
      new Request("http://127.0.0.1/v1/campaigns/camp-retrieve-1/logs?limit=20"),
      env,
      fakeExecCtx,
    );
    assert.equal(restRes.status, 200);
    const restJson = await restRes.json();
    assert.ok(Array.isArray(restJson.logs));
    assert.equal(restJson.source, "r2");
    assert.ok(restJson.logs.some((e) => /Campaign started/.test(e.message)));
    assert.equal(restJson.manifest.campaign_id, "camp-retrieve-1");

    // REST: include_archive lists objects + download URL template.
    const archiveRes = await mod.app.fetch(
      new Request(
        "http://127.0.0.1/v1/campaigns/camp-retrieve-1/logs?include_archive=1",
      ),
      env,
      fakeExecCtx,
    );
    assert.equal(archiveRes.status, 200);
    const archiveJson = await archiveRes.json();
    assert.equal(
      archiveJson.archive.prefix,
      `campaigns/acme/app/${archiveDate}/camp-retrieve-1`,
    );
    const relKeys = archiveJson.archive.objects.map((o) => o.relative_key);
    assert.ok(relKeys.includes("manifest.json"));
    assert.ok(relKeys.includes("summary.json"));
    assert.ok(relKeys.includes("log.jsonl"));
    assert.ok(relKeys.some((k) => k.startsWith("iterations/")));
    assert.ok(relKeys.some((k) => k.startsWith("events/")));
    assert.ok(relKeys.some((k) => k.startsWith("artifacts/")));
    assert.match(archiveJson.archive.download_url_template, /logs\/download\?object=/);

    // REST: authenticated download of log.jsonl and manifest.json.
    const dlRes = await mod.app.fetch(
      new Request(
        "http://127.0.0.1/v1/campaigns/camp-retrieve-1/logs/download?object=log.jsonl",
      ),
      env,
      fakeExecCtx,
    );
    assert.equal(dlRes.status, 200);
    assert.match(dlRes.headers.get("content-disposition") ?? "", /attachment/);
    const dlText = await dlRes.text();
    assert.match(dlText, /Inspecting the parser/);
    assert.match(dlText, /run_sandbox_cmd/);

    const badObj = await mod.app.fetch(
      new Request(
        "http://127.0.0.1/v1/campaigns/camp-retrieve-1/logs/download?object=../../secret",
      ),
      env,
      fakeExecCtx,
    );
    assert.equal(badObj.status, 400);

    // MCP: operator retrieval from R2 with archive listing + inline object.
    const mcpDeps = {
      storage,
      version: "0.21.0",
      runtimes: ["wasm"],
      user: "operator",
      scope: "operator",
      runInlineCommand: async () => ({
        jobId: "j",
        response: { exit_code: 0, stdout: "{}", stderr: "", elapsed_ms: 1, runner_id: "r" },
      }),
      getCampaignLogs: async (id, limit, afterSeq, opts) => {
        const camp = await storage.getCampaign(id);
        return mod.getCampaignLogsService(env, id, limit, afterSeq, camp, opts);
      },
    };
    const mcpRes = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 1,
          method: "tools/call",
          params: {
            name: "spock_cloud_campaign_logs",
            arguments: { campaign_id: "camp-retrieve-1", include_archive: true },
          },
        }),
      }),
      mcpDeps,
    ).then((r) => r.json());
    const mcpPayload = JSON.parse(mcpRes.result.content[0].text);
    assert.equal(mcpPayload.source, "r2");
    assert.ok(mcpPayload.logs.some((e) => /Campaign completed/.test(e.message)));
    assert.ok(mcpPayload.archive.objects.some((o) => o.relative_key === "manifest.json"));

    const mcpObjRes = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 2,
          method: "tools/call",
          params: {
            name: "spock_cloud_campaign_logs",
            arguments: {
              campaign_id: "camp-retrieve-1",
              archive_object: "manifest.json",
            },
          },
        }),
      }),
      mcpDeps,
    ).then((r) => r.json());
    const mcpObjPayload = JSON.parse(mcpObjRes.result.content[0].text);
    assert.equal(mcpObjPayload.object.relative_key, "manifest.json");
    assert.match(mcpObjPayload.object.text, /camp-retrieve-1/);

    // MCP ownership: user-scoped caller with a different repo allowlist gets "not found".
    const deniedMcpRes = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 3,
          method: "tools/call",
          params: {
            name: "spock_cloud_campaign_logs",
            arguments: { campaign_id: "camp-retrieve-1" },
          },
        }),
      }),
      {
        ...mcpDeps,
        user: "bob",
        scope: "user",
        allowedRepos: new Set(["other/repo"]),
      },
    ).then((r) => r.json());
    const deniedText = deniedMcpRes.result.content[0].text;
    assert.match(deniedText, /not found/i);

    // REST ownership via public /v1 bearer token allowlist.
    const tokOther = "spock_archive_other_token";
    const tokAllowed = "spock_archive_allowed_token";
    await storage.saveDeviceToken(await sha256Hex(new TextEncoder().encode(tokOther)), {
      id: "tok-other",
      user: "bob",
      githubUserId: 2002,
      scope: "user",
      allowedRepos: ["other/repo"],
      deviceName: "other",
      createdAt: Date.now(),
    });
    await storage.saveDeviceToken(await sha256Hex(new TextEncoder().encode(tokAllowed)), {
      id: "tok-allowed",
      user: "alice",
      githubUserId: 2001,
      scope: "user",
      allowedRepos: ["acme/app"],
      deviceName: "allowed",
      createdAt: Date.now(),
    });
    const deniedRest = await mod.publicApp.fetch(
      new Request("https://spock.cloud/v1/campaigns/camp-retrieve-1/logs", {
        headers: { authorization: `Bearer ${tokOther}` },
      }),
      env,
      fakeExecCtx,
    );
    assert.equal(deniedRest.status, 404);
    const allowedRest = await mod.publicApp.fetch(
      new Request("https://spock.cloud/v1/campaigns/camp-retrieve-1/logs", {
        headers: { authorization: `Bearer ${tokAllowed}` },
      }),
      env,
      fakeExecCtx,
    );
    assert.equal(allowedRest.status, 200);
    const allowedJson = await allowedRest.json();
    assert.equal(allowedJson.source, "r2");
    assert.ok(allowedJson.logs.length > 0);
    assert.equal(
      resolveCampaignArchiveObjectKey(
        campaignArchiveIdentity({
          campaignId: "camp-retrieve-1",
          user: "alice",
          repo: "acme/app",
          date: archiveDate,
        }),
        "../escape",
      ),
      null,
    );
  });
});
