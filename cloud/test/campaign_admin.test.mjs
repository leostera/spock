import assert from "node:assert/strict";
import { describe, it } from "node:test";

import { isAdmin, isBootstrapAdmin } from "../src/auth.ts";
import { handleMcpRequest } from "../src/mcp.ts";
import { sha256Hex } from "../src/protocol.ts";
import { MemoryKeystoneTable, SpockStorage } from "../src/storage.ts";
import { ADMIN_ONLY_CAMPAIGN_MESSAGE, canStartCampaigns } from "../web/helpers.ts";

function makeStorageTables() {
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
  return { tables, storage };
}

const fakeExecCtx = {
  waitUntil() {},
  passThroughOnException() {},
};

async function withWorkerModule(fn) {
  const mod = await import("node:module");
  const hooks = mod.registerHooks({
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
    const workerMod = await import(`../src/index.ts?admin_test=${Date.now()}_${Math.random()}`);
    return await fn(workerMod);
  } finally {
    hooks.deregister();
  }
}

async function putSession(storage, rawToken, session) {
  const hash = await sha256Hex(new TextEncoder().encode(rawToken));
  await storage.putPortalSession(hash, {
    createdAt: Date.now(),
    expiresAt: Date.now() + 3600_000,
    ...session,
  });
}

async function putDeviceToken(storage, rawToken, rec) {
  const hash = await sha256Hex(new TextEncoder().encode(rawToken));
  await storage.saveDeviceToken(hash, {
    id: `tok-${Math.random().toString(36).slice(2)}`,
    deviceName: "test",
    createdAt: Date.now(),
    revoked: false,
    ...rec,
  });
}

describe("admin policy helpers", () => {
  it("isAdmin fails closed by default and accepts explicit/admin/operator/bootstrap identities", () => {
    assert.equal(isAdmin({ user: "random" }, {}), false);
    assert.equal(isAdmin({ user: "leostera" }, {}), false, "no implicit owner admin when env unset");
    assert.equal(isAdmin({ user: "random", scope: "user" }, {}), false);
    assert.equal(isAdmin({ user: "random", scope: "operator" }, {}), true);
    assert.equal(isAdmin({ user: "random", isAdmin: true }, {}), true);
    assert.equal(isAdmin({ user: "LeoStEra" }, { SPOCK_ADMIN_GITHUB_LOGINS: "leostera, alice" }), true);
    assert.equal(isAdmin({ user: "bob" }, { SPOCK_ADMIN_GITHUB_LOGINS: "leostera, alice" }), false);
    assert.equal(isAdmin({ user: "bob", githubUserId: 42 }, { SPOCK_ADMIN_GITHUB_IDS: "7, 42" }), true);
    assert.equal(isAdmin({ user: "bob", githubUserId: 43 }, { SPOCK_ADMIN_GITHUB_IDS: "7, 42" }), false);
    assert.equal(isBootstrapAdmin({ SPOCK_ADMIN_GITHUB_LOGINS: "" }, "", 0), false);
    assert.equal(isBootstrapAdmin({ SPOCK_ADMIN_GITHUB_LOGINS: "leostera" }, "LEOSTERA"), true);
  });

  it("web canStartCampaigns matches portal operator/admin flags", () => {
    assert.equal(canStartCampaigns(null), false);
    assert.equal(canStartCampaigns({}), false);
    assert.equal(canStartCampaigns({ tier: "foss", operator: false }), false);
    assert.equal(canStartCampaigns({ tier: "pro", operator: false }), false);
    assert.equal(canStartCampaigns({ tier: "admin", operator: true }), true);
    assert.equal(canStartCampaigns({ tier: "foss", operator: true }), true);
    assert.match(ADMIN_ONLY_CAMPAIGN_MESSAGE, /only be started by admins/i);
  });
});

describe("portal admin gating for campaign starts", () => {
  it("gates scan/create/start with 403 for non-admins while keeping schedule config, campaign reads, and existing-campaign controls working", async () => {
    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const env = {
        __tables: tables,
        SPOCK_ADMIN_GITHUB_LOGINS: "bootstrap-admin",
        CAMPAIGN_AGENT: {
          getByName() {
            return {
              async fetch(url) {
                const path = String(url);
                if (path.includes("/start") || path.includes("/resume")) {
                  return Response.json({ state: { status: "running", spentUsd: 0 } });
                }
                if (path.includes("/stop")) {
                  return Response.json({ state: { status: "cancelled", spentUsd: 0 } });
                }
                if (path.includes("/pause")) {
                  return Response.json({ state: { status: "paused", spentUsd: 0 } });
                }
                if (path.includes("/status")) {
                  return Response.json({ state: { status: "running" } });
                }
                if (path.includes("/logs")) return Response.json({ logs: [] });
                return Response.json({ state: { status: "paused", spentUsd: 0 } });
              },
            };
          },
        },
      };

      const nonAdminSid = "sess-non-admin-campaign-gate";
      await putSession(storage, nonAdminSid, {
        id: "s-nonadmin",
        githubUserId: 201,
        login: "maintainer",
        name: "Maintainer",
        maintainedRepos: [
          { repo: "acme/repo", org: "acme", name: "repo", ecosystem: "rust", role: "admin", installationId: 1, private: false, pvrEnabled: false, hasSecurityMd: false, defaultBranch: "main" },
        ],
      });
      const maintained = [
        { repo: "acme/repo", org: "acme", name: "repo", ecosystem: "rust", role: "admin", installationId: 1, private: false, pvrEnabled: false, hasSecurityMd: false, defaultBranch: "main" },
      ];
      const adminSid = "sess-admin-campaign-gate";
      await putSession(storage, adminSid, {
        id: "s-admin",
        githubUserId: 999,
        login: "rootadmin",
        name: "Root",
        maintainedRepos: maintained,
      });
      await storage.setUserTier(999, "admin", "bootstrap");
      const bootstrapSid = "sess-bootstrap-campaign-gate";
      await putSession(storage, bootstrapSid, {
        id: "s-bootstrap",
        githubUserId: 1000,
        login: "bootstrap-admin",
        name: "Bootstrap",
        maintainedRepos: maintained,
      });

      await storage.upsertConnectedRepo({
        repo: "acme/repo",
        org: "acme",
        name: "repo",
        ecosystem: "rust",
        role: "admin",
        installationId: 1,
        connected: true,
        pvrEnabled: false,
        hasSecurityMd: false,
        trigger: "manual",
        allowAutoPr: false,
        prAsDraft: true,
        maxOpenPrs: 2,
        connectedBy: "maintainer",
        updatedAt: Date.now(),
      });
      await storage.createCampaign({
        id: "camp-running",
        repo: "acme/repo",
        baseSha: "a".repeat(40),
        visibility: "public",
        durationMs: 60_000,
        budgetUsd: 5,
        user: "github:maintainer",
        startedBy: "github:maintainer",
      });
      await storage.updateCampaign("camp-running", { status: "running" });
      await storage.createCampaign({
        id: "camp-paused",
        repo: "acme/repo",
        baseSha: "b".repeat(40),
        visibility: "public",
        durationMs: 60_000,
        budgetUsd: 5,
        user: "github:maintainer",
        startedBy: "github:maintainer",
      });
      await storage.updateCampaign("camp-paused", { status: "paused" });

      const post = (path, sid, body, method = "POST") =>
        mod.publicApp.fetch(
          new Request(`https://spock.cloud${path}`, {
            method,
            headers: {
              cookie: `spock_gh_session=${sid}`,
              origin: "https://spock.cloud",
              "content-type": "application/json",
            },
            ...(body !== undefined ? { body: JSON.stringify(body) } : {}),
          }),
          env,
          fakeExecCtx,
        );

      // Non-admin: all campaign-start paths are denied with the clear 403.
      for (const [path, body, method] of [
        ["/api/repos/scan", { repo: "acme/repo" }, "POST"],
        ["/api/campaigns", { repo: "acme/repo", base_sha: "c".repeat(40), budget_usd: 5, duration_ms: 60_000 }, "POST"],
        ["/api/campaigns/camp-paused/start", {}, "POST"],
      ]) {
        const res = await post(path, nonAdminSid, body, method);
        assert.equal(res.status, 403, `non-admin ${method} ${path} must be 403`);
        assert.deepEqual(await res.json(), { error: "campaigns can only be started by admins" });
      }
      assert.equal((await storage.listCampaigns(50)).length, 2, "denied requests must not create campaigns");

      // Non-admin: allowed actions keep working.
      const settingsRes = await post("/api/settings", nonAdminSid, { defaultTrigger: "nightly" }, "PUT");
      assert.equal(settingsRes.status, 200);
      const repoCfgRes = await post(
        "/api/repos",
        nonAdminSid,
        { updates: [{ repo: "acme/repo", trigger: "nightly", durationMinutes: 45 }] },
        "PUT",
      );
      assert.equal(repoCfgRes.status, 200, "non-admin can configure schedules");
      assert.equal((await storage.getConnectedRepo("acme/repo"))?.trigger, "nightly");

      const readRes = await post("/api/campaigns/camp-running", nonAdminSid, undefined, "GET");
      assert.equal(readRes.status, 200, "non-admin can read campaign status/logs");
      const meRes = await post("/api/me", nonAdminSid, undefined, "GET");
      assert.equal(meRes.status, 200);
      const meJson = await meRes.json();
      assert.equal(meJson.operator, false);
      assert.equal(meJson.tier, "foss");

      const stopRes = await post("/api/repos/scan/stop", nonAdminSid, { campaign_id: "camp-running" });
      assert.equal(stopRes.status, 200, "non-admin maintainer can stop existing campaign");
      const pauseRes = await post("/api/campaigns/camp-paused/resume", nonAdminSid, {});
      assert.equal(pauseRes.status, 200, "non-admin maintainer can control existing campaign");

      // Admin by tier: can scan (already running short-circuit), create, and start.
      const adminScan = await post("/api/repos/scan", adminSid, { repo: "acme/repo" });
      assert.equal(adminScan.status, 200);
      assert.equal((await adminScan.json()).already_running, true);

      const adminCreate = await post("/api/campaigns", adminSid, {
        repo: "acme/repo",
        base_sha: "c".repeat(40),
        budget_usd: 5,
        duration_ms: 60_000,
      });
      assert.equal(adminCreate.status, 201);
      const adminCreated = await adminCreate.json();
      assert.ok(adminCreated.campaign?.id);

      // Bootstrap env allowlist admin (no tier set) also passes the gate.
      const bootCreate = await post("/api/campaigns", bootstrapSid, {
        repo: "acme/repo",
        base_sha: "d".repeat(40),
        budget_usd: 5,
        duration_ms: 60_000,
      });
      assert.equal(bootCreate.status, 201, "SPOCK_ADMIN_GITHUB_LOGINS bootstrap admin must be allowed");

      // Admin start uses repo_artifact_hash to avoid network staging.
      await storage.updateCampaignDefaults({ maxConcurrentCampaigns: 10 });
      const startable = await storage.createCampaign({
        id: "camp-admin-start",
        repo: "acme/other",
        baseSha: "e".repeat(40),
        visibility: "public",
        durationMs: 60_000,
        budgetUsd: 5,
        user: "rootadmin",
        startedBy: "rootadmin",
      });
      assert.ok(startable);
      const adminStart = await post("/api/campaigns/camp-admin-start/start", adminSid, {
        repo_artifact_hash: "f".repeat(64),
      });
      assert.equal(adminStart.status, 200, "admin can start a campaign");
      assert.equal((await storage.getCampaign("camp-admin-start"))?.status, "running");
    });
  });
});

describe("operator/public REST and MCP admin gating for campaign starts", () => {
  it("gates /v1/campaigns create/start for non-admin tokens and allows admins; inline check/prove still work", async () => {
    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const env = {
        __tables: tables,
        SPOCK_PUBLIC_PORTAL: "1",
        SPOCK_ADMIN_GITHUB_LOGINS: "bootstrap-admin",
        SPOCK_RUNNER: {
          getByName() {
            return {
              async fetch() {
                return Response.json({
                  runner_id: "runner-1",
                  exit_code: 0,
                  stdout: "ok",
                  stderr: "",
                  elapsed_ms: 5,
                });
              },
            };
          },
        },
      };

      const nonAdminTok = "spock_non_admin_rest_token";
      await putDeviceToken(storage, nonAdminTok, {
        user: "maintainer",
        githubUserId: 301,
        scope: "user",
        allowedRepos: ["acme/repo"],
      });
      const operatorTok = "spock_operator_rest_token";
      await putDeviceToken(storage, operatorTok, {
        user: "operator",
        scope: "operator",
      });
      const bootstrapTok = "spock_bootstrap_rest_token";
      await putDeviceToken(storage, bootstrapTok, {
        user: "bootstrap-admin",
        githubUserId: 302,
        scope: "user",
        allowedRepos: ["acme/repo"],
      });

      const createBody = {
        repo: "acme/repo",
        base_sha: "a".repeat(40),
        budget_usd: 5,
        duration_ms: 60_000,
      };
      for (const path of ["/v1/campaigns", "/v1/campaigns/camp-x/start"]) {
        const res = await mod.publicApp.fetch(
          new Request(`https://spock.cloud${path}`, {
            method: "POST",
            headers: {
              authorization: `Bearer ${nonAdminTok}`,
              "content-type": "application/json",
            },
            body: JSON.stringify(createBody),
          }),
          env,
          fakeExecCtx,
        );
        assert.equal(res.status, 403, `non-admin ${path} must be 403`);
        assert.deepEqual(await res.json(), { error: "campaigns can only be started by admins" });
      }

      // Admin operator token can create via public /v1.
      const adminCreate = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/campaigns", {
          method: "POST",
          headers: {
            authorization: `Bearer ${operatorTok}`,
            "content-type": "application/json",
          },
          body: JSON.stringify(createBody),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(adminCreate.status, 201);
      assert.ok((await adminCreate.json()).campaign?.id);

      // Bootstrap login admin with a user-scope token also passes.
      const bootCreate = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/campaigns", {
          method: "POST",
          headers: {
            authorization: `Bearer ${bootstrapTok}`,
            "content-type": "application/json",
          },
          body: JSON.stringify(createBody),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(bootCreate.status, 201, "bootstrap admin user token must be allowed");

      // Non-admin inline check/prove remain allowed (not campaigns).
      const checkRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/check", {
          method: "POST",
          headers: {
            authorization: `Bearer ${nonAdminTok}`,
            "content-type": "application/json",
          },
          body: JSON.stringify({
            files: [{ path: "spec/a.spock", hash: "a".repeat(64) }],
            paths: ["spec/a.spock"],
          }),
        }),
        env,
        fakeExecCtx,
      );
      // Request passes the admin gate and reaches the check handler (artifact-missing 400/404 or runner response, never 403).
      assert.notEqual(checkRes.status, 403, "non-admin inline check must not be admin-gated");

      // Operator app (loopback local-dev is operator/admin) still allows create.
      const opCreate = await mod.app.fetch(
        new Request("http://127.0.0.1/v1/campaigns", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify(createBody),
        }),
        { __tables: tables },
        fakeExecCtx,
      );
      assert.equal(opCreate.status, 201);
    });
  });

  it("returns MCP tool errors for non-admin campaign starts, allows admin starts, and keeps non-admin reads/checks working", async () => {
    const { storage } = makeStorageTables();
    let scanCalls = 0;
    let startCalls = 0;
    const baseDeps = {
      storage,
      version: "0.21.0",
      runtimes: ["wasm"],
      user: "maintainer",
      scope: "user",
      allowedRepos: new Set(["acme/repo"]),
      listRepos: async () => [{ repo: "acme/repo", connected: true }],
      scanRepo: async () => {
        scanCalls += 1;
        return { campaign: { id: "camp-scan" }, already_running: true };
      },
      startCampaign: async (id) => {
        startCalls += 1;
        return { campaign: { id }, state: { status: "running" } };
      },
      runInlineCommand: async () => ({
        jobId: "job-check",
        response: { exit_code: 0, stdout: "{}", stderr: "", elapsed_ms: 1, runner_id: "r1" },
      }),
    };

    const call = async (deps, name, args = {}) => {
      const res = await handleMcpRequest(
        new Request("https://spock.cloud/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 1,
            method: "tools/call",
            params: { name, arguments: args },
          }),
        }),
        deps,
      );
      return res.json();
    };

    for (const name of ["spock_cloud_repo_scan", "spock_repo_scan", "spock_cloud_campaign_create", "spock_cloud_campaign_start"]) {
      const body = await call(baseDeps, name, {
        repo: "acme/repo",
        base_sha: "a".repeat(40),
        campaign_id: "camp-1",
      });
      assert.equal(body.result.isError, true, `non-admin ${name} must return an MCP tool error`);
      assert.equal(
        JSON.parse(body.result.content[0].text).error,
        "campaigns can only be started by admins",
      );
    }
    assert.equal(scanCalls, 0, "non-admin scanRepo must not be invoked");
    assert.equal(startCalls, 0, "non-admin startCampaign must not be invoked");

    // Non-admin reads and inline checks remain available.
    const listBody = await call(baseDeps, "spock_cloud_campaign_list", {});
    assert.notEqual(listBody.result.isError, true);
    const checkBody = await call(baseDeps, "spock_cloud_check", { source: "module M {}" });
    assert.notEqual(checkBody.result.isError, true);
    assert.equal(JSON.parse(checkBody.result.content[0].text).job_id, "job-check");

    // tools/list stays user-safe for non-admins, full for admins.
    const listTools = async (deps) => {
      const res = await handleMcpRequest(
        new Request("https://spock.cloud/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ jsonrpc: "2.0", id: 2, method: "tools/list" }),
        }),
        deps,
      );
      return (await res.json()).result.tools.map((t) => t.name);
    };
    const nonAdminTools = await listTools(baseDeps);
    assert.ok(!nonAdminTools.includes("spock_cloud_repo_scan"), "non-admin tools/list must omit repo_scan");
    assert.ok(!nonAdminTools.includes("spock_cloud_campaign_start"));
    assert.ok(!nonAdminTools.includes("spock_cloud_campaign_create"));
    assert.ok(!nonAdminTools.includes("spock_cloud_finding_publish"));
    assert.ok(nonAdminTools.includes("spock_cloud_repos_list"));
    assert.ok(nonAdminTools.includes("spock_cloud_repo_connect"));
    assert.ok(nonAdminTools.includes("spock_cloud_campaign_list"));
    assert.ok(nonAdminTools.includes("spock_cloud_campaign_status"));
    assert.ok(nonAdminTools.includes("spock_cloud_campaign_logs"));
    assert.ok(nonAdminTools.includes("spock_cloud_campaign_stop"));
    assert.ok(nonAdminTools.includes("spock_cloud_check"));
    assert.ok(nonAdminTools.includes("spock_cloud_prove"));

    const adminDeps = { ...baseDeps, isAdmin: true };
    const adminTools = await listTools(adminDeps);
    assert.ok(adminTools.includes("spock_cloud_repo_scan"));
    assert.ok(adminTools.includes("spock_cloud_campaign_start"));
    assert.ok(adminTools.includes("spock_cloud_campaign_create"));
    assert.ok(adminTools.includes("spock_cloud_finding_publish"));

    const adminScan = await call(adminDeps, "spock_cloud_repo_scan", { repo: "acme/repo" });
    assert.notEqual(adminScan.result.isError, true);
    assert.equal(scanCalls, 1);
    const adminStart = await call(adminDeps, "spock_cloud_campaign_start", { campaign_id: "camp-1" });
    assert.notEqual(adminStart.result.isError, true);
    assert.equal(startCalls, 1);
  });

  it("gates public /mcp device tokens by resolved admin identity", async () => {
    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const env = {
        __tables: tables,
        SPOCK_PUBLIC_PORTAL: "1",
        SPOCK_ADMIN_GITHUB_LOGINS: "bootstrap-admin",
      };
      await storage.upsertConnectedRepo({
        repo: "acme/repo",
        org: "acme",
        name: "repo",
        ecosystem: "rust",
        role: "admin",
        connected: true,
        pvrEnabled: false,
        hasSecurityMd: false,
        trigger: "nightly",
        allowAutoPr: false,
        prAsDraft: true,
        maxOpenPrs: 2,
        connectedBy: "maintainer",
        updatedAt: Date.now(),
      });
      await storage.createCampaign({
        id: "camp-existing",
        repo: "acme/repo",
        baseSha: "a".repeat(40),
        visibility: "public",
        durationMs: 60_000,
        budgetUsd: 5,
        user: "github:maintainer",
      });
      await storage.updateCampaign("camp-existing", { status: "running" });

      const userTok = "spock_mcp_non_admin_token";
      await putDeviceToken(storage, userTok, {
        user: "maintainer",
        githubUserId: 401,
        scope: "user",
        allowedRepos: ["acme/repo"],
      });
      const adminTok = "spock_mcp_bootstrap_admin_token";
      await putDeviceToken(storage, adminTok, {
        user: "bootstrap-admin",
        githubUserId: 402,
        scope: "user",
        allowedRepos: ["acme/repo"],
      });

      const mcpCall = (token, name, args = {}) =>
        mod.publicApp.fetch(
          new Request("https://spock.cloud/mcp", {
            method: "POST",
            headers: {
              authorization: `Bearer ${token}`,
              "content-type": "application/json",
            },
            body: JSON.stringify({
              jsonrpc: "2.0",
              id: 7,
              method: "tools/call",
              params: { name, arguments: args },
            }),
          }),
          env,
          fakeExecCtx,
        );

      const denied = await mcpCall(userTok, "spock_cloud_repo_scan", { repo: "acme/repo" });
      assert.equal(denied.status, 200);
      const deniedBody = await denied.json();
      assert.equal(deniedBody.result.isError, true);
      assert.equal(
        JSON.parse(deniedBody.result.content[0].text).error,
        "campaigns can only be started by admins",
      );

      const allowed = await mcpCall(adminTok, "spock_cloud_repo_scan", { repo: "acme/repo" });
      assert.equal(allowed.status, 200);
      const allowedBody = await allowed.json();
      assert.notEqual(allowedBody.result.isError, true, "bootstrap admin device token can scan via MCP");
      assert.equal(JSON.parse(allowedBody.result.content[0].text).already_running, true);

      // Admin device-token MCP must wire the campaign/finding service dependencies,
      // not fail with "not configured" from missing deps.
      const expectHandlerError = async (name, args, expectedSubstr) => {
        const res = await mcpCall(adminTok, name, args);
        const body = await res.json();
        const parsed = JSON.parse(body.result.content[0].text);
        assert.equal(body.result.isError, true, `${name} expected error for missing env/finding`);
        assert.ok(
          String(parsed.error ?? "").includes(expectedSubstr),
          `${name} should reach its handler (${expectedSubstr}), got: ${JSON.stringify(parsed).slice(0, 200)}`,
        );
      };
      await expectHandlerError(
        "spock_cloud_campaign_start",
        { campaign_id: "camp-existing" },
        "CAMPAIGN_AGENT Durable Object binding is not configured",
      );
      await expectHandlerError(
        "spock_cloud_finding_submit",
        {
          repo: "acme/repo",
          base_sha: "a".repeat(40),
          bug_slug: "e2e",
          title: "e2e",
          repro_cmd: "true",
          repro_patch: "",
          fix_patch: "",
        },
        "01-repro.patch must be non-empty",
      );
      await expectHandlerError(
        "spock_cloud_finding_verify",
        { finding_id: "missing-finding" },
        "finding not found: missing-finding",
      );
      await expectHandlerError(
        "spock_cloud_finding_publish",
        { finding_id: "missing-finding" },
        "finding not found: missing-finding",
      );
      await expectHandlerError(
        "spock_cloud_finding_security_triage",
        { finding_id: "missing-finding" },
        "Workers AI binding (AI) is not configured",
      );
    });
  });
});

describe("device token repo allowlist refresh", () => {
  it("includes repos connected after token mint and allows connecting user-owned repos via MCP", async () => {
    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const env = { __tables: tables, SPOCK_PUBLIC_PORTAL: "1" };
      const token = "spock_mcp_allowlist_token";
      await putDeviceToken(storage, token, {
        user: "maintainer",
        githubUserId: 501,
        scope: "user",
        allowedRepos: ["acme/repo"],
      });
      await storage.createFinding({
        id: "finding-new-repo",
        repo: "maintainer/new-repo",
        baseSha: "b".repeat(40),
        bugSlug: "new-repo-bug",
        title: "New repo bug",
        severity: "medium",
        ecosystem: "rust",
        visibility: "private",
        status: "verified",
        dedupKey: "dk-new-repo",
        reproCmd: "cargo test",
        reproFiles: ["tests/repro.rs"],
        fixFiles: ["src/lib.rs"],
        r2Prefix: "findings/finding-new-repo",
        hasBundle: false,
        user: "maintainer",
        createdAt: Date.now(),
        updatedAt: Date.now(),
      });

      const mcpCall = async (name, args = {}) => {
        const res = await mod.publicApp.fetch(
          new Request("https://spock.cloud/mcp", {
            method: "POST",
            headers: {
              authorization: `Bearer ${token}`,
              "content-type": "application/json",
            },
            body: JSON.stringify({
              jsonrpc: "2.0",
              id: 9,
              method: "tools/call",
              params: { name, arguments: args },
            }),
          }),
          env,
          fakeExecCtx,
        );
        const body = await res.json();
        return { isError: body.result?.isError === true, payload: JSON.parse(body.result.content[0].text) };
      };

      // Repo minted after the token was issued is not in the frozen snapshot yet.
      const before = await mcpCall("spock_cloud_repos_list", { query: "maintainer/new-repo" });
      assert.equal(before.payload.count, 0);
      const beforeFinding = await mcpCall("spock_cloud_finding_list", { repo: "maintainer/new-repo" });
      assert.equal(beforeFinding.payload.count, 0);

      // Owner can connect a new repo not present in the minted allowlist.
      const connected = await mcpCall("spock_cloud_repo_connect", {
        repo: "maintainer/new-repo",
        connected: true,
        trigger: "manual",
      });
      assert.equal(connected.isError, false, JSON.stringify(connected.payload));
      assert.equal(connected.payload.repo.connected, true);
      assert.equal(connected.payload.repo.connectedBy, "maintainer");

      // Next request reflects the newly connected repo for repos_list, finding_list and repo ACLs.
      const after = await mcpCall("spock_cloud_repos_list", { query: "maintainer/new-repo" });
      assert.equal(after.payload.count, 1);
      assert.equal(after.payload.repos[0].connected, true);
      const afterFinding = await mcpCall("spock_cloud_finding_list", { repo: "maintainer/new-repo" });
      assert.equal(afterFinding.payload.count, 1);
      assert.equal(afterFinding.payload.findings[0].id, "finding-new-repo");

      // Unrelated repos remain inaccessible (owner shortcut does not match; no GitHub token configured -> fail closed).
      const denied = await mcpCall("spock_cloud_repo_connect", { repo: "someone/else" });
      assert.equal(denied.isError, true);
      assert.match(String(denied.payload.error), /repository not accessible/);
    });
  });
});

describe("admin gating for GitHub publishing and PR shepherd actions", () => {
  it("blocks non-admin publish/shepherd-poll on portal, public /v1 and MCP, and allows admins", async () => {
    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const shepherdCalls = [];
      const env = {
        __tables: tables,
        SPOCK_PUBLIC_PORTAL: "1",
        PR_SHEPHERD: {
          getByName(name) {
            return {
              async fetch(url, init) {
                shepherdCalls.push({ name, url: String(url), body: init?.body ? JSON.parse(init.body) : null });
                return Response.json({ ok: true, state: { status: "fixing" } });
              },
            };
          },
        },
      };

      const findingId = "finding-publish-gate";
      await storage.createFinding({
        id: findingId,
        repo: "acme/repo",
        baseSha: "a".repeat(40),
        bugSlug: "publish-gate",
        title: "Publish gate test",
        severity: "high",
        ecosystem: "rust",
        visibility: "public",
        status: "verified",
        dedupKey: "dk-publish-gate",
        reproCmd: "cargo test --test repro",
        reproFiles: ["tests/repro.rs"],
        fixFiles: ["src/lib.rs"],
        r2Prefix: `findings/${findingId}`,
        hasBundle: false,
        user: "github:maintainer",
        createdAt: Date.now(),
        updatedAt: Date.now(),
      });
      await storage.updateFinding(findingId, { githubPrNumber: 42 });

      const nonAdminSid = "sess-non-admin-publish-gate";
      await putSession(storage, nonAdminSid, {
        id: "s-nonadmin-pub",
        githubUserId: 501,
        login: "maintainer",
        name: "Maintainer",
        maintainedRepos: [
          { repo: "acme/repo", org: "acme", name: "repo", ecosystem: "rust", role: "admin", installationId: 1, private: false, pvrEnabled: false, hasSecurityMd: false, defaultBranch: "main" },
        ],
      });
      const adminSid = "sess-admin-publish-gate";
      await putSession(storage, adminSid, {
        id: "s-admin-pub",
        githubUserId: 999,
        login: "rootadmin",
        name: "Root",
        maintainedRepos: [
          { repo: "acme/repo", org: "acme", name: "repo", ecosystem: "rust", role: "admin", installationId: 1, private: false, pvrEnabled: false, hasSecurityMd: false, defaultBranch: "main" },
        ],
      });
      await storage.setUserTier(999, "admin", "bootstrap");

      const portalPost = (path, sid, body) =>
        mod.publicApp.fetch(
          new Request(`https://spock.cloud${path}`, {
            method: "POST",
            headers: {
              cookie: `spock_gh_session=${sid}`,
              origin: "https://spock.cloud",
              "content-type": "application/json",
            },
            body: JSON.stringify(body ?? {}),
          }),
          env,
          fakeExecCtx,
        );

      for (const path of [
        `/api/findings/${findingId}/publish`,
        `/api/findings/${findingId}/shepherd/poll`,
      ]) {
        const res = await portalPost(path, nonAdminSid, {});
        assert.equal(res.status, 403, `non-admin portal ${path} must be 403`);
        assert.deepEqual(await res.json(), { error: "publishing findings requires an admin" });
      }
      assert.equal(shepherdCalls.length, 0, "non-admin must never trigger PR shepherd");

      const adminPublishDryRun = await portalPost(`/api/findings/${findingId}/publish`, adminSid, {
        dry_run: true,
      });
      assert.equal(adminPublishDryRun.status, 200, "admin publish dry-run passes the admin gate");
      assert.ok((await adminPublishDryRun.json()).eligibility);

      const adminPoll = await portalPost(`/api/findings/${findingId}/shepherd/poll`, adminSid, {});
      assert.equal(adminPoll.status, 200, "admin can trigger shepherd poll");
      assert.equal(shepherdCalls.length, 1);
      assert.equal(shepherdCalls[0].body?.reason, "manual");

      // Public /v1 non-admin device token gets the clear publishing error.
      const userTok = "spock_publish_gate_user_token";
      await putDeviceToken(storage, userTok, {
        user: "maintainer",
        githubUserId: 501,
        scope: "user",
        allowedRepos: ["acme/repo"],
      });
      for (const path of [
        `/v1/findings/${findingId}/publish`,
        `/v1/findings/${findingId}/shepherd/poll`,
      ]) {
        const res = await mod.publicApp.fetch(
          new Request(`https://spock.cloud${path}`, {
            method: "POST",
            headers: {
              authorization: `Bearer ${userTok}`,
              "content-type": "application/json",
            },
            body: JSON.stringify({ dry_run: true }),
          }),
          env,
          fakeExecCtx,
        );
        assert.equal(res.status, 403, `non-admin public ${path} must be 403`);
        assert.deepEqual(await res.json(), { error: "publishing findings requires an admin" });
      }

      // MCP: non-admin gets tool error; admin reaches deps.publishFinding.
      const mcpCall = async (deps, name, args) => {
        const res = await handleMcpRequest(
          new Request("https://spock.cloud/mcp", {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({
              jsonrpc: "2.0",
              id: 3,
              method: "tools/call",
              params: { name, arguments: args },
            }),
          }),
          deps,
        );
        return res.json();
      };
      let publishCalls = 0;
      const baseDeps = {
        storage,
        version: "0.21.0",
        runtimes: [],
        user: "maintainer",
        scope: "user",
        allowedRepos: new Set(["acme/repo"]),
        publishFinding: async (id) => {
          publishCalls += 1;
          return { finding_id: id, published: { route: "public_pr" } };
        },
        runInlineCommand: async () => ({
          jobId: "j",
          response: { exit_code: 0, stdout: "", stderr: "", elapsed_ms: 1, runner_id: "r" },
        }),
      };
      const denied = await mcpCall(baseDeps, "spock_cloud_finding_publish", { finding_id: findingId });
      assert.equal(denied.result.isError, true);
      assert.equal(
        JSON.parse(denied.result.content[0].text).error,
        "publishing findings requires an admin",
      );
      assert.equal(publishCalls, 0);

      const allowed = await mcpCall(
        { ...baseDeps, isAdmin: true },
        "spock_cloud_finding_publish",
        { finding_id: findingId },
      );
      assert.notEqual(allowed.result.isError, true);
      assert.equal(publishCalls, 1);
    });
  });
});
