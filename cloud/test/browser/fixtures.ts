import type { Page } from "@playwright/test";

const now = Date.now();
const repo = {
  repo: "example/a-long-repository-name", org: "example", name: "a-long-repository-name",
  ecosystem: "rust", role: "admin", connected: true, pvrEnabled: true, hasSecurityMd: true,
  trigger: "on_push", durationMinutes: 60, allowAutoPr: false, prAsDraft: true,
  maxOpenPrs: 2, defaultBranch: "main", hasAdvisory: true, preferredNodeId: "node-1",
};
const campaign = {
  id: "campaign-1", repo: repo.repo, baseSha: "a".repeat(40), ecosystem: "rust", status: "running",
  createdAt: now, updatedAt: now, durationMs: 3600000, findingsCount: 1,
  notes: "Check concurrency and safety across a long-running distributed workload.", startedBy: "example",
};
const finding = {
  id: "finding-1", campaignId: campaign.id, repo: repo.repo, baseSha: campaign.baseSha,
  bugSlug: "concurrent-update", title: "Concurrent updates can lose acknowledged writes",
  severity: "high", ecosystem: "rust", visibility: "private", status: "verified",
  dedupKey: "fixture", reproCmd: "cargo test --test concurrent_updates", summary: "A reproducible concurrency issue.",
  reproFiles: ["tests/concurrent.rs"], fixFiles: ["src/lib.rs"], r2Prefix: "fixture", hasBundle: false,
  user: "example", tags: ["concurrency", "correctness"], createdAt: now, updatedAt: now,
};
const node = {
  nodeId: "node-1", name: "Mac Studio — local development runner", os: "macos", arch: "arm64",
  slots: 8, sandbox: "docker", version: "0.18.0", lanPeers: 2, connectedAt: now,
  lastSeenAt: now, busyCount: 1, tags: ["development", "local"],
};
const job = {
  id: "job-1", kind: "check", status: "running", spec: "specs/distributed_concurrent_updates.spock",
  user: "example", shardsRequested: 4, shardsCompleted: 2, startedAt: now, updatedAt: now,
  runnerIds: ["runner-1"], summary: "Checking distributed updates", output: { states: 12000 },
};
const logs = [{ seq: 1, ts: now, level: "info", runnerId: "runner-1", message: "Checking " + "long_symbol_name_".repeat(30) }];
const defaults = {
  model: "@cf/deepseek-ai/deepseek-v4.1-flash-1017", gatewayId: "", reasoningEffort: "medium",
  maxTokens: 4096, durationMs: 3600000, maxIterations: 40, maxConcurrentCampaigns: 3,
};

// Browser request interception only. No server-side bypass or real credentials.
export async function mockPortal(page: Page, authenticated = true, operator = true) {
  await page.route("**/api/**", async (route) => {
    const path = new URL(route.request().url()).pathname;
    const responses: Record<string, unknown> = {
      "/api/me": {
        authenticated, operator, tier: operator ? "admin" : "foss", user: { id: 1, login: "example" },
        install_url: "https://github.com/apps/spock-for-github/installations/new", repos: [repo],
        findings: [finding], advisories: [finding], pullRequests: [], campaigns: [campaign],
        activeRuns: [{ campaignId: campaign.id, repo: repo.repo, status: "running", startedAt: now, durationMs: 3600000 }],
      },
      "/api/nodes": { nodes: [node] },
      "/api/models": { models: [{ id: defaults.model, name: defaults.model }] },
      "/api/campaign-defaults": { defaults },
      "/api/config": { config: { maxInstances: 10, defaultShards: 4, defaultInstanceType: "standard-1", inactivityTimeoutMs: 300000 } },
      "/api/admin/users": { users: [{ githubUserId: 1, login: "a-long-github-account-name", email: "example@example.invalid", effectiveTier: "admin", bootstrapAdmin: true, lastSeenAt: now }] },
      "/api/campaigns": { campaigns: [campaign] },
      "/api/campaigns/campaign-1": { campaign, findings: [finding], agent: { status: "running", iteration: 3, maxIterations: 40 }, logs },
      "/api/findings": { findings: [finding] },
      "/api/findings/finding-1": {
        finding, report_md: "# Concurrent updates\n\nA reproducible concurrency issue.\n\n```rust\n" + "long_symbol_name_".repeat(30) + "\n```",
        repro_patch: "--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1 +1 @@\n-old\n+" + "long_symbol_name_".repeat(30),
        fix_patch: "--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -1 +1 @@\n-old\n+new",
        verifier_log: "verified " + "long_symbol_name_".repeat(30), bundle_url: null,
      },
      "/api/findings/finding-1/repro-prompt": { prompt: "Reproduce this issue with " + "long_symbol_name_".repeat(30) },
      "/api/jobs": { jobs: [job] },
      "/api/jobs/job-1": { job, logs },
      "/api/jobs/job-1/logs": { logs },
      "/api/tokens": { tokens: [{ id: "token-1", name: "Local development agent", prefix: "spock_example", createdAt: now, scopes: ["read"] }] },
      "/api/cli/device/info": { code: "ABCD-EFGH", status: "pending", expiresAt: now + 600000, clientName: "Local CLI" },
    };
    if (!authenticated && path === "/api/me") {
      await route.fulfill({ status: 401, json: { authenticated: false, oauth_configured: true } });
      return;
    }
    if (!(path in responses)) throw new Error(`Missing browser API fixture: ${path}`);
    await route.fulfill({ json: responses[path] });
  });
  await page.routeWebSocket("**/ws**", (socket) => socket.close());
}
