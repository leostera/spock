// Cloudflare CLI (`cf`) typed configuration for spock cloud:
// - Cloudflare Containers (durable-object scheduling policy)
// - KeystoneDB (self-splitting SQLite Durable Object storage + live runner config)
// - EventHub (Hibernatable WebSocket Durable Object for real-time UI updates)
// - Static Assets (React + @cloudflare/kumo SPA)
// - Custom domains via comma-separated `SPOCK_DOMAIN` env var (workersDev: false, previewUrls: false)
import { bindings, defineConfig, defineContainer, exports, triggers } from "cf/config";
import * as entrypoint from "./src/index.ts" with { type: "cf-worker" };
import pkg from "./package.json" with { type: "json" };

declare const process: { readonly env: Record<string, string | undefined> };

const WORKER_NAME = process.env.SPOCK_WORKER_NAME?.trim() || "spock-cloud";
const PORTAL_ONLY = process.env.SPOCK_PORTAL_ONLY === "1" || process.env.SPOCK_PORTAL_ONLY === "true";
const NO_CONTAINERS = process.env.SPOCK_NO_CONTAINERS === "1" || process.env.SPOCK_NO_CONTAINERS === "true";
const R2_BUCKET_NAME = process.env.SPOCK_R2_BUCKET?.trim() || "spock-cloud-snapshots";
const CAMPAIGN_LOGS_BUCKET_NAME =
  process.env.SPOCK_CAMPAIGN_LOGS_BUCKET?.trim() || "spock-campaign-logs";
const ARTIFACTS_NAMESPACE = process.env.SPOCK_ARTIFACTS_NAMESPACE?.trim() ?? "spock-findings";
const RUNNER_CONTAINER_NAME =
  process.env.SPOCK_RUNNER_CONTAINER_NAME?.trim() ||
  (WORKER_NAME === "spock-cloud" ? "spock-runner" : `${WORKER_NAME}-runner`);
const VERIFIER_CONTAINER_NAME =
  process.env.SPOCK_VERIFIER_CONTAINER_NAME?.trim() ||
  (WORKER_NAME === "spock-cloud" ? "spock-verifier" : `${WORKER_NAME}-verifier`);

const runnerImageRef = process.env.SPOCK_RUNNER_IMAGE?.trim();
// Optional: git commit being deployed, surfaced as `commit` on /health for deploy verification.
const DEPLOY_COMMIT = process.env.SPOCK_CLOUD_COMMIT?.trim() || "";
const ADMIN_GITHUB_LOGINS = process.env.SPOCK_ADMIN_GITHUB_LOGINS?.trim() || "";
const ADMIN_GITHUB_IDS = process.env.SPOCK_ADMIN_GITHUB_IDS?.trim() || "";
const verifierImageRef = process.env.SPOCK_VERIFIER_IMAGE?.trim();

const spockRunnerContainer = NO_CONTAINERS
  ? null
  : defineContainer({
      name: RUNNER_CONTAINER_NAME,
      schedulingPolicy: "durable-object",
      observability: { enabled: true },
      images: {
        runner: runnerImageRef
          ? { reference: runnerImageRef }
          : { dockerfile: "./Dockerfile", buildContext: ".." },
      },
    });

const spockVerifierContainer = NO_CONTAINERS
  ? null
  : defineContainer({
      name: VERIFIER_CONTAINER_NAME,
      schedulingPolicy: "durable-object",
      observability: { enabled: true },
      images: {
        verifier: verifierImageRef
          ? { reference: verifierImageRef }
          : { dockerfile: "./Dockerfile.verifier", buildContext: "." },
      },
    });

export default defineConfig(({ mode }) => {
  const local = mode === "development";
  const domains = (process.env.SPOCK_DOMAIN ?? "")
    .split(",")
    .map((d) => d.trim())
    .filter(Boolean);
  const accountId = process.env.CLOUDFLARE_ACCOUNT_ID?.trim();
  return {
    ...(accountId ? { accountId } : {}),
    worker: {
      name: WORKER_NAME,
      entrypoint,
      compatibilityDate: "2026-12-08",
      compatibilityFlags: ["nodejs_compat"],
      workersDev: false,
      previewUrls: false,
      domains: local ? [] : domains,
      triggers: [triggers.scheduled({ schedule: "0 */6 * * *" })],
      assets: {
        notFoundHandling: "single-page-application",
        runWorkerFirst: [
          "/health",
          "/auth/*",
          "/ws",
          "/ws/*",
          "/v1/*",
          "/api/*",
          "/admin/api/*",
          "/portal/api/*",
          "/mcp",
          "/mcp/*",
          "/.well-known/*",
          "/webhooks/*",
        ],
      },
      observability: {
        enabled: true,
        headSamplingRate: 0.01,
        logs: { enabled: true, headSamplingRate: 0.01, invocationLogs: true, persist: true },
      },
      env: {
        ASSETS: bindings.assets(),
        SPOCK_CLOUD_VERSION: bindings.text(pkg.version),
        ...(DEPLOY_COMMIT ? { SPOCK_CLOUD_COMMIT: bindings.text(DEPLOY_COMMIT) } : {}),
        ...(PORTAL_ONLY ? { SPOCK_PUBLIC_PORTAL: bindings.text("1") } : {}),
        ...(ADMIN_GITHUB_LOGINS
          ? { SPOCK_ADMIN_GITHUB_LOGINS: bindings.text(ADMIN_GITHUB_LOGINS) }
          : {}),
        ...(ADMIN_GITHUB_IDS ? { SPOCK_ADMIN_GITHUB_IDS: bindings.text(ADMIN_GITHUB_IDS) } : {}),
        AI: bindings.ai(),
        LOADER: bindings.workerLoader(),
        SNAPSHOTS: bindings.r2({ name: R2_BUCKET_NAME }),
        CAMPAIGN_LOGS: bindings.r2({ name: CAMPAIGN_LOGS_BUCKET_NAME }),
        ...(ARTIFACTS_NAMESPACE && ARTIFACTS_NAMESPACE !== "none"
          ? { FINDING_REPOS: bindings.artifacts({ namespace: ARTIFACTS_NAMESPACE }) }
          : {}),
        ...(!NO_CONTAINERS
          ? {
              SPOCK_RUNNER: bindings.durableObject({
                worker: WORKER_NAME,
                exportName: "SpockRunner",
              }),
              VERIFIER_SANDBOX: bindings.durableObject({
                worker: WORKER_NAME,
                exportName: "VerifierSandbox",
              }),
            }
          : {}),
        JOB_COORDINATOR: bindings.durableObject({
          worker: WORKER_NAME,
          exportName: "SpockJobCoordinator",
        }),
        CAMPAIGN_AGENT: bindings.durableObject({
          worker: WORKER_NAME,
          exportName: "CampaignAgent",
        }),
        EVENT_HUB: bindings.durableObject({
          worker: WORKER_NAME,
          exportName: "EventHub",
        }),
        PR_SHEPHERD: bindings.durableObject({
          worker: WORKER_NAME,
          exportName: "PrShepherd",
        }),
        NODE_HUB: bindings.durableObject({
          worker: WORKER_NAME,
          exportName: "NodeHub",
        }),
        KEYSTONE_SHARD: bindings.durableObject({
          worker: WORKER_NAME,
          exportName: "KeystoneShardDO",
        }),
        KEYSTONE_ROUTER: bindings.durableObject({
          worker: WORKER_NAME,
          exportName: "KeystoneRouterDO",
        }),
        KEYSTONE_OUTBOX_DRAINER: bindings.durableObject({
          worker: WORKER_NAME,
          exportName: "KeystoneOutboxDrainerDO",
        }),
      },
      exports: {
        ...(spockRunnerContainer
          ? {
              SpockRunner: exports.durableObject({
                storage: "sqlite",
                container: spockRunnerContainer,
              }),
            }
          : {}),
        ...(spockVerifierContainer
          ? {
              VerifierSandbox: exports.durableObject({
                storage: "sqlite",
                container: spockVerifierContainer,
              }),
            }
          : {}),
        SpockJobCoordinator: exports.durableObject({ storage: "sqlite" }),
        CampaignAgent: exports.durableObject({ storage: "sqlite" }),
        EventHub: exports.durableObject({ storage: "sqlite" }),
        PrShepherd: exports.durableObject({ storage: "sqlite" }),
        NodeHub: exports.durableObject({ storage: "sqlite" }),
        KeystoneShardDO: exports.durableObject({ storage: "sqlite" }),
        KeystoneRouterDO: exports.durableObject({ storage: "sqlite" }),
        KeystoneOutboxDrainerDO: exports.durableObject({ storage: "sqlite" }),
        Keystone: exports.worker(),
      },
    },
    ...(spockRunnerContainer && spockVerifierContainer
      ? { containers: [spockRunnerContainer, spockVerifierContainer] }
      : {}),
  };
});
