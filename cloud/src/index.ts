// Cloudflare Worker + Cloudflare Containers + KeystoneDB + Hono + WebSockets entrypoint.
//
// - Routing: Hono (`/health`, `/ws`, `/api/*`, `/v1/*`, `/mcp`, SPA static assets fallback).
// - Real-time: `EventHub` Hibernatable WebSocket Durable Object pushing live job/log/config/snapshot events.
// - Compute: Cloudflare Containers via native Durable Object API (`ctx.container`, durable-object policy).
// - Storage: KeystoneDB (artifacts, jobs/logs, device tokens, snapshots metadata, live runner config) + R2 snapshots.
// - Auth: Default Cloudflare Access (`ctx.access` + auto-discovered JWKS JWT verification) + KeystoneDB device tokens.

import { DurableObject } from "cloudflare:workers";
import { type Context, Hono, type MiddlewareHandler } from "hono";
import cloudPkg from "../package.json" with { type: "json" };

const DEFAULT_SPOCK_CLOUD_VERSION = cloudPkg.version;
const CLOUD_UA_VERSION = DEFAULT_SPOCK_CLOUD_VERSION.split(".").slice(0, 2).join(".");
import { KeystoneReadCache } from "keystonedb/client";
import {
  Keystone,
  KeystoneOutboxDrainerDO,
  KeystoneRouterDO,
  KeystoneShardDO,
  KeystoneTable,
  type KeystoneServiceEnv,
} from "keystonedb/server";
import { TableName, type JsonValue } from "keystonedb/shared";
import {
  AuthError,
  type AuthEnv,
  type AuthIdentity,
  authenticateRequest,
  generateDeviceToken,
  isAdmin,
  isAuthRequired,
  isBootstrapAdmin,
} from "./auth.ts";
import {
  type CoordinatedJobInput,
  JobCoordinatorCore,
  type R2ListableBucket,
  type Tier1JobMetadata,
  sweepExpiredR2Artifacts,
} from "./coordinator.ts";
import {
  TIER1_MAX_WASM_BYTES,
  type WorkerLoaderBindingLike,
  classifyCheckTier1,
  classifyTestTier1,
  runCheckInTier1Dynamic,
  runDstShardInTier1Dynamic,
} from "./tier1_dynamic.ts";
import {
  type ArtifactsBindingLike,
  buildAgentReproPrompt,
  mintFindingReadClone,
  pushFindingBundleToArtifacts,
} from "./artifacts_git.ts";
import {
  exchangeGithubOAuthCode,
  fetchGithubOAuthUser,
  fetchGithubRepoCollaboratorPermission,
  fetchGithubUserMaintainedRepos,
  fetchPrFeedbackSnapshot,
  findRepoInstallationId,
  getInstallationToken,
  pushFollowupCommitToBranch,
  replyToPrFeedback,
  verifyGithubWebhookSignature,
} from "./github_app.ts";
import {
  evaluateIssuePublishEligibility,
  evaluatePublishEligibility,
  publishFindingToGithub,
} from "./github_publisher.ts";
import { PrShepherdCore, type PrShepherdState } from "./pr_shepherd.ts";
import { SPOCK_GITHUB_APP_ID, vetPublicGithubRepo } from "./repo_vetting.ts";
import { runClefSecurityTriage } from "./security_triage.ts";
import {
  type AiBindingLike,
  CampaignAgentCore,
  type CampaignAgentState,
  type CampaignLogEntry,
  extractObligationsProved,
  extractStatesChecked,
  type CampaignStartInput,
  listAvailableModels,
  sanitizeCampaignLogMessageForUser,
  sanitizeCampaignSummaryForUser,
} from "./campaign_agent.ts";
import {
  archiveDateFromMs,
  archiveFindingPublicationToR2,
  type CampaignLogsBucket,
  campaignArchiveIdentity,
  campaignArchiveKeys,
  listCampaignArchiveObjects,
  readCampaignArchiveManifest,
  readCampaignArchiveObject,
  readCampaignLogsFromArchive,
  resolveCampaignArchiveObjectKey,
} from "./campaign_log_archive.ts";
import { type CloudEvent, EventHub } from "./events.ts";
import {
  handleMcpRequest,
  type McpFindingSubmitInput,
  projectAgentStateForUser,
  sanitizeCampaignForUser,
} from "./mcp.ts";
import {
  DEFAULT_AIRGAPPED,
  containerEnableInternet,
  containerNeedsNetworkRestart,
  containerNetworkEnv,
  exploreRunCmdMaxTimeoutSec,
  parseAirgapped,
  runnerPoolName,
  verifierSandboxName,
} from "./network_policy.ts";
import { NodeHub } from "./node_hub.ts";
import {
  type ArtifactRef,
  type CloudCheckRequest,
  type CloudProveRequest,
  type CloudTestRequest,
  type CommandRunResponse,
  GITHUB_REPO_RE,
  HEX_SHA256,
  SAFE_SNAPSHOT_ID_RE,
  type SnapshotCaptureRequest,
  type TestShardRequest,
  extractBearerToken,
  extractWebhookPrNumber,
  findPrimaryWasmArtifact,
  isSameOriginWebSocket,
  isValidGithubPrUrl,
  isValidMaxMemory,
  parseInstanceTypeOrThrow,
  partitionSeeds,
  readCookie,
  resolveShardPoolTag,
  sanitizePortalNext,
  sha256Hex,
  verifyCsrfOriginOrReferer,
} from "./protocol.ts";
import {
  type CampaignDefaults,
  type CampaignRecord,
  type CampaignStatus,
  type ConnectedRepoRecord,
  DEFAULT_DEVICE_TOKEN_TTL_MS,
  type DeviceTokenRecord,
  type FindingRecord,
  type FindingSeverity,
  type FindingStatus,
  type JobRecord,
  type InstanceTypeName,
  type KeystoneTableLike,
  type PortalGithubSession,
  type ReasoningEffort,
  type RepoTriggerMode,
  type RunnerConfig,
  SpockStorage,
  type UserTier,
  VALID_INSTANCE_TYPES,
} from "./storage.ts";
import {
  SAFE_BUG_SLUG,
  computeFindingDedupKey,
  validateTwoCommitPatches,
} from "./verifier.ts";

export { EventHub, Keystone, KeystoneOutboxDrainerDO, KeystoneRouterDO, KeystoneShardDO, NodeHub };

const CONTAINER_PORT = 8080;

export function shepherdDoName(repo: string, prNumber: number): string {
  return `${repo.trim().toLowerCase()}#${prNumber}`;
}

function generateContainerAuthToken(): string {
  const bytes = new Uint8Array(32);
  crypto.getRandomValues(bytes);
  return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
}

function sanitizeCampaignResponseForUser(body: Record<string, unknown>): Record<string, unknown> {
  const out: Record<string, unknown> = { ...body };
  if (out.campaign && typeof out.campaign === "object") {
    out.campaign = sanitizeCampaignForUser(out.campaign as Record<string, unknown>);
  }
  if (out.state && typeof out.state === "object") {
    out.state = projectAgentStateForUser(out.state as Record<string, unknown>);
  }
  return out;
}

function campaignBelongsToUser(camp: CampaignRecord, loginLower: string): boolean {
  const u = (camp.user ?? "").trim().toLowerCase();
  const sb = (camp.startedBy ?? "").trim().toLowerCase();
  const attr = (camp.attributedTo ?? "").trim().toLowerCase();
  return (
    u === loginLower ||
    u === `github:${loginLower}` ||
    u === `mcp:${loginLower}` ||
    sb === loginLower ||
    sb === `github:${loginLower}` ||
    sb === `mcp:${loginLower}` ||
    attr === `@${loginLower}` ||
    attr === loginLower
  );
}
const DEFAULT_RUNTIMES = ["wasm", "check", "prove", "js", "python"];
const R2_ARTIFACT_THRESHOLD_BYTES = 1024 * 1024; // Store artifacts > 1 MiB in R2 (streamed, zero DO RAM spike).
const MAX_ARTIFACT_BYTES = 128 * 1024 * 1024; // 128 MiB hard per-artifact ceiling (fits Ruby/CPython + rootfs).
const MAX_INLINE_PROVE_BYTES = 2 * 1024 * 1024; // 2 MiB hard limit for inline prove source payloads.
const DEFAULT_ARTIFACT_TTL_MS = 14 * 24 * 60 * 60 * 1000; // 14-day metadata TTL / R2 lifecycle alignment.
const DEFAULT_SHARD_TIMEOUT_MS = 15 * 60 * 1000; // 15-minute bounded per-shard timeout.
const MAX_SHARD_TIMEOUT_MS = 60 * 60 * 1000; // 60-minute max per-shard timeout.
const MAX_SEEDS_PER_REQUEST = 1_000_000;
const MAX_SHARDS_PER_REQUEST = 64;
const USER_VISIBLE_FINDING_STATUSES = new Set<FindingStatus>([
  "verified",
  "review",
  "pr_opened",
  "merged",
]);

class HttpStatusError extends Error {
  readonly status: number;
  constructor(status: number, message: string) {
    super(message);
    this.status = status;
  }
}

class PayloadTooLargeError extends HttpStatusError {
  constructor(maxBytes: number) {
    super(413, `payload exceeds max size (${maxBytes} bytes)`);
  }
}

export async function readBoundedBytes(
  message: Request | Response,
  maxBytes: number,
): Promise<Uint8Array> {
  const clHeader = message.headers.get("content-length");
  if (clHeader !== null) {
    const cl = Number(clHeader);
    if (Number.isFinite(cl) && cl > maxBytes) {
      await message.body?.cancel().catch(() => undefined);
      throw new PayloadTooLargeError(maxBytes);
    }
  }
  if (!message.body) {
    const buf = new Uint8Array(await message.arrayBuffer());
    if (buf.byteLength > maxBytes) throw new PayloadTooLargeError(maxBytes);
    return buf;
  }
  const reader = message.body.getReader();
  const chunks: Uint8Array[] = [];
  let total = 0;
  try {
    while (true) {
      const { done, value } = await reader.read();
      if (done) break;
      if (!value) continue;
      total += value.byteLength;
      if (total > maxBytes) {
        await reader.cancel().catch(() => undefined);
        throw new PayloadTooLargeError(maxBytes);
      }
      chunks.push(value);
    }
  } finally {
    reader.releaseLock();
  }
  const out = new Uint8Array(total);
  let offset = 0;
  for (const chunk of chunks) {
    out.set(chunk, offset);
    offset += chunk.byteLength;
  }
  return out;
}

function createBoundedStream(
  body: ReadableStream<Uint8Array>,
  maxBytes: number,
): ReadableStream<Uint8Array> {
  let seen = 0;
  return body.pipeThrough(
    new TransformStream<Uint8Array, Uint8Array>({
      transform(chunk, controller) {
        seen += chunk.byteLength;
        if (seen > maxBytes) {
          controller.error(new PayloadTooLargeError(maxBytes));
          return;
        }
        controller.enqueue(chunk);
      },
    }),
  );
}

export interface Env extends KeystoneServiceEnv, AuthEnv {
  ASSETS?: Fetcher;
  AI?: AiBindingLike;
  LOADER?: WorkerLoaderBindingLike;
  SNAPSHOTS?: R2Bucket;
  CAMPAIGN_LOGS?: R2Bucket;
  FINDING_REPOS?: ArtifactsBindingLike;
  SPOCK_RUNNER?: DurableObjectNamespace<SpockRunner>;
  VERIFIER_SANDBOX?: DurableObjectNamespace<VerifierSandbox>;
  JOB_COORDINATOR?: DurableObjectNamespace<SpockJobCoordinator>;
  CAMPAIGN_AGENT?: DurableObjectNamespace<CampaignAgent>;
  PR_SHEPHERD?: DurableObjectNamespace<PrShepherd>;
  NODE_HUB?: DurableObjectNamespace<NodeHub>;
  EVENT_HUB?: DurableObjectNamespace<EventHub>;
  KEYSTONE_OUTBOX_DRAINER?: DurableObjectNamespace<KeystoneOutboxDrainerDO>;
  SPOCK_CLOUD_VERSION?: string;
  /** Git commit the deployed bundle was built from (set at deploy time; optional). */
  SPOCK_CLOUD_COMMIT?: string;
  GITHUB_APP_ID?: string;
  GITHUB_APP_PRIVATE_KEY?: string;
  GITHUB_APP_CLIENT_ID?: string;
  GITHUB_APP_CLIENT_SECRET?: string;
  GITHUB_APP_SLUG?: string;
  /** When "1", exposes only the public GitHub-authenticated Maintainer Portal + webhooks. */
  SPOCK_PUBLIC_PORTAL?: string;
  /** Comma-separated GitHub logins automatically granted the `admin` tier. */
  SPOCK_ADMIN_GITHUB_LOGINS?: string;
  /** Comma-separated numeric GitHub user IDs automatically granted the `admin` tier. */
  SPOCK_ADMIN_GITHUB_IDS?: string;
  GITHUB_WEBHOOK_SECRET?: string;
  GITHUB_FALLBACK_TOKEN?: string;
}

type AppVariables = {
  identity: AuthIdentity;
  storage: SpockStorage;
  publish: (event: CloudEvent) => void;
};

type AppEnv = { Bindings: Env; Variables: AppVariables };
type AppContext = Context<AppEnv>;

function openStorage(env: Env, waitUntil?: (p: Promise<unknown>) => void): SpockStorage {
  const rawArtifacts = new KeystoneTable(env, TableName.parse("artifacts"));
  // Use in-isolate L1 LRU read-through cache for immutable content-addressed artifacts.
  // (Avoids Workers Cache API L2 synthetic-origin errors on `caches.default.delete()`.)
  const cachedArtifacts = new KeystoneReadCache(rawArtifacts, {
    ttlMs: 5 * 60_000,
    l1MaxEntries: 256,
    ...(waitUntil ? { waitUntil } : {}),
  });

  const artifactsAdapter: KeystoneTableLike = {
    get: (key) => cachedArtifacts.get(key),
    put: (key, value, options) => cachedArtifacts.put(key, value, options),
    rm: (key, options) => cachedArtifacts.rm(key, options),
    scan: (target, options) => rawArtifacts.scan(target, options),
    stats: () => rawArtifacts.stats(),
  };

  return new SpockStorage({
    artifacts: artifactsAdapter,
    jobs: new KeystoneTable(env, TableName.parse("jobs")),
    tokens: new KeystoneTable(env, TableName.parse("device_tokens")),
    snapshots: new KeystoneTable(env, TableName.parse("snapshots")),
    config: new KeystoneTable(env, TableName.parse("config")),
    campaigns: new KeystoneTable(env, TableName.parse("campaigns")),
    findings: new KeystoneTable(env, TableName.parse("findings")),
  });
}

function makePublisher(
  env: Env,
  waitUntil?: (p: Promise<unknown>) => void,
): (event: CloudEvent) => void {
  return (event: CloudEvent) => {
    if (!env.EVENT_HUB) return;
    const p = env.EVENT_HUB
      .getByName("global")
      .fetch("http://hub/broadcast", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify(event),
      })
      .catch(() => undefined);
    if (waitUntil) waitUntil(p);
  };
}

async function resolveGithubTokenForRepo(
  env: Env,
  repo: string,
  preferredInstallationId?: number,
): Promise<{ token: string; isAppInstalled: boolean }> {
  if (env.GITHUB_APP_PRIVATE_KEY?.trim()) {
    const appId = env.GITHUB_APP_ID?.trim() || SPOCK_GITHUB_APP_ID;
    const cfg = { appId, privateKeyPem: env.GITHUB_APP_PRIVATE_KEY };
    let instId: number | null = null;
    try {
      instId = await findRepoInstallationId(cfg, repo);
    } catch (err) {
      if (!preferredInstallationId) throw err;
    }
    if (instId === null && preferredInstallationId) {
      instId = preferredInstallationId;
    }
    if (instId !== null) {
      const token = await getInstallationToken(cfg, instId);
      return { token, isAppInstalled: true };
    }
  }
  if (env.GITHUB_FALLBACK_TOKEN?.trim()) {
    return { token: env.GITHUB_FALLBACK_TOKEN.trim(), isAppInstalled: false };
  }
  throw new Error(
    `No GitHub token available for ${repo}: install spock-for-github (App ${SPOCK_GITHUB_APP_ID}) and configure GITHUB_APP_PRIVATE_KEY`,
  );
}

/**
 * Stateful Durable Object watching an opened PR (keyed by `owner/repo#prNumber`)
 * for automated bot feedback (Codex, CodeRabbit, changeset-bot, CI failures).
 */
export class PrShepherd extends DurableObject<Env> {
  private readonly core: PrShepherdCore;

  constructor(ctx: DurableObjectState, env: Env) {
    super(ctx, env);
    const storage = openStorage(env, (p) => ctx.waitUntil(p));
    const publish = makePublisher(env, (p) => ctx.waitUntil(p));
    this.core = new PrShepherdCore({
      storage: {
        get: (key) => ctx.storage.get(key),
        put: (key, val) => ctx.storage.put(key, val),
        setAlarm: (at) => ctx.storage.setAlarm(at),
        deleteAlarm: () => ctx.storage.deleteAlarm(),
      },
      fetchFeedback: async (repo, prNumber) => {
        const { token } = await resolveGithubTokenForRepo(env, repo);
        return fetchPrFeedbackSnapshot(token, repo, prNumber);
      },
      proposeAndVerifyFollowup: async ({ items }) => {
        // Default fail-safe: escalate actionable bot/CI items with exact context until
        // automated follow-up verifier pass is attached for the target repository.
        const summary = items.map((i) => `[${i.kind}] ${i.source}: ${i.summary.slice(0, 140)}`).join(" | ");
        return { action: "escalate", reason: summary };
      },
      pushCommit: async (repo, branchName, headSha, patchText, commitMessage) => {
        const { token } = await resolveGithubTokenForRepo(env, repo);
        return pushFollowupCommitToBranch(token, repo, branchName, headSha, patchText, commitMessage);
      },
      reply: async (repo, prNumber, body, replyToCommentId) => {
        const { token } = await resolveGithubTokenForRepo(env, repo);
        return replyToPrFeedback(token, repo, prNumber, body, replyToCommentId);
      },
      onStateChange: async (state: PrShepherdState) => {
        const disclosureMap: Record<PrShepherdState["status"], FindingRecord["disclosureState"]> = {
          watching: "pr_opened",
          fixing: "review_followup",
          pr_ready: "pr_ready",
          needs_human: "review_followup",
          merged: "merged",
          closed: "pr_opened",
        };
        const updated = await storage.updateFinding(state.findingId, {
          ...(state.status === "merged" ? { status: "merged" } : {}),
          disclosureState: disclosureMap[state.status],
          reviewIterations: state.iterations,
          ...(state.lastSummary ? { lastReviewSummary: state.lastSummary.slice(0, 400) } : {}),
        });
        if (updated) publish({ type: "finding:updated", finding: updated });
      },
    });
  }

  override async alarm(): Promise<void> {
    await this.core.step("alarm");
  }

  override async fetch(request: Request): Promise<Response> {
    const url = new URL(request.url);
    if (request.method === "GET" && url.pathname === "/state") {
      const state = await this.core.getState();
      return Response.json({ state });
    }
    if (request.method === "POST" && url.pathname === "/start") {
      const input = (await request.json()) as {
        findingId: string;
        repo: string;
        prNumber: number;
        branchName: string;
        headSha: string;
      };
      const state = await this.core.start(input);
      return Response.json({ state });
    }
    if (request.method === "POST" && url.pathname === "/step") {
      const body = (await request.json().catch(() => ({}))) as { reason?: string };
      const state = await this.core.step(body.reason ?? "webhook");
      return Response.json({ state });
    }
    return Response.json({ error: "not found" }, { status: 404 });
  }
}

// ---------------------------------------------------------------------------
// Stateful SpockJobCoordinator (Durable Object keyed by jobId)
// Owns multi-minute/hour async campaign lifetime, cross-isolate cancellation,
// and a Durable Object watchdog alarm so jobs never get stuck "running".
// ---------------------------------------------------------------------------

async function readStoredArtifactBytes(
  env: Env,
  storage: SpockStorage,
  hash: string,
  maxBytes?: number,
): Promise<Uint8Array | null> {
  const meta = await storage.getArtifactMeta(hash);
  if (!meta) return null;
  if (maxBytes !== undefined && meta.size > maxBytes) return null;
  if (meta.storage === "r2" && meta.r2Key) {
    if (!env.SNAPSHOTS) return null;
    const obj = await env.SNAPSHOTS.get(meta.r2Key);
    if (!obj) return null;
    return new Uint8Array(await obj.arrayBuffer());
  }
  const raw = await storage.getArtifact(hash);
  return raw ? new Uint8Array(raw) : null;
}

export class SpockJobCoordinator extends DurableObject<Env> {
  private readonly core: JobCoordinatorCore;
  private readonly artifactBytesCache = new Map<string, Uint8Array>();

  constructor(ctx: DurableObjectState, env: Env) {
    super(ctx, env);
    const storage = openStorage(env, (p) => ctx.waitUntil(p));
    this.core = new JobCoordinatorCore({
      storage,
      publish: makePublisher(env, (p) => ctx.waitUntil(p)),
      alarmStorage: {
        put: (k, v) => ctx.storage.put(k, v),
        get: <T>(k: string) => ctx.storage.get<T>(k),
        delete: (k) => ctx.storage.delete(k),
        setAlarm: (t) => ctx.storage.setAlarm(t),
        deleteAlarm: () => ctx.storage.deleteAlarm(),
      },
      dispatchShard: async (runnerName, shardReq, signal) => {
        if (!env.SPOCK_RUNNER) {
          return new Response(
            JSON.stringify({ error: "container runner is not configured" }),
            { status: 503, headers: { "content-type": "application/json" } },
          );
        }
        const stub = env.SPOCK_RUNNER.getByName(runnerName);
        return stub.fetch("http://runner/internal/test", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify(shardReq),
          signal,
        });
      },
      dispatchTier1Shard: async (tier1, body, shard, signal) => {
        if (!env.LOADER || !env.ASSETS) {
          return {
            ok: false,
            promotable: true,
            reason: "LOADER or ASSETS binding unavailable",
          };
        }
        let specBytes = this.artifactBytesCache.get(tier1.specHash);
        if (!specBytes) {
          const loaded = await readStoredArtifactBytes(env, storage, tier1.specHash, 2 * 1024 * 1024);
          if (!loaded) {
            return { ok: false, promotable: true, reason: "spec artifact unreadable for Tier-1" };
          }
          this.artifactBytesCache.set(tier1.specHash, loaded);
          specBytes = loaded;
        }
        let wasmBytes = this.artifactBytesCache.get(tier1.wasmHash);
        if (!wasmBytes) {
          const loaded = await readStoredArtifactBytes(
            env,
            storage,
            tier1.wasmHash,
            TIER1_MAX_WASM_BYTES,
          );
          if (!loaded) {
            return { ok: false, promotable: true, reason: "wasm artifact exceeds Tier-1 size cap" };
          }
          this.artifactBytesCache.set(tier1.wasmHash, loaded);
          wasmBytes = loaded;
        }
        const specSource = new TextDecoder().decode(specBytes);
        return runDstShardInTier1Dynamic(
          env.LOADER,
          env.ASSETS,
          {
            wasmHash: tier1.wasmHash,
            wasmBytes,
            specSource,
            specPath: tier1.specPath,
            testName: body.test_name,
            testConfig: tier1.testConfig,
            shardIndex: shard.index,
            seedStart: shard.seed_start,
            seedEnd: shard.seed_end,
            stepsOverride: body.steps,
          },
          signal,
        );
      },
    });
  }

  override async fetch(request: Request): Promise<Response> {
    const url = new URL(request.url);
    if (request.method === "POST" && url.pathname === "/start") {
      const input = (await request.json()) as CoordinatedJobInput & { async?: boolean };
      const runPromise = this.core.run(input);
      if (input.async) {
        // Active shard fetches + DO watchdog alarm keep this DO alive for the full campaign.
        this.ctx.waitUntil(
          runPromise.catch((err) => {
            console.error(`[SpockJobCoordinator] job ${input.jobId} crashed:`, err);
          }),
        );
        return Response.json(
          {
            job_id: input.jobId,
            status: "running",
            shards: input.shards.length,
            instance_type: input.effectiveInstanceType,
            poll_url: `/v1/jobs/${input.jobId}`,
            cancel_url: `/v1/jobs/${input.jobId}/cancel`,
          },
          { status: 202 },
        );
      }
      const outcome = await runPromise;
      return Response.json(outcome.payload, { status: outcome.ok ? 200 : outcome.status });
    }

    if (request.method === "POST" && url.pathname === "/cancel") {
      let jobId = "";
      let reason = "cancelled by user";
      try {
        const body = (await request.json()) as { jobId?: string; reason?: string };
        if (typeof body?.jobId === "string") jobId = body.jobId;
        if (typeof body?.reason === "string" && body.reason.trim()) {
          reason = body.reason.trim().slice(0, 200);
        }
      } catch {
        // optional body
      }
      const updated = await this.core.cancel(jobId, reason);
      if (!updated) {
        return Response.json({ error: "job not found" }, { status: 404 });
      }
      return Response.json({ job: updated, cancelled: updated.status === "cancelled" });
    }

    return Response.json({ error: "not found" }, { status: 404 });
  }

  override async alarm(): Promise<void> {
    await this.core.onAlarm();
  }
}

// ---------------------------------------------------------------------------
// Container network mode (shared by SpockRunner + VerifierSandbox)
// ---------------------------------------------------------------------------

const CONTAINER_AIRGAPPED_KEY = "containerAirgapped";

/**
 * Resolve the network mode a request needs and make sure a running container
 * matches it. `requested === undefined` (e.g. health probes) keeps whatever is
 * running, or starts with the default (internet) when nothing is running.
 * A running container whose recorded mode differs is destroyed so the caller
 * restarts it in the right mode; fails closed if it does not stop. Returns the
 * mode the container is (or will be started) in.
 */
async function reconcileContainerNetworkMode(
  storage: DurableObjectStorage | undefined,
  container: Container,
  requested: boolean | undefined,
  onReset: () => void,
): Promise<boolean> {
  const stored = await storage?.get<boolean>(CONTAINER_AIRGAPPED_KEY);
  const runningAirgapped = typeof stored === "boolean" ? stored : undefined;
  if (!container.running) return requested ?? DEFAULT_AIRGAPPED;
  // Unknown (legacy) containers were all started airgapped.
  const effectiveRunning = runningAirgapped ?? true;
  const want = requested ?? effectiveRunning;
  if (!containerNeedsNetworkRestart(runningAirgapped, want)) return effectiveRunning;
  await container.destroy().catch(() => undefined);
  for (let i = 0; i < 50 && container.running; i++) {
    await scheduler.wait(200);
  }
  if (container.running) {
    throw new Error(
      `container is still running in ${effectiveRunning ? "airgapped" : "internet"} mode; refusing to reuse it for an ${want ? "airgapped" : "internet"} request`,
    );
  }
  onReset();
  return want;
}

/** True when Cloudflare's container runtime reports a stale/not-started container. */
function isContainerNotStartedError(err: unknown): boolean {
  const msg = err instanceof Error ? err.message : String(err ?? "");
  return /has not been started|container is not running/i.test(msg);
}

// ---------------------------------------------------------------------------
// Mechanical 2-Commit VerifierSandbox (ZERO secrets). Internet-enabled by
// default so dependencies can be installed; `airgapped: true` => enableInternet: false.
// ---------------------------------------------------------------------------

export class VerifierSandbox extends DurableObject<Env> {
  private starting: Promise<void> | undefined;
  private monitoring: Promise<void> | undefined;
  private authToken: string | undefined;
  private readonly syncedHashes = new Set<string>();

  private async getAuthToken(): Promise<string> {
    if (this.authToken) return this.authToken;
    const stored = await this.ctx.storage?.get<string>("verifierAuthToken").catch(() => undefined);
    if (typeof stored === "string" && stored.length > 0) {
      this.authToken = stored;
      return stored;
    }
    const fresh = generateContainerAuthToken();
    this.authToken = fresh;
    await this.ctx.storage?.put("verifierAuthToken", fresh).catch(() => undefined);
    return fresh;
  }

  private async rotateAuthToken(): Promise<string> {
    const fresh = generateContainerAuthToken();
    this.authToken = fresh;
    await this.ctx.storage?.put("verifierAuthToken", fresh);
    return fresh;
  }

  private async fetchInternal(port: Fetcher, path: string, init: RequestInit = {}): Promise<Response> {
    const token = await this.getAuthToken();
    const headers = new Headers(init.headers);
    headers.set("authorization", `Bearer ${token}`);
    return port.fetch(`http://container${path}`, { ...init, headers });
  }

  private getContainer(): Container {
    const container = this.ctx.container;
    if (!container) {
      throw new Error("VerifierSandbox container binding is not enabled on this Durable Object");
    }
    return container;
  }

  private observeExit(): void {
    if (this.monitoring) return;
    const container = this.getContainer();
    const monitoring = container
      .monitor()
      .catch(() => undefined)
      .finally(() => {
        if (this.monitoring === monitoring) {
          this.monitoring = undefined;
          this.authToken = undefined;
          this.syncedHashes.clear();
        }
      });
    this.monitoring = monitoring;
  }

  /** Destroy a stale container and clear cached state so the next start is clean. */
  private async resetContainer(): Promise<void> {
    const container = this.getContainer();
    await container.destroy().catch(() => undefined);
    for (let i = 0; i < 25 && container.running; i++) {
      await scheduler.wait(200);
    }
    const pendingMonitor = this.monitoring;
    if (pendingMonitor) {
      await Promise.race([pendingMonitor.catch(() => undefined), scheduler.wait(2000)]);
    }
    if (this.monitoring === pendingMonitor) this.monitoring = undefined;
    this.authToken = undefined;
    this.syncedHashes.clear();
  }

  private async ensureReady(instanceType?: string, airgapped?: boolean): Promise<Fetcher> {
    const cfg = await openStorage(this.env).getRunnerConfig();
    const requestedType = parseInstanceTypeOrThrow(
      instanceType,
      // Default to standard-2 (6 GiB RAM, 12 GB disk) for native builds unless overridden.
      cfg.defaultInstanceType === "lite" || cfg.defaultInstanceType === "basic"
        ? "standard-2"
        : cfg.defaultInstanceType,
      VALID_INSTANCE_TYPES,
    );
    // Keep VerifierSandbox idle timeout short (<= 60s) so containers sleep promptly during AI backoff.
    const verifierIdleMs = Math.min(60_000, Math.max(15_000, cfg.inactivityTimeoutMs));
    // Serialize starts so a request never piggybacks on a start for a different network mode.
    while (this.starting) await this.starting.catch(() => undefined);
    this.starting = this.startAndWaitForPort(requestedType, verifierIdleMs, airgapped).finally(
      () => {
        this.starting = undefined;
      },
    );
    await this.starting;
    return this.getContainer().getTcpPort(CONTAINER_PORT);
  }

  private async startAndWaitForPort(
    instanceType: InstanceTypeName,
    timeoutMs: number,
    requestedAirgapped: boolean | undefined,
  ): Promise<void> {
    const container = this.getContainer();
    const image = container.images.verifier;
    if (!image) {
      throw new Error("container image 'verifier' is not configured in cloudflare.config.ts");
    }
    const imageKey = typeof image === "string" ? image : String(image);
    let lastError: unknown;
    for (let attempt = 0; attempt < 2; attempt++) {
      const airgapped = await reconcileContainerNetworkMode(
        this.ctx.storage,
        container,
        requestedAirgapped,
        () => this.syncedHashes.clear(),
      );
      const prevImage = await this.ctx.storage.get<string>("verifierImage").catch(() => undefined);
      if (container.running && prevImage && prevImage !== imageKey) {
        await container.destroy().catch(() => undefined);
        for (let i = 0; i < 25 && container.running; i++) {
          await scheduler.wait(200);
        }
        this.syncedHashes.clear();
      }
      if (!container.running) {
        this.syncedHashes.clear();
        const verifierToken = await this.rotateAuthToken();
        await this.ctx.storage.put(CONTAINER_AIRGAPPED_KEY, airgapped);
        container.start({
          image,
          instance: instanceType,
          enableInternet: containerEnableInternet(airgapped),
          env: {
            PORT: String(CONTAINER_PORT),
            RUNNER_ID: `verifier-${this.ctx.id.toString().slice(0, 12)}`,
            SPOCK_VERIFIER_TOKEN: verifierToken,
            ...containerNetworkEnv(airgapped),
          },
        });
        await this.ctx.storage.put("verifierImage", imageKey).catch(() => undefined);
      } else {
        await this.getAuthToken();
      }
      this.observeExit();
      try {
        await container.setInactivityTimeout(timeoutMs);
      } catch (err) {
        lastError = err;
        if (attempt === 0 && isContainerNotStartedError(err)) {
          await this.resetContainer();
          continue;
        }
        throw err;
      }

      const port = container.getTcpPort(CONTAINER_PORT);
      let healthError: unknown;
      let staleContainer = false;
      for (let healthAttempt = 0; healthAttempt < 100; healthAttempt++) {
        try {
          const response = await port.fetch("http://container/health", {
            signal: AbortSignal.timeout(1000),
          });
          await response.body?.cancel();
          if (response.ok) return;
          healthError = new Error(`verifier /health returned ${response.status}`);
        } catch (err) {
          healthError = err;
          if (isContainerNotStartedError(err)) {
            staleContainer = true;
            break;
          }
        }
        await scheduler.wait(200);
      }
      lastError = healthError;
      if (attempt === 0 && staleContainer) {
        await this.resetContainer();
        continue;
      }
      throw new Error(`VerifierSandbox container did not become ready on port ${CONTAINER_PORT}`, {
        cause: lastError,
      });
    }
    throw new Error(`VerifierSandbox container did not become ready on port ${CONTAINER_PORT}`, {
      cause: lastError,
    });
  }

  private async syncHashes(port: Fetcher, hashes: string[]): Promise<void> {
    const unique = Array.from(new Set(hashes.filter(Boolean)));
    const unchecked = unique.filter((h) => !this.syncedHashes.has(h));
    if (unchecked.length === 0) return;

    const checkRes = await this.fetchInternal(port, "/internal/artifacts/check", {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ hashes: unchecked }),
    });
    if (!checkRes.ok) {
      throw new Error(`verifier artifact check failed: ${checkRes.status}`);
    }
    const { present, missing } = (await checkRes.json()) as {
      present: string[];
      missing: string[];
    };
    for (const h of present) this.syncedHashes.add(h);
    if (missing.length === 0) return;

    const storage = openStorage(this.env, (p) => this.ctx.waitUntil(p));
    await Promise.all(
      missing.map(async (hash) => {
        const meta = await storage.getArtifactMeta(hash);
        if (!meta) throw new Error(`artifact ${hash} missing from KeystoneDB`);
        let putRes: Response;
        if (meta.storage === "r2" && meta.r2Key) {
          if (!this.env.SNAPSHOTS) {
            throw new Error(`SNAPSHOTS R2 bucket is not bound for artifact ${hash}`);
          }
          const obj = await this.env.SNAPSHOTS.get(meta.r2Key);
          if (!obj) throw new Error(`artifact ${hash} missing from R2 (${meta.r2Key})`);
          putRes = await this.fetchInternal(port, `/internal/artifacts/${hash}`, {
            method: "PUT",
            headers: {
              "content-type": "application/octet-stream",
              "content-length": String(obj.size),
            },
            body: obj.body,
          });
        } else {
          const bytes = await storage.getArtifact(hash);
          if (!bytes) throw new Error(`artifact ${hash} missing from KeystoneDB`);
          putRes = await this.fetchInternal(port, `/internal/artifacts/${hash}`, {
            method: "PUT",
            headers: { "content-type": "application/octet-stream" },
            body: bytes,
          });
        }
        if (!putRes.ok) {
          throw new Error(`verifier sync ${hash} failed (${putRes.status}): ${await putRes.text()}`);
        }
        this.syncedHashes.add(hash);
      }),
    );
  }

  override async fetch(request: Request): Promise<Response> {
    const url = new URL(request.url);
    if (
      request.method === "POST" &&
      (url.pathname === "/internal/verify" || url.pathname === "/internal/explore")
    ) {
      const rawBody = await request.text();
      const parsed = JSON.parse(rawBody) as {
        repo_artifact_hash?: string;
        vendor_artifact_hash?: string | null;
        instance_type?: string;
        airgapped?: unknown;
      };
      const hashes = [parsed.repo_artifact_hash ?? ""];
      if (parsed.vendor_artifact_hash) hashes.push(parsed.vendor_artifact_hash);
      const run = async (): Promise<Response> => {
        const port = await this.ensureReady(parsed.instance_type, parseAirgapped(parsed.airgapped));
        await this.syncHashes(port, hashes);
        return this.fetchInternal(port, url.pathname, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: rawBody,
        });
      };
      try {
        return await run();
      } catch (err) {
        if (!isContainerNotStartedError(err)) throw err;
        await this.resetContainer();
        return await run();
      }
    }
    return Response.json({ error: "not found" }, { status: 404 });
  }
}

// ---------------------------------------------------------------------------
// Phase 2: Autonomous DST Bug-Hunting `CampaignAgent` Durable Object
// (Prompt-injection immune: AI binding only, ZERO GitHub/push credentials)
// ---------------------------------------------------------------------------

export class CampaignAgent extends DurableObject<Env> {
  private readonly core: CampaignAgentCore;

  constructor(ctx: DurableObjectState, env: Env) {
    super(ctx, env);
    const storage = openStorage(env, (p) => ctx.waitUntil(p));
    const publish = makePublisher(env, (p) => ctx.waitUntil(p));
    const aiBinding: AiBindingLike = env.AI ?? {
      run: async () => {
        throw new Error("Cloudflare AI binding (env.AI) is not configured");
      },
    };

    this.core = new CampaignAgentCore(
      {
        put: (k, v) => ctx.storage.put(k, v),
        get: <T>(k: string) => ctx.storage.get<T>(k),
        delete: (k) => ctx.storage.delete(k),
        setAlarm: (t) => ctx.storage.setAlarm(t),
        deleteAlarm: () => ctx.storage.deleteAlarm(),
      },
      aiBinding,
      {
        explore: async (input) => {
          // If this campaign targets an owner-joined local node (`spock cloud join`), forward over NodeHub WSS.
          if (input.nodeOwnerKey && env.NODE_HUB) {
            const hub = env.NODE_HUB.getByName(input.nodeOwnerKey);
            const res = await hub.fetch("http://nodehub/rpc", {
              method: "POST",
              headers: { "content-type": "application/json" },
              body: JSON.stringify({
                node_id: input.nodeId ?? "auto",
                method: "explore",
                params: {
                  repo: input.repo,
                  base_sha: input.baseSha,
                  action: input.action,
                  subdir: input.subdir,
                  max_entries: input.max_entries,
                  path: input.path,
                  start_line: input.start_line,
                  end_line: input.end_line,
                  query: input.query,
                  path_prefix: input.path_prefix,
                  max_matches: input.max_matches,
                  cmd: input.cmd,
                  timeout_sec: input.timeout_sec,
                },
                timeout_ms: Math.min(300_000, ((input.timeout_sec ?? 60) + 15) * 1000),
              }),
            });
            const json = (await res.json().catch(() => ({}))) as Record<string, unknown>;
            if (!res.ok) return { ok: false, error: json.error ?? `node RPC HTTP ${res.status}` };
            return (json.data && typeof json.data === "object"
              ? (json.data as Record<string, unknown>)
              : json);
          }
          if (!env.VERIFIER_SANDBOX) {
            throw new Error("VERIFIER_SANDBOX binding not configured");
          }
          const exploreAirgapped = input.airgapped === true;
          const stub = env.VERIFIER_SANDBOX.getByName(
            verifierSandboxName("standard-2", input.repoArtifactHash, exploreAirgapped),
          );
          const exploreTimeoutSec = Math.min(
            exploreRunCmdMaxTimeoutSec(exploreAirgapped),
            Math.max(5, Number(input.timeout_sec ?? 45) || 45),
          );
          const res = await stub.fetch("http://verifier/internal/explore", {
            method: "POST",
            headers: { "content-type": "application/json" },
            // Container cold start + artifact sync + the command's own bounded timeout.
            signal: AbortSignal.timeout(Math.max(75_000, (exploreTimeoutSec + 30) * 1000)),
            body: JSON.stringify({
              repo_artifact_hash: input.repoArtifactHash,
              vendor_artifact_hash: input.vendorArtifactHash ?? null,
              action: input.action,
              subdir: input.subdir,
              max_entries: input.max_entries,
              path: input.path,
              start_line: input.start_line,
              end_line: input.end_line,
              query: input.query,
              path_prefix: input.path_prefix,
              max_matches: input.max_matches,
              cmd: input.cmd,
              timeout_sec: input.timeout_sec,
              instance_type: "standard-2",
              airgapped: exploreAirgapped,
            }),
          });
          const json = (await res.json().catch(() => ({}))) as Record<string, unknown>;
          if (!res.ok) {
            return { ok: false, error: json.error ?? `HTTP ${res.status}` };
          }
          return json;
        },
        runSpockCheck: async (input) => {
          const started = Date.now();
          if (input.nodeOwnerKey && env.NODE_HUB) {
            const hub = env.NODE_HUB.getByName(input.nodeOwnerKey);
            const res = await hub.fetch("http://nodehub/rpc", {
              method: "POST",
              headers: { "content-type": "application/json" },
              body: JSON.stringify({
                node_id: input.nodeId ?? "auto",
                method: "spock_check",
                params: { source: input.specSource, model: input.model },
                timeout_ms: 90_000,
              }),
            });
            const json = (await res.json().catch(() => ({}))) as {
              ok?: boolean;
              data?: { ok?: boolean; exit_code?: number; stdout?: string; stderr?: string };
              exit_code?: number;
              stdout?: string;
              stderr?: string;
              error?: string;
            };
            const inner = json.data ?? json;
            return {
              ok: Boolean(json.ok && (inner.ok ?? (inner.exit_code ?? 0) === 0)),
              exit_code: inner.exit_code ?? (res.ok ? 0 : 1),
              stdout: (inner.stdout ?? "").slice(0, 12_000),
              stderr: (inner.stderr ?? json.error ?? "").slice(0, 6_000),
              duration_ms: Date.now() - started,
            };
          }
          const bytes = new TextEncoder().encode(input.specSource);
          const stored = await storeArtifactBytes(env, storage, {
            kind: "spec",
            name: "campaign_model.spock",
            bytes,
          });
          const out = await runCommandInContainer(
            "check",
            {
              files: [{ path: "campaign_model.spock", hash: stored.sha256 }],
              paths: ["campaign_model.spock"],
              model: input.model,
              json: true,
              airgapped: input.airgapped === true,
            },
            env,
            storage,
            { authMode: "local-dev", user: "campaign-agent" },
            publish,
          );
          const resp = out.body as Partial<CommandRunResponse>;
          return {
            ok: resp.exit_code === 0,
            exit_code: resp.exit_code ?? out.status,
            stdout: (resp.stdout ?? "").slice(0, 12_000),
            stderr: (resp.stderr ?? "").slice(0, 6_000),
            duration_ms: Date.now() - started,
          };
        },
        runSpockProve: async (input) => {
          const started = Date.now();
          const timeoutSec = Math.max(1, Math.min(60, input.timeoutSec ?? 10));
          if (input.nodeOwnerKey && env.NODE_HUB) {
            const hub = env.NODE_HUB.getByName(input.nodeOwnerKey);
            const res = await hub.fetch("http://nodehub/rpc", {
              method: "POST",
              headers: { "content-type": "application/json" },
              body: JSON.stringify({
                node_id: input.nodeId ?? "auto",
                method: "spock_prove",
                params: {
                  source: input.specSource,
                  model: input.model,
                  ...(input.solver ? { solver: input.solver } : {}),
                  timeout: timeoutSec,
                },
                timeout_ms: Math.min(120_000, (timeoutSec + 20) * 1000),
              }),
            });
            const json = (await res.json().catch(() => ({}))) as {
              ok?: boolean;
              data?: { ok?: boolean; exit_code?: number; stdout?: string; stderr?: string };
              error?: string;
            };
            const inner = json.data ?? {};
            return {
              ok: Boolean(json.ok && inner.ok),
              exit_code: inner.exit_code ?? (res.ok ? 0 : 1),
              stdout: (inner.stdout ?? "").slice(0, 12_000),
              stderr: (inner.stderr ?? json.error ?? "").slice(0, 6_000),
              duration_ms: Date.now() - started,
            };
          }
          const bytes = new TextEncoder().encode(input.specSource);
          const hash = await sha256Hex(bytes);
          await storage.putArtifact(hash, "spock", "campaign_model.spock", bytes);
          const out = await runCommandInContainer(
            "prove",
            {
              files: [{ path: "campaign_model.spock", hash }],
              paths: ["campaign_model.spock"],
              model: input.model,
              ...(input.solver ? { solver: input.solver } : {}),
              timeout: timeoutSec,
              json: false,
              airgapped: input.airgapped === true,
            },
            env,
            storage,
            { authMode: "local-dev", user: "campaign-agent" },
            publish,
          );
          const resp = out.body as Partial<CommandRunResponse>;
          return {
            ok: resp.exit_code === 0,
            exit_code: resp.exit_code ?? out.status,
            stdout: (resp.stdout ?? "").slice(0, 12_000),
            stderr: (resp.stderr ?? "").slice(0, 6_000),
            duration_ms: Date.now() - started,
          };
        },
        submitAndVerifyFinding: async (input) => {
          const hasValidRepoArtifactHash =
            typeof input.repoArtifactHash === "string" &&
            HEX_SHA256.test(input.repoArtifactHash);
          const hasValidVendorArtifactHash =
            typeof input.vendorArtifactHash === "string" &&
            HEX_SHA256.test(input.vendorArtifactHash);
          const canVerifyNow = hasValidRepoArtifactHash || input.visibility === "public";
          const submitted = await submitFindingService(
            env,
            storage,
            {
              authMode: "local-dev",
              user: input.attributedTo ?? input.submittedBy ?? "campaign-agent",
            },
            publish,
            {
              repo: input.repo,
              base_sha: input.baseSha,
              bug_slug: input.bugSlug,
              title: input.title,
              severity: input.severity,
              ecosystem: input.ecosystem,
              visibility: input.visibility,
              campaign_id: input.campaignId,
              spock_seed: input.spockSeed,
              spock_replay_cmd: input.spockReplayCmd,
              repro_cmd: input.reproCmd,
              suite_cmd: input.suiteCmd,
              lint_cmd: input.lintCmd,
              dst_verify_cmd: input.dstVerifyCmd,
              ...(hasValidRepoArtifactHash ? { repo_artifact_hash: input.repoArtifactHash } : {}),
              ...(hasValidVendorArtifactHash
                ? { vendor_artifact_hash: input.vendorArtifactHash }
                : {}),
              repro_patch: input.reproPatch,
              fix_patch: input.fixPatch,
              report_md: input.reportMd,
              submitted_by: input.submittedBy,
              attributed_to: input.attributedTo,
              verify_now: canVerifyNow,
              airgapped: input.airgapped === true,
            },
          );
          const f = submitted.finding;
          const detail = await getFindingDetailService(env, storage, f.id);
          const log = detail?.verifier_log ?? "";
          return {
            findingId: f.id,
            verified: f.status === "verified",
            status: f.status,
            ...(f.rejectionReason ? { rejectionReason: f.rejectionReason } : {}),
            ...(f.artifactRepo ? { artifactRepo: f.artifactRepo } : {}),
            verifierLogTail: log.slice(-2000),
          };
        },
        getFindingArchiveDetail: async (findingId) => {
          const f = await storage.getFinding(findingId);
          return f ? (f as unknown as Record<string, unknown>) : null;
        },
        syncCampaignRecord: async (state) => {
          const elapsedMs = Math.max(
            state.containerMs,
            (state.finishedAt ?? Date.now()) - state.startedAt,
          );
          const updated = await storage.updateCampaign(state.campaignId, {
            status: state.status,
            spentUsd: state.spentUsd,
            modelsRun: state.modelsRun ?? 0,
            statesChecked: state.statesChecked ?? 0,
            proofsRun: state.proofsRun ?? 0,
            obligationsProved: state.obligationsProved ?? 0,
            elapsedMs,
            ...(state.summary ? { notes: state.summary.slice(0, 1000) } : {}),
          });
          if (updated) publish({ type: "campaign:updated", campaign: updated });
        },
        publishLog: (campaignId, entry) => {
          publish({ type: "campaign:log", campaignId, entry });
        },
        getInferenceCooldown: async () => {
          const pacing = await storage.getAiPacing();
          return pacing.cooldownUntilMs;
        },
        recordInferenceCooldown: async (untilMs, reason) => {
          await storage.recordAiCooldown(untilMs, reason);
        },
      },
      undefined,
      {
        archiveBucket: (env.CAMPAIGN_LOGS ?? env.SNAPSHOTS) as unknown as
          | CampaignLogsBucket
          | undefined,
      },
    );
  }

  override async fetch(request: Request): Promise<Response> {
    const url = new URL(request.url);
    if (request.method === "POST" && url.pathname === "/start") {
      const input = (await request.json()) as CampaignStartInput;
      const state = await this.core.start(input);
      return Response.json({ state });
    }
    if (request.method === "POST" && url.pathname === "/pause") {
      const state = await this.core.pause();
      if (!state) return Response.json({ error: "campaign agent not started" }, { status: 404 });
      return Response.json({ state });
    }
    if (request.method === "POST" && url.pathname === "/resume") {
      const state = await this.core.resume();
      if (!state) return Response.json({ error: "campaign agent not started" }, { status: 404 });
      return Response.json({ state });
    }
    if (request.method === "POST" && url.pathname === "/stop") {
      let reason = "Stopped by operator";
      try {
        const body = (await request.json()) as { reason?: string };
        if (typeof body?.reason === "string" && body.reason.trim()) {
          reason = body.reason.trim().slice(0, 300);
        }
      } catch {
        // optional
      }
      const state = await this.core.stop(reason);
      if (!state) return Response.json({ error: "campaign agent not started" }, { status: 404 });
      return Response.json({ state });
    }
    if (request.method === "GET" && url.pathname === "/status") {
      const state = await this.core.getState();
      if (!state) return Response.json({ error: "campaign agent not started" }, { status: 404 });
      return Response.json({ state });
    }
    if (request.method === "GET" && url.pathname === "/logs") {
      const limit = Math.min(400, Math.max(1, Number(url.searchParams.get("limit") ?? "150") || 150));
      const afterSeq = Math.max(0, Number(url.searchParams.get("after_seq") ?? "0") || 0);
      const logs = await this.core.getLogs(limit, afterSeq);
      return Response.json({ logs });
    }
    return Response.json({ error: "not found" }, { status: 404 });
  }

  override async alarm(): Promise<void> {
    await this.core.step();
  }
}

// ---------------------------------------------------------------------------
// Container-backed SpockRunner (Durable Object with native ctx.container API)
// ---------------------------------------------------------------------------

export class SpockRunner extends DurableObject<Env> {
  private starting: Promise<void> | undefined;
  private monitoring: Promise<void> | undefined;
  private authToken: string | undefined;
  private syncedHashes = new Set<string>();
  private syncedSnapshots = new Set<string>();
  private syncedCwasmSnapshots = new Set<string>();

  private async getAuthToken(): Promise<string> {
    if (this.authToken) return this.authToken;
    const stored = await this.ctx.storage?.get<string>("runnerAuthToken").catch(() => undefined);
    if (typeof stored === "string" && stored.length > 0) {
      this.authToken = stored;
      return stored;
    }
    const fresh = generateContainerAuthToken();
    this.authToken = fresh;
    await this.ctx.storage?.put("runnerAuthToken", fresh).catch(() => undefined);
    return fresh;
  }

  private async rotateAuthToken(): Promise<string> {
    const fresh = generateContainerAuthToken();
    this.authToken = fresh;
    await this.ctx.storage?.put("runnerAuthToken", fresh);
    return fresh;
  }

  private async fetchInternal(port: Fetcher, path: string, init: RequestInit = {}): Promise<Response> {
    const token = await this.getAuthToken();
    const headers = new Headers(init.headers);
    headers.set("authorization", `Bearer ${token}`);
    return port.fetch(`http://container${path}`, { ...init, headers });
  }

  constructor(ctx: DurableObjectState, env: Env) {
    super(ctx, env);
    const container = ctx.container;
    if (container?.running) {
      void ctx.blockConcurrencyWhile(async () => {
        const cfg = await openStorage(env).getRunnerConfig().catch(() => null);
        await container.setInactivityTimeout(cfg?.inactivityTimeoutMs ?? 300_000);
      });
      this.observeExit();
    }
  }

  private getContainer(): Container {
    const container = this.ctx.container;
    if (!container) {
      throw new Error("ctx.container is unavailable on this Durable Object");
    }
    return container;
  }

  private observeExit(): void {
    if (this.monitoring) return;
    const container = this.getContainer();
    this.monitoring = container
      .monitor()
      .catch(() => undefined)
      .finally(() => {
        this.monitoring = undefined;
        this.authToken = undefined;
        this.syncedHashes.clear();
        this.syncedSnapshots.clear();
        this.syncedCwasmSnapshots.clear();
      });
  }

  private async ensureReady(instanceType?: string, airgapped?: boolean): Promise<Fetcher> {
    const cfg = await openStorage(this.env).getRunnerConfig();
    const requestedType = parseInstanceTypeOrThrow(
      instanceType,
      cfg.defaultInstanceType,
      VALID_INSTANCE_TYPES,
    );
    // Serialize starts so a request never piggybacks on a start for a different network mode.
    while (this.starting) await this.starting.catch(() => undefined);
    this.starting = this.startAndWaitForPort(
      requestedType,
      cfg.inactivityTimeoutMs,
      airgapped,
    ).finally(() => {
      this.starting = undefined;
    });
    await this.starting;
    return this.getContainer().getTcpPort(CONTAINER_PORT);
  }

  private async startAndWaitForPort(
    instanceType: InstanceTypeName,
    timeoutMs: number,
    requestedAirgapped: boolean | undefined,
  ): Promise<void> {
    const container = this.getContainer();
    const airgapped = await reconcileContainerNetworkMode(
      this.ctx.storage,
      container,
      requestedAirgapped,
      () => {
        this.syncedHashes.clear();
        this.syncedSnapshots.clear();
        this.syncedCwasmSnapshots.clear();
      },
    );
    if (!container.running) {
      this.syncedHashes.clear();
      this.syncedSnapshots.clear();
      this.syncedCwasmSnapshots.clear();
      const image = container.images.runner;
      if (!image) {
        throw new Error("container image 'runner' is not configured in cloudflare.config.ts");
      }
      const runnerToken = await this.rotateAuthToken();
      await this.ctx.storage.put(CONTAINER_AIRGAPPED_KEY, airgapped);
      container.start({
        image,
        instance: instanceType,
        enableInternet: containerEnableInternet(airgapped),
        env: {
          PORT: String(CONTAINER_PORT),
          RUNNER_ID: this.ctx.id.toString(),
          SPOCK_RUNNER_TOKEN: runnerToken,
          ...containerNetworkEnv(airgapped),
        },
      });
    } else {
      await this.getAuthToken();
    }
    this.observeExit();
    await container.setInactivityTimeout(timeoutMs);

    const port = container.getTcpPort(CONTAINER_PORT);
    let lastError: unknown;
    for (let attempt = 0; attempt < 100; attempt++) {
      try {
        const response = await port.fetch("http://container/health", {
          signal: AbortSignal.timeout(1000),
        });
        await response.body?.cancel();
        if (response.ok) return;
        lastError = new Error(`container /health returned ${response.status}`);
      } catch (err) {
        lastError = err;
      }
      await scheduler.wait(200);
    }
    throw new Error(`SpockRunner container did not become ready on port ${CONTAINER_PORT}`, {
      cause: lastError,
    });
  }

  private async syncArtifacts(port: Fetcher, files: ArtifactRef[]): Promise<void> {
    const uniqueHashes = Array.from(new Set(files.map((f) => f.hash)));
    const unchecked = uniqueHashes.filter((h) => !this.syncedHashes.has(h));
    if (unchecked.length === 0) return;

    const checkRes = await this.fetchInternal(port, "/internal/artifacts/check", {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ hashes: unchecked }),
    });
    if (!checkRes.ok) {
      throw new Error(`container artifact check failed: ${checkRes.status}`);
    }
    const { present, missing } = (await checkRes.json()) as {
      present: string[];
      missing: string[];
    };
    for (const h of present) this.syncedHashes.add(h);
    if (missing.length === 0) return;

    const storage = openStorage(this.env, (p) => this.ctx.waitUntil(p));
    await Promise.all(
      missing.map(async (hash) => {
        const meta = await storage.getArtifactMeta(hash);
        if (!meta) {
          throw new Error(`artifact ${hash} missing from KeystoneDB`);
        }
        let putRes: Response;
        if (meta.storage === "r2" && meta.r2Key) {
          if (!this.env.SNAPSHOTS) {
            throw new Error(`SNAPSHOTS R2 bucket is not bound for R2 artifact ${hash}`);
          }
          const obj = await this.env.SNAPSHOTS.get(meta.r2Key);
          if (!obj) {
            throw new Error(`artifact ${hash} missing from R2 (${meta.r2Key})`);
          }
          // Stream directly from R2 to the container HTTP port (zero DO memory buffering).
          putRes = await this.fetchInternal(port, `/internal/artifacts/${hash}`, {
            method: "PUT",
            headers: {
              "content-type": "application/octet-stream",
              "content-length": String(obj.size),
            },
            body: obj.body,
          });
        } else {
          const bytes = await storage.getArtifact(hash);
          if (!bytes) {
            throw new Error(`artifact ${hash} missing from KeystoneDB`);
          }
          putRes = await this.fetchInternal(port, `/internal/artifacts/${hash}`, {
            method: "PUT",
            headers: { "content-type": "application/octet-stream" },
            body: bytes,
          });
        }
        if (!putRes.ok) {
          const text = await putRes.text();
          throw new Error(`failed pushing artifact ${hash} to container: ${putRes.status} ${text}`);
        }
        this.syncedHashes.add(hash);
      }),
    );
  }

  private async syncSnapshots(port: Fetcher, snapshotIds: string[]): Promise<void> {
    const unique = Array.from(new Set(snapshotIds.filter(Boolean)));
    const unchecked = unique.filter((id) => !this.syncedSnapshots.has(id));
    if (unchecked.length === 0) return;

    const checkRes = await this.fetchInternal(port, "/internal/snapshots/check", {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ ids: unchecked }),
    });
    if (!checkRes.ok) {
      throw new Error(`container snapshot check failed: ${checkRes.status}`);
    }
    const { present, missing } = (await checkRes.json()) as {
      present: string[];
      missing: string[];
    };
    for (const id of present) this.syncedSnapshots.add(id);
    if (missing.length === 0) return;

    if (!this.env.SNAPSHOTS) {
      throw new Error("SNAPSHOTS R2 bucket binding is not configured");
    }
    const storage = openStorage(this.env, (p) => this.ctx.waitUntil(p));
    await Promise.all(
      missing.map(async (id) => {
        const meta = await storage.getSnapshotMeta(id);
        const r2Key = meta?.r2Key ?? `snapshots/${id}`;
        const obj = await this.env.SNAPSHOTS!.get(r2Key);
        if (!obj) {
          throw new Error(`snapshot ${id} missing from R2 (${r2Key})`);
        }
        // Stream directly from R2 to container (supports large memory snapshots without DO OOM).
        const putRes = await this.fetchInternal(port, `/internal/snapshots/${id}`, {
          method: "PUT",
          headers: {
            "content-type": "application/octet-stream",
            "content-length": String(obj.size),
          },
          body: obj.body,
        });
        if (!putRes.ok) {
          const text = await putRes.text();
          throw new Error(`failed pushing snapshot ${id} to container: ${putRes.status} ${text}`);
        }
        this.syncedSnapshots.add(id);
      }),
    );
  }

  private async syncCwasmSnapshots(port: Fetcher, cwasmIds: string[]): Promise<void> {
    const unique = Array.from(new Set(cwasmIds.filter(Boolean)));
    const unchecked = unique.filter((id) => !this.syncedCwasmSnapshots.has(id));
    if (unchecked.length === 0) return;

    const checkRes = await this.fetchInternal(port, "/internal/cwasm/check", {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ ids: unchecked }),
    });
    if (!checkRes.ok) {
      throw new Error(`container cwasm check failed: ${checkRes.status}`);
    }
    const { present = [], missing = [] } = (await checkRes.json()) as {
      present?: string[];
      missing?: string[];
    };
    for (const id of present) this.syncedCwasmSnapshots.add(id);
    if (missing.length === 0) return;

    if (!this.env.SNAPSHOTS) {
      throw new Error("SNAPSHOTS R2 bucket binding is not configured");
    }
    const storage = openStorage(this.env, (p) => this.ctx.waitUntil(p));
    await Promise.all(
      missing.map(async (id) => {
        const meta = await storage.getSnapshotMeta(id);
        if (meta && meta.kind !== "cwasm") {
          throw new Error(`refusing to sync non-cwasm snapshot ${id} into trusted CWASM_DIR`);
        }
        const r2Key = meta?.r2Key ?? `snapshots/${id}`;
        const obj = await this.env.SNAPSHOTS!.get(r2Key);
        if (!obj) {
          throw new Error(`cwasm snapshot ${id} missing from R2 (${r2Key})`);
        }
        const wasmHash = (meta?.wasmHash ?? obj.customMetadata?.wasmHash ?? "").trim().toLowerCase();
        if (!HEX_SHA256.test(wasmHash)) {
          throw new Error(`cwasm snapshot ${id} missing valid 64-hex wasmHash metadata`);
        }
        const putRes = await this.fetchInternal(port, `/internal/cwasm/${id}`, {
          method: "PUT",
          headers: {
            "content-type": "application/octet-stream",
            "content-length": String(obj.size),
            "x-spock-wasm-hash": wasmHash,
          },
          body: obj.body,
        });
        if (!putRes.ok) {
          const text = await putRes.text();
          throw new Error(`failed pushing cwasm snapshot ${id} to container: ${putRes.status} ${text}`);
        }
        this.syncedCwasmSnapshots.add(id);
      }),
    );
  }

  async fetch(request: Request): Promise<Response> {
    const url = new URL(request.url);
    try {
      if (url.pathname === "/internal/health") {
        const port = await this.ensureReady();
        return port.fetch("http://container/health");
      }

      if (request.method === "POST" && url.pathname === "/internal/test") {
        const payload = (await request.json()) as TestShardRequest & { instance_type?: string };
        const port = await this.ensureReady(payload.instance_type, parseAirgapped(payload.airgapped));
        await this.syncArtifacts(port, payload.files);
        const syncTasks: Promise<void>[] = [];
        if (typeof payload.snapshot_id === "string" && payload.snapshot_id.length > 0) {
          syncTasks.push(this.syncSnapshots(port, [payload.snapshot_id]));
        }
        if (typeof payload.cwasm_snapshot_id === "string" && payload.cwasm_snapshot_id.length > 0) {
          syncTasks.push(this.syncCwasmSnapshots(port, [payload.cwasm_snapshot_id]));
        }
        if (syncTasks.length > 0) {
          await Promise.all(syncTasks);
        }
        return this.fetchInternal(port, "/internal/test", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify(payload),
        });
      }

      if (request.method === "POST" && url.pathname === "/internal/snapshots/capture") {
        const payload = (await request.json()) as SnapshotCaptureRequest & {
          instance_type?: string;
        };
        const port = await this.ensureReady(payload.instance_type, parseAirgapped(payload.airgapped));
        const files: ArtifactRef[] =
          Array.isArray(payload.files) && payload.files.length > 0
            ? payload.files
            : [{ path: payload.wasm_path || "module.wasm", hash: payload.wasm_hash }];
        if (!files.some((f) => f.hash === payload.wasm_hash)) {
          files.unshift({ path: payload.wasm_path || "module.wasm", hash: payload.wasm_hash });
        }
        await this.syncArtifacts(port, files);
        const normalized = {
          ...payload,
          files,
          wasm_path: payload.wasm_path || files[0].path,
        };
        return this.fetchInternal(port, "/internal/snapshots/capture", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify(normalized),
        });
      }

      if (
        request.method === "POST" &&
        (url.pathname === "/internal/check" || url.pathname === "/internal/prove")
      ) {
        const payload = (await request.json()) as (CloudCheckRequest | CloudProveRequest) & {
          instance_type?: string;
        };
        const port = await this.ensureReady(payload.instance_type, parseAirgapped(payload.airgapped));
        await this.syncArtifacts(port, payload.files);
        return this.fetchInternal(port, url.pathname, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify(payload),
        });
      }

      return new Response(JSON.stringify({ error: "not found" }), {
        status: 404,
        headers: { "content-type": "application/json" },
      });
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      const cause =
        err instanceof Error && err.cause
          ? err.cause instanceof Error
            ? err.cause.message
            : String(err.cause)
          : undefined;
      return new Response(
        JSON.stringify({ error: cause ? `${msg}: ${cause}` : msg }),
        { status: 500, headers: { "content-type": "application/json" } },
      );
    }
  }
}

// ---------------------------------------------------------------------------
// Job orchestration helpers (with real-time EventHub broadcasts)
// ---------------------------------------------------------------------------

async function appendAndBroadcastLog(
  storage: SpockStorage,
  publish: (ev: CloudEvent) => void,
  jobId: string,
  level: "info" | "warn" | "error",
  runnerId: string,
  message: string,
): Promise<void> {
  const entry = await storage.appendLog(jobId, level, runnerId, message);
  publish({ type: "job:log", jobId, entry });
}

async function runCommandInContainer(
  kind: "check" | "prove",
  body: CloudCheckRequest | CloudProveRequest,
  env: Env,
  storage: SpockStorage,
  identity: AuthIdentity,
  publish: (ev: CloudEvent) => void,
): Promise<{ status: number; jobId?: string; body: Record<string, unknown> }> {
  if (!Array.isArray(body.files) || body.files.length === 0) {
    return { status: 400, body: { error: "files must be a non-empty array" } };
  }
  if (kind === "check") {
    const checkBody = body as CloudCheckRequest;
    if (
      checkBody.max_memory !== undefined &&
      checkBody.max_memory !== null &&
      checkBody.max_memory !== "" &&
      !isValidMaxMemory(checkBody.max_memory)
    ) {
      return { status: 400, body: { error: `invalid max_memory: ${String(checkBody.max_memory)}` } };
    }
    if (checkBody.auto_symmetry !== undefined && typeof checkBody.auto_symmetry !== "boolean") {
      return { status: 400, body: { error: "auto_symmetry must be a boolean" } };
    }
  }
  const { missing } = await storage.checkArtifacts(body.files.map((f) => f.hash));
  if (missing.length > 0) {
    return { status: 422, body: { error: "missing artifacts", missing } };
  }

  const started = Date.now();
  const runnerCfg = await storage.getRunnerConfig();
  let effectiveInstanceType: InstanceTypeName;
  try {
    effectiveInstanceType = parseInstanceTypeOrThrow(
      body.instance_type,
      runnerCfg.defaultInstanceType,
      VALID_INSTANCE_TYPES,
    );
  } catch (err) {
    return { status: 400, body: { error: err instanceof Error ? err.message : String(err) } };
  }
  const poolWidth =
    runnerCfg.maxInstances !== null ? Math.max(1, Math.min(4, runnerCfg.maxInstances)) : 4;
  const slot = parseInt(body.files[0].hash.slice(0, 8), 16) % poolWidth;
  const airgapped = parseAirgapped(body.airgapped);
  body = { ...body, airgapped };
  const runnerName = runnerPoolName(`${kind}-${effectiveInstanceType}-${slot}`, airgapped);
  const specLabel = (body.paths && body.paths[0]) || body.files[0].path;

  const jobId = crypto.randomUUID();
  let executionTier: "tier1-dynamic" | "tier2-container" | "tier2-promoted" = "tier2-container";
  let promotionReason: string | undefined;

  const created = await storage.createJob({
    id: jobId,
    kind,
    spec: specLabel,
    user: identity.user,
    shardsRequested: 1,
    executionTier: kind === "check" && env.LOADER && env.ASSETS ? "tier1-dynamic" : "tier2-container",
    airgapped,
  });
  publish({ type: "job:created", job: created });

  // Tier-1 Dynamic Worker fast path for single-file pure `.spock` check (zero containers).
  // Any OOM / RangeError / CPU limit / isolate error fails closed and promotes to Tier-2 below!
  if (kind === "check" && env.LOADER && env.ASSETS) {
    const checkBody = body as CloudCheckRequest;
    const specFile = body.files[0];
    const specBytes = await readStoredArtifactBytes(env, storage, specFile.hash, 2 * 1024 * 1024);
    if (specBytes) {
      const specSource = new TextDecoder().decode(specBytes);
      const elig = classifyCheckTier1(specSource, checkBody);
      if (elig.eligible) {
        await appendAndBroadcastLog(
          storage,
          publish,
          jobId,
          "info",
          "tier1-dynamic",
          `running spock check on ${specLabel} via Tier-1 Dynamic Worker (zero containers)`,
        );
        const t1 = await runCheckInTier1Dynamic(
          env.LOADER,
          env.ASSETS,
          specSource,
          specLabel,
          checkBody,
        );
        if (t1.ok) {
          const wallMs = Date.now() - started;
          const result = t1.response;
          if (result.stdout.trim()) {
            await appendAndBroadcastLog(
              storage,
              publish,
              jobId,
              "info",
              result.runner_id,
              result.stdout.trim().slice(0, 4000),
            );
          }
          if (result.stderr.trim()) {
            await appendAndBroadcastLog(
              storage,
              publish,
              jobId,
              "warn",
              result.runner_id,
              result.stderr.trim().slice(0, 4000),
            );
          }
          const finished = await storage.finishJob(jobId, {
            status: result.exit_code === 0 ? "passed" : "failed",
            shardsCompleted: 1,
            wallMs,
            runnerIds: [result.runner_id],
            executionTier: "tier1-dynamic",
            summary: `exit_code=${result.exit_code}`,
            output: { ...result, execution_tier: "tier1-dynamic" } as unknown as JsonValue,
          });
          if (finished) publish({ type: "job:finished", job: finished });
          return {
            status: 200,
            jobId,
            body: { ...result, job_id: jobId, execution_tier: "tier1-dynamic" },
          };
        }
        if (t1.promotable) {
          executionTier = "tier2-promoted";
          promotionReason = t1.reason;
          await appendAndBroadcastLog(
            storage,
            publish,
            jobId,
            "warn",
            "coordinator",
            `[tier1 -> tier2] ${t1.reason}; automatically promoting check to Tier-2 Container (${runnerName})`,
          );
          await storage.updateJobProgress(jobId, {
            executionTier: "tier2-promoted",
            promotionReason: t1.reason,
          });
          const updated = await storage.getJob(jobId);
          if (updated) publish({ type: "job:updated", job: updated });
        }
      } else {
        await appendAndBroadcastLog(
          storage,
          publish,
          jobId,
          "info",
          "coordinator",
          `routing check to Tier-2 container: ${elig.reason}`,
        );
      }
    }
  }

  await appendAndBroadcastLog(
    storage,
    publish,
    jobId,
    "info",
    runnerName,
    `running spock ${kind} on ${specLabel}`,
  );

  if (!env.SPOCK_RUNNER) {
    const wallMs = Date.now() - started;
    const msg = "container runner is not configured";
    await appendAndBroadcastLog(storage, publish, jobId, "error", runnerName, msg);
    const finished = await storage.finishJob(jobId, {
      status: "error",
      shardsCompleted: 0,
      wallMs,
      runnerIds: [runnerName],
      summary: msg,
    });
    if (finished) publish({ type: "job:finished", job: finished });
    return { status: 503, jobId, body: { error: msg, job_id: jobId } };
  }

  const stub = env.SPOCK_RUNNER.getByName(runnerName);
  let res: Response;
  try {
    res = await stub.fetch(`http://runner/internal/${kind}`, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify(body),
    });
  } catch (err) {
    const wallMs = Date.now() - started;
    const msg = `runner ${kind} RPC failed: ${err instanceof Error ? err.message : String(err)}`;
    await appendAndBroadcastLog(storage, publish, jobId, "error", runnerName, msg);
    const finished = await storage.finishJob(jobId, {
      status: "error",
      shardsCompleted: 0,
      wallMs,
      runnerIds: [runnerName],
      summary: msg,
    });
    if (finished) publish({ type: "job:finished", job: finished });
    return { status: 502, jobId, body: { error: msg, job_id: jobId } };
  }
  const wallMs = Date.now() - started;

  if (!res.ok) {
    const text = await res.text();
    const msg = `runner ${kind} failed (${res.status}): ${text}`;
    const finished = await storage.finishJob(jobId, {
      status: "error",
      shardsCompleted: 0,
      wallMs,
      runnerIds: [runnerName],
      summary: msg,
    });
    if (finished) publish({ type: "job:finished", job: finished });
    return { status: 502, jobId, body: { error: msg, job_id: jobId } };
  }

  const result = (await res.json()) as CommandRunResponse;
  if (result.stdout.trim()) {
    await appendAndBroadcastLog(
      storage,
      publish,
      jobId,
      "info",
      result.runner_id,
      result.stdout.trim().slice(0, 4000),
    );
  }
  if (result.stderr.trim()) {
    await appendAndBroadcastLog(
      storage,
      publish,
      jobId,
      "warn",
      result.runner_id,
      result.stderr.trim().slice(0, 4000),
    );
  }
  const finished = await storage.finishJob(jobId, {
    status: result.exit_code === 0 ? "passed" : "failed",
    shardsCompleted: 1,
    wallMs,
    runnerIds: [result.runner_id],
    executionTier,
    ...(promotionReason ? { promotionReason } : {}),
    summary: `exit_code=${result.exit_code}`,
    output: {
      ...result,
      execution_tier: executionTier,
      ...(promotionReason ? { promotion_reason: promotionReason } : {}),
    } as unknown as JsonValue,
  });
  if (finished) publish({ type: "job:finished", job: finished });

  return {
    status: 200,
    jobId,
    body: {
      ...result,
      job_id: jobId,
      execution_tier: executionTier,
      ...(promotionReason ? { promotion_reason: promotionReason } : {}),
    },
  };
}

function buildHealthPayload(
  env: Env,
  authRequired: boolean,
  identity: AuthIdentity | null,
  runnerCfg: RunnerConfig,
): Record<string, unknown> {
  return {
    ok: true,
    service: "spock-cloud",
    version: env.SPOCK_CLOUD_VERSION ?? DEFAULT_SPOCK_CLOUD_VERSION,
    ...(env.SPOCK_CLOUD_COMMIT ? { commit: env.SPOCK_CLOUD_COMMIT } : {}),
    protocol_version: 1,
    storage: "keystonedb",
    runtimes: DEFAULT_RUNTIMES,
    auth_required: authRequired,
    authenticated: identity !== null,
    ...(identity ? { auth_mode: identity.authMode, user: identity.user } : {}),
    admin_url: "/",
    mcp_url: "/mcp",
    ws_url: "/ws",
    container_pool: {
      max_instances: runnerCfg.maxInstances,
      default_instance_type: runnerCfg.defaultInstanceType,
      default_shards: runnerCfg.defaultShards,
      scheduling_policy: "durable-object",
      inactivity_timeout_ms: runnerCfg.inactivityTimeoutMs,
    },
  };
}

// ---------------------------------------------------------------------------
// Hono Application
// ---------------------------------------------------------------------------

export const app = new Hono<AppEnv>();

function isPublicPortalOnly(env: Env): boolean {
  return env.SPOCK_PUBLIC_PORTAL === "1" || env.SPOCK_PUBLIC_PORTAL === "true";
}

const MUTATING_METHODS = new Set(["POST", "PUT", "PATCH", "DELETE"]);

export const securityHeadersMiddleware: MiddlewareHandler<AppEnv> = async (c, next) => {
  await next();
  if (!c.res || c.res.status === 101) return;
  // Clone first because Responses from `env.ASSETS.fetch` and Durable Object `stub.fetch`
  // carry immutable Headers in workerd; mutating `c.res.headers` directly throws TypeError.
  c.res = new Response(c.res.body, {
    status: c.res.status,
    statusText: c.res.statusText,
    headers: new Headers(c.res.headers),
  });
  c.res.headers.set("X-Frame-Options", "DENY");
  c.res.headers.set("Content-Security-Policy", "frame-ancestors 'none'");
  c.res.headers.set("X-Content-Type-Options", "nosniff");
  c.res.headers.set("Referrer-Policy", "strict-origin-when-cross-origin");
};

const csrfProtectionMiddleware: MiddlewareHandler<AppEnv> = async (c, next) => {
  if (MUTATING_METHODS.has(c.req.method.toUpperCase())) {
    const pathname = new URL(c.req.url).pathname;
    if (pathname !== "/webhooks/github") {
      const cookieHeader = c.req.header("cookie");
      const hasSessionCookie = Boolean(
        readCookie(cookieHeader, PORTAL_SESSION_COOKIE) ||
          readCookie(cookieHeader, "CF_Authorization"),
      );
      if (hasSessionCookie) {
        // NEVER skip Origin/Referer validation when a browser session cookie is present,
        // even if an Authorization: Bearer header is also attached.
        const check = verifyCsrfOriginOrReferer(c.req.raw);
        if (!check.ok) {
          return c.json({ error: check.reason }, 403);
        }
      }
    }
  }
  await next();
};

const handleAppError = (err: Error, c: AppContext) => {
  if (err instanceof HttpStatusError) {
    return c.json({ error: err.message }, err.status as 400 | 401 | 403 | 404 | 409 | 413 | 502 | 503);
  }
  console.error("[spock-cloud] unhandled error:", err);
  return c.json({ error: "internal server error" }, 500);
};

// RFC 9728 protected-resource metadata for /mcp. Spock Cloud MCP is a bearer-token
// endpoint (device tokens minted under Onboard your agent); it does not run an OAuth
// authorization server, so the metadata advertises bearer auth only and never points
// clients at a nonexistent authorization server.
const MCP_PROTECTED_RESOURCE_PATH = "/.well-known/oauth-protected-resource";
const MCP_AUTH_DOC =
  "Spock Cloud MCP uses Authorization: Bearer <MCP token> (device token), not OAuth. " +
  "Mint a token in Spock Cloud under Onboard your agent, then connect from mcpfs with " +
  "API Key / Headers mode (or `mcpfs add spock-cloud https://cloud.spocklang.dev/mcp --auth`).";

function mcpResourceMetadataUrl(requestUrl: string): string {
  return `${new URL(requestUrl).origin}${MCP_PROTECTED_RESOURCE_PATH}`;
}

function handleMcpProtectedResourceMetadata(c: AppContext): Response {
  const origin = new URL(c.req.url).origin;
  return c.json(
    {
      resource: `${origin}/mcp`,
      resource_name: "Spock Cloud MCP",
      bearer_methods_supported: ["header"],
      scopes_supported: [],
      resource_documentation: `${origin}/`,
    },
    200,
  );
}

function handleMcpNoOAuthMetadata(c: AppContext): Response {
  return c.json(
    {
      error: "spock-cloud does not expose an OAuth authorization server",
      detail: MCP_AUTH_DOC,
    },
    404,
  );
}

// Security headers, CSRF defense on cookie-authenticated mutations, and sanitized JSON 500s.
app.use("*", securityHeadersMiddleware);
app.use("*", csrfProtectionMiddleware);
app.onError(handleAppError);

// GitHub App Webhook receiver (HMAC-SHA256 verified via X-Hub-Signature-256; bypasses Access).
async function handleGithubWebhook(c: AppContext) {
  const secret = c.env.GITHUB_WEBHOOK_SECRET?.trim();
  if (!secret) {
    return c.json({ error: "GITHUB_WEBHOOK_SECRET is not configured" }, 503);
  }
  const rawBytes = new Uint8Array(await c.req.arrayBuffer());
  const sig = c.req.header("x-hub-signature-256");
  const valid = await verifyGithubWebhookSignature(rawBytes, sig, secret);
  if (!valid) {
    return c.json({ error: "invalid GitHub webhook signature" }, 401);
  }
  const event = c.req.header("x-github-event") ?? "";
  let payload: Record<string, unknown>;
  try {
    payload = JSON.parse(new TextDecoder().decode(rawBytes)) as Record<string, unknown>;
  } catch {
    return c.json({ error: "invalid JSON webhook payload" }, 400);
  }

  const repoObj = payload.repository as { full_name?: string } | undefined;
  const repo = repoObj?.full_name;
  const prNumber = extractWebhookPrNumber(payload);

  if (
    c.env.PR_SHEPHERD &&
    repo &&
    typeof prNumber === "number" &&
    (event === "pull_request_review" ||
      event === "pull_request_review_comment" ||
      event === "issue_comment" ||
      event === "check_suite" ||
      event === "pull_request")
  ) {
    const stub = c.env.PR_SHEPHERD.getByName(shepherdDoName(repo, prNumber));
    c.executionCtx.waitUntil(
      stub
        .fetch("http://shepherd/step", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ reason: `webhook:${event}` }),
        })
        .catch(() => undefined),
    );
    return c.json({ ok: true, event, repo, pr_number: prNumber, queued: true });
  }
  return c.json({ ok: true, event, ignored: true });
}
app.post("/webhooks/github", handleGithubWebhook);

// ---------------------------------------------------------------------------
// Maintainer Portal API (`/portal/api/*`) — GitHub App OAuth + Repo-Scoped ACL
// Fails closed with ZERO data before GitHub login; strictly scopes every read/write
// to repositories where GitHub verifies the caller's admin/maintain permission.
// ---------------------------------------------------------------------------

const PORTAL_SESSION_COOKIE = "spock_gh_session";
const PORTAL_STATE_COOKIE = "spock_gh_oauth_state";
const PORTAL_NEXT_COOKIE = "spock_gh_next";
const PORTAL_SESSION_TTL_MS = 7 * 24 * 60 * 60 * 1000;
const VALID_REPO_TRIGGERS = new Set<RepoTriggerMode>(["on_push", "on_release", "nightly", "manual"]);

function makePortalCookie(name: string, value: string, maxAgeSec: number, isHttps: boolean): string {
  return [
    `${name}=${encodeURIComponent(value)}`,
    "Path=/",
    "HttpOnly",
    "SameSite=Lax",
    ...(isHttps ? ["Secure"] : []),
    `Max-Age=${maxAgeSec}`,
  ].join("; ");
}

async function resolvePortalSession(
  c: Context<AppEnv>,
  storage: SpockStorage,
): Promise<{ session: PortalGithubSession; tokenHash: string } | null> {
  const raw = readCookie(c.req.header("cookie"), PORTAL_SESSION_COOKIE);
  if (!raw || raw.length < 16) return null;
  const tokenHash = await sha256Hex(new TextEncoder().encode(raw));
  const session = await storage.getPortalSession(tokenHash);
  if (!session) return null;
  return { session, tokenHash };
}

function portalInstallUrl(env: Env): string {
  const slug = env.GITHUB_APP_SLUG?.trim() || "spock-for-github";
  return `https://github.com/apps/${encodeURIComponent(slug)}/installations/new`;
}

function portalHomePath(): string {
  return "/";
}

async function resolvePortalUserTier(
  env: Env,
  storage: SpockStorage,
  session: { githubUserId: number; login: string },
): Promise<UserTier> {
  if (isAdmin({ user: session.login, githubUserId: session.githubUserId }, env)) return "admin";
  const account = await storage.getUserAccount(session.githubUserId);
  return account?.tier ?? "foss";
}

async function resolveIdentityAdmin(
  env: Env,
  storage: SpockStorage,
  identity: AuthIdentity,
): Promise<boolean> {
  if (isAdmin(identity, env)) return true;
  if (typeof identity.githubUserId === "number") {
    const account = await storage.getUserAccount(identity.githubUserId);
    if (account?.tier === "admin") return true;
  }
  // Operator-deployment identities (Access, static bearer, local dev, legacy operator
  // device tokens without a user scope) are admins; public-portal user tokens carry
  // explicit `scope: "user"` and never fall through here.
  return identity.scope !== "user";
}

function tierLimitsFor(tier: UserTier) {
  if (tier === "admin") {
    return {
      label: "Admin",
      cloudPrivateRepos: true,
      localNodesUnlimited: true,
      maxConcurrentCampaigns: 50,
      maxDurationMinutes: 240,
    };
  }
  if (tier === "pro") {
    return {
      label: "Pro",
      cloudPrivateRepos: true,
      localNodesUnlimited: true,
      maxConcurrentCampaigns: 5,
      maxDurationMinutes: 240,
    };
  }
  return {
    label: "FOSS",
    cloudPrivateRepos: false,
    localNodesUnlimited: true,
    maxConcurrentCampaigns: 1,
    maxDurationMinutes: 60,
  };
}

async function resolvePortalAdminContext(c: AppContext): Promise<boolean> {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return false;
  const tier = await resolvePortalUserTier(c.env, storage, resolved.session);
  if (tier !== "admin") return false;
  c.set("storage", storage);
  c.set("identity", {
    authMode: "bearer",
    user: resolved.session.login,
    email: resolved.session.email,
    githubUserId: resolved.session.githubUserId,
    isAdmin: true,
  });
  c.set("publish", makePublisher(c.env, (p) => c.executionCtx.waitUntil(p)));
  return true;
}

function withPortalAdmin(
  handler: (c: AppContext) => Response | Promise<Response>,
  deniedMessage = "admin tier required",
) {
  return async (c: AppContext) => {
    const ok = await resolvePortalAdminContext(c);
    if (!ok) return c.json({ error: deniedMessage }, 403);
    return handler(c);
  };
}

async function handleListAdminUsers(c: AppContext) {
  const storage = c.get("storage");
  const accounts = await storage.listUserAccounts(200);
  return c.json({
    users: accounts.map((u) => {
      const bootstrap = isBootstrapAdmin(c.env, u.login, u.githubUserId);
      return {
        ...u,
        effectiveTier: bootstrap ? ("admin" as UserTier) : u.tier,
        bootstrapAdmin: bootstrap,
      };
    }),
  });
}

async function handleUpdateUserTier(c: AppContext) {
  const storage = c.get("storage");
  const identity = c.get("identity");
  const rawId = Number(c.req.param("id"));
  if (!Number.isFinite(rawId) || rawId <= 0) {
    return c.json({ error: "valid numeric github user id required" }, 400);
  }
  let body: { tier?: string; login?: string };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const tier = body.tier;
  if (tier !== "foss" && tier !== "pro" && tier !== "admin") {
    return c.json({ error: "tier must be 'foss', 'pro', or 'admin'" }, 400);
  }
  const existing = await storage.getUserAccount(rawId);
  if (isBootstrapAdmin(c.env, existing?.login ?? body.login, rawId) && tier !== "admin") {
    return c.json(
      { error: "bootstrap admin is configured via SPOCK_ADMIN_GITHUB_LOGINS and cannot be demoted here" },
      400,
    );
  }
  const updated = await storage.setUserTier(rawId, tier, identity.user, body.login);
  return c.json({
    user: {
      ...updated,
      effectiveTier: updated.tier,
      bootstrapAdmin: isBootstrapAdmin(c.env, updated.login, updated.githubUserId),
    },
  });
}

const portalApi = new Hono<AppEnv>();

portalApi.get("/config", async (c) => {
  if (await resolvePortalAdminContext(c)) {
    return handleGetConfig(c);
  }
  return c.json({
    auth_mode: "github",
    operator: false,
    oauth_configured: Boolean(
      c.env.GITHUB_APP_CLIENT_ID?.trim() && c.env.GITHUB_APP_CLIENT_SECRET?.trim(),
    ),
    install_url: portalInstallUrl(c.env),
  });
});

const CANONICAL_GITHUB_OAUTH_HOST = "cloud.spocklang.dev";
const LEGACY_GITHUB_OAUTH_HOSTS = new Set(["spock-cloud.leostera.dev"]);

function canonicalGithubAuthRedirect(url: URL): string | null {
  if (LEGACY_GITHUB_OAUTH_HOSTS.has(url.hostname.toLowerCase())) {
    return `https://${CANONICAL_GITHUB_OAUTH_HOST}${url.pathname}${url.search}`;
  }
  return null;
}

function resolveGithubOAuthRedirectUri(url: URL): string | undefined {
  const host = url.hostname.toLowerCase();
  if (url.protocol === "https:" && host === CANONICAL_GITHUB_OAUTH_HOST) {
    return `https://${CANONICAL_GITHUB_OAUTH_HOST}/auth/github/callback`;
  }
  if (
    (url.protocol === "http:" || url.protocol === "https:") &&
    (host === "localhost" || host === "127.0.0.1" || host === "[::1]")
  ) {
    return `${url.origin}/auth/github/callback`;
  }
  return undefined;
}

function handleGithubLogin(c: AppContext) {
  const url = new URL(c.req.url);
  const canonical = canonicalGithubAuthRedirect(url);
  if (canonical) {
    return c.redirect(canonical, 302);
  }
  const clientId = c.env.GITHUB_APP_CLIENT_ID?.trim();
  const home = portalHomePath();
  if (!clientId) {
    return c.redirect(`${home}?auth_error=github_oauth_not_configured`, 302);
  }
  const nextPath = sanitizePortalNext(c.req.query("next"), home);
  const state = crypto.randomUUID().replace(/-/g, "");
  const authUrl = new URL("https://github.com/login/oauth/authorize");
  authUrl.searchParams.set("client_id", clientId);
  const redirectUri = resolveGithubOAuthRedirectUri(url);
  if (redirectUri) {
    authUrl.searchParams.set("redirect_uri", redirectUri);
  }
  authUrl.searchParams.set("state", state);

  const res = c.redirect(authUrl.toString(), 302);
  const isHttps = url.protocol === "https:";
  res.headers.append("Set-Cookie", makePortalCookie(PORTAL_STATE_COOKIE, state, 600, isHttps));
  res.headers.append("Set-Cookie", makePortalCookie(PORTAL_NEXT_COOKIE, nextPath, 600, isHttps));
  return res;
}

async function handleGithubCallback(c: AppContext) {
  const url = new URL(c.req.url);
  const canonical = canonicalGithubAuthRedirect(url);
  if (canonical) {
    return c.redirect(canonical, 302);
  }
  const home = portalHomePath();
  const code = c.req.query("code") ?? "";
  const state = c.req.query("state") ?? "";
  const expectedState = readCookie(c.req.header("cookie"), PORTAL_STATE_COOKIE);
  const nextPath = sanitizePortalNext(readCookie(c.req.header("cookie"), PORTAL_NEXT_COOKIE), home);
  if (!code || !state || !expectedState || state !== expectedState) {
    return c.redirect(`${home}?auth_error=invalid_oauth_state`, 302);
  }
  const clientId = c.env.GITHUB_APP_CLIENT_ID?.trim();
  const clientSecret = c.env.GITHUB_APP_CLIENT_SECRET?.trim();
  if (!clientId || !clientSecret) {
    return c.redirect(`${home}?auth_error=github_oauth_not_configured`, 302);
  }
  const redirectUri =
    url.pathname === "/auth/github/callback" ? resolveGithubOAuthRedirectUri(url) : undefined;
  try {
    const { accessToken } = await exchangeGithubOAuthCode(clientId, clientSecret, code, redirectUri);
    const [ghUser, maintainedRepos] = await Promise.all([
      fetchGithubOAuthUser(accessToken),
      fetchGithubUserMaintainedRepos(accessToken),
    ]);

    const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
    const rawSessionToken = generateDeviceToken();
    const tokenHash = await sha256Hex(new TextEncoder().encode(rawSessionToken));
    const now = Date.now();
    await storage.putPortalSession(tokenHash, {
      githubUserId: ghUser.id,
      login: ghUser.login,
      ...(ghUser.avatarUrl ? { avatarUrl: ghUser.avatarUrl } : {}),
      ...(ghUser.email ? { email: ghUser.email } : {}),
      userAccessToken: accessToken,
      maintainedRepos,
      createdAt: now,
      expiresAt: now + PORTAL_SESSION_TTL_MS,
    });
    await storage
      .recordSeenUser({
        githubUserId: ghUser.id,
        login: ghUser.login,
        avatarUrl: ghUser.avatarUrl,
        email: ghUser.email,
        defaultTier: isBootstrapAdmin(c.env, ghUser.login, ghUser.id) ? "admin" : "foss",
      })
      .catch(() => undefined);

    const res = c.redirect(nextPath, 302);
    const isHttps = url.protocol === "https:";
    res.headers.append(
      "Set-Cookie",
      makePortalCookie(
        PORTAL_SESSION_COOKIE,
        rawSessionToken,
        Math.floor(PORTAL_SESSION_TTL_MS / 1000),
        isHttps,
      ),
    );
    res.headers.append("Set-Cookie", makePortalCookie(PORTAL_STATE_COOKIE, "", 0, isHttps));
    res.headers.append("Set-Cookie", makePortalCookie(PORTAL_NEXT_COOKIE, "", 0, isHttps));
    return res;
  } catch (err) {
    console.error("[spock-portal] OAuth callback failed:", err);
    return c.redirect(`${home}?auth_error=oauth_exchange_failed`, 302);
  }
}

async function handleAuthLogout(c: AppContext) {
  const url = new URL(c.req.url);
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (resolved) {
    await storage.deletePortalSession(resolved.tokenHash).catch(() => undefined);
  }
  const res = c.json({ ok: true });
  res.headers.append(
    "Set-Cookie",
    makePortalCookie(PORTAL_SESSION_COOKIE, "", 0, url.protocol === "https:"),
  );
  return res;
}

// Provider-namespaced auth sub-router mounted via Hono `.route("/auth", authRouter)`.
const authRouter = new Hono<AppEnv>();
authRouter.get("/github", handleGithubLogin);
authRouter.get("/github/login", handleGithubLogin);
authRouter.get("/github/callback", handleGithubCallback);
authRouter.post("/logout", handleAuthLogout);

app.route("/auth", authRouter);

portalApi.get("/me", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) {
    return c.json(
      {
        authenticated: false,
        oauth_configured: Boolean(
          c.env.GITHUB_APP_CLIENT_ID?.trim() && c.env.GITHUB_APP_CLIENT_SECRET?.trim(),
        ),
        install_url: portalInstallUrl(c.env),
      },
      401,
    );
  }
  const { session } = resolved;
  const tier = await resolvePortalUserTier(c.env, storage, session);
  const isAdmin = tier === "admin";
  c.executionCtx.waitUntil(
    storage
      .recordSeenUser({
        githubUserId: session.githubUserId,
        login: session.login,
        avatarUrl: session.avatarUrl,
        email: session.email,
        defaultTier: isAdmin ? "admin" : "foss",
      })
      .catch(() => undefined),
  );
  const allowedSet = new Set(session.maintainedRepos.map((r) => r.repo.toLowerCase()));
  const [saved, allFindings, allCampaigns, userSettings, recentJobs] = await Promise.all([
    storage.listConnectedRepos(allowedSet),
    storage.listFindings({ limit: 200 }),
    storage.listCampaigns(100),
    storage.getPortalUserSettings(session.githubUserId),
    isAdmin ? storage.listRecentJobs(120).catch(() => []) : Promise.resolve([]),
  ]);
  const savedByKey = new Map(saved.map((r) => [r.repo.toLowerCase(), r]));

  // Strict repo-ACL isolation for non-admins: ONLY verified findings for repos the GitHub user maintains.
  // Admin tier sees all findings (including pending_verify/verifying) so they can verify & publish.
  const scopedFindings = isAdmin
    ? allFindings
    : allFindings.filter(
        (f) =>
          allowedSet.has(f.repo.toLowerCase()) &&
          f.status !== "rejected" &&
          f.status !== "dismissed" &&
          f.status !== "pending_verify" &&
          f.status !== "verifying",
      );
  const advisories = scopedFindings.filter(
    (f) => !f.securityTriage || f.securityTriage.disclosurePath !== "public_pr",
  );
  const pullRequests = scopedFindings.filter(
    (f) => f.securityTriage?.disclosurePath === "public_pr" && !f.securityTriage.error,
  );
  const advisoryRepos = new Set(advisories.map((f) => f.repo.toLowerCase()));

  const repos = session.maintainedRepos.map((m) => {
    const cfg = savedByKey.get(m.repo.toLowerCase());
    return {
      repo: m.repo,
      org: m.org,
      name: m.name,
      ecosystem: m.ecosystem,
      role: m.role,
      installationId: cfg?.installationId ?? m.installationId,
      connected: cfg?.connected ?? false,
      pvrEnabled: m.pvrEnabled || Boolean(cfg?.pvrEnabled),
      hasSecurityMd: m.hasSecurityMd || Boolean(cfg?.hasSecurityMd),
      trigger: cfg?.trigger ?? userSettings.defaultTrigger,
      durationMinutes: cfg?.durationMinutes ?? userSettings.defaultDurationMinutes,
      allowAutoPr: cfg?.allowAutoPr ?? userSettings.defaultAllowAutoPr,
      prAsDraft: cfg?.prAsDraft ?? userSettings.defaultPrAsDraft,
      maxOpenPrs: cfg?.maxOpenPrs ?? userSettings.defaultMaxOpenPrs,
      preferredNodeId: cfg?.preferredNodeId ?? null,
      private: Boolean(m.private),
      defaultBranch: m.defaultBranch,
      updatedAt: m.updatedAt,
      hasAdvisory: advisoryRepos.has(m.repo.toLowerCase()),
    };
  });

  const findingsByCampaign = new Map<string, number>();
  for (const f of scopedFindings) {
    if (f.campaignId) {
      findingsByCampaign.set(f.campaignId, (findingsByCampaign.get(f.campaignId) ?? 0) + 1);
    }
  }

  const scopedCampaigns = allCampaigns
    .filter((camp) => isAdmin || allowedSet.has(camp.repo.toLowerCase()))
    .sort((a, b) => b.createdAt - a.createdAt)
    .map((camp) => ({
      id: camp.id,
      repo: camp.repo,
      baseSha: camp.baseSha,
      ecosystem: camp.ecosystem ?? "unknown",
      status: camp.status,
      createdAt: camp.createdAt,
      updatedAt: camp.updatedAt,
      durationMs: camp.durationMs,
      findingsCount: findingsByCampaign.get(camp.id) ?? 0,
      startedBy: camp.startedBy ?? camp.user,
      notes: camp.notes,
      airgapped: camp.airgapped === true,
    }));

  const activeRuns = scopedCampaigns
    .filter((camp) => camp.status === "active" || camp.status === "running" || camp.status === "paused")
    .map((camp) => ({
      campaignId: camp.id,
      repo: camp.repo,
      status: camp.status,
      startedAt: camp.createdAt,
      durationMs: camp.durationMs,
      ecosystem: camp.ecosystem,
    }));

  const telemetry = buildDashboardTelemetry(
    scopedCampaigns.map((c) => {
      const orig = allCampaigns.find((oc) => oc.id === c.id);
      return {
        repo: c.repo,
        ecosystem: c.ecosystem,
        status: c.status,
        createdAt: c.createdAt,
        updatedAt: c.updatedAt,
        durationMs: c.durationMs,
        modelsRun: orig?.modelsRun,
        statesChecked: orig?.statesChecked,
        proofsRun: orig?.proofsRun,
        obligationsProved: orig?.obligationsProved,
        elapsedMs: orig?.elapsedMs,
      };
    }),
    scopedFindings,
    recentJobs,
  );

  return c.json({
    authenticated: true,
    operator: isAdmin,
    tier,
    tier_limits: tierLimitsFor(tier),
    user: {
      id: session.githubUserId,
      login: session.login,
      avatarUrl: session.avatarUrl,
      email: session.email,
    },
    install_url: portalInstallUrl(c.env),
    settings: userSettings,
    repos,
    findings: scopedFindings,
    advisories,
    pullRequests,
    campaigns: scopedCampaigns,
    activeRuns,
    telemetry,
  });
});

function buildDashboardTelemetry(
  campaigns: ReadonlyArray<{
    readonly repo: string;
    readonly ecosystem?: string;
    readonly status: string;
    readonly createdAt: number;
    readonly updatedAt: number;
    readonly durationMs?: number;
    readonly modelsRun?: number;
    readonly statesChecked?: number;
    readonly proofsRun?: number;
    readonly obligationsProved?: number;
    readonly elapsedMs?: number;
  }>,
  findings: ReadonlyArray<FindingRecord>,
  jobs: ReadonlyArray<JobRecord>,
) {
  const now = Date.now();
  const DAY_MS = 86_400_000;
  const DAYS = 30;
  const MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
  const dayKey = (ts: number) => new Date(ts).toISOString().slice(0, 10);
  const dayLabel = (iso: string) => {
    const [, m, d] = iso.split("-");
    return `${MONTHS[Math.max(0, Number(m) - 1)] ?? m} ${Number(d)}`;
  };

  const buckets = new Map<
    string,
    {
      day: string;
      label: string;
      campaigns: number;
      modelsRun: number;
      statesChecked: number;
      proofsRun: number;
      obligationsProved: number;
      runtimeMs: number;
      findings: number;
    }
  >();
  for (let i = DAYS - 1; i >= 0; i--) {
    const iso = dayKey(now - i * DAY_MS);
    buckets.set(iso, {
      day: iso,
      label: dayLabel(iso),
      campaigns: 0,
      modelsRun: 0,
      statesChecked: 0,
      proofsRun: 0,
      obligationsProved: 0,
      runtimeMs: 0,
      findings: 0,
    });
  }

  const byRepoMap = new Map<
    string,
    {
      repo: string;
      ecosystem: string;
      campaigns: number;
      modelsRun: number;
      statesChecked: number;
      proofsRun: number;
      obligationsProved: number;
      runtimeMs: number;
      findings: number;
      advisories: number;
    }
  >();
  const ensureRepo = (repo: string, ecosystem?: string) => {
    const k = repo.toLowerCase();
    let cur = byRepoMap.get(k);
    if (!cur) {
      cur = {
        repo,
        ecosystem: ecosystem ?? "unknown",
        campaigns: 0,
        modelsRun: 0,
        statesChecked: 0,
        proofsRun: 0,
        obligationsProved: 0,
        runtimeMs: 0,
        findings: 0,
        advisories: 0,
      };
      byRepoMap.set(k, cur);
    }
    return cur;
  };

  let totalModelsRun = 0;
  let totalStatesChecked = 0;
  let totalProofsRun = 0;
  let totalObligationsProved = 0;
  let totalRuntimeMs = 0;
  let activeRuns = 0;

  for (const camp of campaigns) {
    const isLive = camp.status === "running" || camp.status === "active";
    if (isLive || camp.status === "paused") activeRuns += 1;
    const rawElapsed =
      typeof camp.elapsedMs === "number" && camp.elapsedMs >= 0
        ? camp.elapsedMs
        : Math.max(0, (isLive ? now : camp.updatedAt) - camp.createdAt);
    const capMs =
      typeof camp.durationMs === "number" && camp.durationMs > 0 ? camp.durationMs : 4 * 3600_000;
    const runtimeMs = Math.min(rawElapsed, capMs);
    const models = typeof camp.modelsRun === "number" && camp.modelsRun > 0 ? camp.modelsRun : 1;
    const states =
      typeof camp.statesChecked === "number" && camp.statesChecked > 0 ? camp.statesChecked : 0;
    const proofs = typeof camp.proofsRun === "number" && camp.proofsRun > 0 ? camp.proofsRun : 0;
    const obligations =
      typeof camp.obligationsProved === "number" && camp.obligationsProved > 0
        ? camp.obligationsProved
        : 0;

    totalModelsRun += models;
    totalStatesChecked += states;
    totalProofsRun += proofs;
    totalObligationsProved += obligations;
    totalRuntimeMs += runtimeMs;

    const rr = ensureRepo(camp.repo, camp.ecosystem);
    rr.campaigns += 1;
    rr.modelsRun += models;
    rr.statesChecked += states;
    rr.proofsRun += proofs;
    rr.obligationsProved += obligations;
    rr.runtimeMs += runtimeMs;

    const b = buckets.get(dayKey(camp.createdAt));
    if (b) {
      b.campaigns += 1;
      b.modelsRun += models;
      b.statesChecked += states;
      b.proofsRun += proofs;
      b.obligationsProved += obligations;
      b.runtimeMs += runtimeMs;
    }
  }

  for (const job of jobs) {
    const runtimeMs = Math.max(
      0,
      typeof job.wallMs === "number"
        ? job.wallMs
        : (job.finishedAt ?? job.updatedAt) - job.startedAt,
    );
    const models =
      job.kind === "test" ? Math.max(1, job.shardsCompleted || job.shardsRequested || 1) : 1;
    let states = 0;
    let obligations = 0;
    const isProve = job.kind === "prove";
    if (job.output && typeof job.output === "object" && !Array.isArray(job.output)) {
      const o = job.output as Record<string, unknown>;
      if (typeof o.distinct_states === "number") states += o.distinct_states;
      else if (typeof o.states === "number") states += o.states;
      else if (typeof o.seeds_run === "number") states += o.seeds_run;
      if (states === 0 && typeof o.stdout === "string") states += extractStatesChecked(o.stdout);
      if (isProve && typeof o.stdout === "string") obligations += extractObligationsProved(o.stdout);
    }
    if (states === 0 && job.summary) states += extractStatesChecked(job.summary);
    if (isProve && obligations === 0 && job.summary) {
      obligations += extractObligationsProved(job.summary);
    }

    totalModelsRun += models;
    totalStatesChecked += states;
    if (isProve) {
      totalProofsRun += 1;
      totalObligationsProved += obligations;
    }
    totalRuntimeMs += runtimeMs;

    const b = buckets.get(dayKey(job.startedAt));
    if (b) {
      b.modelsRun += models;
      b.statesChecked += states;
      if (isProve) {
        b.proofsRun += 1;
        b.obligationsProved += obligations;
      }
      b.runtimeMs += runtimeMs;
    }
  }

  for (const f of findings) {
    const isAdv = !f.securityTriage || f.securityTriage.disclosurePath !== "public_pr";
    const rr = ensureRepo(f.repo, f.ecosystem);
    rr.findings += 1;
    if (isAdv) rr.advisories += 1;
    const b = buckets.get(dayKey(f.createdAt));
    if (b) b.findings += 1;
  }

  return {
    totals: {
      modelsRun: totalModelsRun,
      statesChecked: totalStatesChecked,
      proofsRun: totalProofsRun,
      obligationsProved: totalObligationsProved,
      runtimeMs: totalRuntimeMs,
      campaignsRun: campaigns.length,
      verifiedFindings: findings.length,
      activeRuns,
    },
    daily: Array.from(buckets.values()).map((b) => ({
      day: b.day,
      label: b.label,
      campaigns: b.campaigns,
      modelsRun: b.modelsRun,
      statesChecked: b.statesChecked,
      proofsRun: b.proofsRun,
      obligationsProved: b.obligationsProved,
      runtimeMin: Math.round((b.runtimeMs / 60_000) * 10) / 10,
      findings: b.findings,
    })),
    byRepo: Array.from(byRepoMap.values()).sort(
      (a, b) =>
        b.statesChecked - a.statesChecked ||
        b.obligationsProved - a.obligationsProved ||
        b.campaigns - a.campaigns ||
        b.findings - a.findings,
    ),
  };
}

portalApi.put("/settings", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  let body: {
    defaultTrigger?: RepoTriggerMode;
    defaultDurationMinutes?: number;
    defaultAllowAutoPr?: boolean;
    defaultPrAsDraft?: boolean;
    defaultMaxOpenPrs?: number;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const updated = await storage.putPortalUserSettings(resolved.session.githubUserId, {
    ...(body.defaultTrigger && VALID_REPO_TRIGGERS.has(body.defaultTrigger)
      ? { defaultTrigger: body.defaultTrigger }
      : {}),
    ...(typeof body.defaultDurationMinutes === "number"
      ? { defaultDurationMinutes: body.defaultDurationMinutes }
      : {}),
    ...(typeof body.defaultAllowAutoPr === "boolean"
      ? { defaultAllowAutoPr: body.defaultAllowAutoPr }
      : {}),
    ...(typeof body.defaultPrAsDraft === "boolean"
      ? { defaultPrAsDraft: body.defaultPrAsDraft }
      : {}),
    ...(typeof body.defaultMaxOpenPrs === "number"
      ? { defaultMaxOpenPrs: body.defaultMaxOpenPrs }
      : {}),
  });
  return c.json({ settings: updated });
});

portalApi.put("/repos", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const { session } = resolved;
  const userSettings = await storage.getPortalUserSettings(session.githubUserId);
  const allowedByKey = new Map(session.maintainedRepos.map((r) => [r.repo.toLowerCase(), r]));

  let body: {
    updates?: Array<{
      repo: string;
      connected?: boolean;
      trigger?: RepoTriggerMode;
      durationMinutes?: number;
      allowAutoPr?: boolean;
      prAsDraft?: boolean;
      maxOpenPrs?: number;
    }>;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const updates = Array.isArray(body.updates) ? body.updates.slice(0, 100) : [];
  const saved: ConnectedRepoRecord[] = [];
  for (const u of updates) {
    if (typeof u.repo !== "string") continue;
    const key = u.repo.trim().toLowerCase();
    const maintained = allowedByKey.get(key);
    if (!maintained) continue;
    const prev = await storage.getConnectedRepo(maintained.repo);
    const trigger: RepoTriggerMode =
      u.trigger && VALID_REPO_TRIGGERS.has(u.trigger)
        ? u.trigger
        : (prev?.trigger ?? userSettings.defaultTrigger);
    const durationMinutes =
      typeof u.durationMinutes === "number" && Number.isFinite(u.durationMinutes)
        ? Math.max(15, Math.min(240, Math.round(u.durationMinutes)))
        : (prev?.durationMinutes ?? userSettings.defaultDurationMinutes);
    const rec = await storage.upsertConnectedRepo({
      repo: maintained.repo,
      org: maintained.org,
      name: maintained.name,
      ecosystem: maintained.ecosystem,
      role: maintained.role,
      ...(maintained.installationId ? { installationId: maintained.installationId } : {}),
      connected: typeof u.connected === "boolean" ? u.connected : (prev?.connected ?? true),
      pvrEnabled: maintained.pvrEnabled,
      hasSecurityMd: maintained.hasSecurityMd,
      trigger,
      durationMinutes,
      allowAutoPr:
        typeof u.allowAutoPr === "boolean"
          ? u.allowAutoPr
          : (prev?.allowAutoPr ?? userSettings.defaultAllowAutoPr),
      prAsDraft:
        typeof u.prAsDraft === "boolean"
          ? u.prAsDraft
          : (prev?.prAsDraft ?? userSettings.defaultPrAsDraft),
      maxOpenPrs:
        typeof u.maxOpenPrs === "number" && Number.isInteger(u.maxOpenPrs)
          ? Math.max(1, Math.min(5, u.maxOpenPrs))
          : (prev?.maxOpenPrs ?? userSettings.defaultMaxOpenPrs),
      preferredNodeId:
        "preferredNodeId" in u
          ? (typeof (u as { preferredNodeId?: unknown }).preferredNodeId === "string" &&
            (u as { preferredNodeId: string }).preferredNodeId.trim() &&
            (u as { preferredNodeId: string }).preferredNodeId !== "cloud"
              ? (u as { preferredNodeId: string }).preferredNodeId.trim()
              : null)
          : (prev?.preferredNodeId ?? null),
      connectedBy: session.login,
      updatedAt: Date.now(),
    });
    saved.push(rec);
  }
  return c.json({ saved });
});

// ---------------------------------------------------------------------------
// Public Analytics (`GET /api/stats`), CLI Device Login, and NodeHub WSS
// ---------------------------------------------------------------------------

function generateCliUserCode(): string {
  const alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
  const bytes = new Uint8Array(8);
  crypto.getRandomValues(bytes);
  let s = "";
  for (let i = 0; i < 8; i++) s += alphabet[bytes[i] % alphabet.length];
  return `${s.slice(0, 4)}-${s.slice(4)}`;
}

async function handlePublicStats(c: AppContext) {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const stats = await storage.getPublicAnalytics();
  return c.json(
    { ok: true, ...stats },
    200,
    { "cache-control": "public, max-age=30" },
  );
}

async function handleCliDeviceStart(c: AppContext) {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  let body: { device_name?: string } = {};
  try {
    body = await c.req.json();
  } catch {
    // optional body
  }
  const deviceCode = generateDeviceToken();
  const userCode = generateCliUserCode();
  const now = Date.now();
  const expiresInSec = 600;
  const deviceName =
    typeof body.device_name === "string" && body.device_name.trim()
      ? body.device_name.trim().slice(0, 64)
      : "spock CLI";
  await storage.putCliDeviceAuth({
    deviceCode,
    userCode,
    deviceName,
    status: "pending",
    createdAt: now,
    expiresAt: now + expiresInSec * 1000,
  });
  const origin = new URL(c.req.url).origin;
  return c.json({
    device_code: deviceCode,
    user_code: userCode,
    verification_url: `${origin}/cli/login?code=${encodeURIComponent(userCode)}`,
    expires_in: expiresInSec,
    interval: 2,
  });
}

async function handleCliDevicePoll(c: AppContext) {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  let body: { device_code?: string } = {};
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const deviceCode = typeof body.device_code === "string" ? body.device_code.trim() : "";
  if (!deviceCode) return c.json({ error: "device_code is required" }, 400);
  const rec = await storage.getCliDeviceAuth(deviceCode);
  if (!rec || Date.now() > rec.expiresAt) {
    if (rec) await storage.consumeCliDeviceAuth(rec.deviceCode, rec.userCode);
    return c.json({ status: "expired" }, 410);
  }
  if (rec.status === "denied") {
    await storage.consumeCliDeviceAuth(rec.deviceCode, rec.userCode);
    return c.json({ status: "denied" }, 403);
  }
  if (rec.status === "consumed") {
    await storage.consumeCliDeviceAuth(rec.deviceCode, rec.userCode);
    return c.json({ status: "expired" }, 410);
  }
  if (rec.status === "approved" && rec.user) {
    // Atomic CAS approved -> consumed so concurrent polls can never mint more than one token.
    const claimed = await storage.transitionCliDeviceAuth(rec.deviceCode, rec, {
      ...rec,
      status: "consumed",
    });
    if (!claimed) {
      return c.json({ status: "expired" }, 410);
    }
    const minted = await mintPersonalToken(storage, {
      user: rec.user,
      email: rec.email,
      label: rec.deviceName || "spock CLI",
      scope: rec.scope ?? "user",
      ...(typeof rec.githubUserId === "number" ? { githubUserId: rec.githubUserId } : {}),
      ...(Array.isArray(rec.allowedRepos) ? { allowedRepos: [...rec.allowedRepos] } : {}),
    });
    await storage.consumeCliDeviceAuth(rec.deviceCode, rec.userCode);
    return c.json(
      {
        status: "approved",
        token: minted.token,
        user: rec.user,
        ...(rec.email ? { email: rec.email } : {}),
      },
      200,
    );
  }
  return c.json({ status: "pending" }, 202);
}

async function handleNodeWebSocket(c: AppContext): Promise<Response> {
  if (c.req.header("upgrade")?.toLowerCase() !== "websocket") {
    return c.json({ error: "expected WebSocket upgrade" }, 426);
  }
  if (!c.env.NODE_HUB) {
    return c.json({ error: "NODE_HUB binding is not configured" }, 503);
  }
  const authHeader = c.req.header("authorization") ?? "";
  const match = /^Bearer\s+(.+)$/i.exec(authHeader.trim());
  const rawToken = match?.[1]?.trim() ?? "";
  if (!rawToken) {
    return c.json({ error: "missing Authorization: Bearer <token>" }, 401);
  }
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const tokenHash = await sha256Hex(new TextEncoder().encode(rawToken));
  const rec = await storage.lookupDeviceTokenFull(tokenHash);
  if (!rec || rec.revoked) {
    return c.json({ error: "invalid or revoked node token" }, 401);
  }
  const ownerKey =
    typeof rec.githubUserId === "number" ? `gh:${rec.githubUserId}` : `op:${rec.user}`;
  const hubUrl = new URL(c.req.url);
  hubUrl.searchParams.set("token_id", rec.id);
  const forwarded = new Request(hubUrl.toString(), c.req.raw);
  return c.env.NODE_HUB.getByName(ownerKey).fetch(forwarded);
}

async function listOwnerNodes(env: Env, ownerKey: string) {
  if (!env.NODE_HUB) return [];
  try {
    const res = await env.NODE_HUB.getByName(ownerKey).fetch("http://nodehub/nodes");
    if (!res.ok) return [];
    const data = (await res.json()) as { nodes?: unknown[] };
    return Array.isArray(data.nodes) ? data.nodes : [];
  } catch {
    return [];
  }
}

async function pingOwnerNode(env: Env, ownerKey: string, nodeId: string) {
  if (!env.NODE_HUB) return { ok: false, error: "NODE_HUB is not configured" };
  const res = await env.NODE_HUB.getByName(ownerKey).fetch("http://nodehub/rpc", {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ node_id: nodeId, method: "ping", params: {}, timeout_ms: 10_000 }),
  });
  return (await res.json().catch(() => ({ ok: false, error: `HTTP ${res.status}` }))) as Record<
    string,
    unknown
  >;
}

// Public & user-scoped routes on `portalApi` (`/api/*` in public mode):
portalApi.get("/stats", handlePublicStats);
portalApi.post("/cli/device/start", handleCliDeviceStart);
portalApi.post("/cli/device/poll", handleCliDevicePoll);

portalApi.get("/cli/device/info", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const code = c.req.query("code") ?? "";
  if (!code.trim()) return c.json({ error: "code is required" }, 400);
  const rec = await storage.getCliDeviceAuthByUserCode(code);
  if (!rec || Date.now() > rec.expiresAt) return c.json({ error: "code expired or not found" }, 404);
  return c.json({
    user_code: rec.userCode,
    device_name: rec.deviceName,
    status: rec.status,
    expires_at: rec.expiresAt,
  });
});

portalApi.post("/cli/device/approve", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  let body: { code?: string; approve?: boolean } = {};
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const rec = await storage.getCliDeviceAuthByUserCode(body.code ?? "");
  if (!rec || Date.now() > rec.expiresAt) return c.json({ error: "code expired or not found" }, 404);
  if (rec.status !== "pending") return c.json({ error: `already ${rec.status}` }, 409);
  if (body.approve === false) {
    const ok = await storage.transitionCliDeviceAuth(rec.deviceCode, rec, {
      ...rec,
      status: "denied",
    });
    if (!ok) return c.json({ error: "device code already processed" }, 409);
    return c.json({ ok: true, status: "denied" });
  }
  const ok = await storage.transitionCliDeviceAuth(rec.deviceCode, rec, {
    ...rec,
    status: "approved",
    user: resolved.session.login,
    ...(resolved.session.email ? { email: resolved.session.email } : {}),
    scope: "user",
    githubUserId: resolved.session.githubUserId,
    allowedRepos: resolved.session.maintainedRepos.map((r) => r.repo),
  });
  if (!ok) return c.json({ error: "device code already processed" }, 409);
  return c.json({ ok: true, status: "approved", user: resolved.session.login });
});

async function handleInlineProve(
  c: AppContext,
  storage: SpockStorage,
  identity: AuthIdentity,
  ownerKey: string,
) {
  let body: {
    source?: string;
    filename?: string;
    model?: string;
    solver?: "native" | "z3" | "cvc5";
    timeout?: number;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const source = typeof body.source === "string" ? body.source : "";
  if (!source.trim()) return c.json({ error: "source is required" }, 400);
  if (source.length > MAX_INLINE_PROVE_BYTES) {
    return c.json(
      { error: `source exceeds max size (${MAX_INLINE_PROVE_BYTES} bytes)` },
      413,
    );
  }
  const sourceBytes = new TextEncoder().encode(source);
  if (sourceBytes.byteLength > MAX_INLINE_PROVE_BYTES) {
    return c.json(
      { error: `source exceeds max size (${MAX_INLINE_PROVE_BYTES} bytes)` },
      413,
    );
  }
  const solver =
    body.solver === "z3" || body.solver === "cvc5" || body.solver === "native"
      ? body.solver
      : undefined;
  const timeout =
    typeof body.timeout === "number" && Number.isFinite(body.timeout)
      ? Math.max(1, Math.min(60, Math.round(body.timeout)))
      : 10;
  const filename =
    typeof body.filename === "string" && body.filename.trim()
      ? body.filename.trim()
      : "spec/playground.spock";
  const started = Date.now();

  // Prefer an online local node if the user has joined one (runs latest local `spock_smt`!).
  const nodes = await listOwnerNodes(c.env, ownerKey);
  if (nodes.length > 0 && c.env.NODE_HUB) {
    const hub = c.env.NODE_HUB.getByName(ownerKey);
    const res = await hub.fetch("http://nodehub/rpc", {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({
        node_id: "auto",
        method: "spock_prove",
        params: {
          source,
          model: body.model || undefined,
          ...(solver ? { solver } : {}),
          timeout,
        },
        timeout_ms: Math.min(90_000, (timeout + 15) * 1000),
      }),
    });
    const rpc = (await res.json().catch(() => ({}))) as {
      ok?: boolean;
      node_id?: string;
      wall_ms?: number;
      data?: { ok?: boolean; exit_code?: number; stdout?: string; stderr?: string };
      error?: string;
    };
    if (res.ok && rpc.ok && rpc.data) {
      const stdout = rpc.data.stdout ?? "";
      const stderr = rpc.data.stderr ?? "";
      return c.json({
        ok: Boolean(rpc.data.ok),
        exit_code: rpc.data.exit_code ?? 0,
        stdout,
        stderr,
        wall_ms: rpc.wall_ms ?? Date.now() - started,
        solver: solver ?? "native",
        target: rpc.node_id ? `node:${rpc.node_id}` : "local-node",
        obligations_proved: extractObligationsProved(`${stdout}\n${stderr}`),
      });
    }
  }

  // Fallback: execute `spock prove` (defaults to native solver) in SpockRunner container.
  const publish = makePublisher(c.env, (p) => c.executionCtx.waitUntil(p));
  const saved = await storeArtifactBytes(c.env, storage, {
    kind: "spock",
    name: filename,
    bytes: sourceBytes,
  });
  const hash = saved.artifact_hash;
  const out = await runCommandInContainer(
    "prove",
    {
      files: [{ path: filename, hash }],
      paths: [filename],
      model: body.model || undefined,
      ...(solver ? { solver } : {}),
      timeout,
      json: false,
    },
    c.env,
    storage,
    identity,
    publish,
  );
  const resp = out.body as Partial<CommandRunResponse> & { error?: string };
  const stdout = resp.stdout ?? "";
  const stderr = resp.stderr ?? resp.error ?? "";
  return c.json(
    {
      ok: out.status < 400 && resp.exit_code === 0,
      exit_code: resp.exit_code ?? out.status,
      stdout,
      stderr,
      wall_ms: resp.elapsed_ms ?? Date.now() - started,
      solver: solver ?? "native",
      target: "cloud-runner",
      obligations_proved: extractObligationsProved(`${stdout}\n${stderr}`),
    },
    out.status < 500 ? 200 : (out.status as 500),
  );
}

portalApi.post("/prove", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  return handleInlineProve(
    c,
    storage,
    { authMode: "bearer", user: resolved.session.login, email: resolved.session.email },
    `gh:${resolved.session.githubUserId}`,
  );
});

portalApi.get("/nodes", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const nodes = await listOwnerNodes(c.env, `gh:${resolved.session.githubUserId}`);
  return c.json({ nodes });
});

portalApi.post("/nodes/:id/ping", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const nodeId = c.req.param("id") ?? "";
  const out = await pingOwnerNode(c.env, `gh:${resolved.session.githubUserId}`, nodeId);
  return c.json(out, out.ok ? 200 : 503);
});

export async function triggerRepoScanService(
  env: Env,
  storage: SpockStorage,
  publish: (ev: CloudEvent) => void,
  opts: {
    repo: string;
    defaultBranch?: string;
    ecosystem?: string;
    actor: string;
    attributedTo: string;
    durationMinutes: number;
    notePrefix?: string;
    notes?: string;
    nodeOwnerKey?: string;
    nodeId?: string | null;
    installationId?: number;
    userAccessToken?: string;
    isPrivate?: boolean;
    enforceTierForUser?: { githubUserId: number; login: string };
    /** Opt-in: no outbound network in this campaign's containers. Default false. */
    airgapped?: boolean;
  },
): Promise<{ status: number; body: Record<string, unknown> }> {
  const repoLower = opts.repo.trim().toLowerCase();
  const allCampaigns = await storage.listCampaigns(200);
  let effectiveDurationMinutes = Math.max(15, Math.min(240, Math.round(opts.durationMinutes)));
  let tierLimits: ReturnType<typeof tierLimitsFor> | null = null;
  let userTier: UserTier | null = null;
  if (opts.enforceTierForUser) {
    userTier = await resolvePortalUserTier(env, storage, opts.enforceTierForUser);
    tierLimits = tierLimitsFor(userTier);
    effectiveDurationMinutes = Math.min(effectiveDurationMinutes, tierLimits.maxDurationMinutes);
  }
  const shouldSanitizeForUser = Boolean(opts.enforceTierForUser && userTier !== "admin");
  const formatBody = (body: Record<string, unknown>) =>
    shouldSanitizeForUser ? sanitizeCampaignResponseForUser(body) : body;

  const running = allCampaigns.find(
    (camp) =>
      camp.repo.toLowerCase() === repoLower &&
      (camp.status === "active" || camp.status === "running"),
  );
  if (running) {
    return {
      status: 200,
      body: formatBody({
        campaign: running as unknown as Record<string, unknown>,
        already_running: true,
      }),
    };
  }

  if (opts.enforceTierForUser && tierLimits) {
    // Enforce per-user concurrent campaign limit identically across Portal API and public MCP,
    // including paused campaigns so `scan -> pause -> scan -> resume` cannot bypass quotas.
    const loginLower = opts.enforceTierForUser.login.trim().toLowerCase();
    const userActiveCount = allCampaigns.filter(
      (camp) =>
        (camp.status === "active" || camp.status === "running") &&
        campaignBelongsToUser(camp, loginLower),
    ).length;
    if (userActiveCount >= tierLimits.maxConcurrentCampaigns) {
      return {
        status: 429,
        body: {
          error: `${tierLimits.label} tier allows at most ${tierLimits.maxConcurrentCampaigns} concurrent campaign(s); stop an active campaign or wait for it to finish.`,
        },
      };
    }
    const userActiveOrPausedCount = allCampaigns.filter(
      (camp) =>
        (camp.status === "active" || camp.status === "running" || camp.status === "paused") &&
        campaignBelongsToUser(camp, loginLower),
    ).length;
    if (userTier !== "admin" && userActiveOrPausedCount >= tierLimits.maxConcurrentCampaigns) {
      return {
        status: 429,
        body: {
          error: `${tierLimits.label} tier allows at most ${tierLimits.maxConcurrentCampaigns} active or paused campaign(s); resume or stop a paused campaign before starting another.`,
        },
      };
    }
    if (opts.isPrivate === true && !opts.nodeId && !tierLimits.cloudPrivateRepos) {
      return {
        status: 402,
        body: {
          error:
            "FOSS tier covers public repos on Spock Cloud and unlimited private repos on your own local nodes. Run `spock cloud join` and pick a Local Node target, or upgrade your tier.",
        },
      };
    }
  }

  const branch = opts.defaultBranch || "main";
  const fetchHeadCommit = async (token?: string) =>
    fetch(`https://api.github.com/repos/${opts.repo}/commits/${encodeURIComponent(branch)}`, {
      headers: {
        accept: "application/vnd.github+json",
        "user-agent": `spock-for-github/${CLOUD_UA_VERSION}`,
        "x-github-api-version": "2022-11-28",
        ...(token ? { authorization: `Bearer ${token}` } : {}),
      },
      signal: AbortSignal.timeout(15_000),
    });

  // Try GitHub App installation token first, then user's OAuth token, then unauthenticated public fallback.
  const tokenCandidates: Array<{ label: string; token?: string }> = [];
  let appTokenErr: string | null = null;
  try {
    const t = await resolveGithubTokenForRepo(env, opts.repo, opts.installationId);
    tokenCandidates.push({ label: "app", token: t.token });
  } catch (err) {
    appTokenErr = err instanceof Error ? err.message : String(err);
  }
  if (opts.userAccessToken?.trim()) {
    tokenCandidates.push({ label: "oauth", token: opts.userAccessToken.trim() });
  }
  if (tokenCandidates.length === 0) {
    tokenCandidates.push({ label: "anon" });
  }

  let commitResp: Response | null = null;
  let workingToken: string | undefined;
  let lastGitHubMsg = "";
  for (const cand of tokenCandidates) {
    const resp = await fetchHeadCommit(cand.token);
    commitResp = resp;
    if (resp.ok) {
      workingToken = cand.token;
      break;
    }
    const rawBody = await resp.text().catch(() => "");
    try {
      const parsed = JSON.parse(rawBody) as { message?: string };
      lastGitHubMsg = parsed.message?.trim() || rawBody.slice(0, 180);
    } catch {
      lastGitHubMsg = rawBody.slice(0, 180);
    }
  }

  let baseSha = "";
  if (commitResp && commitResp.ok) {
    const commitJson = (await commitResp.json()) as { sha?: string };
    baseSha = commitJson.sha?.trim() ?? "";
  } else if (opts.nodeOwnerKey && opts.nodeId && env.NODE_HUB) {
    // Local node fallback: resolve HEAD directly from the user's joined machine (uses local git/gh auth).
    try {
      const hub = env.NODE_HUB.getByName(opts.nodeOwnerKey);
      const rpcRes = await hub.fetch("http://nodehub/rpc", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          node_id: opts.nodeId,
          method: "explore",
          params: {
            repo: opts.repo,
            action: "rev_parse_head",
          },
          timeout_ms: 40_000,
        }),
      });
      const rpcJson = (await rpcRes.json().catch(() => ({}))) as {
        ok?: boolean;
        data?: { ok?: boolean; sha?: string; stdout?: string };
      };
      const candidate =
        rpcJson.data?.sha?.trim() ||
        rpcJson.data?.stdout?.trim().split(/\s+/)[0] ||
        "";
      if (rpcRes.ok && rpcJson.ok && GITHUB_SHA_RE.test(candidate)) {
        baseSha = candidate;
      }
    } catch {
      // Fall through to GitHub error below.
    }
  }

  if (!baseSha) {
    const status = commitResp?.status ?? 502;
    const detailParts = [lastGitHubMsg, appTokenErr].filter(Boolean);
    const detail = detailParts.length > 0 ? `: ${detailParts.join(" · ")}` : "";
    const hint =
      status === 403 || status === 404
        ? " — verify spock-for-github is installed on this repo with Contents: Read access (or sign out and back in)"
        : "";
    return {
      status: 400,
      body: {
        error: `failed to resolve ${opts.repo}@${branch} (HTTP ${status})${detail}${hint}`,
      },
    };
  }
  if (!GITHUB_SHA_RE.test(baseSha)) {
    return {
      status: 502,
      body: { error: `invalid HEAD sha returned for ${opts.repo}@${branch}` },
    };
  }

  // Determine true visibility so private repos are never recorded or vetted as public.
  let isPrivate = opts.isPrivate;
  if (isPrivate === undefined) {
    try {
      const metaRes = await fetch(`https://api.github.com/repos/${opts.repo}`, {
        headers: {
          accept: "application/vnd.github+json",
          ...(workingToken ? { authorization: `Bearer ${workingToken}` } : {}),
          "user-agent": `spock-for-github/${CLOUD_UA_VERSION}`,
          "x-github-api-version": "2022-11-28",
        },
        signal: AbortSignal.timeout(10_000),
      });
      if (metaRes.ok) {
        const meta = (await metaRes.json()) as { private?: boolean };
        isPrivate = Boolean(meta.private);
      } else if (workingToken && (metaRes.status === 403 || metaRes.status === 404)) {
        isPrivate = true;
      }
    } catch {
      // keep undefined
    }
  }
  if (tierLimits && !opts.nodeId && !tierLimits.cloudPrivateRepos && isPrivate !== false) {
    return {
      status: 402,
      body: {
        error:
          "FOSS tier covers public repos on Spock Cloud and unlimited private repos on your own local nodes. Run `spock cloud join` and pick a Local Node target, or upgrade your tier.",
      },
    };
  }

  const defaults = await storage.getCampaignDefaults();
  const durationMs = effectiveDurationMinutes * 60_000;
  const campaign = await storage.createCampaign({
    id: crypto.randomUUID(),
    repo: opts.repo,
    baseSha,
    visibility: isPrivate ? "private" : "public",
    ecosystem: opts.ecosystem ?? "unknown",
    durationMs,
    ...(defaults.budgetUsd !== null ? { budgetUsd: defaults.budgetUsd } : {}),
    notes: opts.notes?.trim()
      ? `${opts.notePrefix ?? "DST scan"} (${opts.attributedTo}): ${opts.notes.trim().slice(0, 600)}`
      : `${opts.notePrefix ?? "DST scan"} triggered by ${opts.attributedTo}`,
    user: opts.actor,
    startedBy: opts.actor,
    attributedTo: opts.attributedTo,
    airgapped: parseAirgapped(opts.airgapped),
  });
  publish({ type: "campaign:created", campaign });

  try {
    const started = await startCampaignService(env, storage, publish, campaign.id, {
      budgetUsd: defaults.budgetUsd,
      maxTokensTotal: defaults.maxTokensTotal,
      durationMs,
      ...(workingToken ? { githubToken: workingToken } : {}),
      ...(opts.installationId ? { installationId: opts.installationId } : {}),
      ...(opts.nodeOwnerKey && opts.nodeId ? { nodeOwnerKey: opts.nodeOwnerKey, nodeId: opts.nodeId } : {}),
    });
    return { status: 201, body: formatBody(started as unknown as Record<string, unknown>) };
  } catch (err) {
    const cancelled =
      (await storage.updateCampaign(campaign.id, { status: "cancelled" }).catch(() => null)) ?? {
        ...campaign,
        status: "cancelled" as const,
      };
    publish({ type: "campaign:updated", campaign: cancelled });
    const status = err instanceof HttpStatusError ? err.status : 400;
    return {
      status,
      body: formatBody({
        campaign: cancelled as unknown as Record<string, unknown>,
        error: err instanceof Error ? err.message : String(err),
      }),
    };
  }
}

async function mintPersonalToken(
  storage: SpockStorage,
  opts: {
    user: string;
    email?: string;
    label: string;
    scope: "user" | "operator";
    githubUserId?: number;
    allowedRepos?: string[];
  },
) {
  const raw = generateDeviceToken();
  const tokenHash = await sha256Hex(new TextEncoder().encode(raw));
  const id = crypto.randomUUID();
  const prefix = `${raw.slice(0, 12)}…`;
  const now = Date.now();
  const rec: DeviceTokenRecord = {
    id,
    user: opts.user,
    ...(opts.email ? { email: opts.email } : {}),
    deviceName: opts.label || "MCP Agent",
    createdAt: now,
    expiresAt: now + DEFAULT_DEVICE_TOKEN_TTL_MS,
    revoked: false,
    prefix,
    scope: opts.scope,
    ...(typeof opts.githubUserId === "number" ? { githubUserId: opts.githubUserId } : {}),
    ...(opts.allowedRepos ? { allowedRepos: opts.allowedRepos } : {}),
  };
  await storage.saveDeviceToken(tokenHash, rec);
  return {
    token: raw,
    record: {
      id: rec.id,
      label: rec.deviceName,
      prefix,
      scope: opts.scope,
      createdAt: rec.createdAt,
      expiresAt: rec.expiresAt,
    },
  };
}

/**
 * Effective repository allowlist for a device token: the token's minted repo
 * snapshot plus any repo the token's user has connected since minting. This
 * keeps MCP/REST access current when users add or connect new repositories
 * without widening access to repos the user did not connect.
 */
async function resolveDeviceTokenAllowedRepos(
  storage: SpockStorage,
  rec: { readonly user: string; readonly allowedRepos?: readonly string[] },
): Promise<{ list: string[]; set: Set<string> }> {
  const list: string[] = [];
  const seen = new Set<string>();
  const add = (repo: string) => {
    const trimmed = repo.trim();
    const key = trimmed.toLowerCase();
    if (!key || seen.has(key)) return;
    seen.add(key);
    list.push(trimmed);
  };
  for (const repo of rec.allowedRepos ?? []) add(repo);
  const connected = await storage.listConnectedRepos();
  const login = rec.user.trim().toLowerCase();
  for (const repo of connected) {
    if (repo.connected && (repo.connectedBy ?? "").trim().toLowerCase() === login) {
      add(repo.repo);
    }
  }
  return { list, set: seen };
}

/** Live check for a repo the token user owns or maintains on GitHub. */
async function deviceTokenCanAccessRepo(
  env: Env,
  rec: { readonly user: string },
  repo: string,
): Promise<boolean> {
  const trimmed = repo.trim();
  if (!GITHUB_REPO_RE.test(trimmed)) return false;
  const owner = trimmed.split("/")[0]?.toLowerCase() ?? "";
  if (owner && owner === rec.user.trim().toLowerCase()) return true;
  try {
    const { token } = await resolveGithubTokenForRepo(env, trimmed);
    const permission = await fetchGithubRepoCollaboratorPermission(token, trimmed, rec.user);
    return permission === "admin" || permission === "maintain";
  } catch {
    return false;
  }
}

async function handlePublicMcpRequest(c: AppContext): Promise<Response> {
  const authHeader = c.req.header("authorization") ?? "";
  const match = /^Bearer\s+(.+)$/i.exec(authHeader.trim());
  const rawToken = match?.[1]?.trim() ?? "";
  if (!rawToken) {
    return c.json(
      {
        error:
          "missing Authorization: Bearer <token> header; generate an MCP token in Spock Cloud under Onboard your agent (bearer token auth only, no OAuth)",
      },
      401,
      {
        "WWW-Authenticate": `Bearer realm="spock-cloud", resource_metadata="${mcpResourceMetadataUrl(c.req.url)}"`,
      },
    );
  }
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const tokenHash = await sha256Hex(new TextEncoder().encode(rawToken));
  const rec = await storage.lookupDeviceTokenFull(tokenHash);
  if (!rec || rec.revoked) {
    return c.json({ error: "invalid or revoked MCP bearer token" }, 401, {
      "WWW-Authenticate": `Bearer realm="spock-cloud", error="invalid_token", resource_metadata="${mcpResourceMetadataUrl(c.req.url)}"`,
    });
  }
  const { list: allowedList, set: allowedSet } = await resolveDeviceTokenAllowedRepos(storage, rec);
  const publish = makePublisher(c.env, (p) => c.executionCtx.waitUntil(p));
  const ghUserId = typeof rec.githubUserId === "number" ? rec.githubUserId : 0;
  const mcpAccount =
    ghUserId > 0 ? await storage.getUserAccount(ghUserId) : null;
  const mcpIdentity: AuthIdentity = {
    user: rec.user,
    ...(rec.email ? { email: rec.email } : {}),
    authMode: "device-token",
    scope: rec.scope ?? "user",
    ...(ghUserId > 0 ? { githubUserId: ghUserId } : {}),
    ...(allowedList.length > 0 ? { allowedRepos: allowedList } : {}),
    isAdmin: mcpAccount?.tier === "admin",
  };
  const mcpIsAdmin = isAdmin(mcpIdentity, c.env);
  const identity: AuthIdentity = mcpIdentity;

  return handleMcpRequest(c.req.raw, {
    storage,
    version: c.env.SPOCK_CLOUD_VERSION ?? DEFAULT_SPOCK_CLOUD_VERSION,
    runtimes: DEFAULT_RUNTIMES,
    user: rec.user,
    scope: "user",
    isAdmin: mcpIsAdmin,
    allowedRepos: allowedSet,
    canAccessRepo: (repo) => deviceTokenCanAccessRepo(c.env, rec, repo),
    listRepos: async () => {
      const [connected, settings] = await Promise.all([
        storage.listConnectedRepos(allowedSet),
        storage.getPortalUserSettings(ghUserId),
      ]);
      const byKey = new Map(connected.map((r) => [r.repo.toLowerCase(), r]));
      return allowedList.map((repo) => {
        const cfg = byKey.get(repo.toLowerCase());
        return {
          repo,
          connected: cfg?.connected ?? false,
          trigger: cfg?.trigger ?? settings.defaultTrigger,
          duration_minutes: cfg?.durationMinutes ?? settings.defaultDurationMinutes,
          allow_auto_pr: cfg?.allowAutoPr ?? settings.defaultAllowAutoPr,
          pr_as_draft: cfg?.prAsDraft ?? settings.defaultPrAsDraft,
          max_open_prs: cfg?.maxOpenPrs ?? settings.defaultMaxOpenPrs,
        };
      });
    },
    updateRepo: async (input) => {
      const settings = await storage.getPortalUserSettings(ghUserId);
      const prev = await storage.getConnectedRepo(input.repo);
      const idx = input.repo.indexOf("/");
      const org = idx > 0 ? input.repo.slice(0, idx) : input.repo;
      const name = idx > 0 ? input.repo.slice(idx + 1) : input.repo;
      const saved = await storage.upsertConnectedRepo({
        repo: input.repo,
        org: prev?.org ?? org,
        name: prev?.name ?? name,
        ecosystem: prev?.ecosystem ?? "unknown",
        role: prev?.role ?? "admin",
        connected: typeof input.connected === "boolean" ? input.connected : (prev?.connected ?? true),
        pvrEnabled: prev?.pvrEnabled ?? false,
        hasSecurityMd: prev?.hasSecurityMd ?? false,
        trigger: input.trigger ?? prev?.trigger ?? settings.defaultTrigger,
        durationMinutes:
          typeof input.duration_minutes === "number"
            ? Math.max(15, Math.min(240, Math.round(input.duration_minutes)))
            : (prev?.durationMinutes ?? settings.defaultDurationMinutes),
        allowAutoPr:
          typeof input.allow_auto_pr === "boolean"
            ? input.allow_auto_pr
            : (prev?.allowAutoPr ?? settings.defaultAllowAutoPr),
        prAsDraft:
          typeof input.pr_as_draft === "boolean"
            ? input.pr_as_draft
            : (prev?.prAsDraft ?? settings.defaultPrAsDraft),
        maxOpenPrs:
          typeof input.max_open_prs === "number"
            ? Math.max(1, Math.min(5, Math.round(input.max_open_prs)))
            : (prev?.maxOpenPrs ?? settings.defaultMaxOpenPrs),
        ...(prev?.installationId !== undefined ? { installationId: prev.installationId } : {}),
        ...(prev?.preferredNodeId !== undefined ? { preferredNodeId: prev.preferredNodeId } : {}),
        connectedBy: rec.user,
        updatedAt: Date.now(),
      });
      allowedSet.add(saved.repo.toLowerCase());
      return { repo: saved };
    },
    scanRepo: async (repo, scanOpts) => {
      if (!mcpIsAdmin) {
        throw new Error("campaigns can only be started by admins");
      }
      const [cfg, settings] = await Promise.all([
        storage.getConnectedRepo(repo),
        storage.getPortalUserSettings(ghUserId),
      ]);
      if (!cfg?.connected) {
        throw new Error("connect this repository first (via spock_cloud_repo_connect) before starting a DST scan");
      }
      const res = await triggerRepoScanService(c.env, storage, publish, {
        repo,
        ecosystem: cfg.ecosystem,
        actor: `mcp:${rec.user}`,
        attributedTo: `@${rec.user}`,
        durationMinutes: cfg.durationMinutes ?? settings.defaultDurationMinutes,
        notePrefix: "MCP DST scan",
        ...(cfg.installationId ? { installationId: cfg.installationId } : {}),
        ...(cfg.preferredNodeId && ghUserId > 0
          ? { nodeOwnerKey: `gh:${ghUserId}`, nodeId: cfg.preferredNodeId }
          : {}),
        enforceTierForUser: { githubUserId: ghUserId, login: rec.user },
        airgapped: parseAirgapped(scanOpts?.airgapped),
      });
      if (res.status >= 400) throw new Error(String(res.body.error ?? `HTTP ${res.status}`));
      return sanitizeCampaignResponseForUser(res.body);
    },
    getFindingDetail: (id) => getFindingDetailService(c.env, storage, id),
    getFindingReproPrompt: async (id) => {
      const detail = await getFindingDetailService(c.env, storage, id);
      if (
        !detail ||
        !allowedSet.has(detail.finding.repo.toLowerCase()) ||
        !USER_VISIBLE_FINDING_STATUSES.has(detail.finding.status)
      ) {
        return null;
      }
      let cloneUrl: string | null = null;
      let expiresAt: string | null = null;
      if (c.env.FINDING_REPOS && detail.finding.artifactRepo) {
        try {
          const minted = await mintFindingReadClone(
            c.env.FINDING_REPOS,
            detail.finding.artifactRepo,
            900,
          );
          cloneUrl = minted.cloneUrl;
          expiresAt = minted.expiresAt;
        } catch {
          // ignore
        }
      }
      const prompt = buildAgentReproPrompt({
        finding: detail.finding,
        cloneUrl,
        remote: detail.finding.artifactRemote ?? null,
        expiresAt,
      });
      return { finding_id: id, clone_url: cloneUrl, expires_at: expiresAt, prompt };
    },
    acknowledgeFinding: async (id) => {
      const existing = await storage.getFinding(id);
      if (
        !existing ||
        !allowedSet.has(existing.repo.toLowerCase()) ||
        !USER_VISIBLE_FINDING_STATUSES.has(existing.status)
      ) {
        return null;
      }
      if (existing.status !== "verified" && existing.status !== "review") {
        throw new Error(
          `cannot acknowledge finding in status '${existing.status}'; must be 'verified' or 'review'`,
        );
      }
      const updated = await storage.updateFinding(id, {
        status: "review",
        disclosureState: "ghsa_draft",
        lastReviewSummary: `Acknowledged via MCP by @${rec.user}`,
      });
      return { finding: updated ?? existing };
    },
    controlCampaign: (id, action, reason) =>
      controlCampaignService(c.env, storage, publish, id, action, reason, {
        enforceTierForUser: { githubUserId: ghUserId, login: rec.user },
      }),
    getCampaignStatus: (id) => getCampaignStatusService(c.env, storage, id),
    getCampaignLogs: async (id, limit, afterSeq, opts) => {
      const camp = await storage.getCampaign(id);
      return getCampaignLogsService(c.env, id, limit, afterSeq, camp, opts);
    },
    submitFinding: (input) => submitFindingService(c.env, storage, identity, publish, input),
    verifyFinding: (id, opts) => verifyFindingService(c.env, storage, publish, id, opts ?? {}),
    publishFinding: async (id, opts) => {
      const out = await publishFindingService(c.env, storage, publish, id, {
        ...(opts?.mode ? { mode: opts.mode } : {}),
        draft: opts?.draft !== false,
      });
      return {
        finding: out.finding,
        result: out.published,
        eligibility: out.eligibility,
        issue_eligibility: out.issue_eligibility,
      } as unknown as Record<string, unknown>;
    },
    runFindingSecurityTriage: async (id) => {
      const out = await runFindingSecurityTriageService(c.env, storage, publish, id);
      if (!out) throw new Error(`finding not found: ${id}`);
      return out as unknown as Record<string, unknown>;
    },
    startCampaign: (id, opts) => startCampaignService(c.env, storage, publish, id, opts ?? {}),
    runInlineCommand: async (kind, input) => {
      const reqBody =
        kind === "check"
          ? ({
              files: [{ path: input.filename, hash: input.hash }],
              paths: [input.filename],
              model: input.model,
              symbolic: input.symbolic,
              json: input.json,
            } satisfies CloudCheckRequest)
          : ({
              files: [{ path: input.filename, hash: input.hash }],
              paths: [input.filename],
              model: input.model,
              solver: input.solver,
              timeout: input.timeout,
              json: input.json,
            } satisfies CloudProveRequest);
      const out = await runCommandInContainer(kind, reqBody, c.env, storage, identity, publish);
      if (out.status !== 200) {
        throw new Error(String(out.body.error ?? `command failed (${out.status})`));
      }
      return { jobId: out.jobId ?? "", response: out.body as unknown as CommandRunResponse };
    },
  });
}

portalApi.get("/tokens", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const ownerKey = `gh:${resolved.session.githubUserId}`;
  const tokens = await storage.listUserTokens(ownerKey);
  return c.json({
    tokens: tokens.map((t) => ({
      id: t.id,
      label: t.deviceName,
      prefix: t.prefix ?? "spk_…",
      scope: t.scope ?? "user",
      createdAt: t.createdAt,
    })),
  });
});

portalApi.post("/tokens", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  let body: { label?: string } = {};
  try {
    body = await c.req.json();
  } catch {
    // default label
  }
  const label =
    typeof body.label === "string" && body.label.trim()
      ? body.label.trim().slice(0, 64)
      : "MCP Agent";
  const minted = await mintPersonalToken(storage, {
    user: resolved.session.login,
    email: resolved.session.email,
    label,
    scope: "user",
    githubUserId: resolved.session.githubUserId,
    allowedRepos: resolved.session.maintainedRepos.map((r) => r.repo),
  });
  return c.json(minted, 201);
});

portalApi.delete("/tokens/:id", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const id = c.req.param("id") ?? "";
  const ownerKey = `gh:${resolved.session.githubUserId}`;
  const ok = await storage.revokeUserToken(ownerKey, id);
  if (!ok) return c.json({ error: "token not found" }, 404);
  if (c.env.NODE_HUB) {
    await c.env.NODE_HUB
      .getByName(ownerKey)
      .fetch("http://nodehub/revoke-token", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ token_id: id }),
      })
      .catch(() => undefined);
  }
  return c.json({ ok: true });
});

portalApi.post("/repos/scan", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const tier = await resolvePortalUserTier(c.env, storage, resolved.session);
  if (tier !== "admin") {
    return c.json({ error: "campaigns can only be started by admins" }, 403);
  }

  let body: {
    repo?: string;
    duration_minutes?: number;
    node_id?: string | null;
    notes?: string;
    airgapped?: boolean;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const repoLower = typeof body.repo === "string" ? body.repo.trim().toLowerCase() : "";
  const maintained = resolved.session.maintainedRepos.find(
    (r) => r.repo.toLowerCase() === repoLower,
  );
  if (!maintained) {
    return c.json({ error: "repository not found or insufficient permissions" }, 403);
  }
  const existingRecord = await storage.getConnectedRepo(maintained.repo);
  if (!existingRecord?.connected) {
    return c.json({ error: "connect this repository before starting a DST scan" }, 400);
  }
  const userSettings = await storage.getPortalUserSettings(resolved.session.githubUserId);
  const fallbackMins = existingRecord.durationMinutes ?? userSettings.defaultDurationMinutes ?? 60;
  const requestedMins =
    typeof body.duration_minutes === "number" && Number.isFinite(body.duration_minutes)
      ? Math.max(15, Math.min(240, Math.round(body.duration_minutes)))
      : fallbackMins;
  const effectiveNodeId =
    "node_id" in body
      ? (typeof body.node_id === "string" && body.node_id.trim() && body.node_id !== "cloud"
          ? body.node_id.trim()
          : null)
      : (existingRecord.preferredNodeId ?? null);
  const publish = makePublisher(c.env, (p) => c.executionCtx.waitUntil(p));
  const out = await triggerRepoScanService(c.env, storage, publish, {
    repo: maintained.repo,
    defaultBranch: maintained.defaultBranch || "main",
    ecosystem: maintained.ecosystem,
    actor: `github:${resolved.session.login}`,
    attributedTo: `@${resolved.session.login}`,
    durationMinutes: requestedMins,
    notePrefix: "DST scan",
    enforceTierForUser: {
      githubUserId: resolved.session.githubUserId,
      login: resolved.session.login,
    },
    ...(maintained.installationId ? { installationId: maintained.installationId } : {}),
    ...(resolved.session.userAccessToken ? { userAccessToken: resolved.session.userAccessToken } : {}),
    ...(maintained.private !== undefined ? { isPrivate: maintained.private } : {}),
    ...(typeof body.notes === "string" && body.notes.trim() ? { notes: body.notes } : {}),
    ...(effectiveNodeId
      ? {
          nodeOwnerKey: `gh:${resolved.session.githubUserId}`,
          nodeId: effectiveNodeId,
        }
      : {}),
    airgapped: parseAirgapped(body.airgapped),
  });
  const responseBody = tier === "admin" ? out.body : sanitizeCampaignResponseForUser(out.body);
  return c.json(responseBody, out.status as 200 | 201 | 400 | 402 | 409 | 429 | 502 | 503);
});

portalApi.post("/repos/scan/stop", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);

  let body: { campaign_id?: string };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const campaignId = typeof body.campaign_id === "string" ? body.campaign_id.trim() : "";
  if (!campaignId) return c.json({ error: "campaign_id is required" }, 400);

  const campaign = await storage.getCampaign(campaignId);
  if (!campaign) return c.json({ error: "campaign not found" }, 404);
  const tier = await resolvePortalUserTier(c.env, storage, resolved.session);
  const allowed = new Set(resolved.session.maintainedRepos.map((r) => r.repo.toLowerCase()));
  if (tier !== "admin" && !allowed.has(campaign.repo.toLowerCase())) {
    return c.json({ error: "forbidden" }, 403);
  }
  const publish = makePublisher(c.env, (p) => c.executionCtx.waitUntil(p));
  try {
    const out = await controlCampaignService(
      c.env,
      storage,
      publish,
      campaignId,
      "stop",
      "Stopped via portal",
    );
    const rawCampaign = (out.campaign ?? campaign) as unknown as Record<string, unknown>;
    const safeCampaign = tier === "admin" ? rawCampaign : sanitizeCampaignForUser(rawCampaign);
    return c.json({ ok: true, campaign: safeCampaign });
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    const status =
      err instanceof HttpStatusError
        ? err.status
        : msg.startsWith("campaign not found")
          ? 404
          : 400;
    return c.json({ error: msg }, status as 400 | 404 | 409 | 429 | 503);
  }
});

portalApi.get("/campaigns/:id", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);

  const id = c.req.param("id") ?? "";
  const campaign = await storage.getCampaign(id);
  if (!campaign) return c.json({ error: "campaign not found" }, 404);
  const tier = await resolvePortalUserTier(c.env, storage, resolved.session);
  const isAdmin = tier === "admin";
  const allowed = new Set(resolved.session.maintainedRepos.map((r) => r.repo.toLowerCase()));
  if (!isAdmin && !allowed.has(campaign.repo.toLowerCase())) {
    return c.json({ error: "forbidden" }, 403);
  }

  const allFindings = await storage.listFindings({ campaignId: id, limit: 100 });
  const findings = isAdmin
    ? allFindings
    : allFindings.filter(
        (f) =>
          f.status !== "rejected" &&
          f.status !== "dismissed" &&
          f.status !== "pending_verify" &&
          f.status !== "verifying",
      );

  let agentState: Record<string, unknown> | null = null;
  let logs: Array<Record<string, unknown>> = [];
  if (c.env.CAMPAIGN_AGENT) {
    const statusResp = await c.env.CAMPAIGN_AGENT.getByName(id)
      .fetch("http://campaign/status")
      .catch(() => null);
    if (statusResp?.ok) {
      const s = (await statusResp.json().catch(() => null)) as {
        state?: Record<string, unknown>;
      } | null;
      const raw = s?.state ?? null;
      if (raw) {
        // Expose only user-facing DST progress; never leak internal control-plane model/token/cost metrics.
        agentState = {
          status: raw.status,
          iteration: raw.iteration,
          maxIterations: raw.maxIterations,
          containerMs: raw.containerMs,
          startedAt: raw.startedAt,
          updatedAt: raw.updatedAt,
          finishedAt: raw.finishedAt,
          durationMs: raw.durationMs,
          findingsSubmitted: raw.findingsSubmitted,
          findingsVerified: raw.findingsVerified,
          ...(typeof raw.summary === "string"
            ? { summary: isAdmin ? raw.summary : sanitizeCampaignSummaryForUser(raw.summary) }
            : {}),
          ...(typeof raw.lastError === "string"
            ? { lastError: isAdmin ? raw.lastError : sanitizeCampaignLogMessageForUser(raw.lastError) }
            : {}),
        };
      }
    }
  }
  const logsOut = await getCampaignLogsService(c.env, id, 150, 0, campaign);
  const rawLogs = logsOut.logs as unknown as Array<Record<string, unknown>>;
  logs = rawLogs.map((entry) => ({
    seq: entry.seq,
    ts: entry.ts,
    level: entry.level,
    kind: entry.kind,
    tool: entry.tool,
    message:
      !isAdmin && typeof entry.message === "string"
        ? sanitizeCampaignLogMessageForUser(entry.message)
        : entry.message,
    summary:
      !isAdmin && typeof entry.summary === "string"
        ? sanitizeCampaignSummaryForUser(entry.summary)
        : entry.summary,
    text:
      !isAdmin && typeof entry.text === "string"
        ? sanitizeCampaignLogMessageForUser(entry.text)
        : entry.text,
  }));

  return c.json({
    campaign: {
      id: campaign.id,
      repo: campaign.repo,
      baseSha: campaign.baseSha,
      ecosystem: campaign.ecosystem ?? "unknown",
      status: campaign.status,
      createdAt: campaign.createdAt,
      updatedAt: campaign.updatedAt,
      durationMs: campaign.durationMs,
      startedBy: campaign.startedBy ?? campaign.user,
      notes: campaign.notes,
      airgapped: campaign.airgapped === true,
    },
    findings,
    agent: agentState,
    logs,
  });
});

// Register `/campaigns/:id/start` BEFORE `/campaigns/:id/:action` so `start` is not swallowed by `:action`.
portalApi.post("/campaigns/:id/start", withPortalAdmin(handleStartCampaign, "campaigns can only be started by admins"));

portalApi.post("/campaigns/:id/:action", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);

  const id = c.req.param("id") ?? "";
  const action = c.req.param("action") ?? "";
  if (action !== "pause" && action !== "resume" && action !== "stop") {
    return c.json({ error: "unsupported action" }, 400);
  }
  const campaign = await storage.getCampaign(id);
  if (!campaign) return c.json({ error: "campaign not found" }, 404);
  const tier = await resolvePortalUserTier(c.env, storage, resolved.session);
  const allowed = new Set(resolved.session.maintainedRepos.map((r) => r.repo.toLowerCase()));
  if (tier !== "admin" && !allowed.has(campaign.repo.toLowerCase())) {
    return c.json({ error: "forbidden" }, 403);
  }

  const publish = makePublisher(c.env, (p) => c.executionCtx.waitUntil(p));
  let reason: string | undefined;
  try {
    const txt = await c.req.text();
    if (txt.trim()) {
      const parsed = JSON.parse(txt) as { reason?: string };
      if (typeof parsed.reason === "string") reason = parsed.reason;
    }
  } catch {
    // optional body
  }
  try {
    const out = await controlCampaignService(c.env, storage, publish, id, action, reason, {
      enforceTierForUser: {
        githubUserId: resolved.session.githubUserId,
        login: resolved.session.login,
      },
    });
    const rawCampaign = (out.campaign ?? campaign) as unknown as Record<string, unknown>;
    const safeCampaign = tier === "admin" ? rawCampaign : sanitizeCampaignForUser(rawCampaign);
    const safeState =
      tier === "admin" || !out.state
        ? out.state
        : projectAgentStateForUser(out.state as unknown as Record<string, unknown>);
    return c.json({ ok: true, campaign: safeCampaign, state: safeState });
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    const status =
      err instanceof HttpStatusError
        ? err.status
        : msg.startsWith("campaign not found")
          ? 404
          : 400;
    return c.json({ error: msg }, status as 400 | 404 | 409 | 429 | 503);
  }
});

portalApi.get("/findings/:id", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const tier = await resolvePortalUserTier(c.env, storage, resolved.session);
  const allowedSet = new Set(resolved.session.maintainedRepos.map((r) => r.repo.toLowerCase()));
  const id = c.req.param("id") ?? "";
  const detail = await getFindingDetailService(c.env, storage, id);
  if (
    !detail ||
    (tier !== "admin" &&
      (!allowedSet.has(detail.finding.repo.toLowerCase()) ||
        !USER_VISIBLE_FINDING_STATUSES.has(detail.finding.status)))
  ) {
    return c.json({ error: "finding not found" }, 404);
  }
  return c.json(detail);
});

portalApi.post("/findings/:id/repro-prompt", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const tier = await resolvePortalUserTier(c.env, storage, resolved.session);
  const allowedSet = new Set(resolved.session.maintainedRepos.map((r) => r.repo.toLowerCase()));
  const id = c.req.param("id") ?? "";
  const detail = await getFindingDetailService(c.env, storage, id);
  if (
    !detail ||
    (tier !== "admin" &&
      (!allowedSet.has(detail.finding.repo.toLowerCase()) ||
        !USER_VISIBLE_FINDING_STATUSES.has(detail.finding.status)))
  ) {
    return c.json({ error: "finding not found" }, 404);
  }
  let cloneUrl: string | null = null;
  let expiresAt: string | null = null;
  if (c.env.FINDING_REPOS && detail.finding.artifactRepo) {
    try {
      const minted = await mintFindingReadClone(c.env.FINDING_REPOS, detail.finding.artifactRepo, 900);
      cloneUrl = minted.cloneUrl;
      expiresAt = minted.expiresAt;
    } catch {
      // fall back cleanly
    }
  }
  const prompt = buildAgentReproPrompt({
    finding: detail.finding,
    cloneUrl,
    remote: detail.finding.artifactRemote ?? null,
    expiresAt,
  });
  return c.json({ clone_url: cloneUrl, expires_at: expiresAt, prompt });
});

portalApi.post("/findings/:id/acknowledge", async (c) => {
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const resolved = await resolvePortalSession(c, storage);
  if (!resolved) return c.json({ error: "not authenticated" }, 401);
  const tier = await resolvePortalUserTier(c.env, storage, resolved.session);
  const allowedSet = new Set(resolved.session.maintainedRepos.map((r) => r.repo.toLowerCase()));
  const id = c.req.param("id") ?? "";
  const existing = await storage.getFinding(id);
  if (
    !existing ||
    (tier !== "admin" &&
      (!allowedSet.has(existing.repo.toLowerCase()) ||
        !USER_VISIBLE_FINDING_STATUSES.has(existing.status)))
  ) {
    return c.json({ error: "finding not found" }, 404);
  }
  if (existing.status !== "verified" && existing.status !== "review") {
    return c.json(
      { error: `cannot acknowledge finding in status '${existing.status}'; must be 'verified' or 'review'` },
      409,
    );
  }
  const updated = await storage.updateFinding(id, {
    status: "review",
    disclosureState: "ghsa_draft",
    lastReviewSummary: `Acknowledged by maintainer @${resolved.session.login}`,
  });
  return c.json({ finding: updated ?? existing });
});

// Public OAuth discovery endpoints: /mcp is bearer-token-only, so advertise bearer
// metadata and answer authorization-server probes with an explicit JSON 404 instead
// of falling through to the SPA HTML.
app.get(MCP_PROTECTED_RESOURCE_PATH, handleMcpProtectedResourceMetadata);
app.get(`${MCP_PROTECTED_RESOURCE_PATH}/mcp`, handleMcpProtectedResourceMetadata);
app.get("/.well-known/oauth-authorization-server", handleMcpNoOAuthMetadata);
app.get("/.well-known/openid-configuration", handleMcpNoOAuthMetadata);

// Public health probe (validates credentials when present).
app.get("/health", async (c) => {
  const url = new URL(c.req.url);
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const authRequired = isAuthRequired(c.env, url);
  const runnerCfg = await storage.getRunnerConfig();
  const hasAnyCred =
    Boolean(c.executionCtx.access) ||
    Boolean(c.req.header("authorization")) ||
    Boolean(c.req.header("cf-access-jwt-assertion")) ||
    Boolean(c.req.header("cf-access-token"));
  try {
    const identity = await authenticateRequest(
      c.req.raw,
      c.env,
      url,
      storage,
      c.executionCtx.access,
    );
    return c.json(buildHealthPayload(c.env, authRequired, identity, runnerCfg), 200);
  } catch (err) {
    if (hasAnyCred && err instanceof AuthError) {
      return c.json({ ok: false, error: err.message }, err.status as 401);
    }
    return c.json(buildHealthPayload(c.env, authRequired, null, runnerCfg), 200);
  }
});

// Shared authentication + KeystoneDB + EventHub middleware for all API / WS / MCP routes.
const requireAuth: MiddlewareHandler<AppEnv> = async (c, next) => {
  const url = new URL(c.req.url);
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const publish = makePublisher(c.env, (p) => c.executionCtx.waitUntil(p));
  try {
    const identity = await authenticateRequest(
      c.req.raw,
      c.env,
      url,
      storage,
      c.executionCtx.access,
    );
    // Reject user-scoped device tokens on operator control-plane routes (only publicApp's
    // allowlisted `/v1/*` proxy may forward user-scoped tokens in public-portal mode).
    if (
      identity.scope === "user" &&
      (!isPublicPortalOnly(c.env) || !url.pathname.startsWith("/v1/"))
    ) {
      return c.json({ error: "operator scope required" }, 403);
    }
    const admin = await resolveIdentityAdmin(c.env, storage, identity);
    c.set("identity", { ...identity, isAdmin: admin });
    c.set("storage", storage);
    c.set("publish", publish);
    await next();
  } catch (err) {
    if (err instanceof AuthError) {
      return c.json({ error: err.message }, err.status as 401);
    }
    return c.json({ error: "authentication failed" }, 401);
  }
};

// Public unauthenticated endpoints on operator `app` (registered BEFORE requireAuth).
app.get("/api/stats", handlePublicStats);
app.post("/api/cli/device/start", handleCliDeviceStart);
app.post("/api/cli/device/poll", handleCliDevicePoll);
app.get("/ws/node", handleNodeWebSocket);

app.use("/ws", requireAuth);
app.use("/v1/*", requireAuth);
app.use("/api/*", requireAuth);
app.use("/admin/api/*", requireAuth);
app.use("/mcp", requireAuth);
app.use("/mcp/*", requireAuth);

// Authenticated CLI device approval + NodeHub management on operator `app`.
app.get("/api/cli/device/info", async (c) => {
  const storage = c.get("storage");
  const code = c.req.query("code") ?? "";
  if (!code.trim()) return c.json({ error: "code is required" }, 400);
  const rec = await storage.getCliDeviceAuthByUserCode(code);
  if (!rec || Date.now() > rec.expiresAt) return c.json({ error: "code expired or not found" }, 404);
  return c.json({
    user_code: rec.userCode,
    device_name: rec.deviceName,
    status: rec.status,
    expires_at: rec.expiresAt,
  });
});

app.post("/api/cli/device/approve", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  let body: { code?: string; approve?: boolean } = {};
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const rec = await storage.getCliDeviceAuthByUserCode(body.code ?? "");
  if (!rec || Date.now() > rec.expiresAt) return c.json({ error: "code expired or not found" }, 404);
  if (rec.status !== "pending") return c.json({ error: `already ${rec.status}` }, 409);
  if (body.approve === false) {
    const ok = await storage.transitionCliDeviceAuth(rec.deviceCode, rec, {
      ...rec,
      status: "denied",
    });
    if (!ok) return c.json({ error: "device code already processed" }, 409);
    return c.json({ ok: true, status: "denied" });
  }
  const ok = await storage.transitionCliDeviceAuth(rec.deviceCode, rec, {
    ...rec,
    status: "approved",
    user: identity.user,
    ...(identity.email ? { email: identity.email } : {}),
    scope: "operator",
  });
  if (!ok) return c.json({ error: "device code already processed" }, 409);
  return c.json({ ok: true, status: "approved", user: identity.user });
});

app.post("/api/prove", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  return handleInlineProve(c, storage, identity, `op:${identity.user}`);
});

const handleListNodes = async (c: AppContext) => {
  const identity = c.get("identity");
  const ownerKey =
    typeof identity.githubUserId === "number"
      ? `gh:${identity.githubUserId}`
      : `op:${identity.user}`;
  const nodes = await listOwnerNodes(c.env, ownerKey);
  return c.json({ nodes });
};

app.get("/api/nodes", handleListNodes);
app.get("/v1/nodes", handleListNodes);

app.post("/api/nodes/:id/ping", async (c) => {
  const identity = c.get("identity");
  const nodeId = c.req.param("id") ?? "";
  const out = await pingOwnerNode(c.env, `op:${identity.user}`, nodeId);
  return c.json(out, out.ok ? 200 : 503);
});

// Real-time WebSocket stream (Hibernatable Durable Object `EventHub`).
app.get("/ws", async (c) => {
  if (c.req.header("upgrade")?.toLowerCase() !== "websocket") {
    return c.json({ error: "expected WebSocket upgrade" }, 426);
  }
  if (!isSameOriginWebSocket(c.req.raw)) {
    return c.json({ error: "cross-origin WebSocket upgrade rejected" }, 403);
  }
  if (!c.env.EVENT_HUB) {
    return c.json({ error: "EventHub not configured" }, 503);
  }
  return c.env.EVENT_HUB.getByName("global").fetch(c.req.raw);
});

// Device login: exchanges Cloudflare Access identity for a KeystoneDB device token.
app.post("/v1/auth/login", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  const url = new URL(c.req.url);
  let deviceName = "cli";
  try {
    const parsed = (await c.req.json()) as { device_name?: string };
    if (typeof parsed.device_name === "string" && parsed.device_name.trim()) {
      deviceName = parsed.device_name.trim().slice(0, 64);
    }
  } catch {
    // optional body
  }
  const token = generateDeviceToken();
  const tokenHash = await sha256Hex(new TextEncoder().encode(token));
  const now = Date.now();
  await storage.saveDeviceToken(tokenHash, {
    id: crypto.randomUUID(),
    user: identity.user,
    ...(identity.email ? { email: identity.email } : {}),
    deviceName,
    createdAt: now,
    expiresAt: now + DEFAULT_DEVICE_TOKEN_TTL_MS,
    revoked: false,
    scope: "operator",
  });
  const runnerCfg = await storage.getRunnerConfig();
  return c.json({
    token,
    user: identity.user,
    ...(identity.email ? { email: identity.email } : {}),
    auth_mode: identity.authMode,
    health: buildHealthPayload(c.env, isAuthRequired(c.env, url), identity, runnerCfg),
  });
});

// Live KeystoneDB runner config + unified auth mode descriptor.
async function handleGetConfig(c: AppContext) {
  const config = await c.get("storage").getRunnerConfig();
  return c.json({
    config,
    auth_mode: "access",
    operator: true,
    oauth_configured: Boolean(
      c.env.GITHUB_APP_CLIENT_ID?.trim() && c.env.GITHUB_APP_CLIENT_SECRET?.trim(),
    ),
    install_url: portalInstallUrl(c.env),
  });
}

// Unified `/api/me` for Access / operator deployments so the single SPA uses identical endpoints.
app.get("/api/me", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  const [connectedList, allFindings, allCampaigns, userSettings] = await Promise.all([
    storage.listConnectedRepos(),
    storage.listFindings({ limit: 300 }),
    storage.listCampaigns(200),
    storage.getPortalUserSettings(0),
  ]);
  const repoMap = new Map<
    string,
    {
      repo: string;
      org: string;
      name: string;
      ecosystem: string;
      defaultBranch: string;
      role: "admin" | "maintain";
      connected: boolean;
      pvrEnabled: boolean;
      hasSecurityMd: boolean;
      allowAutoPr: boolean;
      prAsDraft: boolean;
      trigger: RepoTriggerMode;
      durationMinutes: number;
      maxOpenPrs: number;
      preferredNodeId?: string | null;
      hasAdvisory: boolean;
    }
  >();
  const splitRepo = (r: string) => {
    const idx = r.indexOf("/");
    return idx > 0 ? { org: r.slice(0, idx), name: r.slice(idx + 1) } : { org: r, name: r };
  };
  for (const cr of connectedList) {
    const { org, name } = splitRepo(cr.repo);
    repoMap.set(cr.repo.toLowerCase(), {
      repo: cr.repo,
      org: cr.org || org,
      name: cr.name || name,
      ecosystem: cr.ecosystem || "unknown",
      defaultBranch: "main",
      role: cr.role ?? "admin",
      connected: cr.connected,
      pvrEnabled: Boolean(cr.pvrEnabled),
      hasSecurityMd: Boolean(cr.hasSecurityMd),
      allowAutoPr: cr.allowAutoPr,
      prAsDraft: cr.prAsDraft,
      trigger: cr.trigger,
      durationMinutes: cr.durationMinutes ?? userSettings.defaultDurationMinutes,
      maxOpenPrs: cr.maxOpenPrs,
      preferredNodeId: cr.preferredNodeId ?? null,
      hasAdvisory: false,
    });
  }
  const findingsByCampaign = new Map<string, number>();
  for (const f of allFindings) {
    if (f.campaignId) {
      findingsByCampaign.set(f.campaignId, (findingsByCampaign.get(f.campaignId) ?? 0) + 1);
    }
    const k = f.repo.toLowerCase();
    let entry = repoMap.get(k);
    if (!entry) {
      const { org, name } = splitRepo(f.repo);
      entry = {
        repo: f.repo,
        org,
        name,
        ecosystem: f.ecosystem || "unknown",
        defaultBranch: "main",
        role: "admin",
        connected: true,
        pvrEnabled: false,
        hasSecurityMd: false,
        allowAutoPr: false,
        prAsDraft: true,
        trigger: "manual",
        durationMinutes: userSettings.defaultDurationMinutes,
        maxOpenPrs: 2,
        hasAdvisory: false,
      };
      repoMap.set(k, entry);
    } else if (entry.ecosystem === "unknown" && f.ecosystem) {
      entry.ecosystem = f.ecosystem;
    }
    if (!f.securityTriage || f.securityTriage.disclosurePath !== "public_pr") {
      entry.hasAdvisory = true;
    }
  }
  const advisories = allFindings.filter(
    (f) => !f.securityTriage || f.securityTriage.disclosurePath !== "public_pr",
  );
  const pullRequests = allFindings.filter(
    (f) => f.securityTriage?.disclosurePath === "public_pr" && !f.securityTriage.error,
  );
  const campaigns = allCampaigns
    .sort((a, b) => b.createdAt - a.createdAt)
    .map((camp) => ({
      id: camp.id,
      repo: camp.repo,
      baseSha: camp.baseSha,
      ecosystem: camp.ecosystem ?? "unknown",
      status: camp.status,
      durationMs: camp.durationMs,
      findingsCount: findingsByCampaign.get(camp.id) ?? 0,
      createdAt: camp.createdAt,
      updatedAt: camp.updatedAt,
      startedBy: camp.startedBy ?? camp.user,
      notes: camp.notes,
      airgapped: camp.airgapped === true,
    }));
  const activeRuns = campaigns
    .filter(
      (camp) => camp.status === "active" || camp.status === "running" || camp.status === "paused",
    )
    .map((camp) => ({
      campaignId: camp.id,
      repo: camp.repo,
      status: camp.status,
      startedAt: camp.createdAt,
      durationMs: camp.durationMs,
      findingsCount: camp.findingsCount,
    }));
  const recentJobs = await storage.listRecentJobs(200).catch(() => [] as JobRecord[]);
  const telemetry = buildDashboardTelemetry(allCampaigns, allFindings, recentJobs);
  return c.json({
    authenticated: true,
    operator: true,
    tier: "admin" as UserTier,
    tier_limits: tierLimitsFor("admin"),
    user: {
      login: identity.user,
      ...(identity.email ? { email: identity.email } : {}),
    },
    install_url: portalInstallUrl(c.env),
    settings: userSettings,
    repos: [...repoMap.values()].sort((a, b) => a.repo.localeCompare(b.repo)),
    findings: allFindings,
    advisories,
    pullRequests,
    campaigns,
    activeRuns,
    telemetry,
  });
});

app.put("/api/settings", async (c) => {
  const storage = c.get("storage");
  let body: {
    defaultTrigger?: RepoTriggerMode;
    defaultDurationMinutes?: number;
    defaultAllowAutoPr?: boolean;
    defaultPrAsDraft?: boolean;
    defaultMaxOpenPrs?: number;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const saved = await storage.putPortalUserSettings(0, {
    ...(body.defaultTrigger && VALID_REPO_TRIGGERS.has(body.defaultTrigger)
      ? { defaultTrigger: body.defaultTrigger }
      : {}),
    ...(typeof body.defaultDurationMinutes === "number"
      ? { defaultDurationMinutes: body.defaultDurationMinutes }
      : {}),
    ...(typeof body.defaultAllowAutoPr === "boolean"
      ? { defaultAllowAutoPr: body.defaultAllowAutoPr }
      : {}),
    ...(typeof body.defaultPrAsDraft === "boolean"
      ? { defaultPrAsDraft: body.defaultPrAsDraft }
      : {}),
    ...(typeof body.defaultMaxOpenPrs === "number"
      ? { defaultMaxOpenPrs: body.defaultMaxOpenPrs }
      : {}),
  });
  return c.json({ settings: saved });
});

app.put("/api/repos", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  let body: {
    updates?: Array<{
      repo: string;
      connected?: boolean;
      allowAutoPr?: boolean;
      prAsDraft?: boolean;
      trigger?: RepoTriggerMode;
      durationMinutes?: number;
      maxOpenPrs?: number;
    }>;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const updates = Array.isArray(body.updates) ? body.updates : [];
  const defaults = await storage.getPortalUserSettings(0);
  const saved: ConnectedRepoRecord[] = [];
  for (const item of updates) {
    const repo = String(item.repo ?? "").trim();
    if (!repo) continue;
    const idx = repo.indexOf("/");
    const org = idx > 0 ? repo.slice(0, idx) : repo;
    const name = idx > 0 ? repo.slice(idx + 1) : repo;
    const existing = await storage.getConnectedRepo(repo);
    const trigger: RepoTriggerMode =
      item.trigger && VALID_REPO_TRIGGERS.has(item.trigger)
        ? item.trigger
        : (existing?.trigger ?? defaults.defaultTrigger);
    const durationMinutes =
      typeof item.durationMinutes === "number" && Number.isFinite(item.durationMinutes)
        ? Math.max(15, Math.min(240, Math.round(item.durationMinutes)))
        : (existing?.durationMinutes ?? defaults.defaultDurationMinutes);
    const maxOpenPrs =
      typeof item.maxOpenPrs === "number" && Number.isFinite(item.maxOpenPrs)
        ? Math.max(1, Math.min(5, Math.round(item.maxOpenPrs)))
        : (existing?.maxOpenPrs ?? defaults.defaultMaxOpenPrs);
    const rec = await storage.upsertConnectedRepo({
      repo,
      org: existing?.org ?? org,
      name: existing?.name ?? name,
      ecosystem: existing?.ecosystem ?? "unknown",
      role: existing?.role ?? "admin",
      connected: typeof item.connected === "boolean" ? item.connected : (existing?.connected ?? true),
      pvrEnabled: existing?.pvrEnabled ?? false,
      hasSecurityMd: existing?.hasSecurityMd ?? false,
      allowAutoPr:
        typeof item.allowAutoPr === "boolean"
          ? item.allowAutoPr
          : (existing?.allowAutoPr ?? defaults.defaultAllowAutoPr),
      prAsDraft:
        typeof item.prAsDraft === "boolean"
          ? item.prAsDraft
          : (existing?.prAsDraft ?? defaults.defaultPrAsDraft),
      trigger,
      durationMinutes,
      maxOpenPrs,
      preferredNodeId:
        "preferredNodeId" in item
          ? (typeof (item as { preferredNodeId?: unknown }).preferredNodeId === "string" &&
            (item as { preferredNodeId: string }).preferredNodeId.trim() &&
            (item as { preferredNodeId: string }).preferredNodeId !== "cloud"
              ? (item as { preferredNodeId: string }).preferredNodeId.trim()
              : null)
          : (existing?.preferredNodeId ?? null),
      connectedBy: identity.user,
      updatedAt: Date.now(),
    });
    saved.push(rec);
  }
  return c.json({ updated: saved.length, repos: saved });
});

app.post("/api/findings/:id/acknowledge", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  const id = c.req.param("id") ?? "";
  const existing = await storage.getFinding(id);
  if (!existing) return c.json({ error: "finding not found" }, 404);
  if (existing.status !== "verified" && existing.status !== "review") {
    return c.json(
      { error: `cannot acknowledge finding in status '${existing.status}'; must be 'verified' or 'review'` },
      409,
    );
  }
  const updated = await storage.updateFinding(id, {
    status: "review",
    disclosureState: "ghsa_draft",
    lastReviewSummary: `Acknowledged by ${identity.user}`,
  });
  return c.json({ finding: updated ?? existing });
});

app.post("/api/repos/scan", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  if (!isAdmin(identity, c.env)) {
    return c.json({ error: "campaigns can only be started by admins" }, 403);
  }
  const publish = c.get("publish");
  let body: {
    repo?: string;
    duration_minutes?: number;
    node_id?: string | null;
    notes?: string;
    airgapped?: boolean;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const repo = typeof body.repo === "string" ? body.repo.trim() : "";
  if (!repo) return c.json({ error: "repo is required" }, 400);
  const existing = await storage.getConnectedRepo(repo);
  const settings = await storage.getPortalUserSettings(0);
  const durationMinutes =
    typeof body.duration_minutes === "number" && Number.isFinite(body.duration_minutes)
      ? Math.max(15, Math.min(240, Math.round(body.duration_minutes)))
      : (existing?.durationMinutes ?? settings.defaultDurationMinutes ?? 60);
  const effectiveNodeId =
    "node_id" in body
      ? (typeof body.node_id === "string" && body.node_id.trim() && body.node_id !== "cloud"
          ? body.node_id.trim()
          : null)
      : (existing?.preferredNodeId ?? null);
  const out = await triggerRepoScanService(c.env, storage, publish, {
    repo,
    ecosystem: existing?.ecosystem ?? "unknown",
    actor: identity.user,
    attributedTo: identity.user,
    durationMinutes,
    notePrefix: "DST scan",
    ...(typeof body.notes === "string" && body.notes.trim() ? { notes: body.notes } : {}),
    ...(effectiveNodeId ? { nodeOwnerKey: `op:${identity.user}`, nodeId: effectiveNodeId } : {}),
    airgapped: parseAirgapped(body.airgapped),
  });
  return c.json(out.body, out.status as 200 | 201 | 400 | 502);
});

app.get("/api/tokens", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  const tokens = await storage.listUserTokens(`op:${identity.user}`);
  return c.json({
    tokens: tokens.map((t) => ({
      id: t.id,
      label: t.deviceName,
      prefix: t.prefix ?? "spk_…",
      scope: t.scope ?? "operator",
      createdAt: t.createdAt,
    })),
  });
});

app.post("/api/tokens", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  let body: { label?: string } = {};
  try {
    body = await c.req.json();
  } catch {
    // default label
  }
  const label =
    typeof body.label === "string" && body.label.trim()
      ? body.label.trim().slice(0, 64)
      : "MCP Agent";
  const minted = await mintPersonalToken(storage, {
    user: identity.user,
    email: identity.email,
    label,
    scope: "operator",
  });
  return c.json(minted, 201);
});

app.delete("/api/tokens/:id", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  const id = c.req.param("id") ?? "";
  const ownerKey = `op:${identity.user}`;
  const ok = await storage.revokeUserToken(ownerKey, id);
  if (!ok) return c.json({ error: "token not found" }, 404);
  if (c.env.NODE_HUB) {
    await c.env.NODE_HUB
      .getByName(ownerKey)
      .fetch("http://nodehub/revoke-token", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ token_id: id }),
      })
      .catch(() => undefined);
  }
  return c.json({ ok: true });
});
async function handlePutConfig(c: AppContext) {
  let body: {
    maxInstances?: number | null;
    defaultShards?: number;
    defaultInstanceType?: string;
    inactivityTimeoutMs?: number;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  try {
    const config = await c.get("storage").updateRunnerConfig(body, c.get("identity").user);
    c.get("publish")({ type: "config:updated", config });
    return c.json({ config });
  } catch (err) {
    return c.json({ error: err instanceof Error ? err.message : String(err) }, 400);
  }
}

app.get("/v1/config", handleGetConfig);
app.put("/v1/config", handlePutConfig);
app.get("/api/config", handleGetConfig);
app.put("/api/config", handlePutConfig);
app.get("/admin/api/config", handleGetConfig);
app.put("/admin/api/config", handlePutConfig);

// Live KeystoneDB campaign defaults + available AI models from `env.AI.models()`.
async function handleGetModels(c: AppContext) {
  const models = await listAvailableModels(c.env.AI);
  return c.json({ models });
}
async function handleGetCampaignDefaults(c: AppContext) {
  const defaults = await c.get("storage").getCampaignDefaults();
  return c.json({ defaults });
}
async function handlePutCampaignDefaults(c: AppContext) {
  let body: {
    model?: string;
    gatewayId?: string;
    reasoningEffort?: ReasoningEffort | string;
    temperature?: number | null;
    topP?: number | null;
    maxTokens?: number;
    budgetUsd?: number | null;
    maxTokensTotal?: number | null;
    durationMs?: number;
    maxIterations?: number;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  try {
    const defaults: CampaignDefaults = await c
      .get("storage")
      .updateCampaignDefaults(body, c.get("identity").user);
    c.get("publish")({ type: "campaign_defaults:updated", defaults });
    return c.json({ defaults });
  } catch (err) {
    return c.json({ error: err instanceof Error ? err.message : String(err) }, 400);
  }
}

app.get("/v1/models", handleGetModels);
app.get("/api/models", handleGetModels);
app.get("/v1/campaign-defaults", handleGetCampaignDefaults);
app.put("/v1/campaign-defaults", handlePutCampaignDefaults);
app.get("/api/campaign-defaults", handleGetCampaignDefaults);
app.put("/api/campaign-defaults", handlePutCampaignDefaults);

// Dashboard APIs (`/api/*` + backwards-compatible `/admin/api/*`).
async function handleOverview(c: AppContext) {
  const storage = c.get("storage");
  const identity = c.get("identity");
  await storage.reapStaleVerifyingFindings().catch(() => undefined);
  const [active, recent, stats, config, campaignDefaults, snapshots, findings, campaigns] =
    await Promise.all([
      storage.listActiveJobs(50),
      storage.listRecentJobs(50),
      storage.storageStats(),
      storage.getRunnerConfig(),
      storage.getCampaignDefaults(),
      storage.listSnapshots({ limit: 50 }),
      storage.listFindings({ limit: 100 }),
      storage.listCampaigns(50),
    ]);
  return c.json({
    service: "spock-cloud",
    version: c.env.SPOCK_CLOUD_VERSION ?? DEFAULT_SPOCK_CLOUD_VERSION,
    user: identity.user,
    auth_mode: identity.authMode,
    runtimes: DEFAULT_RUNTIMES,
    mcp_endpoint: "/mcp",
    ws_endpoint: "/ws",
    container_pool: {
      max_instances: config.maxInstances,
      default_instance_type: config.defaultInstanceType,
      default_shards: config.defaultShards,
      inactivity_timeout_ms: config.inactivityTimeoutMs,
      scheduling_policy: "durable-object",
    },
    config,
    campaign_defaults: campaignDefaults,
    storage: stats,
    active_jobs: active,
    recent_jobs: recent,
    snapshots,
    findings,
    campaigns,
  });
}

async function handleListJobs(c: AppContext) {
  const status = c.req.query("status") ?? "all";
  const limit = Math.min(100, Math.max(1, Number(c.req.query("limit") ?? "50") || 50));
  const jobs =
    status === "running"
      ? await c.get("storage").listActiveJobs(limit)
      : await c.get("storage").listRecentJobs(limit);
  return c.json({ jobs });
}

async function handleGetJob(c: AppContext) {
  const id = c.req.param("id") ?? "";
  const [job, logs] = await Promise.all([
    c.get("storage").getJob(id),
    c.get("storage").getJobLogs(id, 0, 500),
  ]);
  if (!job) return c.json({ error: "job not found" }, 404);
  return c.json({ job, logs });
}

async function handleGetJobLogs(c: AppContext) {
  const id = c.req.param("id") ?? "";
  const after = Math.max(0, Number(c.req.query("after") ?? "0") || 0);
  const [job, logs] = await Promise.all([
    c.get("storage").getJob(id),
    c.get("storage").getJobLogs(id, after, 500),
  ]);
  if (!job) return c.json({ error: "job not found" }, 404);
  return c.json({ job_id: id, status: job.status, logs });
}

app.get("/api/overview", handleOverview);
app.get("/admin/api/overview", handleOverview);
app.get("/api/jobs", handleListJobs);
app.get("/admin/api/jobs", handleListJobs);
app.get("/v1/jobs", handleListJobs);
app.get("/api/jobs/:id", handleGetJob);
app.get("/admin/api/jobs/:id", handleGetJob);
app.get("/v1/jobs/:id", handleGetJob);
async function handleCancelJob(c: AppContext) {
  const id = c.req.param("id") ?? "";
  let reason = "cancelled by user";
  try {
    const body = (await c.req.json()) as { reason?: string };
    if (typeof body?.reason === "string" && body.reason.trim()) {
      reason = body.reason.trim().slice(0, 200);
    }
  } catch {
    // optional JSON body
  }
  // Route cancel directly to the job's SpockJobCoordinator DO so in-flight shard fetches abort across isolates.
  if (c.env.JOB_COORDINATOR) {
    const stub = c.env.JOB_COORDINATOR.getByName(id);
    const res = await stub.fetch("http://coordinator/cancel", {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jobId: id, reason }),
    });
    const text = await res.text();
    return new Response(text, {
      status: res.status,
      headers: { "content-type": "application/json; charset=utf-8" },
    });
  }
  const updated = await c.get("storage").cancelJob(id, reason);
  if (!updated) return c.json({ error: "job not found" }, 404);
  if (updated.status === "cancelled") {
    c.get("publish")({ type: "job:finished", job: updated });
  }
  return c.json({ job: updated, cancelled: updated.status === "cancelled" });
}

app.get("/api/jobs/:id/logs", handleGetJobLogs);
app.get("/admin/api/jobs/:id/logs", handleGetJobLogs);
app.get("/v1/jobs/:id/logs", handleGetJobLogs);
app.post("/api/jobs/:id/cancel", handleCancelJob);
app.post("/admin/api/jobs/:id/cancel", handleCancelJob);
app.post("/v1/jobs/:id/cancel", handleCancelJob);

app.get("/api/snapshots", async (c) => {
  const wasmHash = c.req.query("wasm_hash") ?? undefined;
  const rawKind = c.req.query("kind");
  const kind = rawKind === "cwasm" || rawKind === "wasi-state" ? rawKind : undefined;
  const snapshots = await c.get("storage").listSnapshots({ wasmHash, kind, limit: 100 });
  return c.json({ snapshots });
});

// Interactive inline run from the web playground (`spock check` or `spock prove`).
app.post("/api/run", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  const publish = c.get("publish");
  let body: {
    kind?: "check" | "prove";
    source?: string;
    filename?: string;
    model?: string;
    symbolic?: boolean;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const source = typeof body.source === "string" ? body.source : "";
  if (!source.trim()) return c.json({ error: "source is required" }, 400);
  const kind = body.kind === "prove" ? "prove" : "check";
  const filename =
    typeof body.filename === "string" && body.filename.trim()
      ? body.filename.trim()
      : "spec/playground.spock";
  const bytes = new TextEncoder().encode(source);
  const hash = await sha256Hex(bytes);
  await storage.putArtifact(hash, "spock", filename, bytes);
  const reqPayload: CloudCheckRequest | CloudProveRequest =
    kind === "check"
      ? {
          files: [{ path: filename, hash }],
          paths: [filename],
          model: body.model || undefined,
          symbolic: body.symbolic === true,
          json: true,
        }
      : {
          files: [{ path: filename, hash }],
          paths: [filename],
          model: body.model || undefined,
          json: true,
        };
  const out = await runCommandInContainer(kind, reqPayload, c.env, storage, identity, publish);
  return c.json(out.body, out.status as 200);
});

// ---------------------------------------------------------------------------
// Campaigns + Mechanical 2-Commit Findings Pipeline (Phase 1)
// ---------------------------------------------------------------------------

const VALID_SEVERITIES = new Set<FindingSeverity>(["critical", "high", "medium", "low"]);
const VALID_TRIAGE_STATUSES = new Set<FindingStatus>([
  "review",
  "dismissed",
  "pr_opened",
  "merged",
  "pending_verify",
]);

function base64ToBytes(b64: string): Uint8Array {
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export async function submitFindingService(
  env: Env,
  storage: SpockStorage,
  identity: AuthIdentity,
  publish: (ev: CloudEvent) => void,
  input: McpFindingSubmitInput,
): Promise<{ finding: FindingRecord; deduplicated: boolean }> {
  const repo = typeof input.repo === "string" ? input.repo.trim() : "";
  const baseSha = typeof input.base_sha === "string" ? input.base_sha.trim() : "";
  const bugSlug = typeof input.bug_slug === "string" ? input.bug_slug.trim().toLowerCase() : "";
  const title = typeof input.title === "string" ? input.title.trim() : "";
  if (!repo || !baseSha || !bugSlug || !title) {
    throw new Error("repo, base_sha, bug_slug, and title are required");
  }
  if (!SAFE_BUG_SLUG.test(bugSlug)) {
    throw new Error(`invalid bug_slug '${bugSlug}'; expected lowercase alphanumeric/._- (1..80 chars)`);
  }
  const policy = validateTwoCommitPatches(
    input.repro_patch,
    input.fix_patch,
    input.repro_cmd,
    input.suite_cmd,
    input.lint_cmd,
    input.dst_verify_cmd,
  );
  if (!policy.ok) {
    throw new Error(policy.reason);
  }
  if (input.repo_artifact_hash && !(await storage.hasArtifact(input.repo_artifact_hash))) {
    throw new Error(`repo_artifact_hash ${input.repo_artifact_hash} not uploaded; upload via POST /v1/artifacts first`);
  }
  if (input.vendor_artifact_hash && !(await storage.hasArtifact(input.vendor_artifact_hash))) {
    throw new Error(`vendor_artifact_hash ${input.vendor_artifact_hash} not uploaded`);
  }

  const campaignId = typeof input.campaign_id === "string" ? input.campaign_id.trim() : "";
  let linkedCampaign: CampaignRecord | null = null;
  if (campaignId) {
    linkedCampaign = await storage.getCampaign(campaignId);
    if (!linkedCampaign) {
      throw new HttpStatusError(404, `campaign not found: ${campaignId}`);
    }
    if (linkedCampaign.repo.toLowerCase() !== repo.toLowerCase()) {
      throw new HttpStatusError(
        400,
        `campaign_id '${campaignId}' belongs to '${linkedCampaign.repo}', not '${repo}'`,
      );
    }
  }

  const severity: FindingSeverity = VALID_SEVERITIES.has(input.severity as FindingSeverity)
    ? (input.severity as FindingSeverity)
    : "high";
  const ecosystem =
    typeof input.ecosystem === "string" && input.ecosystem.trim()
      ? input.ecosystem.trim().toLowerCase().slice(0, 32)
      : "rust";
  // Never trust client-supplied `visibility: "public"` for user-scoped callers.
  const visibility =
    identity.scope === "user" ? "private" : input.visibility === "private" ? "private" : "public";
  const dedupKey = await computeFindingDedupKey(repo, baseSha, bugSlug, policy.fixFiles);

  const id = crypto.randomUUID();
  let dedupClaimed = false;
  if (!input.force) {
    const claim = await storage.claimFindingDedupKey(dedupKey, id);
    if (!claim.claimed) {
      const existing = claim.existingId
        ? await storage.getFinding(claim.existingId)
        : await storage.findFindingByDedupKey(dedupKey);
      if (existing) {
        return { finding: existing, deduplicated: true };
      }
      // Existing claim pointed to an unfinished/orphaned submission; do not upload duplicate blobs.
      throw new HttpStatusError(409, "duplicate finding submission already in progress");
    }
    dedupClaimed = true;
  }

  const r2Prefix = `findings/${id}`;
  const reportMd =
    typeof input.report_md === "string" && input.report_md.trim()
      ? input.report_md
      : `# ${title}\n\n- **Repo**: \`${repo}\` @ \`${baseSha}\`\n- **Bug**: \`${bugSlug}\`\n- **Repro cmd**: \`${input.repro_cmd}\`\n`;

  if (!env.SNAPSHOTS) {
    if (dedupClaimed) await storage.releaseFindingDedupKey(dedupKey, id);
    throw new Error("SNAPSHOTS R2 bucket is not bound");
  }
  let saved: { finding: FindingRecord; deduplicated: boolean };
  try {
    await Promise.all([
      env.SNAPSHOTS.put(`${r2Prefix}/01-repro.patch`, input.repro_patch, {
        httpMetadata: { contentType: "text/x-diff; charset=utf-8" },
      }),
      env.SNAPSHOTS.put(`${r2Prefix}/02-fix.patch`, input.fix_patch, {
        httpMetadata: { contentType: "text/x-diff; charset=utf-8" },
      }),
      env.SNAPSHOTS.put(`${r2Prefix}/report.md`, reportMd, {
        httpMetadata: { contentType: "text/markdown; charset=utf-8" },
      }),
    ]);

    const submittedBy =
      typeof input.submitted_by === "string" && input.submitted_by.trim()
        ? input.submitted_by.trim().slice(0, 160)
        : identity.user;
    const attributedTo =
      typeof input.attributed_to === "string" && input.attributed_to.trim()
        ? input.attributed_to.trim().slice(0, 160)
        : (linkedCampaign?.attributedTo ?? linkedCampaign?.startedBy ?? linkedCampaign?.user ?? identity.user);
    const initialTags = Array.isArray(input.tags)
      ? input.tags
          .filter((t): t is string => typeof t === "string" && t.trim().length > 0)
          .map((t) => t.trim().toLowerCase().slice(0, 32))
          .slice(0, 8)
      : undefined;

    const now = Date.now();
    const record: FindingRecord = {
      id,
      ...(campaignId ? { campaignId } : {}),
      repo,
      baseSha,
      bugSlug,
      title,
      severity,
      ecosystem,
      visibility,
      status: "pending_verify",
      dedupKey,
      ...(typeof input.spock_seed === "number" ? { spockSeed: input.spock_seed } : {}),
      ...(typeof input.spock_replay_cmd === "string" && input.spock_replay_cmd.trim()
        ? { spockReplayCmd: input.spock_replay_cmd.trim() }
        : {}),
      reproCmd: input.repro_cmd.trim(),
      ...(typeof input.suite_cmd === "string" && input.suite_cmd.trim()
        ? { suiteCmd: input.suite_cmd.trim() }
        : {}),
      ...(typeof input.lint_cmd === "string" && input.lint_cmd.trim()
        ? { lintCmd: input.lint_cmd.trim() }
        : {}),
      ...(typeof input.dst_verify_cmd === "string" && input.dst_verify_cmd.trim()
        ? { dstVerifyCmd: input.dst_verify_cmd.trim() }
        : {}),
      ...(input.repo_artifact_hash ? { repoArtifactHash: input.repo_artifact_hash } : {}),
      ...(input.vendor_artifact_hash ? { vendorArtifactHash: input.vendor_artifact_hash } : {}),
      ...(typeof input.summary === "string" && input.summary.trim()
        ? { summary: input.summary.trim().slice(0, 500) }
        : {}),
      reproFiles: policy.reproFiles,
      fixFiles: policy.fixFiles,
      r2Prefix,
      hasBundle: false,
      user: identity.user,
      submittedBy,
      attributedTo,
      ...(initialTags && initialTags.length > 0 ? { tags: initialTags } : {}),
      // Stricter wins: findings from an airgapped campaign always verify airgapped.
      airgapped: parseAirgapped(input.airgapped) || linkedCampaign?.airgapped === true,
      createdAt: now,
      updatedAt: now,
    };

    saved = await storage.createFinding(record, { force: input.force, dedupClaimed });
  } catch (err) {
    if (dedupClaimed) {
      await storage.releaseFindingDedupKey(dedupKey, id);
    }
    throw err;
  }
  if (!saved.deduplicated) {
    publish({ type: "finding:created", finding: saved.finding });
  }
  if (input.verify_now && (saved.finding.repoArtifactHash || saved.finding.visibility === "public") && !saved.deduplicated) {
    const verified = await verifyFindingService(env, storage, publish, saved.finding.id, {});
    return { finding: verified.finding, deduplicated: false };
  }
  if (!saved.deduplicated && env.AI) {
    try {
      const triaged = await runFindingSecurityTriageService(env, storage, publish, saved.finding.id);
      if (triaged?.finding) {
        return { finding: triaged.finding, deduplicated: false };
      }
    } catch {
      // Never block submission on advisory triage errors.
    }
  }
  return saved;
}

async function getFindingDetailService(
  env: Env,
  storage: SpockStorage,
  id: string,
): Promise<{
  finding: FindingRecord;
  repro_patch: string;
  fix_patch: string;
  report_md: string;
  verifier_log: string;
  bundle_url: string | null;
} | null> {
  const finding = await storage.getFinding(id);
  if (!finding) return null;
  let reproPatch = "";
  let fixPatch = "";
  let reportMd = "";
  let verifierLog = "";
  if (env.SNAPSHOTS) {
    const [r1, r2, rep, vlog] = await Promise.all([
      env.SNAPSHOTS.get(`${finding.r2Prefix}/01-repro.patch`),
      env.SNAPSHOTS.get(`${finding.r2Prefix}/02-fix.patch`),
      env.SNAPSHOTS.get(`${finding.r2Prefix}/report.md`),
      env.SNAPSHOTS.get(`${finding.r2Prefix}/verifier.log`),
    ]);
    reproPatch = r1 ? await r1.text() : "";
    fixPatch = r2 ? await r2.text() : "";
    reportMd = rep ? await rep.text() : "";
    verifierLog = vlog ? await vlog.text() : "";
  }
  return {
    finding,
    repro_patch: reproPatch,
    fix_patch: fixPatch,
    report_md: reportMd,
    verifier_log: verifierLog,
    bundle_url: finding.hasBundle ? `/v1/findings/${finding.id}?download=bundle` : null,
  };
}


function publishHttpStatus(err: unknown): number {
  if (err instanceof HttpStatusError) return err.status;
  const status = (err as { status?: number })?.status;
  if (typeof status === "number" && status >= 400 && status < 600) return status;
  const msg = err instanceof Error ? err.message : String(err);
  if (/not connected|connect it first/i.test(msg)) return 409;
  if (/No GitHub token available|GITHUB_APP_PRIVATE_KEY/i.test(msg)) return 503;
  if (/finding not found/i.test(msg)) return 404;
  if (/rate.?limit|retry-after/i.test(msg)) return 429;
  return 400;
}

/**
 * Shared finding -> GitHub publish service used by REST, portal MCP and operator MCP.
 * Enforces admin-independent invariants: finding exists, repo is connected, fail-closed
 * security gate, idempotent issue/PR creation, and persists links on the finding.
 */
async function publishFindingService(
  env: Env,
  storage: SpockStorage,
  publish: (event: CloudEvent) => void,
  id: string,
  opts: {
    mode?: "auto" | "issue" | "pr" | "ghsa";
    draft?: boolean;
    openIssueFirst?: boolean;
    baseBranch?: string;
    portalClaimUrl?: string;
    dryRun?: boolean;
  } = {},
): Promise<{
  finding: FindingRecord;
  published: Awaited<ReturnType<typeof publishFindingToGithub>> | null;
  eligibility: ReturnType<typeof evaluatePublishEligibility>;
  issue_eligibility: ReturnType<typeof evaluateIssuePublishEligibility>;
}> {
  const detail = await getFindingDetailService(env, storage, id);
  if (!detail) throw new HttpStatusError(404, `finding not found: ${id}`);
  const eligibility = evaluatePublishEligibility(
    detail.finding,
    detail.repro_patch,
    detail.fix_patch,
    detail.report_md,
  );
  const issueEligibility = evaluateIssuePublishEligibility(
    detail.finding,
    detail.repro_patch,
    detail.fix_patch,
    detail.report_md,
  );
  if (opts.dryRun) {
    return {
      finding: detail.finding,
      published: null,
      eligibility,
      issue_eligibility: issueEligibility,
    };
  }

  const connected = await storage.getConnectedRepo(detail.finding.repo);
  if (!connected?.connected) {
    throw new HttpStatusError(
      409,
      `repository ${detail.finding.repo} is not connected; connect it first before publishing findings`,
    );
  }

  let currentFinding = detail.finding;
  const { token, isAppInstalled } = await resolveGithubTokenForRepo(
    env,
    detail.finding.repo,
    connected.installationId,
  );
  const mode: "auto" | "issue" | "pr" | "ghsa" =
    opts.mode === "issue" || opts.mode === "pr" || opts.mode === "ghsa" ? opts.mode : "auto";
  const result = await publishFindingToGithub({
    token,
    finding: currentFinding,
    reproPatch: detail.repro_patch,
    fixPatch: detail.fix_patch,
    reportMd: detail.report_md,
    baseBranch: opts.baseBranch?.trim() || "main",
    mode,
    openIssueFirst: opts.openIssueFirst ?? isAppInstalled,
    draftPr: opts.draft !== false,
    portalClaimUrl: opts.portalClaimUrl,
    dedupSearch: true,
    onIssueCreated: async (issue) => {
      const saved = await storage.updateFinding(id, { githubIssueUrl: issue.url });
      if (saved) {
        currentFinding = saved;
        publish({ type: "finding:updated", finding: saved });
      }
    },
  });

  const updated = await storage.updateFinding(id, {
    ...(result.prUrl ? { status: "pr_opened", prUrl: result.prUrl } : {}),
    ...(result.issueUrl ? { githubIssueUrl: result.issueUrl } : {}),
    ...(result.prNumber ? { githubPrNumber: result.prNumber } : {}),
    ...(result.ghsaId ? { ghsaId: result.ghsaId } : {}),
    ...(result.ghsaUrl ? { ghsaUrl: result.ghsaUrl } : {}),
    disclosureState:
      result.route === "private_advisory"
        ? "ghsa_draft"
        : result.route === "public_issue"
          ? currentFinding.prUrl || result.prUrl
            ? "pr_opened"
            : "issue_opened"
          : "pr_opened",
  });
  if (updated) publish({ type: "finding:updated", finding: updated });
  const finalFinding = updated ?? currentFinding;
  if (finalFinding.campaignId) {
    const campaign = await storage.getCampaign(finalFinding.campaignId).catch(() => null);
    if (campaign) {
      await archiveFindingPublicationToR2(
        campaignLogsArchiveBucket(env),
        campaign,
        finalFinding as unknown as Record<string, unknown>,
      );
    }
  }
  return {
    finding: finalFinding,
    published: result,
    eligibility,
    issue_eligibility: issueEligibility,
  };
}

const GITHUB_SHA_RE = /^[0-9a-fA-F]{7,40}$/;

async function refreshR2ArtifactTtlIfNeeded(
  env: Env,
  storage: SpockStorage,
  hash: string,
): Promise<void> {
  if (!env.SNAPSHOTS) return;
  const meta = await storage.getArtifactMeta(hash);
  if (!meta || meta.storage !== "r2" || !meta.r2Key) return;
  const remainingMs = typeof meta.expiresAt === "number" ? meta.expiresAt - Date.now() : 0;
  if (remainingMs >= DEFAULT_ARTIFACT_TTL_MS / 2) return;
  const obj = await env.SNAPSHOTS.get(meta.r2Key);
  if (!obj) return;
  const newExpiresAtIso = new Date(Date.now() + DEFAULT_ARTIFACT_TTL_MS).toISOString();
  await env.SNAPSHOTS.put(meta.r2Key, obj.body, {
    sha256: hash,
    customMetadata: {
      ...(obj.customMetadata ?? {}),
      kind: meta.kind,
      name: meta.name,
      expiresAt: newExpiresAtIso,
    },
  });
  await storage.refreshArtifactR2MetaTtl(hash, DEFAULT_ARTIFACT_TTL_MS);
}

async function storeArtifactBytes(
  env: Env,
  storage: SpockStorage,
  opts: { kind: string; name: string; bytes: Uint8Array; preferR2?: boolean },
): Promise<{ artifact_hash: string; sha256: string; size: number; existed: boolean; storage: string }> {
  if (opts.bytes.byteLength > MAX_ARTIFACT_BYTES) {
    throw new Error(`artifact exceeds max size (${MAX_ARTIFACT_BYTES} bytes)`);
  }
  const hash = await sha256Hex(opts.bytes);
  if (await storage.hasArtifact(hash)) {
    const meta = await storage.getArtifactMeta(hash);
    await refreshR2ArtifactTtlIfNeeded(env, storage, hash).catch(() => undefined);
    return {
      artifact_hash: hash,
      sha256: hash,
      size: meta?.size ?? opts.bytes.byteLength,
      existed: true,
      storage: meta?.storage ?? "keystonedb",
    };
  }
  if (env.SNAPSHOTS && (opts.preferR2 || opts.bytes.byteLength > R2_ARTIFACT_THRESHOLD_BYTES)) {
    const r2Key = `artifacts/${hash}`;
    const expiresAtIso = new Date(Date.now() + DEFAULT_ARTIFACT_TTL_MS).toISOString();
    const putObj = await env.SNAPSHOTS.put(r2Key, opts.bytes, {
      sha256: hash,
      customMetadata: { kind: opts.kind, name: opts.name, expiresAt: expiresAtIso },
    });
    if (!putObj) throw new Error("failed writing artifact to R2");
    await storage.putArtifactR2Meta(
      hash,
      opts.kind,
      opts.name,
      putObj.size,
      r2Key,
      DEFAULT_ARTIFACT_TTL_MS,
    );
    return {
      artifact_hash: hash,
      sha256: hash,
      size: putObj.size,
      existed: false,
      storage: "r2",
    };
  }
  await storage.putArtifact(hash, opts.kind, opts.name, opts.bytes);
  return {
    artifact_hash: hash,
    sha256: hash,
    size: opts.bytes.byteLength,
    existed: false,
    storage: "keystonedb",
  };
}

/**
 * Worker-side GitHub source auto-staging: the pinned tarball is fetched by the Worker (with any
 * GitHub token) so tokens never enter containers, and airgapped (`enableInternet: false`)
 * sandboxes can still verify public GitHub findings in one click.
 */
export async function stagePublicGithubRepo(
  env: Env,
  storage: SpockStorage,
  repo: string,
  baseSha: string,
  opts?: { githubToken?: string; installationId?: number; isPrivate?: boolean },
): Promise<string> {
  if (!GITHUB_REPO_RE.test(repo)) {
    throw new Error(`cannot auto-stage repo '${repo}': expected GitHub 'owner/repo'`);
  }
  if (!GITHUB_SHA_RE.test(baseSha)) {
    throw new Error(`cannot auto-stage base_sha '${baseSha}': expected 7..40 hex commit SHA`);
  }
  let authToken = opts?.githubToken?.trim() || "";
  if (!authToken) {
    try {
      const resolved = await resolveGithubTokenForRepo(env, repo, opts?.installationId);
      authToken = resolved.token;
    } catch {
      // Public fallback below if not private.
    }
  }

  // Pre-clone supply-chain vetting via GitHub API BEFORE downloading or extracting any untrusted tarball.
  // Fail closed: if vetting throws/is unavailable, refuse to stage untrusted public code.
  if (!opts?.isPrivate) {
    let vetting: Awaited<ReturnType<typeof vetPublicGithubRepo>>;
    try {
      vetting = await vetPublicGithubRepo(repo, baseSha, {
        githubToken: authToken || undefined,
      });
    } catch (err) {
      const reason = err instanceof Error ? err.message : String(err);
      throw new HttpStatusError(
        503,
        `supply-chain vetting unavailable for ${repo}@${baseSha.slice(0, 12)}: ${reason}`,
      );
    }
    if (!vetting.safe) {
      const summary = vetting.flags
        .filter((f) => f.severity === "high")
        .map((f) => `${f.file}: ${f.reason}`)
        .join("; ");
      throw new Error(`supply-chain vetting blocked ${repo}@${baseSha.slice(0, 12)}: ${summary}`);
    }
  }

  let resp: Response | null = null;
  if (authToken) {
    resp = await fetch(`https://api.github.com/repos/${repo}/tarball/${baseSha}`, {
      redirect: "follow",
      headers: {
        accept: "application/vnd.github+json",
        authorization: `Bearer ${authToken}`,
        "user-agent": `spock-cloud-verifier/${CLOUD_UA_VERSION}`,
        "x-github-api-version": "2022-11-28",
      },
      signal: AbortSignal.timeout(30_000),
    });
  }
  if ((!resp || !resp.ok) && !opts?.isPrivate) {
    const url = `https://codeload.github.com/${repo}/tar.gz/${baseSha}`;
    resp = await fetch(url, {
      redirect: "follow",
      headers: { "user-agent": `spock-cloud-verifier/${CLOUD_UA_VERSION}` },
      signal: AbortSignal.timeout(30_000),
    });
  }
  if (!resp || !resp.ok) {
    const status = resp?.status ?? 401;
    throw new Error(`failed to auto-stage GitHub tarball ${repo}@${baseSha.slice(0, 12)} (HTTP ${status})`);
  }
  const bytes = await readBoundedBytes(resp, MAX_ARTIFACT_BYTES);
  const saved = await storeArtifactBytes(env, storage, {
    kind: "repo-tar",
    name: `${repo.replace("/", "-")}-${baseSha.slice(0, 12)}.tar.gz`,
    bytes,
    preferR2: true,
  });
  return saved.artifact_hash;
}

async function verifyFindingService(
  env: Env,
  storage: SpockStorage,
  publish: (ev: CloudEvent) => void,
  id: string,
  opts: {
    instanceType?: string;
    repoArtifactHash?: string;
    vendorArtifactHash?: string;
    /** Opt-in airgapped verification; can only tighten, never loosen, the finding's own mode. */
    airgapped?: boolean;
  },
): Promise<{ finding: FindingRecord; verified: boolean; verifier_log: string }> {
  const existing = await storage.getFinding(id);
  if (!existing) throw new Error(`finding not found: ${id}`);
  if (!env.SNAPSHOTS) throw new Error("SNAPSHOTS R2 bucket is not bound");
  if (!env.VERIFIER_SANDBOX) throw new Error("VERIFIER_SANDBOX Durable Object is not bound");

  let repoHash = opts.repoArtifactHash ?? existing.repoArtifactHash;
  const vendorHash = opts.vendorArtifactHash ?? existing.vendorArtifactHash;
  if (!repoHash && existing.visibility === "public") {
    repoHash = await stagePublicGithubRepo(env, storage, existing.repo, existing.baseSha);
  }
  if (!repoHash) {
    throw new Error("finding has no repo_artifact_hash; upload repo tar via spock_cloud_artifact_upload or /v1/artifacts and pass repo_artifact_hash");
  }
  if (!(await storage.hasArtifact(repoHash))) {
    throw new Error(`repo_artifact_hash ${repoHash} missing from artifact store`);
  }
  if (vendorHash && !(await storage.hasArtifact(vendorHash))) {
    throw new Error(`vendor_artifact_hash ${vendorHash} missing from artifact store`);
  }

  const [r1, r2] = await Promise.all([
    env.SNAPSHOTS.get(`${existing.r2Prefix}/01-repro.patch`),
    env.SNAPSHOTS.get(`${existing.r2Prefix}/02-fix.patch`),
  ]);
  const reproPatch = r1 ? await r1.text() : "";
  const fixPatch = r2 ? await r2.text() : "";

  const policy = validateTwoCommitPatches(
    reproPatch,
    fixPatch,
    existing.reproCmd,
    existing.suiteCmd,
    existing.lintCmd,
    existing.dstVerifyCmd,
  );
  if (!policy.ok) {
    const rejected = await storage.updateFinding(id, {
      status: "rejected",
      rejectionReason: policy.reason,
    });
    if (rejected) publish({ type: "finding:updated", finding: rejected });
    return { finding: rejected ?? existing, verified: false, verifier_log: policy.reason };
  }

  const runnerCfg = await storage.getRunnerConfig();
  const effectiveInstanceType = parseInstanceTypeOrThrow(
    opts.instanceType,
    runnerCfg.defaultInstanceType === "lite" || runnerCfg.defaultInstanceType === "basic"
      ? "standard-2"
      : runnerCfg.defaultInstanceType,
    VALID_INSTANCE_TYPES,
  );

  const verifying = await storage.updateFinding(id, {
    status: "verifying",
    repoArtifactHash: repoHash,
    ...(vendorHash ? { vendorArtifactHash: vendorHash } : {}),
  });
  if (verifying) publish({ type: "finding:updated", finding: verifying });

  const airgapped = parseAirgapped(opts.airgapped) || existing.airgapped === true;
  const stub = env.VERIFIER_SANDBOX.getByName(
    verifierSandboxName(effectiveInstanceType, repoHash, airgapped),
  );
  let res: Response;
  try {
    res = await stub.fetch("http://verifier/internal/verify", {
      method: "POST",
      headers: { "content-type": "application/json" },
      signal: AbortSignal.timeout(6 * 60 * 1000),
      body: JSON.stringify({
        repo_artifact_hash: repoHash,
        vendor_artifact_hash: vendorHash ?? null,
        base_sha: existing.baseSha,
        bug_slug: existing.bugSlug,
        title: existing.title,
        repro_patch: reproPatch,
        fix_patch: fixPatch,
        repro_cmd: existing.reproCmd,
        suite_cmd: existing.suiteCmd ?? null,
        lint_cmd: existing.lintCmd ?? null,
        dst_verify_cmd: existing.dstVerifyCmd ?? null,
        instance_type: effectiveInstanceType,
        airgapped,
      }),
    });
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    const failed = await storage.updateFinding(id, {
      status: "rejected",
      rejectionReason: `verifier invocation failed: ${msg.slice(0, 400)}`,
    });
    if (failed) publish({ type: "finding:updated", finding: failed });
    return { finding: failed ?? existing, verified: false, verifier_log: msg };
  }
  if (!res.ok) {
    const errText = await res.text();
    const failed = await storage.updateFinding(id, {
      status: "rejected",
      rejectionReason: `verifier container error (${res.status}): ${errText.slice(0, 400)}`,
    });
    if (failed) publish({ type: "finding:updated", finding: failed });
    return { finding: failed ?? existing, verified: false, verifier_log: errText };
  }

  const out = (await res.json()) as {
    verified: boolean;
    rejection_reason?: string;
    repro_exit_code?: number;
    fix_exit_code?: number;
    suite_exit_code?: number;
    lint_exit_code?: number;
    dst_verify_exit_code?: number;
    duration_ms?: number;
    verifier_log?: string;
    bundle_base64?: string;
  };
  let verifierLog = out.verifier_log ?? "";
  let hasBundle = false;
  let artifactRepo = existing.artifactRepo;
  let artifactRemote = existing.artifactRemote;
  if (out.verified && out.bundle_base64) {
    const bundleBytes = base64ToBytes(out.bundle_base64);
    await env.SNAPSHOTS.put(`${existing.r2Prefix}/branch.bundle`, bundleBytes, {
      httpMetadata: { contentType: "application/octet-stream" },
    });
    hasBundle = true;
    if (env.FINDING_REPOS) {
      try {
        const pushed = await pushFindingBundleToArtifacts(env.FINDING_REPOS, existing, bundleBytes);
        artifactRepo = pushed.repoName;
        artifactRemote = pushed.remote;
        verifierLog = `${verifierLog}\n\n=== ARTIFACTS: published spock-findings/${pushed.repoName} (${pushed.remote}) ===`.trim();
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        verifierLog = `${verifierLog}\n\n=== ARTIFACTS WARNING: failed to publish repo: ${msg} ===`.trim();
      }
    }
  }
  await env.SNAPSHOTS.put(`${existing.r2Prefix}/verifier.log`, verifierLog, {
    httpMetadata: { contentType: "text/plain; charset=utf-8" },
  });

  const updated = await storage.updateFinding(id, {
    status: out.verified ? "verified" : "rejected",
    ...(out.rejection_reason ? { rejectionReason: out.rejection_reason } : { rejectionReason: undefined }),
    ...(out.duration_ms !== undefined ? { verifierDurationMs: out.duration_ms } : {}),
    ...(out.repro_exit_code !== undefined ? { reproExitCode: out.repro_exit_code } : {}),
    ...(out.fix_exit_code !== undefined ? { fixExitCode: out.fix_exit_code } : {}),
    ...(out.suite_exit_code !== undefined ? { suiteExitCode: out.suite_exit_code } : {}),
    ...(out.lint_exit_code !== undefined ? { lintExitCode: out.lint_exit_code } : {}),
    ...(out.dst_verify_exit_code !== undefined ? { dstVerifyExitCode: out.dst_verify_exit_code } : {}),
    ...(artifactRepo ? { artifactRepo } : {}),
    ...(artifactRemote ? { artifactRemote } : {}),
    hasBundle,
    ...(out.verified ? { verifiedAt: Date.now() } : {}),
  });
  let finalFinding = updated ?? existing;
  publish({ type: "finding:updated", finding: finalFinding });
  if (out.verified && env.AI) {
    try {
      const triaged = await runFindingSecurityTriageService(env, storage, publish, finalFinding.id);
      if (triaged?.finding) finalFinding = triaged.finding;
    } catch {
      // Never block verification on advisory triage errors.
    }
  }
  return { finding: finalFinding, verified: out.verified, verifier_log: verifierLog };
}

async function runFindingSecurityTriageService(
  env: Env,
  storage: SpockStorage,
  publish: (event: CloudEvent) => void,
  id: string,
): Promise<{ finding: FindingRecord; security_triage: NonNullable<FindingRecord["securityTriage"]> } | null> {
  if (!env.AI) {
    throw new Error("Workers AI binding (AI) is not configured for Clef-2 security triage");
  }
  const detail = await getFindingDetailService(env, storage, id);
  if (!detail) return null;
  const f = detail.finding;
  const triage = await runClefSecurityTriage(env.AI, {
    repo: f.repo,
    ecosystem: f.ecosystem,
    visibility: f.visibility,
    title: f.title,
    bugSlug: f.bugSlug,
    severity: f.severity,
    reproFiles: f.reproFiles,
    fixFiles: f.fixFiles,
    reportMd: detail.report_md,
    reproPatch: detail.repro_patch,
    fixPatch: detail.fix_patch,
  });
  const mergedTags = triage.tags.length > 0 ? triage.tags : (f.tags ?? []);
  const updated =
    (await storage.updateFinding(id, {
      securityTriage: triage,
      ...(mergedTags.length > 0 ? { tags: mergedTags } : {}),
    })) ?? f;
  publish({ type: "finding:updated", finding: updated });
  if (
    updated.status === "verified" &&
    !updated.prUrl &&
    !updated.githubIssueUrl &&
    !triage.error &&
    !triage.isSecurityConcern &&
    triage.disclosurePath === "public_pr"
  ) {
    try {
      const connected = await storage.getConnectedRepo(updated.repo);
      if (connected?.connected && connected.allowAutoPr) {
        const out = await publishFindingService(env, storage, publish, updated.id, {
          mode: "auto",
          draft: connected.prAsDraft !== false,
        });
        return { finding: out.finding, security_triage: triage };
      }
    } catch {
      // Auto-publish is best-effort; manual publish remains available with the real error.
    }
  }
  return { finding: updated, security_triage: triage };
}

// Campaigns REST routes (`/v1/campaigns*` + `/api/campaigns*`)
async function handleListCampaigns(c: AppContext) {
  const limit = Math.min(100, Math.max(1, Number(c.req.query("limit") ?? "50") || 50));
  const campaigns = await c.get("storage").listCampaigns(limit);
  return c.json({ campaigns });
}
async function handleCreateCampaign(c: AppContext) {
  if (!isAdmin(c.get("identity"), c.env)) {
    return c.json({ error: "campaigns can only be started by admins" }, 403);
  }
  let body: {
    repo?: string;
    base_sha?: string;
    visibility?: string;
    ecosystem?: string;
    duration_ms?: number;
    budget_usd?: number | null;
    max_tokens_total?: number | null;
    notes?: string;
    attributed_to?: string;
    start_now?: boolean;
    model?: string;
    gateway_id?: string;
    reasoning_effort?: ReasoningEffort;
    temperature?: number | null;
    top_p?: number | null;
    max_tokens?: number;
    max_iterations?: number;
    repo_artifact_hash?: string;
    vendor_artifact_hash?: string;
    airgapped?: boolean;
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const repo = typeof body.repo === "string" ? body.repo.trim() : "";
  const baseSha = typeof body.base_sha === "string" ? body.base_sha.trim() : "";
  if (!repo || !baseSha) {
    return c.json({ error: "repo and base_sha are required" }, 400);
  }
  const storage = c.get("storage");
  const publish = c.get("publish");
  const defaults = await storage.getCampaignDefaults();
  const effectiveDurationMs =
    typeof body.duration_ms === "number" ? body.duration_ms : defaults.durationMs;
  const effectiveBudgetUsd =
    "budget_usd" in body ? (body.budget_usd ?? null) : defaults.budgetUsd;
  const effectiveMaxTokensTotal =
    "max_tokens_total" in body ? (body.max_tokens_total ?? null) : defaults.maxTokensTotal;
  if (effectiveBudgetUsd === null && effectiveMaxTokensTotal === null) {
    return c.json(
      { error: "campaigns require a time limit plus either budget_usd or max_tokens_total" },
      400,
    );
  }
  const starter = c.get("identity").user;
  const attributedTo =
    typeof body.attributed_to === "string" && body.attributed_to.trim()
      ? body.attributed_to.trim().slice(0, 160)
      : starter;
  const campaign = await storage.createCampaign({
    id: crypto.randomUUID(),
    repo,
    baseSha,
    visibility: body.visibility === "private" ? "private" : "public",
    ecosystem: typeof body.ecosystem === "string" ? body.ecosystem.trim() : undefined,
    durationMs: effectiveDurationMs,
    ...(effectiveBudgetUsd !== null ? { budgetUsd: effectiveBudgetUsd } : {}),
    notes: typeof body.notes === "string" ? body.notes.slice(0, 1000) : undefined,
    user: starter,
    startedBy: starter,
    attributedTo,
    airgapped: parseAirgapped(body.airgapped),
  });
  publish({ type: "campaign:created", campaign });
  if (body.start_now) {
    try {
      const started = await startCampaignService(c.env, storage, publish, campaign.id, {
        model: body.model,
        gatewayId: body.gateway_id,
        reasoningEffort: body.reasoning_effort,
        temperature: "temperature" in body ? body.temperature : undefined,
        topP: "top_p" in body ? body.top_p : undefined,
        maxTokens: body.max_tokens,
        budgetUsd: effectiveBudgetUsd,
        maxTokensTotal: effectiveMaxTokensTotal,
        durationMs: effectiveDurationMs,
        maxIterations: body.max_iterations,
        repoArtifactHash: body.repo_artifact_hash,
        vendorArtifactHash: body.vendor_artifact_hash,
      });
      return c.json(started, 201);
    } catch (err) {
      const status = err instanceof HttpStatusError ? err.status : 400;
      return c.json(
        { campaign, error: err instanceof Error ? err.message : String(err) },
        status as 400 | 409 | 429,
      );
    }
  }
  return c.json({ campaign }, 201);
}
async function handleGetCampaign(c: AppContext) {
  const id = c.req.param("id") ?? "";
  const campaign = await c.get("storage").getCampaign(id);
  if (!campaign) return c.json({ error: "campaign not found" }, 404);
  const findings = await c.get("storage").listFindings({ campaignId: id, limit: 100 });
  let agent: CampaignAgentState | null = null;
  if (c.env.CAMPAIGN_AGENT) {
    const statusResp = await c.env.CAMPAIGN_AGENT.getByName(id)
      .fetch("http://campaign/status")
      .catch(() => null);
    if (statusResp?.ok) {
      const s = (await statusResp.json().catch(() => null)) as {
        state?: CampaignAgentState;
      } | null;
      agent = s?.state ?? null;
    }
  }
  const logsOut = await getCampaignLogsService(c.env, id, 150, 0, campaign);
  const logs = logsOut.logs;
  return c.json({ campaign, findings, agent, logs });
}
async function handlePatchCampaign(c: AppContext) {
  const id = c.req.param("id") ?? "";
  let body: { status?: CampaignStatus; notes?: string; attributed_to?: string };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const updated = await c.get("storage").updateCampaign(id, {
    ...(body.status ? { status: body.status } : {}),
    ...(typeof body.notes === "string" ? { notes: body.notes } : {}),
    ...(typeof body.attributed_to === "string" && body.attributed_to.trim()
      ? { attributedTo: body.attributed_to.trim().slice(0, 160) }
      : {}),
  });
  if (!updated) return c.json({ error: "campaign not found" }, 404);
  c.get("publish")({ type: "campaign:updated", campaign: updated });
  return c.json({ campaign: updated });
}

export async function startCampaignService(
  env: Env,
  storage: SpockStorage,
  publish: (event: CloudEvent) => void,
  campaignId: string,
  opts: {
    model?: string;
    gatewayId?: string;
    reasoningEffort?: ReasoningEffort;
    temperature?: number | null;
    topP?: number | null;
    maxTokens?: number;
    budgetUsd?: number | null;
    maxTokensTotal?: number | null;
    durationMs?: number;
    repoArtifactHash?: string;
    vendorArtifactHash?: string;
    maxIterations?: number;
    nodeOwnerKey?: string;
    nodeId?: string;
    githubToken?: string;
    installationId?: number;
  } = {},
): Promise<{ campaign: Record<string, unknown>; state: CampaignAgentState }> {
  if (!env.CAMPAIGN_AGENT) {
    throw new Error("CAMPAIGN_AGENT Durable Object binding is not configured");
  }
  const [campaign, defaults, existingCampaigns, pacing] = await Promise.all([
    storage.getCampaign(campaignId),
    storage.getCampaignDefaults(),
    storage.listCampaigns(200),
    storage.getAiPacing(),
  ]);
  if (!campaign) throw new Error(`campaign not found: ${campaignId}`);

  // Prevent starting more concurrent campaigns than the inference window can sustain
  // (avoids 3021 rate-limit storms and wasted idle container time) and prevent duplicate
  // active/running campaigns for the same repository.
  const activeOthers = existingCampaigns.filter(
    (c) => (c.status === "running" || c.status === "active") && c.id !== campaignId,
  );
  const repoLower = campaign.repo.trim().toLowerCase();
  const sameRepoActive = activeOthers.find((c) => c.repo.trim().toLowerCase() === repoLower);
  if (sameRepoActive) {
    throw new HttpStatusError(
      409,
      `another campaign (${sameRepoActive.id}) is already ${sameRepoActive.status} for ${campaign.repo}; stop it before starting another`,
    );
  }
  if (activeOthers.length >= defaults.maxConcurrentCampaigns) {
    throw new HttpStatusError(
      429,
      `rate_limit: max concurrent campaigns reached (${activeOthers.length}/${defaults.maxConcurrentCampaigns} running). Pause or stop an active campaign before starting another.`,
    );
  }
  const now = Date.now();
  const initialDelayMs =
    pacing.cooldownUntilMs > now ? Math.min(180_000, pacing.cooldownUntilMs - now + 1_000) : 200;

  const effectiveDurationMs = opts.durationMs ?? campaign.durationMs ?? defaults.durationMs;
  const effectiveBudgetUsd =
    opts.budgetUsd !== undefined
      ? opts.budgetUsd
      : campaign.budgetUsd !== undefined
        ? campaign.budgetUsd
        : defaults.budgetUsd;
  const effectiveMaxTokensTotal =
    opts.maxTokensTotal !== undefined ? opts.maxTokensTotal : defaults.maxTokensTotal;
  if (effectiveBudgetUsd === null && effectiveMaxTokensTotal === null) {
    throw new Error("campaigns require a time limit plus either budget_usd or max_tokens_total");
  }

  let repoHash = opts.repoArtifactHash?.trim() || "";
  if (!repoHash) {
    if (opts.nodeOwnerKey && opts.nodeId) {
      // Campaign executes directly on the user's joined local node; no cloud tarball staging needed.
      repoHash = "local-node";
    } else if (campaign.visibility === "public" || opts.githubToken || opts.installationId) {
      repoHash = await stagePublicGithubRepo(env, storage, campaign.repo, campaign.baseSha, {
        githubToken: opts.githubToken,
        installationId: opts.installationId,
        isPrivate: campaign.visibility === "private",
      });
    } else {
      try {
        repoHash = await stagePublicGithubRepo(env, storage, campaign.repo, campaign.baseSha, {
          isPrivate: true,
        });
      } catch {
        throw new Error(
          "private campaigns require an installed spock-for-github token or repo_artifact_hash (upload source tarball via spock_cloud_artifact_upload first)",
        );
      }
    }
  }

  const stub = env.CAMPAIGN_AGENT.getByName(campaignId);
  const res = await stub.fetch("http://campaign/start", {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({
      campaignId: campaign.id,
      repo: campaign.repo,
      baseSha: campaign.baseSha,
      visibility: campaign.visibility,
      ecosystem: campaign.ecosystem ?? "python",
      repoArtifactHash: repoHash,
      ...(opts.vendorArtifactHash ? { vendorArtifactHash: opts.vendorArtifactHash } : {}),
      model: opts.model?.trim() || defaults.model,
      gatewayId: opts.gatewayId?.trim() || defaults.gatewayId,
      reasoningEffort: opts.reasoningEffort ?? defaults.reasoningEffort,
      temperature: opts.temperature !== undefined ? opts.temperature : defaults.temperature,
      topP: opts.topP !== undefined ? opts.topP : defaults.topP,
      maxTokens: opts.maxTokens ?? defaults.maxTokens,
      budgetUsd: effectiveBudgetUsd,
      maxTokensTotal: effectiveMaxTokensTotal,
      durationMs: effectiveDurationMs,
      maxIterations: opts.maxIterations ?? defaults.maxIterations,
      initialDelayMs,
      ...(campaign.notes ? { notes: campaign.notes } : {}),
      jobId: campaign.id,
      archiveDate: archiveDateFromMs(campaign.createdAt),
      user: campaign.user,
      startedBy: campaign.startedBy ?? campaign.user,
      attributedTo: campaign.attributedTo ?? campaign.startedBy ?? campaign.user,
      ...(opts.nodeOwnerKey ? { nodeOwnerKey: opts.nodeOwnerKey } : {}),
      ...(opts.nodeId ? { nodeId: opts.nodeId } : {}),
      // The campaign record is the single source of truth for the network mode.
      airgapped: campaign.airgapped === true,
    } satisfies CampaignStartInput),
  });
  const json = (await res.json()) as { state?: CampaignAgentState; error?: string };
  if (!res.ok || !json.state) {
    throw new Error(json.error ?? `CampaignAgent start failed (HTTP ${res.status})`);
  }
  const updated = (await storage.updateCampaign(campaignId, { status: "running" })) ?? campaign;
  publish({ type: "campaign:updated", campaign: updated });
  return { campaign: updated as unknown as Record<string, unknown>, state: json.state };
}

export async function controlCampaignService(
  env: Env,
  storage: SpockStorage,
  publish: (event: CloudEvent) => void,
  campaignId: string,
  action: "pause" | "resume" | "stop",
  reason?: string,
  opts?: { enforceTierForUser?: { githubUserId: number; login: string } },
): Promise<{ campaign: Record<string, unknown> | null; state: CampaignAgentState | null }> {
  const campaign = await storage.getCampaign(campaignId);
  if (!campaign) throw new Error(`campaign not found: ${campaignId}`);
  const isTerminal =
    campaign.status === "completed" ||
    campaign.status === "budget_exhausted" ||
    campaign.status === "time_expired" ||
    campaign.status === "cancelled";

  if (isTerminal) {
    return { campaign: campaign as unknown as Record<string, unknown>, state: null };
  }

  if (action === "resume") {
    const [defaults, allCampaigns] = await Promise.all([
      storage.getCampaignDefaults(),
      storage.listCampaigns(200),
    ]);
    const activeOthers = allCampaigns.filter(
      (c) => (c.status === "running" || c.status === "active") && c.id !== campaignId,
    );
    const repoLower = campaign.repo.trim().toLowerCase();
    const sameRepoRunning = activeOthers.find((c) => c.repo.trim().toLowerCase() === repoLower);
    if (sameRepoRunning) {
      throw new HttpStatusError(
        409,
        `another campaign (${sameRepoRunning.id}) is already running for ${campaign.repo}; stop it before resuming`,
      );
    }
    if (activeOthers.length >= defaults.maxConcurrentCampaigns) {
      throw new HttpStatusError(
        429,
        `rate_limit: max concurrent campaigns reached (${activeOthers.length}/${defaults.maxConcurrentCampaigns} running). Pause or stop an active campaign before resuming.`,
      );
    }
    if (opts?.enforceTierForUser) {
      const tier = await resolvePortalUserTier(env, storage, opts.enforceTierForUser);
      if (tier !== "admin") {
        const tierLimits = tierLimitsFor(tier);
        const loginLower = opts.enforceTierForUser.login.trim().toLowerCase();
        const userActiveOthers = activeOthers.filter((c) =>
          campaignBelongsToUser(c, loginLower),
        ).length;
        if (userActiveOthers >= tierLimits.maxConcurrentCampaigns) {
          throw new HttpStatusError(
            429,
            `${tierLimits.label} tier allows at most ${tierLimits.maxConcurrentCampaigns} concurrent campaign(s); stop an active campaign before resuming.`,
          );
        }
      }
    }
  }

  const applyFallbackTransition = async () => {
    if (isTerminal) {
      return { campaign: campaign as unknown as Record<string, unknown>, state: null };
    }
    if (action === "pause" && campaign.status !== "running") {
      return { campaign: campaign as unknown as Record<string, unknown>, state: null };
    }
    if (action === "resume" && campaign.status !== "paused") {
      return { campaign: campaign as unknown as Record<string, unknown>, state: null };
    }
    const nextStatus: CampaignStatus =
      action === "pause" ? "paused" : action === "resume" ? "running" : "cancelled";
    const updated = await storage.updateCampaign(campaignId, { status: nextStatus });
    if (updated) publish({ type: "campaign:updated", campaign: updated });
    return { campaign: (updated ?? campaign) as unknown as Record<string, unknown>, state: null };
  };
  if (!env.CAMPAIGN_AGENT) {
    return applyFallbackTransition();
  }
  const stub = env.CAMPAIGN_AGENT.getByName(campaignId);
  const res = await stub.fetch(`http://campaign/${action}`, {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify(reason ? { reason } : {}),
  });
  if (res.status === 404) {
    return applyFallbackTransition();
  }
  const json = (await res.json()) as { state?: CampaignAgentState; error?: string };
  if (!res.ok) throw new Error(json.error ?? `CampaignAgent ${action} failed (HTTP ${res.status})`);
  const updated = json.state
    ? await storage.updateCampaign(campaignId, {
        status: json.state.status,
        spentUsd: json.state.spentUsd,
      })
    : campaign;
  if (updated) publish({ type: "campaign:updated", campaign: updated });
  return {
    campaign: (updated ?? campaign) as unknown as Record<string, unknown>,
    state: json.state ?? null,
  };
}

async function getCampaignStatusService(
  env: Env,
  storage: SpockStorage,
  campaignId: string,
): Promise<{ campaign: Record<string, unknown>; state: CampaignAgentState | null; findings: FindingRecord[] } | null> {
  const campaign = await storage.getCampaign(campaignId);
  if (!campaign) return null;
  const findings = await storage.listFindings({ campaignId, limit: 100 });
  let state: CampaignAgentState | null = null;
  if (env.CAMPAIGN_AGENT) {
    const res = await env.CAMPAIGN_AGENT.getByName(campaignId).fetch("http://campaign/status");
    if (res.ok) {
      const json = (await res.json()) as { state?: CampaignAgentState };
      state = json.state ?? null;
    }
  }
  return { campaign: campaign as unknown as Record<string, unknown>, state, findings };
}

type CampaignLogsReadOpts = {
  includeArchive?: boolean;
  object?: string;
};

function campaignLogsArchiveBucket(env: Env): CampaignLogsBucket | null {
  const bucket = env.CAMPAIGN_LOGS ?? env.SNAPSHOTS;
  return bucket ? (bucket as unknown as CampaignLogsBucket) : null;
}

function archiveIdentityForCampaign(campaign: CampaignRecord) {
  return campaignArchiveIdentity({
    campaignId: campaign.id,
    user: campaign.user,
    startedBy: campaign.startedBy,
    attributedTo: campaign.attributedTo,
    repo: campaign.repo,
    date: archiveDateFromMs(campaign.createdAt),
  });
}

function canReadCampaignLogs(
  identity: AuthIdentity | undefined,
  campaign: CampaignRecord,
): boolean {
  if (!identity) return false;
  if (identity.scope !== "user" || identity.isAdmin === true) return true;
  const allowed = new Set((identity.allowedRepos ?? []).map((r) => r.trim().toLowerCase()));
  if (allowed.has(campaign.repo.trim().toLowerCase())) return true;
  return campaign.user === identity.user;
}

export async function getCampaignLogsService(
  env: Env,
  campaignId: string,
  limit = 150,
  afterSeq = 0,
  campaign?: CampaignRecord | null,
  opts?: CampaignLogsReadOpts,
): Promise<Record<string, unknown> & { logs: CampaignLogEntry[] }> {
  const bucket = campaignLogsArchiveBucket(env);
  const identity = campaign ? archiveIdentityForCampaign(campaign) : null;
  if (bucket && identity) {
    try {
      if (opts?.object) {
        const obj = await readCampaignArchiveObject(bucket, identity, opts.object);
        return {
          logs: [],
          source: "r2",
          ...(obj
            ? { object: obj }
            : { object: null, error: `archive object not found: ${opts.object}` }),
        };
      }
      const archived = await readCampaignLogsFromArchive(bucket, identity, limit, afterSeq);
      if (archived) {
        const extra: Record<string, unknown> = {};
        if (opts?.includeArchive) {
          const [manifest, objects] = await Promise.all([
            readCampaignArchiveManifest(bucket, identity),
            listCampaignArchiveObjects(bucket, identity),
          ]);
          extra.archive = {
            prefix: campaignArchiveKeys(identity).prefix,
            manifest,
            objects,
            download_url_template: `/v1/campaigns/${encodeURIComponent(campaignId)}/logs/download?object=<relative_key>`,
          };
        }
        return {
          logs: archived.logs,
          source: archived.source,
          ...(archived.manifest ? { manifest: archived.manifest } : {}),
          ...extra,
        };
      }
    } catch {
      // Fall back to live DO logs below.
    }
  }
  if (!env.CAMPAIGN_AGENT) return { logs: [], source: "none" };
  const qs = new URLSearchParams({
    limit: String(Math.min(400, Math.max(1, limit))),
  });
  if (afterSeq > 0) qs.set("after_seq", String(Math.floor(afterSeq)));
  const res = await env.CAMPAIGN_AGENT.getByName(campaignId).fetch(
    `http://campaign/logs?${qs.toString()}`,
  );
  if (!res.ok) return { logs: [], source: "none" };
  const live = (await res.json()) as { logs?: CampaignLogEntry[] };
  return { logs: Array.isArray(live.logs) ? live.logs : [], source: "live" };
}

async function handleStartCampaign(c: AppContext) {
  if (!isAdmin(c.get("identity"), c.env)) {
    return c.json({ error: "campaigns can only be started by admins" }, 403);
  }
  const id = c.req.param("id") ?? "";
  let body: {
    model?: string;
    gateway_id?: string;
    reasoning_effort?: ReasoningEffort;
    temperature?: number | null;
    top_p?: number | null;
    max_tokens?: number;
    budget_usd?: number | null;
    max_tokens_total?: number | null;
    duration_ms?: number;
    repo_artifact_hash?: string;
    vendor_artifact_hash?: string;
    max_iterations?: number;
  } = {};
  try {
    const txt = await c.req.text();
    if (txt.trim()) body = JSON.parse(txt);
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  try {
    const out = await startCampaignService(c.env, c.get("storage"), c.get("publish"), id, {
      model: body.model,
      gatewayId: body.gateway_id,
      reasoningEffort: body.reasoning_effort,
      temperature: "temperature" in body ? body.temperature : undefined,
      topP: "top_p" in body ? body.top_p : undefined,
      maxTokens: body.max_tokens,
      budgetUsd: "budget_usd" in body ? body.budget_usd : undefined,
      maxTokensTotal: "max_tokens_total" in body ? body.max_tokens_total : undefined,
      durationMs: body.duration_ms,
      repoArtifactHash: body.repo_artifact_hash,
      vendorArtifactHash: body.vendor_artifact_hash,
      maxIterations: body.max_iterations,
    });
    return c.json(out);
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    const status =
      err instanceof HttpStatusError
        ? err.status
        : msg.startsWith("campaign not found")
          ? 404
          : msg.startsWith("rate_limit:")
            ? 429
            : 400;
    return c.json({ error: msg }, status as 400 | 404 | 409 | 429 | 503);
  }
}

function makeCampaignControlHandler(action: "pause" | "resume" | "stop") {
  return async (c: AppContext) => {
    const id = c.req.param("id") ?? "";
    let reason: string | undefined;
    try {
      const txt = await c.req.text();
      if (txt.trim()) {
        const parsed = JSON.parse(txt) as { reason?: string };
        if (typeof parsed.reason === "string") reason = parsed.reason;
      }
    } catch {
      // optional
    }
    try {
      const out = await controlCampaignService(
        c.env,
        c.get("storage"),
        c.get("publish"),
        id,
        action,
        reason,
      );
      return c.json(out);
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      const status =
        err instanceof HttpStatusError
          ? err.status
          : msg.startsWith("campaign not found")
            ? 404
            : 400;
      return c.json({ error: msg }, status as 400 | 404 | 409 | 429 | 503);
    }
  };
}

async function handleGetCampaignStatus(c: AppContext) {
  const id = c.req.param("id") ?? "";
  const out = await getCampaignStatusService(c.env, c.get("storage"), id);
  if (!out) return c.json({ error: "campaign not found" }, 404);
  return c.json(out);
}

async function handleGetCampaignLogs(c: AppContext) {
  const id = c.req.param("id") ?? "";
  const storage = c.get("storage");
  const campaign = await storage.getCampaign(id);
  if (!campaign) return c.json({ error: "campaign not found" }, 404);
  if (!canReadCampaignLogs(c.get("identity"), campaign)) {
    return c.json({ error: "campaign not found" }, 404);
  }
  const limit = Math.min(400, Math.max(1, Number(c.req.query("limit") ?? "150") || 150));
  const afterSeq = Math.max(0, Number(c.req.query("after_seq") ?? "0") || 0);
  const includeArchive =
    c.req.query("include_archive") === "1" || c.req.query("include_archive") === "true";
  const out = await getCampaignLogsService(c.env, id, limit, afterSeq, campaign, {
    includeArchive,
  });
  return c.json(out);
}

async function handleGetCampaignArchive(c: AppContext) {
  const id = c.req.param("id") ?? "";
  const storage = c.get("storage");
  const campaign = await storage.getCampaign(id);
  if (!campaign) return c.json({ error: "campaign not found" }, 404);
  if (!canReadCampaignLogs(c.get("identity"), campaign)) {
    return c.json({ error: "campaign not found" }, 404);
  }
  const identity = archiveIdentityForCampaign(campaign);
  const keys = campaignArchiveKeys(identity);
  const bucket = campaignLogsArchiveBucket(c.env);
  if (!bucket) {
    return c.json({
      campaign_id: id,
      source: "none",
      prefix: keys.prefix,
      manifest: null,
      objects: [],
    });
  }
  const [manifest, objects] = await Promise.all([
    readCampaignArchiveManifest(bucket, identity),
    listCampaignArchiveObjects(bucket, identity),
  ]);
  return c.json({
    campaign_id: id,
    source: manifest ? "r2" : "none",
    prefix: keys.prefix,
    manifest,
    objects,
    download_url_template: `/v1/campaigns/${encodeURIComponent(id)}/logs/download?object=<relative_key>`,
  });
}

async function handleDownloadCampaignArchiveObject(c: AppContext) {
  const id = c.req.param("id") ?? "";
  const storage = c.get("storage");
  const campaign = await storage.getCampaign(id);
  if (!campaign) return c.json({ error: "campaign not found" }, 404);
  if (!canReadCampaignLogs(c.get("identity"), campaign)) {
    return c.json({ error: "campaign not found" }, 404);
  }
  const relative = c.req.query("object") ?? "log.jsonl";
  const identity = archiveIdentityForCampaign(campaign);
  const key = resolveCampaignArchiveObjectKey(identity, relative);
  if (!key) return c.json({ error: "invalid archive object" }, 400);
  const bucket = campaignLogsArchiveBucket(c.env);
  if (!bucket) return c.json({ error: "campaign log archive is not configured" }, 404);
  const obj = await bucket.get(key).catch(() => null);
  if (!obj) return c.json({ error: "archive object not found" }, 404);
  const contentType = relative.endsWith(".jsonl")
    ? "application/x-ndjson"
    : relative.endsWith(".json")
      ? "application/json"
      : "text/plain; charset=utf-8";
  const filename = `${id}-${relative.replace(/[^A-Za-z0-9._-]/g, "_")}`;
  const headers = new Headers({
    "content-type": contentType,
    "content-disposition": `attachment; filename="${filename}"`,
  });
  const body = obj.body ?? (await obj.text());
  return new Response(body, { status: 200, headers });
}

app.get("/v1/campaigns", handleListCampaigns);
app.post("/v1/campaigns", handleCreateCampaign);
app.get("/v1/campaigns/:id", handleGetCampaign);
app.patch("/v1/campaigns/:id", handlePatchCampaign);
app.post("/v1/campaigns/:id/start", handleStartCampaign);
app.post("/v1/campaigns/:id/pause", makeCampaignControlHandler("pause"));
app.post("/v1/campaigns/:id/resume", makeCampaignControlHandler("resume"));
app.post("/v1/campaigns/:id/stop", makeCampaignControlHandler("stop"));
app.get("/v1/campaigns/:id/status", handleGetCampaignStatus);
app.get("/v1/campaigns/:id/logs/archive", handleGetCampaignArchive);
app.get("/v1/campaigns/:id/logs/download", handleDownloadCampaignArchiveObject);
app.get("/v1/campaigns/:id/logs", handleGetCampaignLogs);
app.get("/api/campaigns", handleListCampaigns);
app.post("/api/campaigns", handleCreateCampaign);
app.get("/api/campaigns/:id", handleGetCampaign);
app.patch("/api/campaigns/:id", handlePatchCampaign);
app.post("/api/campaigns/:id/start", handleStartCampaign);
app.post("/api/campaigns/:id/pause", makeCampaignControlHandler("pause"));
app.post("/api/campaigns/:id/resume", makeCampaignControlHandler("resume"));
app.post("/api/campaigns/:id/stop", makeCampaignControlHandler("stop"));
app.get("/api/campaigns/:id/status", handleGetCampaignStatus);
app.get("/api/campaigns/:id/logs/archive", handleGetCampaignArchive);
app.get("/api/campaigns/:id/logs/download", handleDownloadCampaignArchiveObject);
app.get("/api/campaigns/:id/logs", handleGetCampaignLogs);

// Findings REST routes (`/v1/findings*` + `/api/findings*`)
async function handleListFindings(c: AppContext) {
  const storage = c.get("storage");
  const reaped = await storage.reapStaleVerifyingFindings().catch(() => []);
  for (const f of reaped) c.get("publish")({ type: "finding:updated", finding: f });
  const status = (c.req.query("status") || undefined) as FindingStatus | undefined;
  const repo = c.req.query("repo") || undefined;
  const campaignId = c.req.query("campaign_id") || undefined;
  const limit = Math.min(200, Math.max(1, Number(c.req.query("limit") ?? "50") || 50));
  const findings = await storage.listFindings({ status, repo, campaignId, limit });
  return c.json({ findings });
}
async function handleCreateFinding(c: AppContext) {
  let body: McpFindingSubmitInput;
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  try {
    const out = await submitFindingService(
      c.env,
      c.get("storage"),
      c.get("identity"),
      c.get("publish"),
      body,
    );
    return c.json(out, out.deduplicated ? 200 : 201);
  } catch (err) {
    if (err instanceof HttpStatusError) {
      return c.json(
        { error: err.message },
        err.status as 400 | 401 | 403 | 404 | 409 | 413 | 502 | 503,
      );
    }
    return c.json({ error: err instanceof Error ? err.message : String(err) }, 400);
  }
}
async function handleGetFinding(c: AppContext) {
  const id = c.req.param("id") ?? "";
  if (c.req.query("download") === "bundle") {
    const f = await c.get("storage").getFinding(id);
    if (!f) return c.json({ error: "finding not found" }, 404);
    if (!f.hasBundle || !c.env.SNAPSHOTS) {
      return c.json({ error: "branch.bundle not available; verify finding first" }, 404);
    }
    const obj = await c.env.SNAPSHOTS.get(`${f.r2Prefix}/branch.bundle`);
    if (!obj) return c.json({ error: "branch.bundle missing in R2" }, 404);
    return new Response(obj.body, {
      status: 200,
      headers: {
        "content-type": "application/octet-stream",
        "content-disposition": `attachment; filename="${f.bugSlug}.bundle"`,
      },
    });
  }
  const detail = await getFindingDetailService(c.env, c.get("storage"), id);
  if (!detail) return c.json({ error: "finding not found" }, 404);
  return c.json(detail);
}
async function handleVerifyFinding(c: AppContext) {
  const id = c.req.param("id") ?? "";
  let body: {
    instance_type?: string;
    repo_artifact_hash?: string;
    vendor_artifact_hash?: string;
    airgapped?: boolean;
  } = {};
  try {
    const text = await c.req.text();
    if (text.trim()) body = JSON.parse(text);
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  try {
    const res = await verifyFindingService(c.env, c.get("storage"), c.get("publish"), id, {
      instanceType: body.instance_type,
      repoArtifactHash: body.repo_artifact_hash,
      vendorArtifactHash: body.vendor_artifact_hash,
      airgapped: parseAirgapped(body.airgapped),
    });
    return c.json(res);
  } catch (err) {
    const msg = err instanceof Error ? err.message : String(err);
    const status =
      err instanceof HttpStatusError
        ? err.status
        : msg.startsWith("finding not found")
          ? 404
          : 400;
    return c.json({ error: msg }, status as 400 | 404 | 503);
  }
}
async function handlePatchFinding(c: AppContext) {
  const id = c.req.param("id") ?? "";
  let body: {
    status?: string | null;
    summary?: string | null;
    pr_url?: string | null;
    attributed_to?: string | null;
    tags?: string[];
    disclosure_path?: "private_advisory" | "public_pr";
  };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  if (body.status !== undefined && body.status !== null) {
    if (typeof body.status !== "string" || !VALID_TRIAGE_STATUSES.has(body.status as FindingStatus)) {
      return c.json(
        { error: `invalid triage status '${body.status}'; allowed: ${Array.from(VALID_TRIAGE_STATUSES).join(", ")}` },
        400,
      );
    }
  }
  if (body.pr_url !== undefined && body.pr_url !== null) {
    if (typeof body.pr_url !== "string") {
      return c.json({ error: "pr_url must be a string" }, 400);
    }
    if (body.pr_url.trim().length > 0 && !isValidGithubPrUrl(body.pr_url)) {
      return c.json({ error: "pr_url must be an https://github.com/ URL" }, 400);
    }
  }
  const tags = Array.isArray(body.tags)
    ? body.tags
        .filter((t): t is string => typeof t === "string" && t.trim().length > 0)
        .map((t) => t.trim().toLowerCase().slice(0, 32))
        .slice(0, 8)
    : undefined;
  let securityTriagePatch: FindingRecord["securityTriage"] | undefined;
  if (body.disclosure_path === "private_advisory" || body.disclosure_path === "public_pr") {
    const existing = await c.get("storage").getFinding(id);
    if (!existing) return c.json({ error: "finding not found" }, 404);
    const prev = existing.securityTriage;
    securityTriagePatch = {
      model: prev?.model ?? "manual",
      isSecurityConcern: body.disclosure_path === "private_advisory",
      disclosurePath: body.disclosure_path,
      securityProbability: prev?.securityProbability ?? (body.disclosure_path === "private_advisory" ? 1 : 0),
      advisoryProbability: prev?.advisoryProbability ?? (body.disclosure_path === "private_advisory" ? 1 : 0),
      confidence: prev?.confidence ?? 1,
      vulnerabilityClass: prev?.vulnerabilityClass ?? "manual",
      severityScore: prev?.severityScore ?? 0,
      severityLabel: prev?.severityLabel ?? "none",
      tags: prev?.tags ?? [],
      ...(prev?.tagScores ? { tagScores: prev.tagScores } : {}),
      triagedAt: prev?.triagedAt ?? Date.now(),
      overriddenBy: c.get("identity").user,
    };
  }
  const updated = await c.get("storage").updateFinding(id, {
    ...(body.status ? { status: body.status as FindingStatus } : {}),
    ...(typeof body.summary === "string" ? { summary: body.summary.slice(0, 500) } : {}),
    ...(typeof body.pr_url === "string" ? { prUrl: body.pr_url.slice(0, 500) } : {}),
    ...(typeof body.attributed_to === "string" && body.attributed_to.trim()
      ? { attributedTo: body.attributed_to.trim().slice(0, 160) }
      : {}),
    ...(tags ? { tags } : {}),
    ...(securityTriagePatch ? { securityTriage: securityTriagePatch } : {}),
  });
  if (!updated) return c.json({ error: "finding not found" }, 404);
  c.get("publish")({ type: "finding:updated", finding: updated });
  return c.json({ finding: updated });
}

async function handleSecurityTriageFinding(c: AppContext) {
  const id = c.req.param("id") ?? "";
  try {
    const out = await runFindingSecurityTriageService(
      c.env,
      c.get("storage"),
      c.get("publish"),
      id,
    );
    if (!out) return c.json({ error: "finding not found" }, 404);
    return c.json(out);
  } catch (err) {
    return c.json({ error: err instanceof Error ? err.message : String(err) }, 500);
  }
}

async function handleReproPromptFinding(c: AppContext) {
  const id = c.req.param("id") ?? "";
  const storage = c.get("storage");
  const detail = await getFindingDetailService(c.env, storage, id);
  if (!detail) return c.json({ error: "finding not found" }, 404);

  let finding = detail.finding;
  let cloneUrl: string | null = null;
  let remote: string | null = finding.artifactRemote ?? null;
  let repoName: string | null = finding.artifactRepo ?? null;
  let expiresAt: string | null = null;
  let source: "artifacts" | "github-fallback" = "github-fallback";
  let warning: string | null = null;

  if (c.env.FINDING_REPOS) {
    // Lazily publish a self-contained bundle to `spock-findings` if not published yet.
    if (!repoName && finding.hasBundle && c.env.SNAPSHOTS) {
      try {
        const obj = await c.env.SNAPSHOTS.get(`${finding.r2Prefix}/branch.bundle`);
        if (obj) {
          const bundleBytes = new Uint8Array(await obj.arrayBuffer());
          const pushed = await pushFindingBundleToArtifacts(c.env.FINDING_REPOS, finding, bundleBytes);
          repoName = pushed.repoName;
          remote = pushed.remote;
          const updated = await storage.updateFinding(id, {
            artifactRepo: pushed.repoName,
            artifactRemote: pushed.remote,
          });
          if (updated) {
            finding = updated;
            c.get("publish")({ type: "finding:updated", finding: updated });
          }
        }
      } catch (err) {
        warning = err instanceof Error ? err.message : String(err);
      }
    }

    if (repoName) {
      try {
        const minted = await mintFindingReadClone(c.env.FINDING_REPOS, repoName, 24 * 3600);
        cloneUrl = minted.cloneUrl;
        remote = minted.remote;
        expiresAt = minted.expiresAt;
        source = "artifacts";
      } catch (err) {
        warning = err instanceof Error ? err.message : String(err);
      }
    }
  }

  const prompt = buildAgentReproPrompt({
    finding,
    cloneUrl,
    remote,
    expiresAt,
    reproPatch: detail.repro_patch,
    fixPatch: detail.fix_patch,
  });

  return c.json({
    prompt,
    clone_url: cloneUrl,
    remote,
    repo_name: repoName,
    expires_at: expiresAt,
    source,
    ...(warning ? { warning } : {}),
  });
}

async function handleBatchProcessFindings(c: AppContext) {
  const storage = c.get("storage");
  const publish = c.get("publish");
  let body: { mode?: "all" | "pending_verify" | "untriaged" | "retriage_all"; limit?: number } = {};
  try {
    body = await c.req.json();
  } catch {
    // optional body
  }
  const mode = body.mode ?? "all";
  const limit = Math.min(25, Math.max(1, Number(body.limit ?? 10) || 10));

  await storage.reapStaleVerifyingFindings().catch(() => undefined);
  const all = await storage.listFindings({ limit: 200 });

  const toVerify =
    mode === "all" || mode === "pending_verify"
      ? all.filter(
          (f) =>
            f.status === "pending_verify" &&
            (Boolean(f.repoArtifactHash) || f.visibility === "public"),
        )
      : [];
  const toTriage =
    mode === "all" || mode === "untriaged"
      ? all.filter(
          (f) =>
            f.status !== "dismissed" &&
            f.status !== "rejected" &&
            (!f.securityTriage || Boolean(f.securityTriage.error)),
        )
      : mode === "retriage_all"
        ? all.filter((f) => f.status !== "dismissed" && f.status !== "rejected")
        : [];

  let verified = 0;
  let rejected = 0;
  let triaged = 0;
  const errors: { id: string; error: string }[] = [];
  let processed = 0;

  for (const f of toVerify) {
    if (processed >= limit) break;
    processed += 1;
    try {
      const out = await verifyFindingService(c.env, storage, publish, f.id, {});
      if (out.verified) verified += 1;
      else rejected += 1;
    } catch (err) {
      errors.push({ id: f.id, error: err instanceof Error ? err.message : String(err) });
    }
  }

  for (const f of toTriage) {
    if (processed >= limit) break;
    processed += 1;
    try {
      await runFindingSecurityTriageService(c.env, storage, publish, f.id);
      triaged += 1;
    } catch (err) {
      errors.push({ id: f.id, error: err instanceof Error ? err.message : String(err) });
    }
  }

  const remaining = Math.max(0, toVerify.length + toTriage.length - processed);
  return c.json({ processed, verified, rejected, triaged, remaining, errors });
}

async function handleVetRepo(c: AppContext) {
  let body: { repo?: string; base_sha?: string };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const repo = typeof body.repo === "string" ? body.repo.trim() : "";
  const baseSha = typeof body.base_sha === "string" ? body.base_sha.trim() : "";
  if (!GITHUB_REPO_RE.test(repo)) {
    return c.json({ error: "invalid repo; expected GitHub 'owner/repo'" }, 400);
  }
  if (baseSha && !GITHUB_SHA_RE.test(baseSha)) {
    return c.json({ error: "invalid base_sha; expected 7..40 hex commit SHA" }, 400);
  }
  let githubToken: string | undefined;
  try {
    const resolved = await resolveGithubTokenForRepo(c.env, repo);
    if (resolved.token) githubToken = resolved.token;
  } catch {
    // Public fallback without GitHub token.
  }
  try {
    const report = await vetPublicGithubRepo(repo, baseSha, { githubToken });
    return c.json(report);
  } catch (err) {
    return c.json({ error: err instanceof Error ? err.message : String(err) }, 502);
  }
}

app.post("/v1/repos/vet", handleVetRepo);
app.post("/api/repos/vet", handleVetRepo);

async function handlePublishFinding(c: AppContext) {
  if (!isAdmin(c.get("identity"), c.env)) {
    return c.json({ error: "publishing findings requires an admin" }, 403);
  }
  const id = c.req.param("id") ?? "";
  let body: {
    mode?: "auto" | "issue" | "pr" | "ghsa";
    open_issue_first?: boolean;
    draft?: boolean;
    base_branch?: string;
    portal_claim_url?: string;
    dry_run?: boolean;
  } = {};
  try {
    body = (await c.req.json()) as typeof body;
  } catch {
    // optional body
  }
  try {
    const out = await publishFindingService(c.env, c.get("storage"), c.get("publish"), id, {
      ...(body.mode === "issue" || body.mode === "pr" || body.mode === "ghsa"
        ? { mode: body.mode }
        : {}),
      draft: body.draft !== false,
      ...(body.open_issue_first !== undefined ? { openIssueFirst: body.open_issue_first } : {}),
      ...(body.base_branch?.trim() ? { baseBranch: body.base_branch.trim() } : {}),
      ...(body.portal_claim_url ? { portalClaimUrl: body.portal_claim_url } : {}),
      dryRun: body.dry_run === true,
    });
    if (body.dry_run) {
      return c.json({
        finding_id: id,
        eligibility: out.eligibility,
        issue_eligibility: out.issue_eligibility,
      });
    }
    const result = out.published!;
    const finding = out.finding;

    // Start automated PR bot-feedback loop (PrShepherd DO) immediately after opening a PR.
    if (
      result.route === "public_pr" &&
      result.prNumber &&
      result.branchName &&
      result.headSha &&
      !result.reusedExisting &&
      c.env.PR_SHEPHERD
    ) {
      const stub = c.env.PR_SHEPHERD.getByName(shepherdDoName(finding.repo, result.prNumber));
      c.executionCtx.waitUntil(
        stub
          .fetch("http://shepherd/start", {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({
              findingId: id,
              repo: finding.repo,
              prNumber: result.prNumber,
              branchName: result.branchName,
              headSha: result.headSha,
            }),
          })
          .catch(() => undefined),
      );
    }

    return c.json({
      finding,
      published: result,
      eligibility: out.eligibility,
      issue_eligibility: out.issue_eligibility,
    });
  } catch (err) {
    return c.json(
      { error: err instanceof Error ? err.message : String(err) },
      publishHttpStatus(err) as 400,
    );
  }
}

async function handleGetFindingShepherd(c: AppContext) {
  const id = c.req.param("id") ?? "";
  const finding = await c.get("storage").getFinding(id);
  if (!finding) return c.json({ error: "finding not found" }, 404);
  if (!finding.githubPrNumber || !c.env.PR_SHEPHERD) {
    return c.json({ state: null });
  }
  const stub = c.env.PR_SHEPHERD.getByName(shepherdDoName(finding.repo, finding.githubPrNumber));
  const res = await stub.fetch("http://shepherd/state");
  return new Response(await res.text(), {
    status: res.status,
    headers: { "content-type": "application/json; charset=utf-8" },
  });
}

async function handlePollFindingShepherd(c: AppContext) {
  if (!isAdmin(c.get("identity"), c.env)) {
    return c.json({ error: "publishing findings requires an admin" }, 403);
  }
  const id = c.req.param("id") ?? "";
  const finding = await c.get("storage").getFinding(id);
  if (!finding) return c.json({ error: "finding not found" }, 404);
  if (!finding.githubPrNumber || !c.env.PR_SHEPHERD) {
    return c.json({ error: "finding has no tracked GitHub PR" }, 400);
  }
  const stub = c.env.PR_SHEPHERD.getByName(shepherdDoName(finding.repo, finding.githubPrNumber));
  const res = await stub.fetch("http://shepherd/step", {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({ reason: "manual" }),
  });
  return new Response(await res.text(), {
    status: res.status,
    headers: { "content-type": "application/json; charset=utf-8" },
  });
}

app.get("/v1/findings", handleListFindings);
app.post("/v1/findings", handleCreateFinding);
app.post("/v1/findings/batch-process", handleBatchProcessFindings);
app.get("/v1/findings/:id", handleGetFinding);
app.post("/v1/findings/:id/verify", handleVerifyFinding);
app.post("/v1/findings/:id/triage", handleSecurityTriageFinding);
app.post("/v1/findings/:id/repro-prompt", handleReproPromptFinding);
app.post("/v1/findings/:id/publish", handlePublishFinding);
app.get("/v1/findings/:id/shepherd", handleGetFindingShepherd);
app.post("/v1/findings/:id/shepherd/poll", handlePollFindingShepherd);
app.patch("/v1/findings/:id", handlePatchFinding);
app.get("/api/findings", handleListFindings);
app.post("/api/findings", handleCreateFinding);
app.post("/api/findings/batch-process", handleBatchProcessFindings);
app.get("/api/findings/:id", handleGetFinding);
app.post("/api/findings/:id/verify", handleVerifyFinding);
app.post("/api/findings/:id/triage", handleSecurityTriageFinding);
app.post("/api/findings/:id/repro-prompt", handleReproPromptFinding);
app.post("/api/findings/:id/publish", handlePublishFinding);
app.get("/api/findings/:id/shepherd", handleGetFindingShepherd);
app.post("/api/findings/:id/shepherd/poll", handlePollFindingShepherd);
app.patch("/api/findings/:id", handlePatchFinding);

// Remote Streamable HTTP MCP server (operator scope under Access / operator device token).
app.all("/mcp", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  if (identity.scope === "user") {
    return c.json({ error: "operator scope required for /mcp" }, 403);
  }
  const publish = c.get("publish");
  return handleMcpRequest(c.req.raw, {
    storage,
    version: c.env.SPOCK_CLOUD_VERSION ?? DEFAULT_SPOCK_CLOUD_VERSION,
    runtimes: DEFAULT_RUNTIMES,
    user: identity.user,
    scope: "operator",
    isAdmin: true,
    listRepos: async () => {
      const repos = await storage.listConnectedRepos();
      return repos.map((r) => ({ ...r }));
    },
    updateRepo: async (input) => {
      const settings = await storage.getPortalUserSettings(0);
      const prev = await storage.getConnectedRepo(input.repo);
      const idx = input.repo.indexOf("/");
      const org = idx > 0 ? input.repo.slice(0, idx) : input.repo;
      const name = idx > 0 ? input.repo.slice(idx + 1) : input.repo;
      const saved = await storage.upsertConnectedRepo({
        repo: input.repo,
        org: prev?.org ?? org,
        name: prev?.name ?? name,
        ecosystem: prev?.ecosystem ?? "unknown",
        role: prev?.role ?? "admin",
        connected: typeof input.connected === "boolean" ? input.connected : (prev?.connected ?? true),
        pvrEnabled: prev?.pvrEnabled ?? false,
        hasSecurityMd: prev?.hasSecurityMd ?? false,
        trigger: input.trigger ?? prev?.trigger ?? settings.defaultTrigger,
        durationMinutes:
          typeof input.duration_minutes === "number"
            ? Math.max(15, Math.min(240, Math.round(input.duration_minutes)))
            : (prev?.durationMinutes ?? settings.defaultDurationMinutes),
        allowAutoPr:
          typeof input.allow_auto_pr === "boolean"
            ? input.allow_auto_pr
            : (prev?.allowAutoPr ?? settings.defaultAllowAutoPr),
        prAsDraft:
          typeof input.pr_as_draft === "boolean"
            ? input.pr_as_draft
            : (prev?.prAsDraft ?? settings.defaultPrAsDraft),
        maxOpenPrs:
          typeof input.max_open_prs === "number"
            ? Math.max(1, Math.min(5, Math.round(input.max_open_prs)))
            : (prev?.maxOpenPrs ?? settings.defaultMaxOpenPrs),
        ...(prev?.installationId !== undefined ? { installationId: prev.installationId } : {}),
        ...(prev?.preferredNodeId !== undefined ? { preferredNodeId: prev.preferredNodeId } : {}),
        connectedBy: identity.user,
        updatedAt: Date.now(),
      });
      return { repo: saved };
    },
    scanRepo: async (repo, scanOpts) => {
      const [cfg, settings] = await Promise.all([
        storage.getConnectedRepo(repo),
        storage.getPortalUserSettings(0),
      ]);
      const res = await triggerRepoScanService(c.env, storage, publish, {
        repo,
        ecosystem: cfg?.ecosystem ?? "unknown",
        actor: identity.user,
        attributedTo: identity.user,
        durationMinutes: cfg?.durationMinutes ?? settings.defaultDurationMinutes,
        notePrefix: "MCP DST scan",
        airgapped: parseAirgapped(scanOpts?.airgapped),
      });
      if (res.status >= 400) throw new Error(String(res.body.error ?? `HTTP ${res.status}`));
      return res.body;
    },
    getFindingReproPrompt: async (id) => {
      const detail = await getFindingDetailService(c.env, storage, id);
      if (!detail) return null;
      let cloneUrl: string | null = null;
      let expiresAt: string | null = null;
      if (c.env.FINDING_REPOS && detail.finding.artifactRepo) {
        try {
          const minted = await mintFindingReadClone(
            c.env.FINDING_REPOS,
            detail.finding.artifactRepo,
            900,
          );
          cloneUrl = minted.cloneUrl;
          expiresAt = minted.expiresAt;
        } catch {
          // ignore
        }
      }
      return {
        finding_id: id,
        clone_url: cloneUrl,
        expires_at: expiresAt,
        prompt: buildAgentReproPrompt({
          finding: detail.finding,
          cloneUrl,
          remote: detail.finding.artifactRemote ?? null,
          expiresAt,
          reproPatch: detail.repro_patch,
          fixPatch: detail.fix_patch,
        }),
      };
    },
    acknowledgeFinding: async (id) => {
      const existing = await storage.getFinding(id);
      if (!existing) return null;
      if (existing.status !== "verified" && existing.status !== "review") {
        throw new Error(
          `cannot acknowledge finding in status '${existing.status}'; must be 'verified' or 'review'`,
        );
      }
      const updated = await storage.updateFinding(id, {
        status: "review",
        disclosureState: "ghsa_draft",
        lastReviewSummary: `Acknowledged via MCP by ${identity.user}`,
      });
      return { finding: updated ?? existing };
    },
    publishFinding: async (id, opts) => {
      const out = await publishFindingService(c.env, storage, publish, id, {
        ...(opts?.mode ? { mode: opts.mode } : {}),
        draft: opts?.draft !== false,
      });
      return {
        finding: out.finding,
        result: out.published,
        eligibility: out.eligibility,
        issue_eligibility: out.issue_eligibility,
      } as unknown as Record<string, unknown>;
    },
    uploadArtifact: (input) =>
      storeArtifactBytes(c.env, storage, {
        kind: input.kind,
        name: input.filename,
        bytes: input.bytes,
        preferR2: input.kind === "repo-tar" || input.kind === "vendor-tar" || input.kind === "wasm",
      }),
    submitFinding: (input) => submitFindingService(c.env, storage, identity, publish, input),
    getFindingDetail: (id) => getFindingDetailService(c.env, storage, id),
    verifyFinding: (id, opts) => verifyFindingService(c.env, storage, publish, id, opts ?? {}),
    triageFinding: async (id, patch) => {
      const updated = await storage.updateFinding(id, patch);
      if (updated) publish({ type: "finding:updated", finding: updated });
      return updated;
    },
    runFindingSecurityTriage: async (id) => {
      const out = await runFindingSecurityTriageService(c.env, storage, publish, id);
      if (!out) throw new Error(`finding not found: ${id}`);
      return out as unknown as Record<string, unknown>;
    },
    startCampaign: (id, opts) => startCampaignService(c.env, storage, publish, id, opts ?? {}),
    controlCampaign: (id, action, reason) =>
      controlCampaignService(c.env, storage, publish, id, action, reason),
    getCampaignStatus: (id) => getCampaignStatusService(c.env, storage, id),
    getCampaignLogs: async (id, limit, afterSeq, opts) => {
      const camp = await storage.getCampaign(id);
      return getCampaignLogsService(c.env, id, limit, afterSeq, camp, opts);
    },
    runInlineCommand: async (kind, input) => {
      const reqBody =
        kind === "check"
          ? ({
              files: [{ path: input.filename, hash: input.hash }],
              paths: [input.filename],
              model: input.model,
              symbolic: input.symbolic,
              json: input.json,
            } satisfies CloudCheckRequest)
          : ({
              files: [{ path: input.filename, hash: input.hash }],
              paths: [input.filename],
              model: input.model,
              solver: input.solver,
              timeout: input.timeout,
              json: input.json,
            } satisfies CloudProveRequest);
      const out = await runCommandInContainer(kind, reqBody, c.env, storage, identity, publish);
      if (out.status !== 200) {
        throw new Error(String(out.body.error ?? `command failed (${out.status})`));
      }
      return {
        jobId: out.jobId ?? "",
        response: out.body as unknown as CommandRunResponse,
      };
    },
  });
});

// Content-addressed artifacts (KeystoneDB).
app.post("/v1/artifacts/gc", async (c) => {
  if (!c.env.SNAPSHOTS) {
    return c.json({ error: "SNAPSHOTS R2 bucket is not bound" }, 503);
  }
  const summary = await sweepExpiredR2Artifacts(
    c.env.SNAPSHOTS as unknown as R2ListableBucket,
    Date.now(),
    DEFAULT_ARTIFACT_TTL_MS,
  );
  return c.json(summary);
});

app.post("/v1/artifacts/check", async (c) => {
  let body: { hashes?: unknown };
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  if (!Array.isArray(body.hashes) || !body.hashes.every((h) => typeof h === "string")) {
    return c.json({ error: "hashes must be an array of sha256 strings" }, 400);
  }
  const storage = c.get("storage");
  const checked = await storage.checkArtifacts(body.hashes as string[]);
  if (checked.present.length > 0 && c.env.SNAPSHOTS) {
    c.executionCtx.waitUntil(
      Promise.all(
        checked.present.map((h) => refreshR2ArtifactTtlIfNeeded(c.env, storage, h).catch(() => undefined)),
      ),
    );
  }
  return c.json(checked);
});

app.post("/v1/artifacts", async (c) => {
  const storage = c.get("storage");
  const declaredHash = c.req.header("x-spock-sha256")?.trim().toLowerCase();
  const kind = c.req.header("x-spock-kind") ?? "blob";
  const name = c.req.header("x-spock-name") ?? declaredHash ?? "artifact";
  const contentLength = Number(c.req.header("content-length") ?? "0");
  if (Number.isFinite(contentLength) && contentLength > MAX_ARTIFACT_BYTES) {
    await c.req.raw.body?.cancel().catch(() => undefined);
    return c.json(
      { error: `artifact exceeds max size (${MAX_ARTIFACT_BYTES} bytes)` },
      413,
    );
  }

  const expiresAtIso = new Date(Date.now() + DEFAULT_ARTIFACT_TTL_MS).toISOString();

  // Fast streaming path for large artifacts (> 1 MiB) when caller provides `x-spock-sha256`:
  // stream directly into R2 with native edge SHA-256 verification and hard byte-count bound.
  if (
    c.env.SNAPSHOTS &&
    declaredHash &&
    /^[0-9a-f]{64}$/.test(declaredHash) &&
    contentLength > R2_ARTIFACT_THRESHOLD_BYTES &&
    c.req.raw.body
  ) {
    if (await storage.hasArtifact(declaredHash)) {
      const existing = await storage.getArtifactMeta(declaredHash);
      await c.req.raw.body.cancel().catch(() => undefined);
      await refreshR2ArtifactTtlIfNeeded(c.env, storage, declaredHash).catch(() => undefined);
      return c.json({
        hash: declaredHash,
        size: existing?.size ?? contentLength,
        existed: true,
        storage: existing?.storage ?? "r2",
      });
    }
    const r2Key = `artifacts/${declaredHash}`;
    try {
      let putObj: R2Object | null;
      if (typeof FixedLengthStream === "function") {
        // workerd's R2Bucket.put() requires a stream with a known length (Request/Response body
        // or the readable half of FixedLengthStream). Piping through FixedLengthStream enforces
        // exact byte count (contentLength <= MAX_ARTIFACT_BYTES) without buffering in Worker RAM.
        const fls = new FixedLengthStream(contentLength);
        let pipeErr: unknown = null;
        const pipePromise = c.req.raw.body.pipeTo(fls.writable).catch((err) => {
          pipeErr = err;
        });
        try {
          putObj = await c.env.SNAPSHOTS.put(r2Key, fls.readable, {
            sha256: declaredHash,
            customMetadata: { kind, name, expiresAt: expiresAtIso },
          });
        } finally {
          await pipePromise;
        }
        if (pipeErr) throw pipeErr;
      } else {
        const bounded = createBoundedStream(c.req.raw.body, MAX_ARTIFACT_BYTES);
        putObj = await c.env.SNAPSHOTS.put(r2Key, bounded, {
          sha256: declaredHash,
          customMetadata: { kind, name, expiresAt: expiresAtIso },
        });
      }
      if (!putObj) {
        return c.json({ error: "failed writing artifact to R2" }, 500);
      }
      const saved = await storage.putArtifactR2Meta(
        declaredHash,
        kind,
        name,
        putObj.size,
        r2Key,
        DEFAULT_ARTIFACT_TTL_MS,
      );
      return c.json(saved);
    } catch (err) {
      if (err instanceof PayloadTooLargeError) {
        return c.json({ error: err.message }, 413);
      }
      const msg = err instanceof Error ? err.message : String(err);
      if (/checksum|sha-?256|mismatch/i.test(msg)) {
        return c.json({ error: `sha256 mismatch for declared ${declaredHash}: ${msg}` }, 400);
      }
      if (/FixedLengthStream|more bytes|fewer bytes|expected.*bytes/i.test(msg)) {
        return c.json({ error: `request body length did not match content-length: ${msg}` }, 400);
      }
      throw err;
    }
  }

  let raw: Uint8Array;
  try {
    raw = await readBoundedBytes(c.req.raw, MAX_ARTIFACT_BYTES);
  } catch (err) {
    if (err instanceof PayloadTooLargeError) {
      return c.json({ error: err.message }, 413);
    }
    throw err;
  }
  const actualHash = await sha256Hex(raw);
  if (declaredHash && declaredHash !== actualHash) {
    return c.json({ error: `sha256 mismatch: declared ${declaredHash}, actual ${actualHash}` }, 400);
  }
  if (await storage.hasArtifact(actualHash)) {
    const existing = await storage.getArtifactMeta(actualHash);
    await refreshR2ArtifactTtlIfNeeded(c.env, storage, actualHash).catch(() => undefined);
    return c.json({
      hash: actualHash,
      size: existing?.size ?? raw.byteLength,
      existed: true,
      storage: existing?.storage ?? "keystonedb",
    });
  }
  if (c.env.SNAPSHOTS && raw.byteLength > R2_ARTIFACT_THRESHOLD_BYTES) {
    const r2Key = `artifacts/${actualHash}`;
    await c.env.SNAPSHOTS.put(r2Key, raw, {
      sha256: actualHash,
      customMetadata: { kind, name, expiresAt: expiresAtIso },
    });
    const saved = await storage.putArtifactR2Meta(
      actualHash,
      kind,
      name,
      raw.byteLength,
      r2Key,
      DEFAULT_ARTIFACT_TTL_MS,
    );
    return c.json(saved);
  }
  const saved = await storage.putArtifact(actualHash, kind, name, raw);
  return c.json(saved);
});

// R2-backed DST WASI state & `.cwasm` snapshots.
app.get("/v1/snapshots", async (c) => {
  const wasmHash = c.req.query("wasm_hash") ?? undefined;
  const rawKind = c.req.query("kind");
  const kind = rawKind === "cwasm" || rawKind === "wasi-state" ? rawKind : undefined;
  const snapshots = await c.get("storage").listSnapshots({ wasmHash, kind, limit: 100 });
  return c.json({ snapshots });
});

app.get("/v1/snapshots/:id", async (c) => {
  const id = c.req.param("id");
  const meta = await c.get("storage").getSnapshotMeta(id);
  if (!meta) return c.json({ error: "snapshot not found" }, 404);
  if (c.req.query("download") === "1" && c.env.SNAPSHOTS) {
    const obj = await c.env.SNAPSHOTS.get(meta.r2Key);
    if (!obj) return c.json({ error: "snapshot blob missing in R2" }, 404);
    return new Response(obj.body, {
      status: 200,
      headers: {
        "content-type": "application/octet-stream",
        "x-spock-snapshot-id": meta.id,
        "x-spock-snapshot-kind": meta.kind,
      },
    });
  }
  return c.json({ snapshot: meta });
});

app.post("/v1/snapshots", async (c) => {
  if (!c.env.SNAPSHOTS) {
    return c.json({ error: "SNAPSHOTS R2 bucket is not bound" }, 500);
  }
  const storage = c.get("storage");
  const identity = c.get("identity");
  const publish = c.get("publish");
  const ct = (c.req.header("content-type") ?? "").toLowerCase();

  if (ct.includes("application/json")) {
    let body: SnapshotCaptureRequest;
    try {
      body = await c.req.json();
    } catch {
      return c.json({ error: "invalid JSON body" }, 400);
    }
    if (!body.wasm_hash || !(await storage.hasArtifact(body.wasm_hash))) {
      return c.json({ error: "wasm_hash artifact missing; upload it via /v1/artifacts first" }, 422);
    }
    if (Array.isArray(body.files) && body.files.length > 0) {
      const { missing } = await storage.checkArtifacts(body.files.map((f) => f.hash));
      if (missing.length > 0) {
        return c.json({ error: "missing snapshot bundle artifacts", missing }, 422);
      }
    }
    const kind = body.kind === "cwasm" ? "cwasm" : "wasi-state";
    if (kind === "cwasm") {
      const existing = await storage.findCwasmSnapshot(body.wasm_hash);
      if (existing) {
        if (existing.user === identity.user) {
          return c.json({ snapshot: existing, cached: true });
        }
        // Never leak another tenant's SnapshotRecord metadata (user, label, createdAt) on cwasm cache hits.
        return c.json({
          snapshot: {
            id: existing.id,
            kind: existing.kind,
            wasmHash: existing.wasmHash,
            r2Key: existing.r2Key,
            size: existing.size,
            ...(body.label ? { label: body.label } : {}),
            user: identity.user,
            createdAt: Date.now(),
          },
          cached: true,
        });
      }
    }
    const runnerCfg = await storage.getRunnerConfig();
    let effectiveInstanceType: InstanceTypeName;
    try {
      effectiveInstanceType = parseInstanceTypeOrThrow(
        body.instance_type,
        runnerCfg.defaultInstanceType,
        VALID_INSTANCE_TYPES,
      );
    } catch (err) {
      return c.json({ error: err instanceof Error ? err.message : String(err) }, 400);
    }
    if (!c.env.SPOCK_RUNNER) {
      return c.json({ error: "container runner is not configured" }, 503);
    }
    const snapshotAirgapped = parseAirgapped(body.airgapped);
    const stub = c.env.SPOCK_RUNNER.getByName(
      runnerPoolName(
        `snapshot-${effectiveInstanceType}-${body.wasm_hash.slice(0, 8)}`,
        snapshotAirgapped,
      ),
    );
    const res = await stub.fetch("http://runner/internal/snapshots/capture", {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({
        ...body,
        kind,
        instance_type: effectiveInstanceType,
        airgapped: snapshotAirgapped,
      }),
    });
    if (!res.ok) {
      return c.json({ error: `snapshot capture failed: ${await res.text()}` }, 502);
    }
    let meta: {
      seed?: number;
      steps?: number;
      virtual_ns?: number;
      memory_bytes?: number;
      cwasm_bytes?: number;
      kind?: string;
    } = {};
    const metaHdr = res.headers.get("x-spock-snapshot-meta");
    if (metaHdr) {
      try {
        meta = JSON.parse(metaHdr);
      } catch {
        // ignore malformed metadata header
      }
    }
    const snapId =
      kind === "cwasm"
        ? `cwasm-${body.wasm_hash.slice(0, 32)}`
        : `snap-${body.wasm_hash.slice(0, 16)}-${crypto.randomUUID().slice(0, 12)}`;
    const r2Key = `snapshots/${snapId}`;
    let size = Number(res.headers.get("content-length") ?? "0");
    if (res.body) {
      const putObj = await c.env.SNAPSHOTS.put(r2Key, res.body, {
        customMetadata: { kind, wasmHash: body.wasm_hash, user: identity.user },
      });
      if (putObj) size = putObj.size;
    } else {
      const raw = await res.arrayBuffer();
      size = raw.byteLength;
      await c.env.SNAPSHOTS.put(r2Key, raw, {
        customMetadata: { kind, wasmHash: body.wasm_hash, user: identity.user },
      });
    }
    const rec = {
      id: snapId,
      kind,
      wasmHash: body.wasm_hash,
      r2Key,
      size,
      ...(meta.seed !== undefined ? { seed: meta.seed } : {}),
      ...(meta.steps !== undefined ? { steps: meta.steps } : {}),
      ...(meta.virtual_ns !== undefined ? { virtualNs: meta.virtual_ns } : {}),
      ...(meta.memory_bytes !== undefined ? { memoryBytes: meta.memory_bytes } : {}),
      ...(body.label ? { label: body.label } : {}),
      user: identity.user,
      createdAt: Date.now(),
    } as const;
    await storage.saveSnapshotMeta(rec);
    publish({ type: "snapshot:created", snapshot: rec });
    return c.json({ snapshot: rec, cached: false });
  }

  const rawKind = c.req.header("x-spock-snapshot-kind")?.trim().toLowerCase();
  // [RUN-01] Edge defense: `.cwasm` snapshots contain native machine code and may ONLY
  // be produced server-side via JSON capture (`--precompile`), never uploaded by clients.
  if (rawKind === "cwasm") {
    await c.req.raw.body?.cancel().catch(() => undefined);
    return c.json(
      {
        error:
          "client-uploaded cwasm snapshots are rejected; cwasm may only be produced server-side via JSON capture",
      },
      400,
    );
  }
  let raw: Uint8Array;
  try {
    raw = await readBoundedBytes(c.req.raw, MAX_ARTIFACT_BYTES);
  } catch (err) {
    if (err instanceof PayloadTooLargeError) {
      return c.json({ error: err.message }, 413);
    }
    throw err;
  }
  const contentHash = await sha256Hex(raw);
  // Scope raw wasi-state snapshot IDs per tenant so Tenant B uploading identical bytes
  // cannot overwrite Tenant A's ownership metadata (`meta.user`).
  const id = identity.user
    ? await sha256Hex(new TextEncoder().encode(`${identity.user}:${contentHash}`))
    : contentHash;
  const kind = "wasi-state" as const;
  const wasmHash = c.req.header("x-spock-wasm-hash") ?? "";
  const label = c.req.header("x-spock-label") ?? undefined;
  const r2Key = `snapshots/${id}`;
  await c.env.SNAPSHOTS.put(r2Key, raw, {
    customMetadata: { kind, wasmHash, user: identity.user },
  });
  const rec = {
    id,
    kind,
    wasmHash,
    r2Key,
    size: raw.byteLength,
    ...(label ? { label } : {}),
    user: identity.user,
    createdAt: Date.now(),
  } as const;
  await storage.saveSnapshotMeta(rec);
  publish({ type: "snapshot:created", snapshot: rec });
  return c.json({ snapshot: rec });
});

// Sharded `spock test` fan-out across Cloudflare Containers (supports both sync and async modes).
app.post("/v1/test", async (c) => {
  const storage = c.get("storage");
  const identity = c.get("identity");
  const publish = c.get("publish");
  const started = Date.now();
  let body: CloudTestRequest;
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  if (!Array.isArray(body.files) || body.files.length === 0) {
    return c.json({ error: "files must be a non-empty array" }, 400);
  }
  if (!body.spec || !body.test_name) {
    return c.json({ error: "spec and test_name are required" }, 400);
  }
  if (Array.isArray(body.runtime_cmds) && body.runtime_cmds.length > 0) {
    return c.json(
      {
        error:
          "runtime_cmds overrides are disabled on spock cloud for security; use built-in container runtimes",
      },
      400,
    );
  }
  if (body.shards !== undefined) {
    if (typeof body.shards !== "number" || !Number.isInteger(body.shards) || body.shards < 1) {
      return c.json({ error: "shards must be a positive integer" }, 400);
    }
  }
  if (body.snapshot_id !== undefined && body.snapshot_id !== null && body.snapshot_id !== "") {
    if (typeof body.snapshot_id !== "string" || !SAFE_SNAPSHOT_ID_RE.test(body.snapshot_id)) {
      return c.json({ error: "invalid snapshot_id format" }, 400);
    }
    const snapMeta = await storage.getSnapshotMeta(body.snapshot_id);
    if (!snapMeta) {
      return c.json({ error: `snapshot not found: ${body.snapshot_id}` }, 404);
    }
  }
  const seedStart = Number(body.seed_start ?? 0);
  const seedEnd = Number(body.seed_end ?? seedStart + 1);
  if (
    !Number.isSafeInteger(seedStart) ||
    !Number.isSafeInteger(seedEnd) ||
    seedStart < 0 ||
    seedEnd <= seedStart
  ) {
    return c.json({ error: `invalid seed range [${seedStart}, ${seedEnd})` }, 400);
  }
  if (seedEnd - seedStart > MAX_SEEDS_PER_REQUEST) {
    return c.json(
      { error: `seed range exceeds max ${MAX_SEEDS_PER_REQUEST} seeds per request` },
      400,
    );
  }
  if (!c.env.JOB_COORDINATOR) {
    return c.json({ error: "job coordinator is not configured" }, 503);
  }

  const { missing } = await storage.checkArtifacts(body.files.map((f) => f.hash));
  if (missing.length > 0) {
    return c.json({ error: "missing artifacts", missing }, 422);
  }

  const runnerCfg = await storage.getRunnerConfig();
  let effectiveInstanceType: InstanceTypeName;
  try {
    effectiveInstanceType = parseInstanceTypeOrThrow(
      body.instance_type,
      runnerCfg.defaultInstanceType,
      VALID_INSTANCE_TYPES,
    );
  } catch (err) {
    return c.json({ error: err instanceof Error ? err.message : String(err) }, 400);
  }
  const poolTag = resolveShardPoolTag(body.pool, body.files);
  const requestedShards = Math.min(
    MAX_SHARDS_PER_REQUEST,
    Math.max(1, body.shards ?? runnerCfg.defaultShards),
  );
  const effectiveMaxInstances =
    runnerCfg.maxInstances !== null
      ? Math.min(MAX_SHARDS_PER_REQUEST, runnerCfg.maxInstances)
      : MAX_SHARDS_PER_REQUEST;
  const shards = partitionSeeds(seedStart, seedEnd, requestedShards, effectiveMaxInstances);
  const stopOnFail = body.stop_on_fail !== false;
  const isAsync = body.async === true || c.req.query("async") === "1" || c.req.query("async") === "true";
  const shardTimeoutMs =
    typeof body.shard_timeout_ms === "number" && Number.isFinite(body.shard_timeout_ms)
      ? Math.min(MAX_SHARD_TIMEOUT_MS, Math.max(10_000, Math.floor(body.shard_timeout_ms)))
      : DEFAULT_SHARD_TIMEOUT_MS;

  // Match both `.wasm` paths and non-`.wasm` WASM binaries (e.g., Ruby's `usr/local/bin/ruby` with kind="wasm").
  let wasmFile = findPrimaryWasmArtifact(body.files);
  if (!wasmFile) {
    for (const f of body.files) {
      if (f.extract) continue;
      const meta = await storage.getArtifactMeta(f.hash);
      if (meta?.kind === "wasm") {
        wasmFile = f;
        break;
      }
    }
  }
  const cwasmSnap = wasmFile ? await storage.findCwasmSnapshot(wasmFile.hash) : null;

  // Automatic Tier-1 (Dynamic Worker) eligibility classification for WASI P1 DST <= 16 MiB.
  let tier1Meta: Tier1JobMetadata | undefined;
  let tier1SkipReason: string | undefined;
  if (c.env.LOADER && c.env.ASSETS) {
    const specEntry =
      body.files.find((f) => f.path === body.spec) ??
      body.files.find((f) => f.path.endsWith(".spock"));
    if (!specEntry) {
      tier1SkipReason = "spec artifact entry not found in files list";
    } else if (!wasmFile) {
      tier1SkipReason = "no Wasm SUT artifact (non-WASI runtime uses Tier-2 container)";
    } else {
      const wasmMeta = await storage.getArtifactMeta(wasmFile.hash);
      if (wasmMeta && wasmMeta.size > TIER1_MAX_WASM_BYTES) {
        const mib = (wasmMeta.size / (1024 * 1024)).toFixed(1);
        tier1SkipReason = `Wasm binary ${mib} MiB exceeds 16 MiB Tier-1 Dynamic Worker limit`;
      } else {
        const [specBytes, wasmBytes] = await Promise.all([
          readStoredArtifactBytes(c.env, storage, specEntry.hash, 2 * 1024 * 1024),
          readStoredArtifactBytes(c.env, storage, wasmFile.hash, TIER1_MAX_WASM_BYTES),
        ]);
        if (!specBytes) {
          tier1SkipReason = "spec artifact exceeds 2 MiB Tier-1 read cap";
        } else {
          const specSource = new TextDecoder().decode(specBytes);
          const elig = classifyTestTier1(specSource, body.test_name, body.files, wasmBytes, {
            snapshotId: body.snapshot_id,
            entryBins: body.entry_bins,
          });
          if (elig.eligible && elig.testConfig) {
            tier1Meta = {
              wasmHash: wasmFile.hash,
              specHash: specEntry.hash,
              specPath: body.spec,
              testConfig: elig.testConfig,
            };
          } else {
            tier1SkipReason = elig.reason;
          }
        }
      }
    }
  }

  const jobId = crypto.randomUUID();
  const created = await storage.createJob({
    id: jobId,
    kind: "test",
    spec: body.spec,
    testName: body.test_name,
    user: identity.user,
    shardsRequested: shards.length,
    executionTier: tier1Meta ? "tier1-dynamic" : "tier2-container",
    airgapped: parseAirgapped(body.airgapped),
  });
  publish({ type: "job:created", job: created });

  // Delegate execution to the job's dedicated SpockJobCoordinator Durable Object so async campaigns
  // outlive stateless Worker waitUntil (~30s) and cross-isolate cancels hit the exact AbortController.
  const coordStub = c.env.JOB_COORDINATOR.getByName(jobId);
  const coordRes = await coordStub.fetch("http://coordinator/start", {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({
      jobId,
      body: { ...body, airgapped: parseAirgapped(body.airgapped) },
      shards,
      effectiveInstanceType,
      poolTag,
      cwasmSnapId: cwasmSnap?.id ?? null,
      shardTimeoutMs,
      stopOnFail,
      started,
      async: isAsync,
      ...(tier1Meta ? { tier1: tier1Meta } : {}),
      ...(tier1SkipReason ? { tier1SkipReason } : {}),
    }),
  });
  const text = await coordRes.text();
  return new Response(text, {
    status: coordRes.status,
    headers: { "content-type": "application/json; charset=utf-8" },
  });
});

app.post("/v1/check", async (c) => {
  let body: CloudCheckRequest;
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const out = await runCommandInContainer(
    "check",
    body,
    c.env,
    c.get("storage"),
    c.get("identity"),
    c.get("publish"),
  );
  return c.json(out.body, out.status as 200);
});

app.post("/v1/prove", async (c) => {
  let body: CloudProveRequest;
  try {
    body = await c.req.json();
  } catch {
    return c.json({ error: "invalid JSON body" }, 400);
  }
  const out = await runCommandInContainer(
    "prove",
    body,
    c.env,
    c.get("storage"),
    c.get("identity"),
    c.get("publish"),
  );
  return c.json(out.body, out.status as 200);
});

async function serveSpaFallback(c: AppContext) {
  if (c.env.ASSETS) {
    const res = await c.env.ASSETS.fetch(c.req.raw);
    if (res.status === 404 && c.req.method === "GET") {
      const url = new URL(c.req.url);
      if (!url.pathname.includes(".")) {
        return c.env.ASSETS.fetch(new Request(new URL("/index.html", url), c.req.raw));
      }
    }
    return res;
  }
  return c.json({ error: "not found" }, 404);
}

app.get("/api/admin/users", handleListAdminUsers);
app.put("/api/admin/users/:id/tier", handleUpdateUserTier);

// Operator app SPA fallback.
app.all("*", serveSpaFallback);

// Admin-tier routes on the GitHub-authenticated portal (`portalApi`): strictly gated to `tier === "admin"` (403 otherwise).
portalApi.put("/config", withPortalAdmin(handlePutConfig));
portalApi.get("/models", withPortalAdmin(handleGetModels));
portalApi.get("/campaign-defaults", withPortalAdmin(handleGetCampaignDefaults));
portalApi.put("/campaign-defaults", withPortalAdmin(handlePutCampaignDefaults));
portalApi.get("/overview", withPortalAdmin(handleOverview));
portalApi.get("/jobs", withPortalAdmin(handleListJobs));
portalApi.get("/jobs/:id", withPortalAdmin(handleGetJob));
portalApi.get("/jobs/:id/logs", withPortalAdmin(handleGetJobLogs));
portalApi.post("/jobs/:id/cancel", withPortalAdmin(handleCancelJob));
portalApi.get(
  "/snapshots",
  withPortalAdmin(async (c) => {
    const storage = c.get("storage");
    const limit = Math.min(200, Math.max(1, Number(c.req.query("limit") ?? "50") || 50));
    const snapshots = await storage.listSnapshots({ limit });
    return c.json({ snapshots });
  }),
);
portalApi.post(
  "/run",
  withPortalAdmin(async (c) => {
    const storage = c.get("storage");
    const identity = c.get("identity");
    const publish = c.get("publish");
    let body: { kind?: "check" | "prove"; filename?: string; source?: string; model?: string; json?: boolean };
    try {
      body = await c.req.json();
    } catch {
      return c.json({ error: "invalid JSON body" }, 400);
    }
    const kind = body.kind === "prove" ? "prove" : "check";
    const filename =
      typeof body.filename === "string" && body.filename.trim() ? body.filename.trim() : "spec/main.spock";
    const source = typeof body.source === "string" ? body.source : "";
    if (!source.trim()) return c.json({ error: "source is required" }, 400);
    const bytes = new TextEncoder().encode(source);
    const hash = await sha256Hex(bytes);
    await storage.putArtifact(hash, "spock", filename, bytes);
    const reqBody: CloudCheckRequest | CloudProveRequest =
      kind === "check"
        ? {
            files: [{ path: filename, hash }],
            paths: [filename],
            model: body.model || undefined,
            json: Boolean(body.json),
          }
        : {
            files: [{ path: filename, hash }],
            paths: [filename],
            model: body.model || undefined,
            json: Boolean(body.json),
          };
    const out = await runCommandInContainer(kind, reqBody, c.env, storage, identity, publish);
    return c.json(out.body, out.status as 200 | 400 | 500 | 502);
  }),
);
portalApi.get("/campaigns", withPortalAdmin(handleListCampaigns));
portalApi.post(
  "/campaigns",
  withPortalAdmin(handleCreateCampaign, "campaigns can only be started by admins"),
);
portalApi.patch("/campaigns/:id", withPortalAdmin(handlePatchCampaign));
portalApi.get("/campaigns/:id/status", withPortalAdmin(handleGetCampaignStatus));
portalApi.get("/campaigns/:id/logs/archive", withPortalAdmin(handleGetCampaignArchive));
portalApi.get("/campaigns/:id/logs/download", withPortalAdmin(handleDownloadCampaignArchiveObject));
portalApi.get("/campaigns/:id/logs", withPortalAdmin(handleGetCampaignLogs));
portalApi.post("/repos/vet", withPortalAdmin(handleVetRepo));
portalApi.get("/findings", withPortalAdmin(handleListFindings));
portalApi.post("/findings", withPortalAdmin(handleCreateFinding));
portalApi.post("/findings/batch-process", withPortalAdmin(handleBatchProcessFindings));
portalApi.post("/findings/:id/verify", withPortalAdmin(handleVerifyFinding));
portalApi.post("/findings/:id/triage", withPortalAdmin(handleSecurityTriageFinding));
portalApi.post(
  "/findings/:id/publish",
  withPortalAdmin(handlePublishFinding, "publishing findings requires an admin"),
);
portalApi.get("/findings/:id/shepherd", withPortalAdmin(handleGetFindingShepherd));
portalApi.post(
  "/findings/:id/shepherd/poll",
  withPortalAdmin(handlePollFindingShepherd, "publishing findings requires an admin"),
);
portalApi.patch("/findings/:id", withPortalAdmin(handlePatchFinding));
portalApi.get("/admin/users", withPortalAdmin(handleListAdminUsers));
portalApi.put("/admin/users/:id/tier", withPortalAdmin(handleUpdateUserTier));

// Public GitHub Auth Hono app (`SPOCK_PUBLIC_PORTAL=1`): pure Hono sub-router composition.
// Mounts `/health`, `/auth/*`, `/api/*` (user-scoped + admin-tier routes gated by 403), `/mcp`,
// `/webhooks/github`, and static SPA assets.
export const publicApp = new Hono<AppEnv>();
publicApp.use("*", securityHeadersMiddleware);
publicApp.use("*", csrfProtectionMiddleware);
publicApp.onError(handleAppError);
publicApp.get(MCP_PROTECTED_RESOURCE_PATH, handleMcpProtectedResourceMetadata);
publicApp.get(`${MCP_PROTECTED_RESOURCE_PATH}/mcp`, handleMcpProtectedResourceMetadata);
publicApp.get("/.well-known/oauth-authorization-server", handleMcpNoOAuthMetadata);
publicApp.get("/.well-known/openid-configuration", handleMcpNoOAuthMetadata);
publicApp.get("/health", async (c) => {
  const version = c.env.SPOCK_CLOUD_VERSION ?? DEFAULT_SPOCK_CLOUD_VERSION;
  const authHeader = c.req.header("authorization");
  if (authHeader) {
    const rawToken = extractBearerToken(authHeader);
    if (!rawToken) {
      return c.json({ ok: false, error: "invalid Authorization header" }, 401);
    }
    const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
    const hash = await sha256Hex(new TextEncoder().encode(rawToken));
    const rec = await storage.lookupDeviceTokenFull(hash);
    if (!rec || rec.revoked) {
      return c.json({ ok: false, error: "invalid or revoked bearer token" }, 401);
    }
    return c.json({
      ok: true,
      mode: "github",
      version,
      auth_required: true,
      authenticated: true,
      auth_mode: "device-token",
      user: rec.user,
    });
  }
  return c.json({
    ok: true,
    mode: "github",
    version,
    ...(c.env.SPOCK_CLOUD_COMMIT ? { commit: c.env.SPOCK_CLOUD_COMMIT } : {}),
    auth_required: true,
    authenticated: false,
  });
});
publicApp.route("/auth", authRouter);
publicApp.get("/portal/api/auth/callback", handleGithubCallback); // transition alias for existing GitHub App setting
publicApp.route("/api", portalApi);
publicApp.all("/v1/*", async (c) => {
  const authHeader = c.req.header("authorization") ?? "";
  const m = authHeader.match(/^Bearer\s+(.+)$/i);
  if (!m) {
    return c.json(
      { error: "Authorization: Bearer <token> required (run `spock cloud login`)" },
      401,
    );
  }
  const storage = openStorage(c.env, (p) => c.executionCtx.waitUntil(p));
  const hash = await sha256Hex(new TextEncoder().encode(m[1].trim()));
  const tokenRec = await storage.lookupDeviceTokenFull(hash);
  if (!tokenRec || tokenRec.revoked) {
    return c.json({ error: "invalid or revoked bearer token" }, 401);
  }
  const tokenAccount =
    typeof tokenRec.githubUserId === "number"
      ? await storage.getUserAccount(tokenRec.githubUserId)
      : null;
  const tokenAllowed = await resolveDeviceTokenAllowedRepos(storage, tokenRec);
  const callerIdentity: AuthIdentity = {
    authMode: "device-token",
    user: tokenRec.user,
    scope: tokenRec.scope ?? "user",
    ...(tokenRec.email ? { email: tokenRec.email } : {}),
    ...(typeof tokenRec.githubUserId === "number"
      ? { githubUserId: tokenRec.githubUserId }
      : {}),
    ...(tokenAllowed.list.length > 0 ? { allowedRepos: tokenAllowed.list } : {}),
    isAdmin: tokenAccount?.tier === "admin",
  };
  const callerIsAdmin = isAdmin(callerIdentity, c.env);

  if (callerIsAdmin) {
    return app.fetch(c.req.raw, c.env, c.executionCtx);
  }

  // Strict explicit allowlist of user-safe method+path pairs for non-admin callers.
  // Everything not matched below fails closed with HTTP 403.
  const method = c.req.method.toUpperCase();
  const pathname = new URL(c.req.url).pathname;
  const allowedRepos = tokenAllowed.set;

  // 1. Artifact check & upload + inline check/prove
  if (
    method === "POST" &&
    (pathname === "/v1/artifacts/check" ||
      pathname === "/v1/artifacts" ||
      pathname === "/v1/check" ||
      pathname === "/v1/prove")
  ) {
    return app.fetch(c.req.raw, c.env, c.executionCtx);
  }

  // 2. Sharded DST test (tenant-check snapshot_id if provided)
  if (method === "POST" && pathname === "/v1/test") {
    const clone = c.req.raw.clone();
    const body = (await clone.json().catch(() => null)) as { snapshot_id?: unknown } | null;
    if (body?.snapshot_id !== undefined && body.snapshot_id !== null && body.snapshot_id !== "") {
      if (typeof body.snapshot_id !== "string" || !SAFE_SNAPSHOT_ID_RE.test(body.snapshot_id)) {
        return c.json({ error: "invalid snapshot_id format" }, 400);
      }
      const snapMeta = await storage.getSnapshotMeta(body.snapshot_id);
      if (!snapMeta || snapMeta.user !== tokenRec.user) {
        return c.json({ error: `snapshot not found: ${body.snapshot_id}` }, 404);
      }
    }
    return app.fetch(c.req.raw, c.env, c.executionCtx);
  }

  const safeDecode = (seg: string): string | null => {
    try {
      return decodeURIComponent(seg);
    } catch {
      return null;
    }
  };

  // 2b. Tenant-scoped connected local compute nodes (`spock cloud status`)
  if (method === "GET" && pathname === "/v1/nodes") {
    const ownerKey =
      typeof tokenRec.githubUserId === "number"
        ? `gh:${tokenRec.githubUserId}`
        : `op:${tokenRec.user}`;
    const nodes = await listOwnerNodes(c.env, ownerKey);
    return c.json({ nodes });
  }

  // 3. Tenant-scoped own-job listing & polling/logs/cancel (`job.user === tokenRec.user`)
  if (method === "GET" && pathname === "/v1/jobs") {
    const status = c.req.query("status") ?? "all";
    const limit = Math.min(100, Math.max(1, Number(c.req.query("limit") ?? "50") || 50));
    const scanLimit = Math.min(500, Math.max(limit * 5, 200));
    const all =
      status === "running"
        ? await storage.listActiveJobs(scanLimit)
        : await storage.listRecentJobs(scanLimit);
    const own = all.filter((job) => job.user === tokenRec.user).slice(0, limit);
    return c.json({ jobs: own });
  }
  const jobMatch = /^\/v1\/jobs\/([^/]+)(?:\/(logs|cancel))?$/.exec(pathname);
  if (jobMatch) {
    const jobId = safeDecode(jobMatch[1]);
    if (!jobId) return c.json({ error: "invalid job id" }, 400);
    const sub = jobMatch[2];
    const allowedJobMethod =
      (!sub && method === "GET") ||
      (sub === "logs" && method === "GET") ||
      (sub === "cancel" && method === "POST");
    if (allowedJobMethod) {
      const job = await storage.getJob(jobId);
      if (!job || job.user !== tokenRec.user) {
        return c.json({ error: "job not found" }, 404);
      }
      return app.fetch(c.req.raw, c.env, c.executionCtx);
    }
    return c.json({ error: "admin tier required" }, 403);
  }

  // 4. Tenant-scoped snapshots (list/get/download ONLY own snapshots; never other tenants')
  if (method === "GET" && pathname === "/v1/snapshots") {
    const wasmHash = c.req.query("wasm_hash") ?? undefined;
    const rawKind = c.req.query("kind");
    const kind = rawKind === "cwasm" || rawKind === "wasi-state" ? rawKind : undefined;
    const all = await storage.listSnapshots({ wasmHash, kind, limit: 200 });
    const own = all.filter((s) => s.user === tokenRec.user);
    return c.json({ snapshots: own });
  }
  const snapMatch = /^\/v1\/snapshots\/([^/]+)$/.exec(pathname);
  if (method === "GET" && snapMatch) {
    const snapId = safeDecode(snapMatch[1]);
    if (!snapId) return c.json({ error: "invalid snapshot id" }, 400);
    const meta = await storage.getSnapshotMeta(snapId);
    if (!meta || meta.user !== tokenRec.user) {
      return c.json({ error: "snapshot not found" }, 404);
    }
    return app.fetch(c.req.raw, c.env, c.executionCtx);
  }
  if (method === "POST" && pathname === "/v1/snapshots") {
    return app.fetch(c.req.raw, c.env, c.executionCtx);
  }

  // 5. Repo-scoped findings (read verified-visible findings; submit private-only findings for allowed repos)
  if (method === "GET" && pathname === "/v1/findings") {
    const repoParam = c.req.query("repo")?.trim().toLowerCase();
    if (repoParam && !allowedRepos.has(repoParam)) {
      return c.json({ error: "forbidden for repository" }, 403);
    }
    const rawStatus = c.req.query("status")?.trim() as FindingStatus | undefined;
    if (rawStatus && !USER_VISIBLE_FINDING_STATUSES.has(rawStatus)) {
      return c.json({ findings: [] });
    }
    const statusParam = rawStatus || undefined;
    const all = await storage.listFindings({
      ...(repoParam ? { repo: repoParam } : {}),
      ...(statusParam ? { status: statusParam } : {}),
      limit: 200,
    });
    const filtered = all.filter(
      (f) =>
        allowedRepos.has(f.repo.toLowerCase()) &&
        USER_VISIBLE_FINDING_STATUSES.has(f.status) &&
        (!statusParam || f.status === statusParam) &&
        (!repoParam || f.repo.toLowerCase() === repoParam),
    );
    return c.json({ findings: filtered });
  }
  if (method === "POST" && pathname === "/v1/findings") {
    let body: Record<string, unknown> | null = null;
    try {
      body = (await c.req.raw.clone().json()) as Record<string, unknown>;
    } catch {
      return c.json({ error: "invalid JSON body" }, 400);
    }
    const repo = typeof body?.repo === "string" ? body.repo.trim().toLowerCase() : "";
    if (!repo || !allowedRepos.has(repo)) {
      return c.json(
        { error: "forbidden: bearer token does not have access to this repository" },
        403,
      );
    }
    const rawCampaignId = typeof body?.campaign_id === "string" ? body.campaign_id.trim() : "";
    if (rawCampaignId) {
      const linkedCampaign = await storage.getCampaign(rawCampaignId);
      if (!linkedCampaign || !allowedRepos.has(linkedCampaign.repo.toLowerCase())) {
        return c.json({ error: `campaign not found: ${rawCampaignId}` }, 404);
      }
      if (linkedCampaign.repo.toLowerCase() !== repo) {
        return c.json(
          { error: `campaign_id '${rawCampaignId}' belongs to '${linkedCampaign.repo}', not '${repo}'` },
          400,
        );
      }
    }
    // Never trust client-supplied visibility: "public", verify_now: true, or force: true for non-admin callers.
    const forcedHeaders = new Headers(c.req.raw.headers);
    forcedHeaders.delete("content-length");
    forcedHeaders.set("content-type", "application/json");
    const forcedReq = new Request(c.req.raw.url, {
      method: "POST",
      headers: forcedHeaders,
      body: JSON.stringify({
        ...body,
        visibility: "private",
        verify_now: false,
        force: false,
      }),
    });
    return app.fetch(forcedReq, c.env, c.executionCtx);
  }
  const findingGetMatch = /^\/v1\/findings\/([^/]+)$/.exec(pathname);
  if (method === "GET" && findingGetMatch) {
    const findingId = safeDecode(findingGetMatch[1]);
    if (!findingId) return c.json({ error: "invalid finding id" }, 400);
    const existing = await storage.getFinding(findingId);
    if (
      !existing ||
      !allowedRepos.has(existing.repo.toLowerCase()) ||
      !USER_VISIBLE_FINDING_STATUSES.has(existing.status)
    ) {
      return c.json({ error: "finding not found" }, 404);
    }
    return app.fetch(c.req.raw, c.env, c.executionCtx);
  }
  const findingReproMatch = /^\/v1\/findings\/([^/]+)\/repro-prompt$/.exec(pathname);
  if (method === "POST" && findingReproMatch) {
    const findingId = safeDecode(findingReproMatch[1]);
    if (!findingId) return c.json({ error: "invalid finding id" }, 400);
    const existing = await storage.getFinding(findingId);
    if (
      !existing ||
      !allowedRepos.has(existing.repo.toLowerCase()) ||
      !USER_VISIBLE_FINDING_STATUSES.has(existing.status)
    ) {
      return c.json({ error: "finding not found" }, 404);
    }
    return app.fetch(c.req.raw, c.env, c.executionCtx);
  }

  // Tenant-scoped campaign log reads (including archived objects/downloads): only campaigns
  // whose repository is in the token's allowlist (or owned by the caller) are visible.
  const campaignLogsMatch =
    /^\/v1\/campaigns\/([^/]+)\/logs(?:\/(archive|download))?$/.exec(pathname);
  if (method === "GET" && campaignLogsMatch) {
    const campId = safeDecode(campaignLogsMatch[1]);
    if (!campId) return c.json({ error: "invalid campaign id" }, 400);
    const camp = await storage.getCampaign(campId);
    if (
      !camp ||
      (!allowedRepos.has(camp.repo.trim().toLowerCase()) && camp.user !== tokenRec.user)
    ) {
      return c.json({ error: "campaign not found" }, 404);
    }
    return app.fetch(c.req.raw, c.env, c.executionCtx);
  }

  // Campaign creation/start is admin-only (non-admins may still read campaigns via the
  // portal and MCP, configure schedules, connect repos, and run inline check/prove).
  if (
    method === "POST" &&
    (pathname === "/v1/campaigns" || /^\/v1\/campaigns\/[^/]+\/start$/.test(pathname))
  ) {
    return c.json({ error: "campaigns can only be started by admins" }, 403);
  }
  if (
    method === "POST" &&
    (/^\/v1\/findings\/[^/]+\/publish$/.test(pathname) ||
      /^\/v1\/findings\/[^/]+\/shepherd\/poll$/.test(pathname))
  ) {
    return c.json({ error: "publishing findings requires an admin" }, 403);
  }

  // Default deny for everything else (including /v1/auth/login, /v1/findings/:id/{publish,verify,triage},
  // PATCH /v1/findings/:id, /v1/campaigns*, /v1/config*, /v1/artifacts/gc, etc.)
  return c.json({ error: "admin tier required" }, 403);
});
publicApp.get("/ws/node", handleNodeWebSocket);
publicApp.get("/ws", async (c) => {
  if (!(await resolvePortalAdminContext(c))) {
    return c.json({ error: "admin tier required" }, 403);
  }
  if (!isSameOriginWebSocket(c.req.raw)) {
    return c.json({ error: "cross-origin WebSocket upgrade rejected" }, 403);
  }
  if (!c.env.EVENT_HUB) return c.json({ error: "EventHub not configured" }, 503);
  return c.env.EVENT_HUB.getByName("global").fetch(c.req.raw);
});
publicApp.all("/mcp", handlePublicMcpRequest);
publicApp.post("/webhooks/github", handleGithubWebhook);
publicApp.all("/api/*", (c) => c.json({ error: "not found" }, 404));
publicApp.all("/admin/api/*", (c) => c.json({ error: "not available on public deployment" }, 404));
publicApp.all("*", serveSpaFallback);

export default {
  fetch(request: Request, env: Env, ctx: ExecutionContext): Response | Promise<Response> {
    return isPublicPortalOnly(env)
      ? publicApp.fetch(request, env, ctx)
      : app.fetch(request, env, ctx);
  },
  async scheduled(_controller: ScheduledController, env: Env, ctx: ExecutionContext): Promise<void> {
    ctx.waitUntil(
      openStorage(env).reapStaleVerifyingFindings().catch(() => undefined),
    );
    if (!env.SNAPSHOTS) return;
    ctx.waitUntil(
      sweepExpiredR2Artifacts(
        env.SNAPSHOTS as unknown as R2ListableBucket,
        Date.now(),
        DEFAULT_ARTIFACT_TTL_MS,
      ).then((res) => {
        if (res.deleted > 0) {
          console.log(
            `[spock-cloud] R2 artifact GC swept ${res.deleted}/${res.scanned} expired object(s)`,
          );
        }
      }),
    );
  },
};
