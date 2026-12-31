// KeystoneDB storage layer (https://keystonedb.leostera.dev) for spock cloud:
// - Table "artifacts": content-addressed SHA-256 blobs chunked across self-splitting SQLite DO shards
//   (wrapped in KeystoneReadCache for immutable zero-latency L1/L2 reads).
// - Table "jobs": active jobs, reverse-chronological job history, and per-job ordered log streams.
// - Table "device_tokens": SHA-256 hashed scoped device tokens minted via Cloudflare Access login.

import type { JsonValue, TupleKey } from "keystonedb/shared";
import { HEX_SHA256 } from "./protocol.ts";

const CHUNK_BYTES = 256 * 1024; // 256 KiB raw -> ~341 KiB base64 JSON string per Keystone row.
const MAX_TS_INVERT = 9_999_999_999_999; // Year 2286 in ms; yields lexicographic newest-first scans.
export const DEFAULT_DEVICE_TOKEN_TTL_MS = 30 * 24 * 60 * 60 * 1000; // 30 days
export const CLI_DEVICE_AUTH_TTL_MS = 10 * 60 * 1000; // 10 minutes
export const FINDING_DEDUP_CLAIM_LEASE_MS = 120_000; // 120s lease before createFinding commits

export function isCasWriteSucceeded(res: unknown): boolean {
  if (res && typeof res === "object") {
    const obj = res as Record<string, unknown>;
    if ("swapped" in obj) return Boolean(obj.swapped);
    if ("written" in obj) return Boolean(obj.written);
    if ("ok" in obj) return Boolean(obj.ok);
  }
  return false;
}

export function isCasRmDeleted(res: unknown): boolean {
  if (res && typeof res === "object" && "deleted" in res) {
    return Boolean((res as Record<string, unknown>).deleted);
  }
  return false;
}

function canonicalJsonEqual(a: JsonValue | undefined, b: JsonValue | undefined): boolean {
  const stable = (v: unknown): string => {
    if (v === null || typeof v !== "object") return JSON.stringify(v);
    if (Array.isArray(v)) return `[${v.map(stable).join(",")}]`;
    const entries = Object.entries(v as Record<string, unknown>).sort(([k1], [k2]) =>
      k1.localeCompare(k2),
    );
    return `{${entries.map(([k, val]) => `${JSON.stringify(k)}:${stable(val)}`).join(",")}}`;
  };
  return stable(a) === stable(b);
}

async function scanAllEntries(
  table: KeystoneTableLike,
  prefix: TupleKey,
  opts?: { readonly pageSize?: number; readonly direction?: "asc" | "desc"; readonly maxTotal?: number },
): Promise<Array<{ readonly key: TupleKey; readonly value: JsonValue }>> {
  const pageSize = opts?.pageSize ?? 500;
  const direction = opts?.direction ?? "asc";
  const maxTotal = opts?.maxTotal ?? 50_000;
  const out: Array<{ readonly key: TupleKey; readonly value: JsonValue }> = [];
  let cursor: string | undefined;
  while (out.length < maxTotal) {
    const res = await table.scan(cursor ?? prefix, {
      limit: Math.min(pageSize, maxTotal - out.length),
      direction,
    });
    for (const entry of res.entries) out.push(entry);
    if (!res.cursor || res.entries.length === 0) break;
    cursor = res.cursor;
  }
  return out;
}

function stripUndefined<T extends Record<string, unknown>>(obj: T): T {
  const out: Record<string, unknown> = {};
  for (const [k, v] of Object.entries(obj)) {
    if (v !== undefined) out[k] = v;
  }
  return out as T;
}

function assertNoUndefinedJson(val: unknown): void {
  if (val === undefined) throw new Error("KEYSTONE JSON value cannot be undefined");
  if (Array.isArray(val)) {
    for (const item of val) assertNoUndefinedJson(item);
  } else if (val && typeof val === "object") {
    for (const [k, v] of Object.entries(val as Record<string, unknown>)) {
      if (v === undefined) {
        throw new Error(`KEYSTONE JSON object property "${k}" cannot be undefined`);
      }
      assertNoUndefinedJson(v);
    }
  }
}

export interface KeystoneTableLike {
  get(key: TupleKey): Promise<{ readonly found: boolean; readonly value?: JsonValue }>;
  put(
    key: TupleKey,
    value: JsonValue,
    options?: { readonly ifAbsent?: true; readonly expected?: JsonValue; readonly ttlMs?: number },
  ): Promise<unknown>;
  rm(key: TupleKey, options?: { readonly expected?: JsonValue }): Promise<unknown>;
  scan(
    target: TupleKey | string,
    options?: {
      readonly limit?: number;
      readonly direction?: "asc" | "desc";
    },
  ): Promise<{
    readonly entries: ReadonlyArray<{ readonly key: TupleKey; readonly value: JsonValue }>;
    readonly cursor: string | null;
  }>;
  count?(prefix: TupleKey): Promise<{ readonly count: number }>;
  stats?(): Promise<{
    readonly totalRows: number;
    readonly totalLiveBytes: number;
    readonly shards: readonly unknown[];
  }>;
}

export type JobKind = "test" | "check" | "prove";
export type JobStatus = "running" | "passed" | "failed" | "error" | "cancelled";
export type ExecutionTier = "tier1-dynamic" | "tier2-container" | "tier2-promoted";

export interface JobRecord {
  readonly id: string;
  readonly kind: JobKind;
  readonly status: JobStatus;
  readonly spec: string;
  readonly testName?: string;
  readonly user: string;
  readonly shardsRequested: number;
  readonly shardsCompleted: number;
  readonly startedAt: number;
  readonly finishedAt?: number;
  readonly updatedAt: number;
  readonly wallMs?: number;
  readonly failedSeed?: number | null;
  readonly runnerIds: readonly string[];
  readonly executionTier?: ExecutionTier;
  readonly promotionReason?: string;
  readonly summary?: string;
  readonly output?: JsonValue;
  /** Containers ran with no outbound network. Absent on legacy records. */
  readonly airgapped?: boolean;
}

export interface JobLogEntry {
  readonly seq: number;
  readonly ts: number;
  readonly level: "info" | "warn" | "error";
  readonly runnerId: string;
  readonly message: string;
}

export interface DeviceTokenRecord {
  readonly id: string;
  readonly user: string;
  readonly email?: string;
  readonly deviceName: string;
  readonly createdAt: number;
  readonly expiresAt?: number;
  readonly revoked: boolean;
  readonly prefix?: string;
  readonly scope?: "user" | "operator";
  readonly githubUserId?: number;
  readonly allowedRepos?: string[];
  readonly tokenHash?: string;
}

export type SnapshotKind = "wasi-state" | "cwasm";

export interface ArtifactMeta {
  readonly hash: string;
  readonly size: number;
  readonly kind: string;
  readonly name: string;
  readonly storage: "keystone" | "r2";
  readonly r2Key?: string;
  readonly chunks?: number;
  readonly createdAt: number;
  readonly expiresAt?: number;
}

export interface SnapshotRecord {
  readonly id: string;
  readonly kind: SnapshotKind;
  readonly wasmHash: string;
  readonly r2Key: string;
  readonly size: number;
  readonly seed?: number;
  readonly steps?: number;
  readonly virtualNs?: number;
  readonly memoryBytes?: number;
  readonly label?: string;
  readonly user: string;
  readonly createdAt: number;
}

export type InstanceTypeName =
  | "lite"
  | "basic"
  | "standard-1"
  | "standard-2"
  | "standard-3"
  | "standard-4";

export const VALID_INSTANCE_TYPES: ReadonlySet<InstanceTypeName> = new Set<InstanceTypeName>([
  "lite",
  "basic",
  "standard-1",
  "standard-2",
  "standard-3",
  "standard-4",
]);

export type ReasoningEffort = "off" | "low" | "medium" | "high";

export interface CampaignDefaults {
  readonly model: string;
  readonly gatewayId: string;
  readonly reasoningEffort: ReasoningEffort;
  readonly temperature: number | null;
  readonly topP: number | null;
  readonly maxTokens: number;
  readonly budgetUsd: number | null;
  readonly maxTokensTotal: number | null;
  readonly durationMs: number;
  readonly maxIterations: number;
  readonly maxConcurrentCampaigns: number;
  readonly updatedAt: number;
  readonly updatedBy?: string;
}

export interface AiPacingState {
  readonly cooldownUntilMs: number;
  readonly reason?: string;
  readonly updatedAt: number;
}

export const DEFAULT_CAMPAIGN_DEFAULTS: CampaignDefaults = {
  model: "@cf/deepseek-ai/deepseek-v4.1-flash-1017",
  gatewayId: "default",
  reasoningEffort: "medium",
  temperature: null,
  topP: null,
  maxTokens: 8192,
  budgetUsd: 2.0,
  maxTokensTotal: 500_000,
  durationMs: 30 * 60 * 1000,
  maxIterations: 40,
  maxConcurrentCampaigns: 2,
  updatedAt: 0,
};

export type RepoVisibility = "public" | "private";
export type CampaignStatus =
  | "active"
  | "running"
  | "paused"
  | "completed"
  | "budget_exhausted"
  | "time_expired"
  | "cancelled";

export interface CampaignRecord {
  readonly id: string;
  readonly repo: string;
  readonly baseSha: string;
  readonly visibility: RepoVisibility;
  readonly ecosystem?: string;
  readonly durationMs?: number;
  readonly budgetUsd?: number;
  readonly spentUsd: number;
  readonly status: CampaignStatus;
  readonly notes?: string;
  readonly user: string;
  readonly startedBy?: string;
  readonly attributedTo?: string;
  readonly modelsRun?: number;
  readonly statesChecked?: number;
  readonly proofsRun?: number;
  readonly obligationsProved?: number;
  readonly elapsedMs?: number;
  /**
   * Opt-in: run this campaign's containers with no outbound network. Absent
   * (legacy records) or false means containers have internet so dependencies
   * can be installed.
   */
  readonly airgapped?: boolean;
  readonly createdAt: number;
  readonly updatedAt: number;
}

export type FindingSeverity = "critical" | "high" | "medium" | "low";
export type FindingStatus =
  | "pending_verify"
  | "verifying"
  | "verified"
  | "rejected"
  | "review"
  | "pr_opened"
  | "merged"
  | "dismissed";

export type FindingTag =
  | "correctness"
  | "safety"
  | "security"
  | "concurrency"
  | "reliability"
  | "performance"
  | "protocol"
  | "api";

export interface FindingSecurityTriage {
  readonly model: string;
  readonly isSecurityConcern: boolean;
  readonly disclosurePath: "private_advisory" | "public_pr";
  readonly securityProbability: number;
  readonly advisoryProbability: number;
  readonly confidence: number;
  readonly vulnerabilityClass: string;
  readonly severityScore: number;
  readonly severityLabel: "none" | "low" | "medium" | "high" | "critical";
  readonly tags: readonly FindingTag[];
  readonly tagScores?: Readonly<Record<string, number>>;
  readonly triagedAt: number;
  readonly overriddenBy?: string;
  readonly error?: string;
}

export type RepoTriggerMode = "on_push" | "on_release" | "nightly" | "manual";

export interface CliDeviceAuthRecord {
  readonly deviceCode: string;
  readonly userCode: string;
  readonly deviceName: string;
  readonly status: "pending" | "approved" | "denied" | "consumed";
  readonly createdAt: number;
  readonly expiresAt: number;
  readonly user?: string;
  readonly email?: string;
  readonly scope?: "user" | "operator";
  readonly githubUserId?: number;
  readonly allowedRepos?: readonly string[];
}

export interface PublicRepoAnalytics {
  readonly repo: string;
  readonly findings_total: number;
  readonly findings_verified: number;
  readonly campaigns_run: number;
  readonly last_activity_at: number;
}

export interface PublicAnalyticsSnapshot {
  readonly totals: {
    readonly campaigns_run: number;
    readonly findings_total: number;
    readonly findings_verified: number;
    readonly public_repos_scanned: number;
  };
  readonly repos: PublicRepoAnalytics[];
  readonly updated_at: number;
}

export interface ConnectedRepoRecord {
  readonly repo: string;
  readonly org: string;
  readonly name: string;
  readonly ecosystem: string;
  readonly role: "admin" | "maintain";
  readonly installationId?: number;
  readonly connected: boolean;
  readonly pvrEnabled: boolean;
  readonly hasSecurityMd: boolean;
  readonly trigger: RepoTriggerMode;
  readonly durationMinutes?: number;
  readonly allowAutoPr: boolean;
  readonly prAsDraft: boolean;
  readonly maxOpenPrs: number;
  readonly preferredNodeId?: string | null;
  readonly updatedLabel?: string;
  readonly connectedBy: string;
  readonly updatedAt: number;
}

export interface PortalUserSettings {
  readonly defaultTrigger: RepoTriggerMode;
  readonly defaultDurationMinutes: number;
  readonly defaultAllowAutoPr: boolean;
  readonly defaultPrAsDraft: boolean;
  readonly defaultMaxOpenPrs: number;
  readonly updatedAt: number;
}

export const DEFAULT_PORTAL_USER_SETTINGS: PortalUserSettings = {
  defaultTrigger: "on_push",
  defaultDurationMinutes: 60,
  defaultAllowAutoPr: false,
  defaultPrAsDraft: true,
  defaultMaxOpenPrs: 2,
  updatedAt: 0,
};

export interface PortalMaintainedRepo {
  readonly repo: string;
  readonly org: string;
  readonly name: string;
  readonly ecosystem: string;
  readonly role: "admin" | "maintain";
  readonly installationId?: number;
  readonly private?: boolean;
  readonly pvrEnabled: boolean;
  readonly hasSecurityMd: boolean;
  readonly defaultBranch: string;
  readonly updatedAt?: string;
}

export type UserTier = "foss" | "pro" | "admin";

export interface UserAccountRecord {
  readonly githubUserId: number;
  readonly login: string;
  readonly avatarUrl?: string;
  readonly email?: string;
  readonly tier: UserTier;
  readonly createdAt: number;
  readonly lastSeenAt: number;
  readonly updatedAt: number;
  readonly updatedBy?: string;
}

export interface PortalGithubSession {
  readonly githubUserId: number;
  readonly login: string;
  readonly avatarUrl?: string;
  readonly email?: string;
  /** Server-side GitHub OAuth user token (NEVER returned to the browser). */
  readonly userAccessToken?: string;
  readonly maintainedRepos: readonly PortalMaintainedRepo[];
  readonly createdAt: number;
  readonly expiresAt: number;
}

export type FindingDisclosureState =
  | "hold"
  | "private_staging"
  | "ghsa_draft"
  | "issue_opened"
  | "pr_opened"
  | "review_followup"
  | "pr_ready"
  | "merged"
  | "disclosed";

export interface FindingRecord {
  readonly id: string;
  readonly campaignId?: string;
  readonly repo: string;
  readonly baseSha: string;
  readonly bugSlug: string;
  readonly title: string;
  readonly severity: FindingSeverity;
  readonly ecosystem: string;
  readonly visibility: RepoVisibility;
  readonly status: FindingStatus;
  readonly dedupKey: string;
  readonly spockSeed?: number;
  readonly spockReplayCmd?: string;
  readonly reproCmd: string;
  readonly suiteCmd?: string;
  readonly lintCmd?: string;
  readonly dstVerifyCmd?: string;
  readonly repoArtifactHash?: string;
  readonly vendorArtifactHash?: string;
  readonly summary?: string;
  readonly rejectionReason?: string;
  readonly verifierDurationMs?: number;
  readonly reproExitCode?: number;
  readonly fixExitCode?: number;
  readonly suiteExitCode?: number;
  readonly lintExitCode?: number;
  readonly dstVerifyExitCode?: number;
  readonly artifactRepo?: string;
  readonly artifactRemote?: string;
  readonly reproFiles: readonly string[];
  readonly fixFiles: readonly string[];
  readonly r2Prefix: string;
  readonly hasBundle: boolean;
  readonly prUrl?: string;
  readonly disclosureState?: FindingDisclosureState;
  readonly githubIssueUrl?: string;
  readonly githubPrNumber?: number;
  readonly ghsaId?: string;
  readonly ghsaUrl?: string;
  readonly privateStagingRepo?: string;
  readonly reviewIterations?: number;
  readonly lastReviewSummary?: string;
  readonly user: string;
  readonly submittedBy?: string;
  readonly attributedTo?: string;
  readonly tags?: readonly string[];
  readonly securityTriage?: FindingSecurityTriage;
  /** Verify this finding in an airgapped VerifierSandbox (no outbound network). */
  readonly airgapped?: boolean;
  readonly createdAt: number;
  readonly updatedAt: number;
  readonly verifiedAt?: number;
}

export interface RunnerConfig {
  /** Maximum concurrent container instances, or null for unlimited (scale as needed). */
  readonly maxInstances: number | null;
  readonly defaultShards: number;
  readonly defaultInstanceType: InstanceTypeName;
  readonly inactivityTimeoutMs: number;
  readonly updatedAt: number;
  readonly updatedBy?: string;
}

export const DEFAULT_RUNNER_CONFIG: RunnerConfig = {
  maxInstances: null,
  defaultShards: 4,
  defaultInstanceType: "standard-1",
  inactivityTimeoutMs: 300_000,
  updatedAt: 0,
};

function encodeBase64(bytes: Uint8Array): string {
  let bin = "";
  const step = 0x8000;
  for (let i = 0; i < bytes.length; i += step) {
    bin += String.fromCharCode(...bytes.subarray(i, Math.min(i + step, bytes.length)));
  }
  return btoa(bin);
}

function decodeBase64(b64: string): Uint8Array {
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) {
    out[i] = bin.charCodeAt(i);
  }
  return out;
}

function invertTs(ms: number): string {
  const clamped = Math.max(0, Math.min(MAX_TS_INVERT, Math.floor(ms)));
  return String(MAX_TS_INVERT - clamped).padStart(13, "0");
}

function asRecord(val: JsonValue | undefined): Record<string, JsonValue> | null {
  if (typeof val !== "object" || val === null || Array.isArray(val)) return null;
  return val as Record<string, JsonValue>;
}

/**
 * Recursively strip `undefined` object properties and coerce non-finite numbers to `null`
 * so values always satisfy KeystoneDB's strict canonical JSON encoder (`@keystonedb/shared`).
 */
export function sanitizeKeystoneJson(value: unknown): JsonValue {
  if (value === null || value === undefined) return null;
  if (typeof value === "boolean" || typeof value === "string") return value;
  if (typeof value === "number") return Number.isFinite(value) ? value : null;
  if (Array.isArray(value)) {
    return value.map((item) => sanitizeKeystoneJson(item));
  }
  if (typeof value === "object") {
    const out: Record<string, JsonValue> = {};
    for (const [k, v] of Object.entries(value as Record<string, unknown>)) {
      if (v !== undefined) {
        out[k] = sanitizeKeystoneJson(v);
      }
    }
    return out;
  }
  return String(value);
}

export class SpockStorage {
  private readonly artifacts: KeystoneTableLike;
  private readonly jobs: KeystoneTableLike;
  private readonly tokens: KeystoneTableLike;
  private readonly snapshots: KeystoneTableLike;
  private readonly config: KeystoneTableLike;
  private readonly campaigns: KeystoneTableLike;
  private readonly findings: KeystoneTableLike;
  private readonly logSeqs = new Map<string, number>();

  constructor(tables: {
    artifacts: KeystoneTableLike;
    jobs: KeystoneTableLike;
    tokens: KeystoneTableLike;
    snapshots?: KeystoneTableLike;
    config?: KeystoneTableLike;
    campaigns?: KeystoneTableLike;
    findings?: KeystoneTableLike;
  }) {
    this.artifacts = tables.artifacts;
    this.jobs = tables.jobs;
    this.tokens = tables.tokens;
    this.snapshots = tables.snapshots ?? new MemoryKeystoneTable();
    this.config = tables.config ?? new MemoryKeystoneTable();
    this.campaigns = tables.campaigns ?? new MemoryKeystoneTable();
    this.findings = tables.findings ?? new MemoryKeystoneTable();
  }

  // -------------------------------------------------------------------------
  // Content-addressed artifacts (table: "artifacts")
  // -------------------------------------------------------------------------

  async hasArtifact(hash: string): Promise<boolean> {
    if (!HEX_SHA256.test(hash)) return false;
    const res = await this.artifacts.get(["meta", hash]);
    return res.found;
  }

  async getArtifactMeta(hash: string): Promise<ArtifactMeta | null> {
    if (!HEX_SHA256.test(hash)) return null;
    const res = await this.artifacts.get(["meta", hash]);
    if (!res.found) return null;
    const rec = asRecord(res.value);
    if (!rec) return null;
    const storage = rec.storage === "r2" ? "r2" : "keystone";
    return {
      hash,
      size: Number(rec.size ?? 0),
      kind: String(rec.kind ?? "blob"),
      name: String(rec.name ?? hash),
      storage,
      ...(typeof rec.r2Key === "string" ? { r2Key: rec.r2Key } : {}),
      ...(typeof rec.chunks === "number" ? { chunks: rec.chunks } : {}),
      createdAt: Number(rec.createdAt ?? 0),
      ...(typeof rec.expiresAt === "number" ? { expiresAt: rec.expiresAt } : {}),
    };
  }

  async putArtifactR2Meta(
    hash: string,
    kind: string,
    name: string,
    size: number,
    r2Key: string,
    ttlMs?: number,
  ): Promise<{ hash: string; size: number; existed: boolean; storage: "r2"; expiresAt?: number }> {
    if (!HEX_SHA256.test(hash)) {
      throw new Error(`invalid artifact hash: ${hash}`);
    }
    const existing = await this.artifacts.get(["meta", hash]);
    if (existing.found) {
      const rec = asRecord(existing.value);
      return {
        hash,
        size: Number(rec?.size ?? size),
        existed: true,
        storage: "r2",
        ...(typeof rec?.expiresAt === "number" ? { expiresAt: rec.expiresAt } : {}),
      };
    }
    const now = Date.now();
    const expiresAt = ttlMs && ttlMs > 0 ? now + ttlMs : undefined;
    await this.artifacts.put(
      ["meta", hash],
      {
        hash,
        size,
        kind,
        name,
        storage: "r2",
        r2Key,
        createdAt: now,
        ...(expiresAt !== undefined ? { expiresAt } : {}),
      },
      { ifAbsent: true, ...(ttlMs && ttlMs > 0 ? { ttlMs } : {}) },
    );
    return {
      hash,
      size,
      existed: false,
      storage: "r2",
      ...(expiresAt !== undefined ? { expiresAt } : {}),
    };
  }

  async refreshArtifactR2MetaTtl(hash: string, ttlMs: number): Promise<number | null> {
    if (!HEX_SHA256.test(hash) || !(ttlMs > 0)) return null;
    const existing = await this.artifacts.get(["meta", hash]);
    if (!existing.found) return null;
    const rec = asRecord(existing.value);
    if (!rec || rec.storage !== "r2") return null;
    const expiresAt = Date.now() + ttlMs;
    await this.artifacts.put(
      ["meta", hash],
      sanitizeKeystoneJson({ ...rec, expiresAt }),
      { ttlMs },
    );
    return expiresAt;
  }

  async checkArtifacts(
    hashes: readonly string[],
  ): Promise<{ present: string[]; missing: string[] }> {
    const present: string[] = [];
    const missing: string[] = [];
    await Promise.all(
      hashes.map(async (h) => {
        if (await this.hasArtifact(h)) present.push(h);
        else missing.push(h);
      }),
    );
    return { present, missing };
  }

  async putArtifact(
    hash: string,
    kind: string,
    name: string,
    data: ArrayBuffer | Uint8Array,
  ): Promise<{ hash: string; size: number; existed: boolean }> {
    if (!HEX_SHA256.test(hash)) {
      throw new Error(`invalid artifact hash: ${hash}`);
    }
    const existing = await this.artifacts.get(["meta", hash]);
    if (existing.found) {
      const rec = asRecord(existing.value);
      return { hash, size: Number(rec?.size ?? 0), existed: true };
    }

    const bytes = data instanceof Uint8Array ? data : new Uint8Array(data);
    const totalChunks = Math.max(1, Math.ceil(bytes.byteLength / CHUNK_BYTES));

    // Write all chunks first, then publish metadata with CAS `ifAbsent: true`
    // so readers never observe partial uploads.
    for (let idx = 0; idx < totalChunks; idx++) {
      const start = idx * CHUNK_BYTES;
      const end = Math.min(start + CHUNK_BYTES, bytes.byteLength);
      const b64 = encodeBase64(bytes.subarray(start, end));
      await this.artifacts.put(["chunk", hash, idx], b64);
    }

    await this.artifacts.put(
      ["meta", hash],
      {
        hash,
        size: bytes.byteLength,
        kind,
        name,
        chunks: totalChunks,
        createdAt: Date.now(),
      },
      { ifAbsent: true },
    );
    return { hash, size: bytes.byteLength, existed: false };
  }

  async getArtifact(hash: string): Promise<ArrayBuffer | null> {
    if (!HEX_SHA256.test(hash)) return null;
    const metaRes = await this.artifacts.get(["meta", hash]);
    if (!metaRes.found) return null;
    const meta = asRecord(metaRes.value);
    if (!meta) return null;
    const totalSize = Number(meta.size ?? 0);
    const totalChunks = Number(meta.chunks ?? 1);
    const out = new Uint8Array(totalSize);

    let offset = 0;
    for (let idx = 0; idx < totalChunks; idx++) {
      const chunkRes = await this.artifacts.get(["chunk", hash, idx]);
      if (!chunkRes.found || typeof chunkRes.value !== "string") return null;
      const slice = decodeBase64(chunkRes.value);
      out.set(slice, offset);
      offset += slice.byteLength;
    }
    return out.buffer;
  }

  // -------------------------------------------------------------------------
  // Jobs & live logs (table: "jobs")
  // -------------------------------------------------------------------------

  async createJob(input: {
    id: string;
    kind: JobKind;
    spec: string;
    testName?: string;
    user: string;
    shardsRequested: number;
    executionTier?: ExecutionTier;
    airgapped?: boolean;
  }): Promise<JobRecord> {
    const now = Date.now();
    const record: JobRecord = {
      id: input.id,
      kind: input.kind,
      status: "running",
      spec: input.spec,
      ...(input.testName ? { testName: input.testName } : {}),
      user: input.user,
      shardsRequested: input.shardsRequested,
      shardsCompleted: 0,
      startedAt: now,
      updatedAt: now,
      runnerIds: [],
      ...(input.executionTier ? { executionTier: input.executionTier } : {}),
      airgapped: input.airgapped === true,
    };
    const inv = invertTs(now);
    const json = record as unknown as JsonValue;
    await Promise.all([
      this.jobs.put(["active", record.id], json),
      this.jobs.put(["job", inv, record.id], json),
      this.jobs.put(["job_by_id", record.id], { inv, record: json }),
    ]);
    await this.appendLog(
      record.id,
      "info",
      "coordinator",
      `started ${record.kind} job for ${record.spec}${record.testName ? `::${record.testName}` : ""} (${record.shardsRequested} shard(s))`,
    );
    return record;
  }

  private async syncJobSecondaryIndexes(
    jobId: string,
    inv: string,
    prevJson: JsonValue,
    nextJson: JsonValue,
    nextWrap: JsonValue,
    isTerminal: boolean,
  ): Promise<void> {
    const syncActive = async () => {
      if (isTerminal) {
        try {
          const res = await this.jobs.rm(["active", jobId], { expected: prevJson });
          if (isCasRmDeleted(res)) return;
        } catch {
          // fall through to conditional drain
        }
        for (let retry = 0; retry < 4; retry++) {
          const cur = await this.jobs.get(["active", jobId]);
          if (!cur.found) return;
          try {
            const res = await this.jobs.rm(["active", jobId], { expected: cur.value });
            if (isCasRmDeleted(res)) return;
          } catch {
            // retry
          }
        }
        return;
      }

      try {
        const res = await this.jobs.put(["active", jobId], nextJson, { expected: prevJson });
        if (isCasWriteSucceeded(res)) return;
      } catch {
        // fall through to primary verification
      }
      for (let retry = 0; retry < 4; retry++) {
        const primary = await this.jobs.get(["job_by_id", jobId]);
        if (!primary.found || !canonicalJsonEqual(primary.value, nextWrap)) return;
        const cur = await this.jobs.get(["active", jobId]);
        if (!cur.found) return; // Never resurrect an active entry after deletion.
        try {
          const res = await this.jobs.put(["active", jobId], nextJson, { expected: cur.value });
          if (isCasWriteSucceeded(res)) return;
        } catch {
          // retry
        }
      }
    };

    const syncJobRow = async () => {
      const key: TupleKey = ["job", inv, jobId];
      try {
        const res = await this.jobs.put(key, nextJson, { expected: prevJson });
        if (isCasWriteSucceeded(res)) return;
      } catch {
        // fall through to primary verification
      }
      for (let retry = 0; retry < 4; retry++) {
        const primary = await this.jobs.get(["job_by_id", jobId]);
        if (!primary.found || !canonicalJsonEqual(primary.value, nextWrap)) return;
        const cur = await this.jobs.get(key);
        if (cur.found && canonicalJsonEqual(cur.value, nextJson)) return;
        try {
          const res = cur.found
            ? await this.jobs.put(key, nextJson, { expected: cur.value })
            : await this.jobs.put(key, nextJson, { ifAbsent: true });
          if (isCasWriteSucceeded(res)) return;
        } catch {
          // retry
        }
      }
    };

    await Promise.all([syncActive(), syncJobRow()]);
  }

  async updateJobProgress(
    jobId: string,
    patch: {
      shardsCompleted?: number;
      runnerIds?: readonly string[];
      executionTier?: ExecutionTier;
      promotionReason?: string;
      summary?: string;
    },
  ): Promise<void> {
    for (let attempt = 0; attempt < 8; attempt++) {
      const existing = await this.jobs.get(["job_by_id", jobId]);
      const wrap = asRecord(existing.value);
      if (!existing.found || !wrap || typeof wrap.inv !== "string") return;
      const prevJson = wrap.record as JsonValue;
      const prev = prevJson as unknown as JobRecord;
      if (prev.status !== "running") return;
      const next: JobRecord = {
        ...prev,
        shardsCompleted: patch.shardsCompleted ?? prev.shardsCompleted,
        runnerIds: patch.runnerIds ?? prev.runnerIds,
        ...(patch.executionTier !== undefined ? { executionTier: patch.executionTier } : {}),
        ...(patch.promotionReason !== undefined ? { promotionReason: patch.promotionReason } : {}),
        ...(patch.summary !== undefined ? { summary: patch.summary } : {}),
        updatedAt: Date.now(),
      };
      const json = sanitizeKeystoneJson(next);
      const nextWrap: JsonValue = { inv: wrap.inv, record: json };
      let swapped = false;
      try {
        const putRes = await this.jobs.put(["job_by_id", jobId], nextWrap, {
          expected: existing.value,
        });
        swapped = isCasWriteSucceeded(putRes);
      } catch {
        swapped = false;
      }
      if (!swapped) continue;
      await this.syncJobSecondaryIndexes(jobId, wrap.inv, prevJson, json, nextWrap, false);
      return;
    }
  }

  async finishJob(
    jobId: string,
    outcome: {
      status: Exclude<JobStatus, "running">;
      shardsCompleted: number;
      wallMs: number;
      runnerIds: readonly string[];
      failedSeed?: number | null;
      executionTier?: ExecutionTier;
      promotionReason?: string;
      summary: string;
      output?: JsonValue;
    },
  ): Promise<JobRecord | null> {
    for (let attempt = 0; attempt < 8; attempt++) {
      const existing = await this.jobs.get(["job_by_id", jobId]);
      const wrap = asRecord(existing.value);
      if (!existing.found || !wrap || typeof wrap.inv !== "string") return null;
      const prevJson = wrap.record as JsonValue;
      const prev = prevJson as unknown as JobRecord;
      if (prev.status !== "running") return null;
      const now = Date.now();
      const next: JobRecord = {
        ...prev,
        status: outcome.status,
        shardsCompleted: outcome.shardsCompleted,
        finishedAt: now,
        updatedAt: now,
        wallMs: outcome.wallMs,
        runnerIds: outcome.runnerIds,
        ...(outcome.failedSeed !== undefined ? { failedSeed: outcome.failedSeed } : {}),
        ...(outcome.executionTier !== undefined ? { executionTier: outcome.executionTier } : {}),
        ...(outcome.promotionReason !== undefined ? { promotionReason: outcome.promotionReason } : {}),
        summary: outcome.summary,
        ...(outcome.output !== undefined ? { output: outcome.output } : {}),
      };
      const json = sanitizeKeystoneJson(next);
      const nextWrap: JsonValue = { inv: wrap.inv, record: json };
      let swapped = false;
      try {
        const putRes = await this.jobs.put(["job_by_id", jobId], nextWrap, {
          expected: existing.value,
        });
        swapped = isCasWriteSucceeded(putRes);
      } catch {
        swapped = false;
      }
      if (!swapped) continue;
      await this.syncJobSecondaryIndexes(jobId, wrap.inv, prevJson, json, nextWrap, true);
      await this.appendLog(
        jobId,
        outcome.status === "error" ? "error" : outcome.status === "cancelled" ? "warn" : "info",
        "coordinator",
        `finished (${outcome.status}) in ${outcome.wallMs}ms: ${outcome.summary}`,
      );
      return next;
    }
    return null;
  }

  async cancelJob(jobId: string, reason = "cancelled by user"): Promise<JobRecord | null> {
    for (let attempt = 0; attempt < 8; attempt++) {
      const existing = await this.jobs.get(["job_by_id", jobId]);
      const wrap = asRecord(existing.value);
      if (!existing.found || !wrap || typeof wrap.inv !== "string") return null;
      const prevJson = wrap.record as JsonValue;
      const prev = prevJson as unknown as JobRecord;
      if (prev.status !== "running") return prev;
      const now = Date.now();
      const wallMs = Math.max(0, now - prev.startedAt);
      const next: JobRecord = {
        ...prev,
        status: "cancelled",
        finishedAt: now,
        updatedAt: now,
        wallMs,
        summary: reason,
      };
      const json = sanitizeKeystoneJson(next);
      const nextWrap: JsonValue = { inv: wrap.inv, record: json };
      let swapped = false;
      try {
        const putRes = await this.jobs.put(["job_by_id", jobId], nextWrap, {
          expected: existing.value,
        });
        swapped = isCasWriteSucceeded(putRes);
      } catch {
        swapped = false;
      }
      if (!swapped) continue;
      await this.syncJobSecondaryIndexes(jobId, wrap.inv, prevJson, json, nextWrap, true);
      await this.appendLog(jobId, "warn", "coordinator", `cancelled after ${wallMs}ms: ${reason}`);
      return next;
    }
    return this.getJob(jobId);
  }

  async appendLog(
    jobId: string,
    level: JobLogEntry["level"],
    runnerId: string,
    message: string,
  ): Promise<JobLogEntry> {
    let prevSeq = this.logSeqs.get(jobId);
    if (prevSeq === undefined) {
      const last = await this.jobs.scan(["log", jobId], { limit: 1, direction: "desc" });
      if (last.entries.length > 0) {
        const lastEntry = last.entries[0].value as unknown as JobLogEntry;
        prevSeq = typeof lastEntry?.seq === "number" ? lastEntry.seq : 0;
      } else {
        prevSeq = 0;
      }
    }
    const base = Math.max(prevSeq, this.logSeqs.get(jobId) ?? 0);
    let seq = base + 1;
    this.logSeqs.set(jobId, seq);
    for (let attempt = 0; attempt < 32; attempt++) {
      const entry: JobLogEntry = {
        seq,
        ts: Date.now(),
        level,
        runnerId,
        message,
      };
      try {
        const res = await this.jobs.put(["log", jobId, seq], entry as unknown as JsonValue, {
          ifAbsent: true,
        });
        if (isCasWriteSucceeded(res)) {
          this.logSeqs.set(jobId, Math.max(seq, this.logSeqs.get(jobId) ?? 0));
          return entry;
        }
      } catch {
        // CAS conflict -> retry with a higher sequence number
      }
      const last = await this.jobs.scan(["log", jobId], { limit: 1, direction: "desc" });
      const lastEntry =
        last.entries.length > 0 ? (last.entries[0].value as unknown as JobLogEntry) : null;
      const observed = typeof lastEntry?.seq === "number" ? lastEntry.seq : seq;
      seq = Math.max(seq + 1, observed + 1, (this.logSeqs.get(jobId) ?? 0) + 1);
      this.logSeqs.set(jobId, seq);
    }
    throw new Error(`CAS conflict appending log for job ${jobId} after retries`);
  }

  async listActiveJobs(limit = 50): Promise<JobRecord[]> {
    const res = await this.jobs.scan(["active"], { limit, direction: "asc" });
    return res.entries.map((e) => e.value as unknown as JobRecord);
  }

  async listRecentJobs(limit = 50): Promise<JobRecord[]> {
    const res = await this.jobs.scan(["job"], { limit, direction: "asc" });
    return res.entries.map((e) => e.value as unknown as JobRecord);
  }

  async getJob(jobId: string): Promise<JobRecord | null> {
    const res = await this.jobs.get(["job_by_id", jobId]);
    const wrap = asRecord(res.value);
    if (!res.found || !wrap) return null;
    return wrap.record as unknown as JobRecord;
  }

  async getJobLogs(jobId: string, afterSeq = 0, limit = 200): Promise<JobLogEntry[]> {
    const out: JobLogEntry[] = [];
    let cursor: string | undefined;
    while (out.length < limit) {
      const res = await this.jobs.scan(cursor ?? ["log", jobId], {
        limit: 500,
        direction: "asc",
      });
      for (const e of res.entries) {
        const entry = e.value as unknown as JobLogEntry;
        if (entry && entry.seq > afterSeq) {
          out.push(entry);
          if (out.length >= limit) break;
        }
      }
      if (!res.cursor || res.entries.length === 0) break;
      cursor = res.cursor;
    }
    return out;
  }

  // -------------------------------------------------------------------------
  // Device tokens (table: "device_tokens")
  // -------------------------------------------------------------------------

  async saveDeviceToken(tokenHash: string, rec: DeviceTokenRecord): Promise<void> {
    const withExpiry: DeviceTokenRecord = {
      ...rec,
      expiresAt:
        typeof rec.expiresAt === "number"
          ? rec.expiresAt
          : rec.createdAt + DEFAULT_DEVICE_TOKEN_TTL_MS,
      tokenHash,
    };
    const full = sanitizeKeystoneJson(withExpiry) as unknown as JsonValue;
    const ownerKey =
      typeof rec.githubUserId === "number" ? `gh:${rec.githubUserId}` : `op:${rec.user}`;
    await Promise.all([
      this.tokens.put(["token", tokenHash], full),
      this.tokens.put(["token_by_user", ownerKey, rec.id], full),
    ]);
  }

  async lookupDeviceToken(
    tokenHash: string,
  ): Promise<{
    user: string;
    email?: string;
    revoked?: boolean;
    expiresAt?: number;
    scope?: "user" | "operator";
    githubUserId?: number;
    allowedRepos?: string[];
  } | null> {
    const rec = await this.lookupDeviceTokenFull(tokenHash);
    if (!rec) return null;
    return {
      user: rec.user,
      ...(typeof rec.email === "string" ? { email: rec.email } : {}),
      revoked: Boolean(rec.revoked),
      ...(typeof rec.expiresAt === "number" ? { expiresAt: rec.expiresAt } : {}),
      ...(rec.scope ? { scope: rec.scope } : {}),
      ...(typeof rec.githubUserId === "number" ? { githubUserId: rec.githubUserId } : {}),
      ...(Array.isArray(rec.allowedRepos) ? { allowedRepos: rec.allowedRepos } : {}),
    };
  }

  async lookupDeviceTokenFull(tokenHash: string): Promise<DeviceTokenRecord | null> {
    const res = await this.tokens.get(["token", tokenHash]);
    if (!res.found) return null;
    const rec = asRecord(res.value);
    if (!rec || typeof rec.user !== "string") return null;
    const typed = rec as unknown as DeviceTokenRecord;
    if (typeof typed.expiresAt === "number" && Date.now() > typed.expiresAt) {
      return null;
    }
    return typed;
  }

  async listUserTokens(ownerKey: string): Promise<DeviceTokenRecord[]> {
    const entries = await scanAllEntries(this.tokens, ["token_by_user", ownerKey], {
      pageSize: 100,
      direction: "asc",
    });
    const now = Date.now();
    return entries
      .map((e) => e.value as unknown as DeviceTokenRecord)
      .filter((t) => t && !t.revoked && (typeof t.expiresAt !== "number" || now <= t.expiresAt))
      .sort((a, b) => b.createdAt - a.createdAt);
  }

  async revokeUserToken(ownerKey: string, tokenId: string): Promise<boolean> {
    const res = await this.tokens.get(["token_by_user", ownerKey, tokenId]);
    if (!res.found || !res.value) return false;
    const rec = res.value as unknown as DeviceTokenRecord;
    const updated = sanitizeKeystoneJson({ ...rec, revoked: true }) as unknown as JsonValue;
    const ops: Promise<unknown>[] = [
      this.tokens.put(["token_by_user", ownerKey, tokenId], updated),
    ];
    if (rec.tokenHash) {
      ops.push(this.tokens.put(["token", rec.tokenHash], updated));
    }
    await Promise.all(ops);
    return true;
  }

  // -------------------------------------------------------------------------
  // CLI Device-Code Login Flow (`spock cloud login`)
  // -------------------------------------------------------------------------

  async putCliDeviceAuth(rec: CliDeviceAuthRecord): Promise<void> {
    // Never persist raw bearer tokens in cli_device; strip any accidental `token` property.
    const { token: _ignored, ...safe } = rec as CliDeviceAuthRecord & { token?: unknown };
    const clean = sanitizeKeystoneJson(safe) as unknown as JsonValue;
    await Promise.all([
      this.tokens.put(["cli_device", rec.deviceCode], clean, { ttlMs: CLI_DEVICE_AUTH_TTL_MS }),
      this.tokens.put(["cli_user_code", rec.userCode.toUpperCase()], rec.deviceCode, {
        ttlMs: CLI_DEVICE_AUTH_TTL_MS,
      }),
    ]);
  }

  async transitionCliDeviceAuth(
    deviceCode: string,
    expected: CliDeviceAuthRecord,
    next: CliDeviceAuthRecord,
  ): Promise<boolean> {
    const { token: _e, ...safeExpected } = expected as CliDeviceAuthRecord & { token?: unknown };
    const { token: _n, ...safeNext } = next as CliDeviceAuthRecord & { token?: unknown };
    try {
      const res = await this.tokens.put(
        ["cli_device", deviceCode],
        sanitizeKeystoneJson(safeNext),
        {
          expected: sanitizeKeystoneJson(safeExpected),
          ttlMs: CLI_DEVICE_AUTH_TTL_MS,
        },
      );
      return isCasWriteSucceeded(res);
    } catch {
      return false;
    }
  }

  async getCliDeviceAuth(deviceCode: string): Promise<CliDeviceAuthRecord | null> {
    const res = await this.tokens.get(["cli_device", deviceCode]);
    if (!res.found || !res.value) return null;
    return res.value as unknown as CliDeviceAuthRecord;
  }

  async getCliDeviceAuthByUserCode(userCode: string): Promise<CliDeviceAuthRecord | null> {
    const idx = await this.tokens.get(["cli_user_code", userCode.trim().toUpperCase()]);
    if (!idx.found || typeof idx.value !== "string") return null;
    return this.getCliDeviceAuth(idx.value);
  }

  async consumeCliDeviceAuth(deviceCode: string, userCode: string): Promise<void> {
    await Promise.all([
      this.tokens.rm(["cli_device", deviceCode]).catch(() => undefined),
      this.tokens.rm(["cli_user_code", userCode.trim().toUpperCase()]).catch(() => undefined),
    ]);
  }

  // -------------------------------------------------------------------------
  // Maintainer Portal: GitHub OAuth Sessions & Connected Repositories
  // -------------------------------------------------------------------------

  async putPortalSession(tokenHash: string, session: PortalGithubSession): Promise<void> {
    await this.tokens.put(["gh_session", tokenHash], sanitizeKeystoneJson(session));
  }

  async getPortalSession(tokenHash: string): Promise<PortalGithubSession | null> {
    const res = await this.tokens.get(["gh_session", tokenHash]);
    if (!res.found || !res.value) return null;
    const sess = res.value as unknown as PortalGithubSession;
    if (typeof sess.expiresAt === "number" && Date.now() > sess.expiresAt) {
      await this.tokens.rm(["gh_session", tokenHash]).catch(() => undefined);
      return null;
    }
    return sess;
  }

  async deletePortalSession(tokenHash: string): Promise<void> {
    await this.tokens.rm(["gh_session", tokenHash]);
  }

  async upsertConnectedRepo(record: ConnectedRepoRecord): Promise<ConnectedRepoRecord> {
    const key = record.repo.trim().toLowerCase();
    const clean = sanitizeKeystoneJson({
      ...record,
      updatedAt: Date.now(),
    }) as unknown as ConnectedRepoRecord;
    await this.config.put(["portal_repo", key], clean as unknown as JsonValue);
    return clean;
  }

  async getConnectedRepo(repo: string): Promise<ConnectedRepoRecord | null> {
    const res = await this.config.get(["portal_repo", repo.trim().toLowerCase()]);
    if (!res.found || !res.value) return null;
    return res.value as unknown as ConnectedRepoRecord;
  }

  async listConnectedRepos(allowedRepos?: ReadonlySet<string>): Promise<ConnectedRepoRecord[]> {
    const entries = await scanAllEntries(this.config, ["portal_repo"], {
      pageSize: 500,
      direction: "asc",
    });
    let rows = entries.map((e) => e.value as unknown as ConnectedRepoRecord);
    if (allowedRepos) {
      rows = rows.filter((r) => allowedRepos.has(r.repo.toLowerCase()));
    }
    return rows;
  }

  async getPortalUserSettings(githubUserId: number): Promise<PortalUserSettings> {
    const hit = await this.config.get(["portal_prefs", String(githubUserId)]);
    if (!hit.found || !hit.value || typeof hit.value !== "object") {
      return { ...DEFAULT_PORTAL_USER_SETTINGS };
    }
    const raw = hit.value as unknown as Partial<PortalUserSettings>;
    return {
      defaultTrigger: raw.defaultTrigger ?? DEFAULT_PORTAL_USER_SETTINGS.defaultTrigger,
      defaultDurationMinutes:
        typeof raw.defaultDurationMinutes === "number"
          ? raw.defaultDurationMinutes
          : DEFAULT_PORTAL_USER_SETTINGS.defaultDurationMinutes,
      defaultAllowAutoPr:
        typeof raw.defaultAllowAutoPr === "boolean"
          ? raw.defaultAllowAutoPr
          : DEFAULT_PORTAL_USER_SETTINGS.defaultAllowAutoPr,
      defaultPrAsDraft:
        typeof raw.defaultPrAsDraft === "boolean"
          ? raw.defaultPrAsDraft
          : DEFAULT_PORTAL_USER_SETTINGS.defaultPrAsDraft,
      defaultMaxOpenPrs:
        typeof raw.defaultMaxOpenPrs === "number"
          ? raw.defaultMaxOpenPrs
          : DEFAULT_PORTAL_USER_SETTINGS.defaultMaxOpenPrs,
      updatedAt: raw.updatedAt ?? 0,
    };
  }

  async putPortalUserSettings(
    githubUserId: number,
    patch: Partial<Omit<PortalUserSettings, "updatedAt">>,
  ): Promise<PortalUserSettings> {
    const cur = await this.getPortalUserSettings(githubUserId);
    const next: PortalUserSettings = {
      defaultTrigger: patch.defaultTrigger ?? cur.defaultTrigger,
      defaultDurationMinutes:
        typeof patch.defaultDurationMinutes === "number"
          ? Math.max(15, Math.min(240, Math.round(patch.defaultDurationMinutes)))
          : cur.defaultDurationMinutes,
      defaultAllowAutoPr:
        typeof patch.defaultAllowAutoPr === "boolean"
          ? patch.defaultAllowAutoPr
          : cur.defaultAllowAutoPr,
      defaultPrAsDraft:
        typeof patch.defaultPrAsDraft === "boolean"
          ? patch.defaultPrAsDraft
          : cur.defaultPrAsDraft,
      defaultMaxOpenPrs:
        typeof patch.defaultMaxOpenPrs === "number"
          ? Math.max(1, Math.min(5, Math.round(patch.defaultMaxOpenPrs)))
          : cur.defaultMaxOpenPrs,
      updatedAt: Date.now(),
    };
    await this.config.put(["portal_prefs", String(githubUserId)], next as unknown as JsonValue);
    return next;
  }

  // -------------------------------------------------------------------------
  // DST WASI snapshots metadata index (table: "snapshots", blobs in R2)
  // -------------------------------------------------------------------------

  async saveSnapshotMeta(rec: SnapshotRecord): Promise<void> {
    const json = rec as unknown as JsonValue;
    const inv = invertTs(rec.createdAt);
    await Promise.all([
      this.snapshots.put(["snapshot", rec.id], json),
      this.snapshots.put(["by_time", inv, rec.id], json),
      this.snapshots.put(["by_wasm", rec.wasmHash, rec.kind, rec.id], json),
    ]);
  }

  async getSnapshotMeta(id: string): Promise<SnapshotRecord | null> {
    const res = await this.snapshots.get(["snapshot", id]);
    if (!res.found) return null;
    return res.value as unknown as SnapshotRecord;
  }

  async findCwasmSnapshot(wasmHash: string): Promise<SnapshotRecord | null> {
    const res = await this.snapshots.scan(["by_wasm", wasmHash, "cwasm"], {
      limit: 1,
      direction: "desc",
    });
    if (res.entries.length === 0) return null;
    return res.entries[0].value as unknown as SnapshotRecord;
  }

  async listSnapshots(opts?: {
    wasmHash?: string;
    kind?: SnapshotKind;
    limit?: number;
  }): Promise<SnapshotRecord[]> {
    const limit = opts?.limit ?? 50;
    const prefix: TupleKey = opts?.wasmHash
      ? opts.kind
        ? ["by_wasm", opts.wasmHash, opts.kind]
        : ["by_wasm", opts.wasmHash]
      : ["by_time"];
    const res = await this.snapshots.scan(prefix, { limit, direction: "asc" });
    const items = res.entries.map((e) => e.value as unknown as SnapshotRecord);
    return opts?.kind && !opts.wasmHash ? items.filter((s) => s.kind === opts.kind) : items;
  }

  // -------------------------------------------------------------------------
  // Runtime runner configuration (table: "config")
  // -------------------------------------------------------------------------

  async getRunnerConfig(): Promise<RunnerConfig> {
    const res = await this.config.get(["runner"]);
    if (!res.found) return DEFAULT_RUNNER_CONFIG;
    const rec = asRecord(res.value);
    if (!rec) return DEFAULT_RUNNER_CONFIG;
    const rawMax = rec.maxInstances;
    const maxInstances =
      rawMax === null || rawMax === undefined
        ? null
        : typeof rawMax === "number" && Number.isInteger(rawMax) && rawMax > 0
          ? rawMax
          : null;
    const defaultShards =
      typeof rec.defaultShards === "number" &&
      Number.isInteger(rec.defaultShards) &&
      rec.defaultShards > 0
        ? rec.defaultShards
        : DEFAULT_RUNNER_CONFIG.defaultShards;
    const defaultInstanceType =
      typeof rec.defaultInstanceType === "string" &&
      VALID_INSTANCE_TYPES.has(rec.defaultInstanceType as InstanceTypeName)
        ? (rec.defaultInstanceType as InstanceTypeName)
        : DEFAULT_RUNNER_CONFIG.defaultInstanceType;
    const inactivityTimeoutMs =
      typeof rec.inactivityTimeoutMs === "number" &&
      Number.isInteger(rec.inactivityTimeoutMs) &&
      rec.inactivityTimeoutMs >= 5_000
        ? rec.inactivityTimeoutMs
        : DEFAULT_RUNNER_CONFIG.inactivityTimeoutMs;
    const updatedAt = typeof rec.updatedAt === "number" ? rec.updatedAt : 0;
    const updatedBy = typeof rec.updatedBy === "string" ? rec.updatedBy : undefined;
    return {
      maxInstances,
      defaultShards,
      defaultInstanceType,
      inactivityTimeoutMs,
      updatedAt,
      ...(updatedBy ? { updatedBy } : {}),
    };
  }

  async updateRunnerConfig(
    patch: {
      maxInstances?: number | null;
      defaultShards?: number;
      defaultInstanceType?: string;
      inactivityTimeoutMs?: number;
    },
    updatedBy?: string,
  ): Promise<RunnerConfig> {
    const cur = await this.getRunnerConfig();
    let maxInstances = cur.maxInstances;
    if ("maxInstances" in patch) {
      if (patch.maxInstances === null) {
        maxInstances = null;
      } else if (
        typeof patch.maxInstances === "number" &&
        Number.isInteger(patch.maxInstances) &&
        patch.maxInstances > 0
      ) {
        maxInstances = patch.maxInstances;
      } else {
        throw new Error("maxInstances must be a positive integer or null (unlimited)");
      }
    }
    let defaultShards = cur.defaultShards;
    if (patch.defaultShards !== undefined) {
      if (
        typeof patch.defaultShards !== "number" ||
        !Number.isInteger(patch.defaultShards) ||
        patch.defaultShards < 1
      ) {
        throw new Error("defaultShards must be a positive integer");
      }
      defaultShards = patch.defaultShards;
    }
    let defaultInstanceType = cur.defaultInstanceType;
    if (patch.defaultInstanceType !== undefined) {
      if (!VALID_INSTANCE_TYPES.has(patch.defaultInstanceType as InstanceTypeName)) {
        throw new Error(
          `invalid defaultInstanceType: expected one of ${Array.from(VALID_INSTANCE_TYPES).join(", ")}`,
        );
      }
      defaultInstanceType = patch.defaultInstanceType as InstanceTypeName;
    }
    let inactivityTimeoutMs = cur.inactivityTimeoutMs;
    if (patch.inactivityTimeoutMs !== undefined) {
      if (
        typeof patch.inactivityTimeoutMs !== "number" ||
        !Number.isInteger(patch.inactivityTimeoutMs) ||
        patch.inactivityTimeoutMs < 5_000
      ) {
        throw new Error("inactivityTimeoutMs must be an integer >= 5000");
      }
      inactivityTimeoutMs = patch.inactivityTimeoutMs;
    }
    const next: RunnerConfig = {
      maxInstances,
      defaultShards,
      defaultInstanceType,
      inactivityTimeoutMs,
      updatedAt: Date.now(),
      ...(updatedBy ? { updatedBy } : {}),
    };
    await this.config.put(["runner"], next as unknown as JsonValue);
    return next;
  }

  async getCampaignDefaults(): Promise<CampaignDefaults> {
    const res = await this.config.get(["campaign_defaults"]);
    const raw = asRecord(res.value);
    if (!res.found || !raw) return { ...DEFAULT_CAMPAIGN_DEFAULTS };
    const effort = raw.reasoningEffort;
    return {
      model:
        typeof raw.model === "string" && raw.model.trim()
          ? raw.model.trim()
          : DEFAULT_CAMPAIGN_DEFAULTS.model,
      gatewayId:
        typeof raw.gatewayId === "string" && raw.gatewayId.trim()
          ? raw.gatewayId.trim()
          : DEFAULT_CAMPAIGN_DEFAULTS.gatewayId,
      reasoningEffort:
        effort === "off" || effort === "low" || effort === "medium" || effort === "high"
          ? effort
          : DEFAULT_CAMPAIGN_DEFAULTS.reasoningEffort,
      temperature:
        typeof raw.temperature === "number" && Number.isFinite(raw.temperature)
          ? raw.temperature
          : null,
      topP: typeof raw.topP === "number" && Number.isFinite(raw.topP) ? raw.topP : null,
      maxTokens:
        typeof raw.maxTokens === "number" && Number.isInteger(raw.maxTokens) && raw.maxTokens >= 256
          ? raw.maxTokens
          : DEFAULT_CAMPAIGN_DEFAULTS.maxTokens,
      budgetUsd:
        raw.budgetUsd === null
          ? null
          : typeof raw.budgetUsd === "number" && Number.isFinite(raw.budgetUsd) && raw.budgetUsd >= 0.05
            ? raw.budgetUsd
            : DEFAULT_CAMPAIGN_DEFAULTS.budgetUsd,
      maxTokensTotal:
        raw.maxTokensTotal === null
          ? null
          : typeof raw.maxTokensTotal === "number" &&
              Number.isInteger(raw.maxTokensTotal) &&
              raw.maxTokensTotal >= 1000
            ? raw.maxTokensTotal
            : DEFAULT_CAMPAIGN_DEFAULTS.maxTokensTotal,
      durationMs:
        typeof raw.durationMs === "number" && Number.isInteger(raw.durationMs) && raw.durationMs >= 60_000
          ? raw.durationMs
          : DEFAULT_CAMPAIGN_DEFAULTS.durationMs,
      maxIterations:
        typeof raw.maxIterations === "number" &&
        Number.isInteger(raw.maxIterations) &&
        raw.maxIterations >= 1
          ? raw.maxIterations
          : DEFAULT_CAMPAIGN_DEFAULTS.maxIterations,
      maxConcurrentCampaigns:
        typeof raw.maxConcurrentCampaigns === "number" &&
        Number.isInteger(raw.maxConcurrentCampaigns) &&
        raw.maxConcurrentCampaigns >= 1
          ? Math.min(20, raw.maxConcurrentCampaigns)
          : DEFAULT_CAMPAIGN_DEFAULTS.maxConcurrentCampaigns,
      updatedAt: typeof raw.updatedAt === "number" ? raw.updatedAt : 0,
      ...(typeof raw.updatedBy === "string" ? { updatedBy: raw.updatedBy } : {}),
    };
  }

  async updateCampaignDefaults(
    patch: {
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
      maxConcurrentCampaigns?: number;
    },
    updatedBy?: string,
  ): Promise<CampaignDefaults> {
    const cur = await this.getCampaignDefaults();
    let model = cur.model;
    if (patch.model !== undefined) {
      const m = patch.model.trim();
      if (!m || m.length > 160) throw new Error("model must be a non-empty model ID");
      model = m;
    }
    let gatewayId = cur.gatewayId;
    if (patch.gatewayId !== undefined) {
      const g = patch.gatewayId.trim();
      if (!g || g.length > 80) throw new Error("gatewayId must be non-empty");
      gatewayId = g;
    }
    let reasoningEffort = cur.reasoningEffort;
    if (patch.reasoningEffort !== undefined) {
      if (
        patch.reasoningEffort !== "off" &&
        patch.reasoningEffort !== "low" &&
        patch.reasoningEffort !== "medium" &&
        patch.reasoningEffort !== "high"
      ) {
        throw new Error("reasoningEffort must be one of: off, low, medium, high");
      }
      reasoningEffort = patch.reasoningEffort;
    }
    let temperature = cur.temperature;
    if ("temperature" in patch) {
      if (patch.temperature === null) {
        temperature = null;
      } else if (
        typeof patch.temperature === "number" &&
        Number.isFinite(patch.temperature) &&
        patch.temperature >= 0 &&
        patch.temperature <= 2
      ) {
        temperature = Number(patch.temperature.toFixed(2));
      } else {
        throw new Error("temperature must be between 0 and 2, or null");
      }
    }
    let topP = cur.topP;
    if ("topP" in patch) {
      if (patch.topP === null) {
        topP = null;
      } else if (
        typeof patch.topP === "number" &&
        Number.isFinite(patch.topP) &&
        patch.topP > 0 &&
        patch.topP <= 1
      ) {
        topP = Number(patch.topP.toFixed(2));
      } else {
        throw new Error("topP must be between 0 and 1, or null");
      }
    }
    let maxTokens = cur.maxTokens;
    if (patch.maxTokens !== undefined) {
      if (
        typeof patch.maxTokens !== "number" ||
        !Number.isInteger(patch.maxTokens) ||
        patch.maxTokens < 256 ||
        patch.maxTokens > 1_000_000
      ) {
        throw new Error("maxTokens must be an integer between 256 and 1000000");
      }
      maxTokens = patch.maxTokens;
    }
    let budgetUsd = cur.budgetUsd;
    if ("budgetUsd" in patch) {
      if (patch.budgetUsd === null) {
        budgetUsd = null;
      } else if (
        typeof patch.budgetUsd === "number" &&
        Number.isFinite(patch.budgetUsd) &&
        patch.budgetUsd >= 0.05 &&
        patch.budgetUsd <= 100_000
      ) {
        budgetUsd = Number(patch.budgetUsd.toFixed(2));
      } else {
        throw new Error("budgetUsd must be between 0.05 and 100000, or null");
      }
    }
    let maxTokensTotal = cur.maxTokensTotal;
    if ("maxTokensTotal" in patch) {
      if (patch.maxTokensTotal === null) {
        maxTokensTotal = null;
      } else if (
        typeof patch.maxTokensTotal === "number" &&
        Number.isInteger(patch.maxTokensTotal) &&
        patch.maxTokensTotal >= 1000 &&
        patch.maxTokensTotal <= 10_000_000_000
      ) {
        maxTokensTotal = patch.maxTokensTotal;
      } else {
        throw new Error("maxTokensTotal must be an integer >= 1000, or null");
      }
    }
    if (budgetUsd === null && maxTokensTotal === null) {
      throw new Error("At least one of budgetUsd or maxTokensTotal must be set");
    }
    let durationMs = cur.durationMs;
    if (patch.durationMs !== undefined) {
      if (
        typeof patch.durationMs !== "number" ||
        !Number.isInteger(patch.durationMs) ||
        patch.durationMs < 60_000
      ) {
        throw new Error("durationMs must be an integer >= 60000");
      }
      durationMs = patch.durationMs;
    }
    let maxIterations = cur.maxIterations;
    if (patch.maxIterations !== undefined) {
      if (
        typeof patch.maxIterations !== "number" ||
        !Number.isInteger(patch.maxIterations) ||
        patch.maxIterations < 1 ||
        patch.maxIterations > 50_000
      ) {
        throw new Error("maxIterations must be an integer between 1 and 50000");
      }
      maxIterations = patch.maxIterations;
    }
    let maxConcurrentCampaigns = cur.maxConcurrentCampaigns;
    if (patch.maxConcurrentCampaigns !== undefined) {
      if (
        typeof patch.maxConcurrentCampaigns !== "number" ||
        !Number.isInteger(patch.maxConcurrentCampaigns) ||
        patch.maxConcurrentCampaigns < 1 ||
        patch.maxConcurrentCampaigns > 20
      ) {
        throw new Error("maxConcurrentCampaigns must be an integer between 1 and 20");
      }
      maxConcurrentCampaigns = patch.maxConcurrentCampaigns;
    }
    const next: CampaignDefaults = {
      model,
      gatewayId,
      reasoningEffort,
      temperature,
      topP,
      maxTokens,
      budgetUsd,
      maxTokensTotal,
      durationMs,
      maxIterations,
      maxConcurrentCampaigns,
      updatedAt: Date.now(),
      ...(updatedBy ? { updatedBy } : {}),
    };
    await this.config.put(["campaign_defaults"], sanitizeKeystoneJson(next));
    return next;
  }

  async getAiPacing(): Promise<AiPacingState> {
    const res = await this.config.get(["ai_pacing"]);
    const obj = res.found ? asRecord(res.value) : null;
    if (!obj) return { cooldownUntilMs: 0, updatedAt: 0 };
    return {
      cooldownUntilMs: typeof obj.cooldownUntilMs === "number" ? obj.cooldownUntilMs : 0,
      ...(typeof obj.reason === "string" ? { reason: obj.reason } : {}),
      updatedAt: typeof obj.updatedAt === "number" ? obj.updatedAt : 0,
    };
  }

  async recordAiCooldown(untilMs: number, reason: string): Promise<AiPacingState> {
    const cur = await this.getAiPacing();
    const effectiveUntil = Math.max(cur.cooldownUntilMs, Math.floor(untilMs));
    const next: AiPacingState = {
      cooldownUntilMs: effectiveUntil,
      reason: reason.slice(0, 240),
      updatedAt: Date.now(),
    };
    await this.config.put(["ai_pacing"], sanitizeKeystoneJson(next));
    return next;
  }

  // -------------------------------------------------------------------------
  // DST Campaigns (table: "campaigns")
  // -------------------------------------------------------------------------

  async createCampaign(input: {
    id: string;
    repo: string;
    baseSha: string;
    visibility: RepoVisibility;
    ecosystem?: string;
    durationMs?: number;
    budgetUsd?: number;
    notes?: string;
    user: string;
    startedBy?: string;
    attributedTo?: string;
    airgapped?: boolean;
  }): Promise<CampaignRecord> {
    const now = Date.now();
    const record: CampaignRecord = {
      id: input.id,
      repo: input.repo,
      baseSha: input.baseSha,
      visibility: input.visibility,
      ...(input.ecosystem ? { ecosystem: input.ecosystem } : {}),
      ...(input.durationMs !== undefined ? { durationMs: input.durationMs } : {}),
      ...(input.budgetUsd !== undefined ? { budgetUsd: input.budgetUsd } : {}),
      spentUsd: 0,
      status: "active",
      ...(input.notes ? { notes: input.notes } : {}),
      user: input.user,
      startedBy: input.startedBy ?? input.user,
      attributedTo: input.attributedTo ?? input.startedBy ?? input.user,
      airgapped: input.airgapped === true,
      createdAt: now,
      updatedAt: now,
    };
    const inv = invertTs(now);
    const json = sanitizeKeystoneJson(record);
    await Promise.all([
      this.campaigns.put(["campaign", inv, record.id], json),
      this.campaigns.put(["campaign_by_id", record.id], { inv, record: json }),
    ]);
    await this.bumpAnalytics({
      repo: record.repo,
      visibility: record.visibility,
      campaignsDelta: 1,
      ts: record.createdAt,
    }).catch(() => undefined);
    return record;
  }

  async getCampaign(id: string): Promise<CampaignRecord | null> {
    const res = await this.campaigns.get(["campaign_by_id", id]);
    const wrap = asRecord(res.value);
    if (!res.found || !wrap) return null;
    return wrap.record as unknown as CampaignRecord;
  }

  async listCampaigns(limit = 50): Promise<CampaignRecord[]> {
    const res = await this.campaigns.scan(["campaign"], { limit, direction: "asc" });
    return res.entries.map((e) => e.value as unknown as CampaignRecord);
  }

  async updateCampaign(
    id: string,
    patch: Partial<
      Pick<
        CampaignRecord,
        | "status"
        | "spentUsd"
        | "notes"
        | "startedBy"
        | "attributedTo"
        | "modelsRun"
        | "statesChecked"
        | "proofsRun"
        | "obligationsProved"
        | "elapsedMs"
      >
    >,
  ): Promise<CampaignRecord | null> {
    const res = await this.campaigns.get(["campaign_by_id", id]);
    const wrap = asRecord(res.value);
    if (!res.found || !wrap || typeof wrap.inv !== "string") return null;
    const prev = wrap.record as unknown as CampaignRecord;
    const next: CampaignRecord = {
      ...prev,
      ...(patch.status !== undefined ? { status: patch.status } : {}),
      ...(patch.spentUsd !== undefined ? { spentUsd: patch.spentUsd } : {}),
      ...(patch.notes !== undefined ? { notes: patch.notes } : {}),
      ...(patch.startedBy !== undefined ? { startedBy: patch.startedBy } : {}),
      ...(patch.attributedTo !== undefined ? { attributedTo: patch.attributedTo } : {}),
      ...(patch.modelsRun !== undefined ? { modelsRun: patch.modelsRun } : {}),
      ...(patch.statesChecked !== undefined ? { statesChecked: patch.statesChecked } : {}),
      ...(patch.proofsRun !== undefined ? { proofsRun: patch.proofsRun } : {}),
      ...(patch.obligationsProved !== undefined
        ? { obligationsProved: patch.obligationsProved }
        : {}),
      ...(patch.elapsedMs !== undefined ? { elapsedMs: patch.elapsedMs } : {}),
      updatedAt: Date.now(),
    };
    const json = sanitizeKeystoneJson(next);
    await Promise.all([
      this.campaigns.put(["campaign", wrap.inv, id], json),
      this.campaigns.put(["campaign_by_id", id], { inv: wrap.inv, record: json }),
    ]);
    return next;
  }

  // -------------------------------------------------------------------------
  // Verified 2-Commit Findings (table: "findings")
  // -------------------------------------------------------------------------

  async findFindingByDedupKey(dedupKey: string): Promise<FindingRecord | null> {
    const idx = await this.findings.get(["dedup", dedupKey]);
    if (!idx.found || typeof idx.value !== "string") return null;
    return this.getFinding(idx.value);
  }

  async claimFindingDedupKey(
    dedupKey: string,
    findingId: string,
  ): Promise<{ claimed: boolean; existingId?: string }> {
    try {
      const res = await this.findings.put(["dedup", dedupKey], findingId, {
        ifAbsent: true,
        ttlMs: FINDING_DEDUP_CLAIM_LEASE_MS,
      });
      if (isCasWriteSucceeded(res)) {
        return { claimed: true };
      }
    } catch {
      // CAS conflict -> already claimed
    }
    const idx = await this.findings.get(["dedup", dedupKey]);
    return {
      claimed: false,
      ...(idx.found && typeof idx.value === "string" ? { existingId: idx.value } : {}),
    };
  }

  async releaseFindingDedupKey(dedupKey: string, expectedFindingId: string): Promise<void> {
    await this.findings
      .rm(["dedup", dedupKey], { expected: expectedFindingId })
      .catch(() => undefined);
  }

  async createFinding(
    record: FindingRecord,
    opts?: { force?: boolean; dedupClaimed?: boolean },
  ): Promise<{ finding: FindingRecord; deduplicated: boolean }> {
    const clean = sanitizeKeystoneJson(record) as unknown as FindingRecord;
    if (!opts?.force && !opts?.dedupClaimed) {
      const existing = await this.findFindingByDedupKey(clean.dedupKey);
      if (existing) {
        return { finding: existing, deduplicated: true };
      }
    }
    if (opts?.dedupClaimed && !opts?.force) {
      let committed = false;
      try {
        const putRes = await this.findings.put(["dedup", clean.dedupKey], clean.id, {
          expected: clean.id,
        });
        committed = isCasWriteSucceeded(putRes);
      } catch {
        committed = false;
      }
      if (!committed) {
        const existing = await this.findFindingByDedupKey(clean.dedupKey);
        if (existing) {
          return { finding: existing, deduplicated: true };
        }
        throw new Error(
          `dedup claim lost for finding ${clean.id} (key=${clean.dedupKey}) before commit`,
        );
      }
    }
    const inv = invertTs(clean.createdAt);
    const json = clean as unknown as JsonValue;
    const repoLower = clean.repo.trim().toLowerCase();
    const writes: Promise<unknown>[] = [
      this.findings.put(["finding", inv, clean.id], json),
      this.findings.put(["finding_by_id", clean.id], { inv, record: json }),
      ...(!opts?.dedupClaimed || opts?.force
        ? [this.findings.put(["dedup", clean.dedupKey], clean.id)]
        : []),
      this.findings.put(["finding_by_repo", repoLower, inv, clean.id], json),
      this.findings.put(["finding_by_status", clean.status, inv, clean.id], json),
    ];
    if (clean.campaignId) {
      writes.push(this.findings.put(["finding_by_campaign", clean.campaignId, inv, clean.id], json));
    }
    await Promise.all(writes);
    const isVerified =
      clean.status === "verified" ||
      clean.status === "review" ||
      clean.status === "pr_opened" ||
      clean.status === "merged";
    await this.bumpAnalytics({
      repo: clean.repo,
      visibility: clean.visibility,
      findingsTotalDelta: 1,
      findingsVerifiedDelta: isVerified ? 1 : 0,
      ts: clean.createdAt,
    }).catch(() => undefined);
    return { finding: clean, deduplicated: false };
  }

  async getFinding(id: string): Promise<FindingRecord | null> {
    const res = await this.findings.get(["finding_by_id", id]);
    const wrap = asRecord(res.value);
    if (!res.found || !wrap) return null;
    return wrap.record as unknown as FindingRecord;
  }

  private async scanFindingsPrefix(
    prefix: TupleKey,
    limit: number,
    predicate?: (f: FindingRecord) => boolean,
  ): Promise<{ rows: FindingRecord[]; scannedAny: boolean }> {
    const out: FindingRecord[] = [];
    let scannedAny = false;
    let cursor: string | undefined;
    while (out.length < limit) {
      const pageLimit = predicate ? Math.min(200, Math.max(limit * 2, 50)) : Math.min(200, limit - out.length);
      const res = await this.findings.scan(cursor ?? prefix, {
        limit: pageLimit,
        direction: "asc",
      });
      if (res.entries.length > 0) scannedAny = true;
      for (const e of res.entries) {
        const f = e.value as unknown as FindingRecord;
        if (!f) continue;
        if (!predicate || predicate(f)) {
          out.push(f);
          if (out.length >= limit) break;
        }
      }
      if (!res.cursor || res.entries.length === 0) break;
      cursor = res.cursor;
    }
    return { rows: out, scannedAny };
  }

  async listFindings(filter?: {
    status?: FindingStatus;
    repo?: string;
    campaignId?: string;
    limit?: number;
  }): Promise<FindingRecord[]> {
    const limit = Math.min(200, Math.max(1, filter?.limit ?? 50));
    const repoQuery = filter?.repo?.trim().toLowerCase();
    const matchesAll = (f: FindingRecord): boolean => {
      if (filter?.status && f.status !== filter.status) return false;
      if (repoQuery && !f.repo.toLowerCase().includes(repoQuery)) return false;
      if (filter?.campaignId && f.campaignId !== filter.campaignId) return false;
      return true;
    };

    // Prefer secondary indexes when filtering, with fallback to primary scan for substring repo queries
    // or legacy rows written before secondary indexes existed.
    if (filter?.campaignId) {
      const indexed = await this.scanFindingsPrefix(
        ["finding_by_campaign", filter.campaignId],
        limit,
        matchesAll,
      );
      if (indexed.scannedAny) return indexed.rows;
    } else if (repoQuery && repoQuery.includes("/")) {
      const indexed = await this.scanFindingsPrefix(
        ["finding_by_repo", repoQuery],
        limit,
        matchesAll,
      );
      if (indexed.scannedAny) return indexed.rows;
    } else if (filter?.status) {
      const indexed = await this.scanFindingsPrefix(
        ["finding_by_status", filter.status],
        limit,
        matchesAll,
      );
      if (indexed.scannedAny) return indexed.rows;
    }

    const fallback = await this.scanFindingsPrefix(
      ["finding"],
      limit,
      filter?.status || repoQuery || filter?.campaignId ? matchesAll : undefined,
    );
    return fallback.rows;
  }

  async updateFinding(
    id: string,
    patch: Partial<
      Pick<
        FindingRecord,
        | "status"
        | "summary"
        | "rejectionReason"
        | "verifierDurationMs"
        | "reproExitCode"
        | "fixExitCode"
        | "suiteExitCode"
        | "lintExitCode"
        | "dstVerifyExitCode"
        | "hasBundle"
        | "prUrl"
        | "disclosureState"
        | "githubIssueUrl"
        | "githubPrNumber"
        | "ghsaId"
        | "ghsaUrl"
        | "privateStagingRepo"
        | "reviewIterations"
        | "lastReviewSummary"
        | "verifiedAt"
        | "repoArtifactHash"
        | "vendorArtifactHash"
        | "artifactRepo"
        | "artifactRemote"
        | "submittedBy"
        | "attributedTo"
        | "tags"
        | "securityTriage"
      >
    >,
    guard?: (prev: FindingRecord) => boolean,
  ): Promise<FindingRecord | null> {
    for (let attempt = 0; attempt < 8; attempt++) {
      const res = await this.findings.get(["finding_by_id", id]);
      const wrap = asRecord(res.value);
      if (!res.found || !wrap || typeof wrap.inv !== "string") return null;
      const prevJson = wrap.record as JsonValue;
      const prev = prevJson as unknown as FindingRecord;
      if (guard && !guard(prev)) return null;
      const next = sanitizeKeystoneJson({
        ...prev,
        ...patch,
        updatedAt: Date.now(),
      }) as unknown as FindingRecord;
      const json = next as unknown as JsonValue;
      const nextWrap: JsonValue = { inv: wrap.inv, record: json };
      let swapped = false;
      try {
        const putRes = await this.findings.put(["finding_by_id", id], nextWrap, {
          expected: res.value,
        });
        swapped = isCasWriteSucceeded(putRes);
      } catch {
        swapped = false;
      }
      if (!swapped) continue;

      const inv = wrap.inv;
      const repoLower = next.repo.trim().toLowerCase();
      const syncFindingRow = async (key: TupleKey) => {
        try {
          const putRes = await this.findings.put(key, json, { expected: prevJson });
          if (isCasWriteSucceeded(putRes)) return;
        } catch {
          // fall through to primary verification
        }
        for (let retry = 0; retry < 4; retry++) {
          const primary = await this.findings.get(["finding_by_id", id]);
          if (!primary.found || !canonicalJsonEqual(primary.value, nextWrap)) return;
          const cur = await this.findings.get(key);
          if (cur.found && canonicalJsonEqual(cur.value, json)) return;
          try {
            const putRes = cur.found
              ? await this.findings.put(key, json, { expected: cur.value })
              : await this.findings.put(key, json, { ifAbsent: true });
            if (isCasWriteSucceeded(putRes)) return;
          } catch {
            // retry
          }
        }
      };

      const ops: Promise<unknown>[] = [
        syncFindingRow(["finding", inv, id]),
        syncFindingRow(["finding_by_repo", repoLower, inv, id]),
      ];
      if (prev.status === next.status) {
        ops.push(syncFindingRow(["finding_by_status", next.status, inv, id]));
      } else {
        const oldStatusKey: TupleKey = ["finding_by_status", prev.status, inv, id];
        const newStatusKey: TupleKey = ["finding_by_status", next.status, inv, id];
        ops.push(
          (async () => {
            try {
              const rmRes = await this.findings.rm(oldStatusKey, { expected: prevJson });
              if (isCasRmDeleted(rmRes)) return;
            } catch {
              // fall through
            }
            for (let retry = 0; retry < 4; retry++) {
              const primary = await this.findings.get(["finding_by_id", id]);
              const pWrap = asRecord(primary.value);
              const pRec = pWrap?.record as unknown as FindingRecord | undefined;
              if (!primary.found || !pRec || pRec.status === prev.status) return;
              const cur = await this.findings.get(oldStatusKey);
              if (!cur.found) return;
              try {
                const rmRes = await this.findings.rm(oldStatusKey, { expected: cur.value });
                if (isCasRmDeleted(rmRes)) return;
              } catch {
                // retry
              }
            }
          })(),
        );
        ops.push(
          (async () => {
            const postCheckAndCleanup = async () => {
              const primary = await this.findings.get(["finding_by_id", id]);
              const pWrap = asRecord(primary.value);
              const pRec = pWrap?.record as unknown as FindingRecord | undefined;
              if (primary.found && pRec && pRec.status !== next.status) {
                await this.findings.rm(newStatusKey, { expected: json }).catch(() => undefined);
              }
            };
            try {
              const putRes = await this.findings.put(newStatusKey, json, { ifAbsent: true });
              if (isCasWriteSucceeded(putRes)) {
                await postCheckAndCleanup();
                return;
              }
            } catch {
              // fall through
            }
            for (let retry = 0; retry < 4; retry++) {
              const primary = await this.findings.get(["finding_by_id", id]);
              if (!primary.found || !canonicalJsonEqual(primary.value, nextWrap)) return;
              const cur = await this.findings.get(newStatusKey);
              if (cur.found && canonicalJsonEqual(cur.value, json)) {
                await postCheckAndCleanup();
                return;
              }
              try {
                const putRes = cur.found
                  ? await this.findings.put(newStatusKey, json, { expected: cur.value })
                  : await this.findings.put(newStatusKey, json, { ifAbsent: true });
                if (isCasWriteSucceeded(putRes)) {
                  await postCheckAndCleanup();
                  return;
                }
              } catch {
                // retry
              }
            }
          })(),
        );
      }
      if (next.campaignId) {
        ops.push(syncFindingRow(["finding_by_campaign", next.campaignId, inv, id]));
      }
      await Promise.all(ops);
      const verifiedStatuses = new Set<FindingStatus>(["verified", "review", "pr_opened", "merged"]);
      const wasVerified = verifiedStatuses.has(prev.status);
      const nowVerified = verifiedStatuses.has(next.status);
      if (wasVerified !== nowVerified) {
        await this.bumpAnalytics({
          repo: next.repo,
          visibility: next.visibility,
          findingsVerifiedDelta: nowVerified ? 1 : -1,
          ts: next.updatedAt,
        }).catch(() => undefined);
      }
      return next;
    }
    throw new Error(`CAS conflict updating finding ${id} after retries`);
  }

  // -------------------------------------------------------------------------
  // Ready Public Analytics (`GET /api/stats`) — event-driven KeystoneDB counters
  // Private repos contribute to grand campaign/finding totals ONLY, never named.
  // -------------------------------------------------------------------------

  private async bumpAnalytics(delta: {
    repo: string;
    visibility: RepoVisibility;
    campaignsDelta?: number;
    findingsTotalDelta?: number;
    findingsVerifiedDelta?: number;
    ts?: number;
  }): Promise<void> {
    const now = delta.ts ?? Date.now();
    const casUpdate = async (
      key: TupleKey,
      compute: (prev: JsonValue | undefined, found: boolean) => JsonValue | "rebuild" | null,
    ): Promise<"ok" | "rebuild" | "failed"> => {
      for (let attempt = 0; attempt < 5; attempt++) {
        const cur = await this.config.get(key);
        const next = compute(cur.value, cur.found);
        if (next === "rebuild") return "rebuild";
        if (next === null) return "ok";
        try {
          const putRes = cur.found
            ? await this.config.put(key, next, { expected: cur.value })
            : await this.config.put(key, next, { ifAbsent: true });
          if (isCasWriteSucceeded(putRes)) return "ok";
        } catch {
          // CAS conflict; retry
        }
      }
      return "failed";
    };

    const globalStatus = await casUpdate(["analytics", "global"], (raw, found) => {
      const prevGlobal = (found ? asRecord(raw) : null) as {
        campaigns_run?: number;
        findings_total?: number;
        findings_verified?: number;
        initialized?: boolean;
      } | null;
      if (!prevGlobal?.initialized) {
        return "rebuild";
      }
      return {
        initialized: true,
        campaigns_run: Math.max(
          0,
          Number(prevGlobal.campaigns_run ?? 0) + (delta.campaignsDelta ?? 0),
        ),
        findings_total: Math.max(
          0,
          Number(prevGlobal.findings_total ?? 0) + (delta.findingsTotalDelta ?? 0),
        ),
        findings_verified: Math.max(
          0,
          Number(prevGlobal.findings_verified ?? 0) + (delta.findingsVerifiedDelta ?? 0),
        ),
        updated_at: now,
      } as unknown as JsonValue;
    });
    if (globalStatus === "rebuild") {
      // Backfill once from existing KeystoneDB records so counts are exact from day 0.
      await this.rebuildPublicAnalytics();
      return;
    }

    if (delta.visibility === "public" && delta.repo.trim()) {
      const repoKey = delta.repo.trim().toLowerCase();
      await casUpdate(["analytics_repo", repoKey], (raw, found) => {
        const prevRepo = (found ? asRecord(raw) : {}) as Partial<PublicRepoAnalytics>;
        const nextRepo: PublicRepoAnalytics = {
          repo: prevRepo.repo ?? delta.repo.trim(),
          campaigns_run: Math.max(
            0,
            Number(prevRepo.campaigns_run ?? 0) + (delta.campaignsDelta ?? 0),
          ),
          findings_total: Math.max(
            0,
            Number(prevRepo.findings_total ?? 0) + (delta.findingsTotalDelta ?? 0),
          ),
          findings_verified: Math.max(
            0,
            Number(prevRepo.findings_verified ?? 0) + (delta.findingsVerifiedDelta ?? 0),
          ),
          last_activity_at: Math.max(Number(prevRepo.last_activity_at ?? 0), now),
        };
        return nextRepo as unknown as JsonValue;
      });
    }
  }

  async rebuildPublicAnalytics(): Promise<PublicAnalyticsSnapshot> {
    const [campaignEntries, findingEntries] = await Promise.all([
      scanAllEntries(this.campaigns, ["campaign"], { pageSize: 500, direction: "asc" }),
      scanAllEntries(this.findings, ["finding"], { pageSize: 500, direction: "asc" }),
    ]);
    const campaigns = campaignEntries.map((e) => e.value as unknown as CampaignRecord);
    const findings = findingEntries.map((e) => e.value as unknown as FindingRecord);
    const verifiedStatuses = new Set<FindingStatus>(["verified", "review", "pr_opened", "merged"]);

    const repoMap = new Map<string, PublicRepoAnalytics>();
    let findingsVerified = 0;

    for (const c of campaigns) {
      if (c.visibility !== "public" || !c.repo?.trim()) continue;
      const k = c.repo.trim().toLowerCase();
      const prev = repoMap.get(k);
      repoMap.set(k, {
        repo: prev?.repo ?? c.repo.trim(),
        campaigns_run: (prev?.campaigns_run ?? 0) + 1,
        findings_total: prev?.findings_total ?? 0,
        findings_verified: prev?.findings_verified ?? 0,
        last_activity_at: Math.max(prev?.last_activity_at ?? 0, c.updatedAt || c.createdAt || 0),
      });
    }
    for (const f of findings) {
      const isV = verifiedStatuses.has(f.status);
      if (isV) findingsVerified++;
      if (f.visibility !== "public" || !f.repo?.trim()) continue;
      const k = f.repo.trim().toLowerCase();
      const prev = repoMap.get(k);
      repoMap.set(k, {
        repo: prev?.repo ?? f.repo.trim(),
        campaigns_run: prev?.campaigns_run ?? 0,
        findings_total: (prev?.findings_total ?? 0) + 1,
        findings_verified: (prev?.findings_verified ?? 0) + (isV ? 1 : 0),
        last_activity_at: Math.max(prev?.last_activity_at ?? 0, f.updatedAt || f.createdAt || 0),
      });
    }

    const now = Date.now();
    const globalRow = {
      initialized: true,
      campaigns_run: campaigns.length,
      findings_total: findings.length,
      findings_verified: findingsVerified,
      updated_at: now,
    };
    const ops: Promise<unknown>[] = [
      this.config.put(["analytics", "global"], globalRow as unknown as JsonValue),
    ];
    for (const [k, row] of repoMap.entries()) {
      ops.push(this.config.put(["analytics_repo", k], row as unknown as JsonValue));
    }
    await Promise.all(ops);

    const repos = [...repoMap.values()].sort(
      (a, b) => b.findings_verified - a.findings_verified || b.campaigns_run - a.campaigns_run,
    );
    return {
      totals: {
        campaigns_run: globalRow.campaigns_run,
        findings_total: globalRow.findings_total,
        findings_verified: globalRow.findings_verified,
        public_repos_scanned: repos.length,
      },
      repos,
      updated_at: now,
    };
  }

  async getPublicAnalytics(): Promise<PublicAnalyticsSnapshot> {
    const gRes = await this.config.get(["analytics", "global"]);
    const g = asRecord(gRes.value);
    if (!gRes.found || !g || !g.initialized) {
      return this.rebuildPublicAnalytics();
    }
    const rEntries = await scanAllEntries(this.config, ["analytics_repo"], {
      pageSize: 500,
      direction: "asc",
    });
    const repos = rEntries
      .map((e) => e.value as unknown as PublicRepoAnalytics)
      .filter((r) => r && typeof r.repo === "string")
      .sort(
        (a, b) => b.findings_verified - a.findings_verified || b.campaigns_run - a.campaigns_run,
      );
    return {
      totals: {
        campaigns_run: Number(g.campaigns_run ?? 0),
        findings_total: Number(g.findings_total ?? 0),
        findings_verified: Number(g.findings_verified ?? 0),
        public_repos_scanned: repos.length,
      },
      repos,
      updated_at: Number(g.updated_at ?? Date.now()),
    };
  }

  /** Transition any finding stalled in `verifying` past `staleMs` to `rejected`. */
  async reapStaleVerifyingFindings(staleMs = 10 * 60 * 1000): Promise<FindingRecord[]> {
    let entries = await scanAllEntries(this.findings, ["finding_by_status", "verifying"], {
      pageSize: 200,
      direction: "asc",
    });
    if (entries.length === 0) {
      // Backfill compatibility for legacy rows written before `finding_by_status` index existed.
      const all = await scanAllEntries(this.findings, ["finding"], {
        pageSize: 500,
        direction: "asc",
      });
      entries = all.filter((e) => (e.value as unknown as FindingRecord)?.status === "verifying");
    }
    const now = Date.now();
    const reaped: FindingRecord[] = [];
    for (const e of entries) {
      const f = e.value as unknown as FindingRecord;
      if (f && f.status === "verifying" && now - f.updatedAt > staleMs) {
        const updated = await this.updateFinding(
          f.id,
          {
            status: "rejected",
            rejectionReason: `verifier timed out (stalled >${Math.round(staleMs / 60_000)}m)`,
          },
          (prev) => prev.status === "verifying" && Date.now() - prev.updatedAt > staleMs,
        );
        if (updated) reaped.push(updated);
      }
    }
    return reaped;
  }

  async getUserAccount(githubUserId: number): Promise<UserAccountRecord | null> {
    const res = await this.config.get(["user_account", String(githubUserId)]);
    if (!res.found || !res.value) return null;
    return res.value as unknown as UserAccountRecord;
  }

  async recordSeenUser(input: {
    githubUserId: number;
    login: string;
    avatarUrl?: string;
    email?: string;
    defaultTier?: UserTier;
  }): Promise<UserAccountRecord> {
    const existing = await this.getUserAccount(input.githubUserId);
    const now = Date.now();
    const record: UserAccountRecord = {
      githubUserId: input.githubUserId,
      login: input.login,
      ...(input.avatarUrl
        ? { avatarUrl: input.avatarUrl }
        : existing?.avatarUrl
          ? { avatarUrl: existing.avatarUrl }
          : {}),
      ...(input.email
        ? { email: input.email }
        : existing?.email
          ? { email: existing.email }
          : {}),
      tier: existing?.tier ?? input.defaultTier ?? "foss",
      createdAt: existing?.createdAt ?? now,
      lastSeenAt: now,
      updatedAt: existing?.updatedAt ?? now,
      ...(existing?.updatedBy ? { updatedBy: existing.updatedBy } : {}),
    };
    await this.config.put(
      ["user_account", String(input.githubUserId)],
      sanitizeKeystoneJson(record),
    );
    return record;
  }

  async setUserTier(
    githubUserId: number,
    tier: UserTier,
    updatedBy: string,
    loginHint?: string,
  ): Promise<UserAccountRecord> {
    const existing = await this.getUserAccount(githubUserId);
    const now = Date.now();
    const record: UserAccountRecord = {
      githubUserId,
      login: existing?.login ?? loginHint ?? `user-${githubUserId}`,
      ...(existing?.avatarUrl ? { avatarUrl: existing.avatarUrl } : {}),
      ...(existing?.email ? { email: existing.email } : {}),
      tier,
      createdAt: existing?.createdAt ?? now,
      lastSeenAt: existing?.lastSeenAt ?? now,
      updatedAt: now,
      updatedBy,
    };
    await this.config.put(
      ["user_account", String(githubUserId)],
      sanitizeKeystoneJson(record),
    );
    return record;
  }

  async listUserAccounts(limit = 200): Promise<UserAccountRecord[]> {
    const entries = await scanAllEntries(this.config, ["user_account"], {
      pageSize: 500,
      direction: "asc",
    });
    return entries
      .map((e) => e.value as unknown as UserAccountRecord)
      .sort((a, b) => b.lastSeenAt - a.lastSeenAt)
      .slice(0, limit);
  }

  async storageStats(): Promise<{
    engine: "keystonedb";
    artifacts?: { rows: number; liveBytes: number; shards: number };
    jobs?: { rows: number; liveBytes: number; shards: number };
  }> {
    const [artStats, jobStats, recentJobs] = await Promise.all([
      this.artifacts.stats?.().catch(() => undefined),
      this.jobs.stats?.().catch(() => undefined),
      this.listRecentJobs(100).catch(() => [] as JobRecord[]),
    ]);
    const jobRows = Math.max(jobStats?.totalRows ?? 0, recentJobs.length);
    return {
      engine: "keystonedb",
      ...(artStats
        ? {
            artifacts: {
              rows: artStats.totalRows,
              liveBytes: artStats.totalLiveBytes,
              shards: artStats.shards.length,
            },
          }
        : {}),
      ...(jobStats || recentJobs.length > 0
        ? {
            jobs: {
              rows: jobRows,
              liveBytes: jobStats?.totalLiveBytes ?? 0,
              shards: jobStats?.shards.length ?? 0,
            },
          }
        : {}),
    };
  }
}

/** Lightweight in-memory KeystoneTable implementation for unit/integration tests. */
export class MemoryKeystoneTable implements KeystoneTableLike {
  private readonly rows = new Map<
    string,
    { key: TupleKey; value: JsonValue; expiresAt?: number; ttlMs?: number }
  >();

  private encodeKey(key: TupleKey): string {
    return key
      .map((item) => {
        if (typeof item === "number") return `N:${String(item).padStart(16, "0")}`;
        if (typeof item === "string") return `S:${item}`;
        return `J:${JSON.stringify(item)}`;
      })
      .join("\u0000");
  }

  private getLiveRow(enc: string) {
    const hit = this.rows.get(enc);
    if (!hit) return undefined;
    if (typeof hit.expiresAt === "number" && Date.now() > hit.expiresAt) {
      this.rows.delete(enc);
      return undefined;
    }
    return hit;
  }

  getRowMetaForTest(key: TupleKey): { ttlMs?: number; expiresAt?: number } | null {
    const hit = this.getLiveRow(this.encodeKey(key));
    if (!hit) return null;
    return {
      ...(hit.ttlMs !== undefined ? { ttlMs: hit.ttlMs } : {}),
      ...(hit.expiresAt !== undefined ? { expiresAt: hit.expiresAt } : {}),
    };
  }

  async get(key: TupleKey): Promise<{ readonly found: boolean; readonly value?: JsonValue }> {
    const hit = this.getLiveRow(this.encodeKey(key));
    return hit ? { found: true, value: hit.value } : { found: false };
  }

  async put(
    key: TupleKey,
    value: JsonValue,
    options?: { readonly ifAbsent?: true; readonly expected?: JsonValue; readonly ttlMs?: number },
  ): Promise<{
    readonly swapped: boolean;
    readonly value: JsonValue | undefined;
    readonly previous: JsonValue | undefined;
  }> {
    assertNoUndefinedJson(value);
    const enc = this.encodeKey(key);
    const existing = this.getLiveRow(enc);
    if (options?.ifAbsent && existing) {
      return { swapped: false, value: existing.value, previous: existing.value };
    }
    if (options && "expected" in options && options.expected !== undefined) {
      if (!existing || !canonicalJsonEqual(existing.value, options.expected)) {
        return { swapped: false, value: existing?.value, previous: existing?.value };
      }
    }
    const ttlMs =
      typeof options?.ttlMs === "number" && options.ttlMs > 0 ? options.ttlMs : undefined;
    this.rows.set(enc, {
      key,
      value,
      ...(ttlMs !== undefined ? { ttlMs, expiresAt: Date.now() + ttlMs } : {}),
    });
    return { swapped: true, value, previous: existing?.value };
  }

  async rm(
    key: TupleKey,
    options?: { readonly expected?: JsonValue },
  ): Promise<{ readonly deleted: boolean; readonly previous: JsonValue | undefined }> {
    const enc = this.encodeKey(key);
    const existing = this.getLiveRow(enc);
    if (options && "expected" in options && options.expected !== undefined) {
      if (!existing || !canonicalJsonEqual(existing.value, options.expected)) {
        return { deleted: false, previous: existing?.value };
      }
    }
    if (!existing) {
      return { deleted: false, previous: undefined };
    }
    this.rows.delete(enc);
    return { deleted: true, previous: existing.value };
  }

  async scan(
    target: TupleKey | string,
    options?: {
      readonly limit?: number;
      readonly direction?: "asc" | "desc";
    },
  ): Promise<{
    readonly entries: ReadonlyArray<{ readonly key: TupleKey; readonly value: JsonValue }>;
    readonly cursor: string | null;
  }> {
    let prefix: TupleKey;
    let afterEnc: string | null = null;
    let dir: "asc" | "desc";
    if (typeof target === "string") {
      if (!target.startsWith("ksc1:")) {
        throw new Error("invalid KeystoneDB scan cursor token");
      }
      let decoded: { p?: unknown; a?: unknown; d?: unknown };
      try {
        decoded = JSON.parse(target.slice(5)) as { p?: unknown; a?: unknown; d?: unknown };
      } catch {
        throw new Error("malformed KeystoneDB scan cursor token");
      }
      if (!Array.isArray(decoded.p) || typeof decoded.a !== "string") {
        throw new Error("malformed KeystoneDB scan cursor token");
      }
      prefix = decoded.p as TupleKey;
      afterEnc = decoded.a;
      dir =
        options?.direction === "desc" || options?.direction === "asc"
          ? options.direction
          : decoded.d === "desc"
            ? "desc"
            : "asc";
    } else {
      prefix = target;
      dir = options?.direction === "desc" ? "desc" : "asc";
    }

    const now = Date.now();
    const sorted = Array.from(this.rows.entries())
      .filter(([enc, row]) => {
        if (typeof row.expiresAt === "number" && now > row.expiresAt) {
          this.rows.delete(enc);
          return false;
        }
        return prefix.every((seg, i) => row.key[i] === seg);
      })
      .sort(([a], [b]) => (dir === "desc" ? b.localeCompare(a) : a.localeCompare(b)));

    // Deliberately ignore any `options.cursor` to mirror real KeystoneTable.scan(target, options).
    const afterCursor = afterEnc
      ? sorted.filter(([enc]) =>
          dir === "desc" ? enc.localeCompare(afterEnc!) < 0 : enc.localeCompare(afterEnc!) > 0,
        )
      : sorted;

    const limit = options?.limit ?? 100;
    const page = afterCursor.slice(0, limit);
    const hasMore = afterCursor.length > limit;
    const nextCursor =
      hasMore && page.length > 0
        ? `ksc1:${JSON.stringify({ p: prefix, a: page[page.length - 1][0], d: dir })}`
        : null;
    return {
      entries: page.map(([, row]) => ({ key: row.key, value: row.value })),
      cursor: nextCursor,
    };
  }

  async stats(): Promise<{
    readonly totalRows: number;
    readonly totalLiveBytes: number;
    readonly shards: readonly unknown[];
  }> {
    let bytes = 0;
    for (const row of this.rows.values()) {
      bytes += JSON.stringify(row.value).length;
    }
    return { totalRows: this.rows.size, totalLiveBytes: bytes, shards: [{ id: "mem-0" }] };
  }
}
