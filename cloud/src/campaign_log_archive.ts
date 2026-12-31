// Durable R2 archival for autonomous CampaignAgent sessions.
//
// Layout (all keys live under a stable per-campaign prefix, listable by repo/date/campaign):
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/events/<seq>.json   incremental append-only events
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/iterations/iter-000001.json
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/blobs/<seq>-<tool>.json  full large tool outputs
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/artifacts/<kind>/<name>
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/artifacts/index.json
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/findings/<finding-id>.json
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/findings/index.json
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/fixes/<finding-id>.json
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/fixes/index.json
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/logs.json            full structured log entries
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/log.jsonl            final consolidated transcript
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/summary.json         per-campaign mining metrics
//   campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/manifest.json        final session manifest
//   index/campaigns/<campaign-id>.json                                      per-campaign global index entry
//   index/campaigns.jsonl                                                   append-only global corpus index
//
// Every write is best-effort: an R2 outage must never crash or pause a campaign.

export interface CampaignLogsBucketObject {
  text(): Promise<string>;
  arrayBuffer?(): Promise<ArrayBuffer>;
  body?: ReadableStream | null;
  size?: number;
  customMetadata?: Record<string, string>;
}

export interface CampaignLogsBucket {
  get(key: string): Promise<CampaignLogsBucketObject | null>;
  put(
    key: string,
    value: string | Uint8Array | ArrayBuffer | ReadableStream,
    options?: {
      httpMetadata?: { contentType?: string };
      customMetadata?: Record<string, string>;
    },
  ): Promise<unknown>;
  list?(options?: {
    prefix?: string;
    cursor?: string;
    limit?: number;
    include?: string[];
  }): Promise<{
    objects: ReadonlyArray<{
      key: string;
      size?: number;
      uploaded?: Date;
      customMetadata?: Record<string, string>;
    }>;
    truncated?: boolean;
    cursor?: string;
  }>;
  delete?(keys: string | string[]): Promise<void>;
}

export interface ArchiveLogEntry {
  readonly seq: number;
  readonly ts: number;
  readonly level: "info" | "warn" | "error" | "tool" | "finding";
  readonly message: string;
}

export interface CampaignArchiveIdentity {
  readonly campaignId: string;
  readonly user: string;
  readonly repo: string;
  readonly date: string;
}

export interface CampaignArchiveState {
  readonly campaignId: string;
  readonly jobId?: string;
  readonly user?: string;
  readonly repo: string;
  readonly baseSha: string;
  readonly visibility?: string;
  readonly ecosystem?: string;
  readonly model: string;
  readonly modelProvider?: string;
  readonly gatewayId?: string;
  readonly reasoningEffort?: string;
  readonly temperature?: number | null;
  readonly topP?: number | null;
  readonly maxTokens?: number;
  readonly promptVersion?: string;
  readonly promptHash?: string;
  readonly archiveDate?: string;
  readonly status: string;
  readonly startedAt: number;
  readonly updatedAt?: number;
  readonly finishedAt?: number;
  readonly pausedDurationMs?: number;
  readonly durationMs: number;
  readonly budgetUsd: number | null;
  readonly maxTokensTotal: number | null;
  readonly spentUsd: number;
  readonly maxIterations: number;
  readonly iteration: number;
  readonly inputTokens: number;
  readonly outputTokens: number;
  readonly containerMs?: number;
  readonly modelsRun?: number;
  readonly statesChecked?: number;
  readonly proofsRun?: number;
  readonly obligationsProved?: number;
  readonly findingsSubmitted: number;
  readonly findingsVerified: number;
  readonly findingIds?: readonly string[];
  readonly lastError?: string;
  readonly summary?: string;
  readonly startedBy?: string;
  readonly attributedTo?: string;
  readonly airgapped?: boolean;
}

export interface CampaignArchiveArtifact {
  readonly name: string;
  readonly key: string;
  readonly size: number;
  readonly sha256: string;
  readonly content_type: string;
  readonly kind: string;
  readonly created_at: number;
  readonly tool_call_id?: string;
  readonly finding_id?: string;
}

export interface CampaignArchiveFindingSummary {
  readonly finding_id: string;
  readonly slug: string;
  readonly title: string;
  readonly severity: string;
  readonly status: string;
  readonly verified: boolean;
  readonly rejection_reason?: string;
  readonly artifact_repo?: string;
  readonly finding_key: string;
  readonly fix_key?: string;
  readonly repro_patch_key?: string;
  readonly fix_patch_key?: string;
  readonly report_key?: string;
}

export interface CampaignArchiveFixSummary {
  readonly finding_id: string;
  readonly title: string;
  readonly severity: string;
  readonly status: string;
  readonly base_sha: string;
  readonly branch_name?: string | null;
  readonly commit_sha?: string | null;
  readonly pr_url?: string | null;
  readonly pr_number?: number | null;
  readonly issue_url?: string | null;
  readonly issue_number?: number | null;
  readonly ghsa_url?: string | null;
  readonly fix_patch_key?: string;
  readonly repro_patch_key?: string;
  readonly report_key?: string;
  readonly fix_key: string;
  readonly updated_at: number;
}

export interface CampaignArchiveManifest {
  readonly schema_version: 1;
  readonly campaign_id: string;
  readonly campaignId: string;
  readonly job_id: string;
  readonly user: string;
  readonly repo: string;
  readonly base_sha: string;
  readonly commit: string;
  readonly date: string;
  readonly visibility?: string;
  readonly ecosystem?: string;
  readonly model: string;
  readonly model_provider: string;
  readonly gateway_id?: string;
  readonly reasoning_effort?: string;
  readonly prompt_version?: string;
  readonly prompt_hash?: string;
  readonly started_at: number;
  readonly ended_at: number;
  readonly started_at_iso: string;
  readonly ended_at_iso: string;
  readonly duration_ms: number;
  readonly status: string;
  readonly outcome: string;
  readonly stop_reason?: string;
  readonly iterations: number;
  readonly max_iterations: number;
  readonly input_tokens: number;
  readonly output_tokens: number;
  readonly total_tokens: number;
  readonly spent_usd: number;
  readonly estimated_cost_usd: number;
  readonly budget_usd: number | null;
  readonly max_tokens_total: number | null;
  readonly findings_submitted: number;
  readonly findings_verified: number;
  readonly finding_ids: readonly string[];
  readonly findings: readonly CampaignArchiveFindingSummary[];
  readonly fixes: readonly CampaignArchiveFixSummary[];
  readonly artifacts: readonly CampaignArchiveArtifact[];
  readonly verifier_results: ReadonlyArray<Record<string, unknown>>;
  readonly summary?: string;
  readonly last_error?: string;
  readonly started_by?: string;
  readonly attributed_to?: string;
  readonly airgapped?: boolean;
  readonly keys: CampaignArchiveKeys;
  readonly links: Record<string, string>;
  readonly event_count: number;
  readonly log_entry_count: number;
  readonly artifact_count: number;
  readonly finding_count: number;
  readonly fix_count: number;
  readonly finalized_at: number;
  readonly finalized_at_iso: string;
  readonly complete: true;
}

export interface CampaignArchiveKeys {
  readonly prefix: string;
  readonly manifest: string;
  readonly summary: string;
  readonly log: string;
  readonly logs: string;
  readonly events_prefix: string;
  readonly iterations_prefix: string;
  readonly blobs_prefix: string;
  readonly artifacts_prefix: string;
  readonly artifacts_index: string;
  readonly findings_prefix: string;
  readonly findings_index: string;
  readonly fixes_prefix: string;
  readonly fixes_index: string;
  readonly index_entry: string;
  readonly global_index: string;
}

export interface CampaignArchiveEvent {
  readonly schema_version: 1;
  readonly campaign_id: string;
  readonly campaignId: string;
  readonly jobId: string;
  readonly repo: string;
  readonly commit: string;
  readonly seq: number;
  readonly ts: number;
  readonly type:
    | "session_start"
    | "assistant"
    | "tool_result"
    | "log"
    | "status"
    | "error"
    | "retry";
  readonly iteration?: number;
  readonly [key: string]: unknown;
}

export const MAX_ARCHIVED_TOOL_RESULT_CHARS = 24_000;

export function sanitizeArchiveSegment(value: string): string {
  const trimmed = value.trim();
  if (!trimmed) return "unknown";
  return encodeURIComponent(trimmed).replace(/\./g, "%2E");
}

export function sanitizeArtifactFilename(value: string): string {
  const base = value.trim().replace(/\\/g, "/").split("/").pop() ?? "artifact";
  const cleaned = base
    .replace(/[^A-Za-z0-9._-]+/g, "_")
    .replace(/^\.+/, "")
    .slice(0, 140);
  return cleaned || "artifact";
}

export function splitArchiveRepo(repo: string): { owner: string; name: string } {
  const trimmed = repo.trim().replace(/^\/+|\/+$/g, "");
  const idx = trimmed.indexOf("/");
  if (idx <= 0 || idx === trimmed.length - 1) {
    return { owner: "unknown", name: trimmed || "unknown" };
  }
  return {
    owner: trimmed.slice(0, idx),
    name: trimmed.slice(idx + 1),
  };
}

export function archiveDateFromMs(ms: number | undefined): string {
  if (typeof ms !== "number" || !Number.isFinite(ms) || ms <= 0) return "unknown";
  return new Date(ms).toISOString().slice(0, 10);
}

export function campaignArchiveIdentity(input: {
  campaignId?: string;
  id?: string;
  user?: string;
  startedBy?: string;
  attributedTo?: string;
  repo: string;
  date?: string;
  archiveDate?: string;
  createdAt?: number;
  startedAt?: number;
}): CampaignArchiveIdentity {
  const campaignId = (input.campaignId ?? input.id ?? "unknown").trim() || "unknown";
  const user =
    (input.user ?? input.startedBy ?? input.attributedTo ?? "unknown").trim() || "unknown";
  const date =
    (input.date ?? input.archiveDate ?? "").trim() ||
    archiveDateFromMs(input.createdAt ?? input.startedAt);
  return { campaignId, user, repo: input.repo, date };
}

export function campaignArchiveKeys(identity: CampaignArchiveIdentity): CampaignArchiveKeys {
  const { owner, name } = splitArchiveRepo(identity.repo);
  const date = sanitizeArchiveSegment(identity.date || "unknown");
  const prefix = `campaigns/${sanitizeArchiveSegment(owner)}/${sanitizeArchiveSegment(name)}/${date}/${sanitizeArchiveSegment(identity.campaignId)}`;
  return {
    prefix,
    manifest: `${prefix}/manifest.json`,
    summary: `${prefix}/summary.json`,
    log: `${prefix}/log.jsonl`,
    logs: `${prefix}/logs.json`,
    events_prefix: `${prefix}/events`,
    iterations_prefix: `${prefix}/iterations`,
    blobs_prefix: `${prefix}/blobs`,
    artifacts_prefix: `${prefix}/artifacts`,
    artifacts_index: `${prefix}/artifacts/index.json`,
    findings_prefix: `${prefix}/findings`,
    findings_index: `${prefix}/findings/index.json`,
    fixes_prefix: `${prefix}/fixes`,
    fixes_index: `${prefix}/fixes/index.json`,
    index_entry: `index/campaigns/${sanitizeArchiveSegment(identity.campaignId)}.json`,
    global_index: "index/campaigns.jsonl",
  };
}

function padSeq(seq: number): string {
  return String(seq).padStart(8, "0");
}

function padIteration(iteration: number): string {
  return String(iteration).padStart(6, "0");
}

function stateUser(state: CampaignArchiveState): string {
  return (state.user ?? state.startedBy ?? state.attributedTo ?? "unknown").trim() || "unknown";
}

function stateDate(state: CampaignArchiveState): string {
  return state.archiveDate ?? archiveDateFromMs(state.startedAt);
}

export function inferModelProvider(model: string): string {
  const m = model.trim();
  if (m.startsWith("@cf/")) return "cloudflare-workers-ai";
  if (m.includes("/")) return m.split("/")[0] || "unknown";
  return "unknown";
}

async function sha256HexBytes(bytes: Uint8Array): Promise<string> {
  try {
    const copy = new Uint8Array(bytes.byteLength);
    copy.set(bytes);
    const digest = await crypto.subtle.digest("SHA-256", copy.buffer);
    return [...new Uint8Array(digest)].map((b) => b.toString(16).padStart(2, "0")).join("");
  } catch {
    // Fallback for environments without WebCrypto (should not happen in Workers/Node 24).
    let h = 2166136261;
    for (const b of bytes) {
      h ^= b;
      h = Math.imul(h, 16777619) >>> 0;
    }
    return `fnv1a-${h.toString(16).padStart(8, "0")}`;
  }
}

function snapshotState(state: CampaignArchiveState): Record<string, unknown> {
  return {
    campaignId: state.campaignId,
    jobId: state.jobId ?? state.campaignId,
    user: stateUser(state),
    repo: state.repo,
    baseSha: state.baseSha,
    date: stateDate(state),
    model: state.model,
    modelProvider: state.modelProvider ?? inferModelProvider(state.model),
    promptVersion: state.promptVersion,
    promptHash: state.promptHash,
    status: state.status,
    startedAt: state.startedAt,
    updatedAt: state.updatedAt,
    finishedAt: state.finishedAt,
    durationMs: state.durationMs,
    budgetUsd: state.budgetUsd,
    maxTokensTotal: state.maxTokensTotal,
    spentUsd: state.spentUsd,
    maxIterations: state.maxIterations,
    iteration: state.iteration,
    inputTokens: state.inputTokens,
    outputTokens: state.outputTokens,
    containerMs: state.containerMs,
    findingsSubmitted: state.findingsSubmitted,
    findingsVerified: state.findingsVerified,
    findingIds: state.findingIds ?? [],
    ...(state.summary ? { summary: state.summary } : {}),
    ...(state.lastError ? { lastError: state.lastError } : {}),
  };
}

function buildSummaryPayload(
  identity: CampaignArchiveIdentity,
  keys: CampaignArchiveKeys,
  state: CampaignArchiveState,
  findings: readonly CampaignArchiveFindingSummary[],
  fixes: readonly CampaignArchiveFixSummary[],
  artifacts: readonly CampaignArchiveArtifact[],
  events: readonly CampaignArchiveEvent[],
  logEntryCount: number,
  now: number,
): Record<string, unknown> {
  const startedAt = state.startedAt;
  const endedAt = state.finishedAt ?? state.updatedAt ?? now;
  const inputTokens = state.inputTokens;
  const outputTokens = state.outputTokens;
  const verifierResults = findings.map((f) => ({
    finding_id: f.finding_id,
    status: f.status,
    verified: f.verified,
    ...(f.rejection_reason ? { rejection_reason: f.rejection_reason } : {}),
  }));
  return {
    schema_version: 1,
    campaign_id: identity.campaignId,
    campaignId: identity.campaignId,
    job_id: state.jobId ?? identity.campaignId,
    user: identity.user,
    repo: state.repo,
    base_sha: state.baseSha,
    commit: state.baseSha,
    date: identity.date,
    ...(state.visibility ? { visibility: state.visibility } : {}),
    ...(state.ecosystem ? { ecosystem: state.ecosystem } : {}),
    model: state.model,
    model_provider: state.modelProvider ?? inferModelProvider(state.model),
    ...(state.gatewayId ? { gateway_id: state.gatewayId } : {}),
    ...(state.reasoningEffort ? { reasoning_effort: state.reasoningEffort } : {}),
    ...(state.promptVersion ? { prompt_version: state.promptVersion } : {}),
    ...(state.promptHash ? { prompt_hash: state.promptHash } : {}),
    started_at: startedAt,
    ended_at: endedAt,
    started_at_iso: new Date(startedAt).toISOString(),
    ended_at_iso: new Date(endedAt).toISOString(),
    duration_ms: Math.max(0, endedAt - startedAt),
    status: state.status,
    outcome: state.status,
    ...(state.summary ? { stop_reason: state.summary, summary: state.summary } : {}),
    ...(state.lastError ? { last_error: state.lastError } : {}),
    iterations: state.iteration,
    max_iterations: state.maxIterations,
    input_tokens: inputTokens,
    output_tokens: outputTokens,
    total_tokens: inputTokens + outputTokens,
    spent_usd: state.spentUsd,
    estimated_cost_usd: state.spentUsd,
    budget_usd: state.budgetUsd,
    max_tokens_total: state.maxTokensTotal,
    findings_submitted: state.findingsSubmitted,
    findings_verified: state.findingsVerified,
    finding_ids: [...(state.findingIds ?? [])],
    findings: [...findings],
    fixes: [...fixes],
    artifacts: [...artifacts],
    verifier_results: verifierResults,
    ...(state.startedBy ? { started_by: state.startedBy } : {}),
    ...(state.attributedTo ? { attributed_to: state.attributedTo } : {}),
    ...(state.airgapped !== undefined ? { airgapped: state.airgapped } : {}),
    keys,
    links: {
      archive_prefix: keys.prefix,
      manifest: keys.manifest,
      summary: keys.summary,
      log: keys.log,
      logs: keys.logs,
      events_prefix: keys.events_prefix,
      iterations_prefix: keys.iterations_prefix,
      artifacts_index: keys.artifacts_index,
      findings_index: keys.findings_index,
      fixes_index: keys.fixes_index,
      global_index: keys.global_index,
    },
    event_count: events.length,
    log_entry_count: logEntryCount,
    artifact_count: artifacts.length,
    finding_count: findings.length,
    fix_count: fixes.length,
    finalized_at: now,
    finalized_at_iso: new Date(now).toISOString(),
  };
}

function buildManifest(
  identity: CampaignArchiveIdentity,
  keys: CampaignArchiveKeys,
  state: CampaignArchiveState,
  findings: readonly CampaignArchiveFindingSummary[],
  fixes: readonly CampaignArchiveFixSummary[],
  artifacts: readonly CampaignArchiveArtifact[],
  events: readonly CampaignArchiveEvent[],
  logEntryCount: number,
  now: number,
): CampaignArchiveManifest {
  const payload = buildSummaryPayload(
    identity,
    keys,
    state,
    findings,
    fixes,
    artifacts,
    events,
    logEntryCount,
    now,
  );
  return {
    ...(payload as unknown as Omit<CampaignArchiveManifest, "complete">),
    complete: true,
  };
}

async function listAllObjects(
  bucket: CampaignLogsBucket,
  prefix: string,
): Promise<Array<{ key: string; size?: number; uploaded?: Date }>> {
  if (typeof bucket.list !== "function") return [];
  const out: Array<{ key: string; size?: number; uploaded?: Date }> = [];
  let cursor: string | undefined;
  for (let page = 0; page < 200; page++) {
    const res = await bucket.list({
      prefix,
      limit: 1000,
      ...(cursor ? { cursor } : {}),
    });
    for (const obj of res.objects ?? []) {
      out.push({ key: obj.key, size: obj.size, uploaded: obj.uploaded });
    }
    if (!res.truncated || !res.cursor) break;
    cursor = res.cursor;
  }
  return out;
}

function parseJsonLines(text: string): CampaignArchiveEvent[] {
  const out: CampaignArchiveEvent[] = [];
  for (const line of text.split("\n")) {
    const trimmed = line.trim();
    if (!trimmed) continue;
    try {
      const parsed = JSON.parse(trimmed) as CampaignArchiveEvent;
      if (parsed && typeof parsed === "object" && typeof parsed.seq === "number") {
        out.push(parsed);
      }
    } catch {
      // Skip malformed lines in a consolidated log.
    }
  }
  return out;
}

function logEntriesFromEvents(events: readonly CampaignArchiveEvent[]): ArchiveLogEntry[] {
  const entries: ArchiveLogEntry[] = [];
  for (const event of events) {
    if (event.type !== "log") continue;
    const seq = Number(event.log_seq ?? event.seq);
    const level = String(event.level ?? "info");
    const ts = Number(event.ts ?? 0);
    const message = String(event.message ?? "");
    if (!Number.isFinite(seq)) continue;
    entries.push({
      seq,
      ts: Number.isFinite(ts) ? ts : 0,
      level:
        level === "warn" || level === "error" || level === "tool" || level === "finding"
          ? level
          : "info",
      message,
    });
  }
  entries.sort((a, b) => a.seq - b.seq);
  return entries;
}

function sliceLogEntries(
  entries: readonly ArchiveLogEntry[],
  limit: number,
  afterSeq: number,
): ArchiveLogEntry[] {
  const clamped = Math.min(400, Math.max(1, Math.floor(limit) || 150));
  const filtered = afterSeq > 0 ? entries.filter((e) => e.seq > afterSeq) : entries;
  return afterSeq > 0 ? filtered.slice(0, clamped) : filtered.slice(-clamped);
}

export interface CampaignLogArchiverOptions {
  readonly bucket?: CampaignLogsBucket | null;
  readonly storage?: {
    get<T = unknown>(key: string): Promise<T | undefined>;
    put<T = unknown>(key: string, value: T): Promise<void>;
  };
  readonly now?: () => number;
}

export class CampaignLogArchiver {
  private readonly bucket: CampaignLogsBucket | null;
  private readonly storage: CampaignLogArchiverOptions["storage"];
  private readonly now: () => number;
  private identity: CampaignArchiveIdentity | null = null;
  private keys: CampaignArchiveKeys | null = null;
  private state: CampaignArchiveState | null = null;
  private seqLoaded = false;
  private eventSeq = 0;
  private openIteration: number | null = null;
  private openIterationStartedAt: number | null = null;
  private currentIterationEvents: CampaignArchiveEvent[] = [];
  private readonly inMemoryEvents: CampaignArchiveEvent[] = [];
  private readonly keepAllInMemory: boolean;
  private artifacts = new Map<string, CampaignArchiveArtifact>();
  private artifactsLoaded = false;
  private findings = new Map<string, CampaignArchiveFindingSummary>();
  private findingsLoaded = false;
  private fixes = new Map<string, CampaignArchiveFixSummary>();
  private fixesLoaded = false;
  private finalized = false;

  constructor(options: CampaignLogArchiverOptions = {}) {
    this.bucket = options.bucket ?? null;
    this.storage = options.storage;
    this.now = options.now ?? (() => Date.now());
    this.keepAllInMemory = !this.bucket || typeof this.bucket.list !== "function";
  }

  configure(state: CampaignArchiveState): void {
    this.state = state;
    this.identity = campaignArchiveIdentity({
      campaignId: state.campaignId,
      user: stateUser(state),
      repo: state.repo,
      date: stateDate(state),
    });
    this.keys = campaignArchiveKeys(this.identity);
  }

  private baseEventFields(): {
    campaignId: string;
    jobId: string;
    repo: string;
    commit: string;
  } {
    const campaignId = this.identity?.campaignId ?? "unknown";
    return {
      campaignId,
      jobId: this.state?.jobId ?? campaignId,
      repo: this.state?.repo ?? this.identity?.repo ?? "unknown",
      commit: this.state?.baseSha ?? "",
    };
  }

  private async nextSeq(): Promise<number> {
    if (!this.seqLoaded) {
      this.seqLoaded = true;
      try {
        const stored = await this.storage?.get<number>("archiveEventSeq");
        if (typeof stored === "number" && Number.isFinite(stored) && stored > 0) {
          this.eventSeq = Math.floor(stored);
        }
      } catch {
        // Ignore DO storage read errors; event ordering still uses local seq.
      }
    }
    this.eventSeq += 1;
    try {
      await this.storage?.put("archiveEventSeq", this.eventSeq);
    } catch {
      // Best-effort persistence of the archive counter.
    }
    return this.eventSeq;
  }

  private remember(record: CampaignArchiveEvent): void {
    if (this.keepAllInMemory) {
      this.inMemoryEvents.push(record);
    } else {
      this.inMemoryEvents.push(record);
      if (this.inMemoryEvents.length > 500) this.inMemoryEvents.shift();
    }
    if (this.openIteration !== null) {
      this.currentIterationEvents.push(record);
    }
  }

  private async putEvent(record: CampaignArchiveEvent): Promise<CampaignArchiveEvent | null> {
    this.remember(record);
    if (!this.bucket || !this.keys) return null;
    try {
      await this.bucket.put(`${this.keys.events_prefix}/${padSeq(record.seq)}.json`, JSON.stringify(record), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: record.campaign_id,
          kind: "campaign-log-event",
          type: record.type,
        },
      });
      return record;
    } catch {
      return null;
    }
  }

  private async appendEvent(
    type: CampaignArchiveEvent["type"],
    fields: Record<string, unknown>,
  ): Promise<CampaignArchiveEvent | null> {
    if (!this.identity) return null;
    try {
      const seq = await this.nextSeq();
      const record: CampaignArchiveEvent = {
        schema_version: 1,
        campaign_id: this.identity.campaignId,
        ...this.baseEventFields(),
        seq,
        ts: this.now(),
        type,
        ...(this.openIteration !== null ? { iteration: this.openIteration } : {}),
        ...fields,
      };
      return await this.putEvent(record);
    } catch {
      return null;
    }
  }

  async recordSessionStart(
    state: CampaignArchiveState,
    initialMessages: readonly unknown[],
  ): Promise<void> {
    this.configure(state);
    try {
      await this.appendEvent("session_start", {
        iteration: 0,
        user: stateUser(state),
        repo: state.repo,
        base_sha: state.baseSha,
        commit: state.baseSha,
        job_id: state.jobId ?? state.campaignId,
        date: stateDate(state),
        model: state.model,
        model_provider: state.modelProvider ?? inferModelProvider(state.model),
        gateway_id: state.gatewayId,
        reasoning_effort: state.reasoningEffort,
        prompt_version: state.promptVersion,
        prompt_hash: state.promptHash,
        max_tokens: state.maxTokens,
        max_iterations: state.maxIterations,
        duration_ms: state.durationMs,
        budget_usd: state.budgetUsd,
        max_tokens_total: state.maxTokensTotal,
        airgapped: state.airgapped === true,
        initial_messages: initialMessages,
        state: snapshotState(state),
      });
    } catch {
      // best-effort
    }
  }

  async appendLog(entry: ArchiveLogEntry): Promise<void> {
    try {
      await this.appendEvent("log", {
        log_seq: entry.seq,
        level: entry.level,
        message: entry.message,
        ts: entry.ts,
      });
    } catch {
      // best-effort
    }
  }

  async startIteration(iteration: number): Promise<void> {
    this.openIteration = iteration;
    this.openIterationStartedAt = this.now();
    this.currentIterationEvents = [];
  }

  async recordAssistant(input: {
    iteration: number;
    content: string | null;
    reasoning?: string | null;
    toolCalls: ReadonlyArray<{ id: string; name: string; argumentsRaw: string }>;
    inputTokens: number;
    outputTokens: number;
    costUsd: number;
    model: string;
  }): Promise<void> {
    try {
      await this.appendEvent("assistant", {
        iteration: input.iteration,
        content: input.content,
        reasoning: input.reasoning ?? null,
        tool_calls: input.toolCalls.map((tc) => ({
          id: tc.id,
          name: tc.name,
          arguments: tc.argumentsRaw,
        })),
        usage: {
          input_tokens: input.inputTokens,
          output_tokens: input.outputTokens,
          cost_usd: input.costUsd,
        },
        model: input.model,
      });
    } catch {
      // best-effort
    }
  }

  async recordToolResult(input: {
    iteration: number;
    toolCallId: string;
    name: string;
    argumentsRaw: string;
    result: unknown;
    serialized: string;
    durationMs: number;
    error?: string | null;
  }): Promise<void> {
    if (!this.identity || !this.keys) return;
    try {
      const seq = await this.nextSeq();
      const serialized = input.serialized;
      let resultValue: unknown = input.result;
      let truncated = false;
      let fullOutputKey: string | undefined;
      let fullOutputBytes: number | undefined;
      let artifactKey: string | undefined;

      if (serialized.length > MAX_ARCHIVED_TOOL_RESULT_CHARS) {
        truncated = true;
        const safeTool = sanitizeArchiveSegment(input.toolCallId || input.name).slice(0, 80);
        const blobKey = `${this.keys.blobs_prefix}/${padSeq(seq)}-${safeTool}.json`;
        if (this.bucket) {
          try {
            await this.bucket.put(blobKey, serialized, {
              httpMetadata: { contentType: "application/json" },
              customMetadata: {
                campaignId: this.identity.campaignId,
                kind: "campaign-log-tool-output",
                tool: input.name,
              },
            });
            fullOutputKey = blobKey;
            fullOutputBytes = serialized.length;
            artifactKey = blobKey;
            await this.ensureArtifactsLoaded();
            const bytes = new TextEncoder().encode(serialized);
            const meta: CampaignArchiveArtifact = {
              name: `${padSeq(seq)}-${input.name}.output.json`,
              key: blobKey,
              size: bytes.byteLength,
              sha256: await sha256HexBytes(bytes),
              content_type: "application/json",
              kind: "tool-output",
              created_at: this.now(),
              tool_call_id: input.toolCallId,
            };
            this.artifacts.set(blobKey, meta);
            await this.persistArtifactsIndex();
          } catch {
            fullOutputKey = undefined;
            artifactKey = undefined;
          }
        }
        const omitted = serialized.length - MAX_ARCHIVED_TOOL_RESULT_CHARS;
        const marker = `\n…[truncated ${omitted} chars; full output ${
          fullOutputKey ? `stored at ${fullOutputKey}` : "unavailable"
        }]`;
        resultValue = `${serialized.slice(0, MAX_ARCHIVED_TOOL_RESULT_CHARS)}${marker}`;
      } else if (this.bucket) {
        const meta = await this.putArtifact({
          name: `${padSeq(seq)}-${input.name}.output.json`,
          kind: "tool-output",
          content: serialized,
          contentType: "application/json",
          toolCallId: input.toolCallId,
        });
        artifactKey = meta?.key;
      }

      const record: CampaignArchiveEvent = {
        schema_version: 1,
        campaign_id: this.identity.campaignId,
        ...this.baseEventFields(),
        seq,
        ts: this.now(),
        type: "tool_result",
        iteration: input.iteration,
        tool_call_id: input.toolCallId,
        tool: input.name,
        arguments: input.argumentsRaw,
        result: resultValue,
        truncated,
        ...(artifactKey ? { artifact_key: artifactKey } : {}),
        ...(fullOutputKey
          ? { full_output_key: fullOutputKey, full_output_bytes: fullOutputBytes }
          : {}),
        duration_ms: input.durationMs,
        ...(input.error ? { error: input.error } : {}),
      };
      await this.putEvent(record);
    } catch {
      // best-effort
    }
  }

  async recordError(input: {
    iteration?: number;
    phase: string;
    error: string;
    details?: Record<string, unknown>;
  }): Promise<void> {
    try {
      await this.appendEvent("error", {
        ...(input.iteration !== undefined ? { iteration: input.iteration } : {}),
        phase: input.phase,
        error: input.error,
        ...(input.details ? { details: input.details } : {}),
      });
    } catch {
      // best-effort
    }
  }

  async recordRetry(input: {
    iteration?: number;
    phase: string;
    attempt: number;
    backoff_ms: number;
    until_ms: number;
    error: string;
  }): Promise<void> {
    try {
      await this.appendEvent("retry", {
        ...(input.iteration !== undefined ? { iteration: input.iteration } : {}),
        phase: input.phase,
        attempt: input.attempt,
        backoff_ms: input.backoff_ms,
        until_ms: input.until_ms,
        error: input.error,
      });
    } catch {
      // best-effort
    }
  }

  async recordStatus(state: CampaignArchiveState, reason?: string): Promise<void> {
    this.configure(state);
    try {
      await this.appendEvent("status", {
        iteration: state.iteration,
        status: state.status,
        ...(reason ? { reason } : {}),
        spent_usd: state.spentUsd,
        input_tokens: state.inputTokens,
        output_tokens: state.outputTokens,
        findings_submitted: state.findingsSubmitted,
        findings_verified: state.findingsVerified,
        ...(state.summary ? { summary: state.summary } : {}),
        ...(state.lastError ? { last_error: state.lastError } : {}),
        ...(state.finishedAt ? { finished_at: state.finishedAt } : {}),
      });
    } catch {
      // best-effort
    }
  }

  private async ensureArtifactsLoaded(): Promise<void> {
    if (this.artifactsLoaded) return;
    this.artifactsLoaded = true;
    if (!this.bucket || !this.keys) return;
    try {
      const obj = await this.bucket.get(this.keys.artifacts_index);
      if (!obj) return;
      const parsed = JSON.parse(await obj.text());
      if (Array.isArray(parsed)) {
        for (const meta of parsed) {
          if (meta && typeof meta === "object" && typeof meta.key === "string") {
            this.artifacts.set(meta.key, meta as CampaignArchiveArtifact);
          }
        }
      }
    } catch {
      // best-effort
    }
  }

  private async persistArtifactsIndex(): Promise<void> {
    if (!this.bucket || !this.keys) return;
    try {
      const list = [...this.artifacts.values()].sort(
        (a, b) => a.created_at - b.created_at || a.key.localeCompare(b.key),
      );
      await this.bucket.put(this.keys.artifacts_index, JSON.stringify(list, null, 2), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: this.identity?.campaignId ?? "unknown",
          kind: "campaign-artifacts-index",
        },
      });
    } catch {
      // best-effort
    }
  }

  async putArtifact(input: {
    name: string;
    kind: string;
    content: string | Uint8Array;
    contentType?: string;
    toolCallId?: string;
    findingId?: string;
  }): Promise<CampaignArchiveArtifact | null> {
    if (!this.bucket || !this.keys || !this.identity) return null;
    await this.ensureArtifactsLoaded();
    try {
      const bytes =
        typeof input.content === "string"
          ? new TextEncoder().encode(input.content)
          : input.content;
      const contentType = input.contentType ?? "application/octet-stream";
      const kindSeg = sanitizeArchiveSegment(input.kind || "artifact");
      const safeName = sanitizeArtifactFilename(input.name);
      const key = `${this.keys.artifacts_prefix}/${kindSeg}/${safeName}`;
      await this.bucket.put(key, typeof input.content === "string" ? input.content : bytes, {
        httpMetadata: { contentType },
        customMetadata: {
          campaignId: this.identity.campaignId,
          kind: "campaign-artifact",
          artifactKind: input.kind,
          ...(input.toolCallId ? { toolCallId: input.toolCallId } : {}),
          ...(input.findingId ? { findingId: input.findingId } : {}),
        },
      });
      const meta: CampaignArchiveArtifact = {
        name: input.name,
        key,
        size: bytes.byteLength,
        sha256: await sha256HexBytes(bytes),
        content_type: contentType,
        kind: input.kind,
        created_at: this.now(),
        ...(input.toolCallId ? { tool_call_id: input.toolCallId } : {}),
        ...(input.findingId ? { finding_id: input.findingId } : {}),
      };
      this.artifacts.set(key, meta);
      await this.persistArtifactsIndex();
      return meta;
    } catch {
      return null;
    }
  }

  private async ensureFindingsLoaded(): Promise<void> {
    if (this.findingsLoaded) return;
    this.findingsLoaded = true;
    if (!this.bucket || !this.keys) return;
    try {
      const obj = await this.bucket.get(this.keys.findings_index);
      if (!obj) return;
      const parsed = JSON.parse(await obj.text());
      if (Array.isArray(parsed)) {
        for (const f of parsed) {
          if (f && typeof f === "object" && typeof f.finding_id === "string") {
            this.findings.set(f.finding_id, f as CampaignArchiveFindingSummary);
          }
        }
      }
    } catch {
      // best-effort
    }
  }

  private async persistFindingsIndex(): Promise<void> {
    if (!this.bucket || !this.keys) return;
    try {
      const list = [...this.findings.values()].sort((a, b) =>
        a.finding_id.localeCompare(b.finding_id),
      );
      await this.bucket.put(this.keys.findings_index, JSON.stringify(list, null, 2), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: this.identity?.campaignId ?? "unknown",
          kind: "campaign-findings-index",
        },
      });
    } catch {
      // best-effort
    }
  }

  private async ensureFixesLoaded(): Promise<void> {
    if (this.fixesLoaded) return;
    this.fixesLoaded = true;
    if (!this.bucket || !this.keys) return;
    try {
      const obj = await this.bucket.get(this.keys.fixes_index);
      if (!obj) return;
      const parsed = JSON.parse(await obj.text());
      if (Array.isArray(parsed)) {
        for (const f of parsed) {
          if (f && typeof f === "object" && typeof f.finding_id === "string") {
            this.fixes.set(f.finding_id, f as CampaignArchiveFixSummary);
          }
        }
      }
    } catch {
      // best-effort
    }
  }

  private async persistFixesIndex(): Promise<void> {
    if (!this.bucket || !this.keys) return;
    try {
      const list = [...this.fixes.values()].sort((a, b) =>
        a.finding_id.localeCompare(b.finding_id),
      );
      await this.bucket.put(this.keys.fixes_index, JSON.stringify(list, null, 2), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: this.identity?.campaignId ?? "unknown",
          kind: "campaign-fixes-index",
        },
      });
    } catch {
      // best-effort
    }
  }

  async recordFinding(input: {
    findingId: string;
    slug: string;
    title: string;
    severity: string;
    status: string;
    verified: boolean;
    rejectionReason?: string;
    artifactRepo?: string;
    verifierLogTail: string;
    reproCmd: string;
    suiteCmd?: string;
    lintCmd?: string;
    dstVerifyCmd?: string;
    reproPatch: string;
    fixPatch: string;
    reportMd: string;
    spockSeed?: number;
    spockReplayCmd?: string;
    detail?: Record<string, unknown> | null;
  }): Promise<void> {
    if (!this.identity || !this.keys) return;
    try {
      await this.ensureArtifactsLoaded();
      await this.ensureFindingsLoaded();
      await this.ensureFixesLoaded();
      const findingId = input.findingId;
      const safeId = sanitizeArchiveSegment(findingId);
      const reproPatchArtifact = await this.putArtifact({
        name: `${safeId}-repro.patch`,
        kind: "patches",
        content: input.reproPatch ?? "",
        contentType: "text/x-patch",
        findingId,
      });
      const fixPatchArtifact = await this.putArtifact({
        name: `${safeId}-fix.patch`,
        kind: "patches",
        content: input.fixPatch ?? "",
        contentType: "text/x-patch",
        findingId,
      });
      const reportArtifact = await this.putArtifact({
        name: `${safeId}-report.md`,
        kind: "reports",
        content: input.reportMd ?? "",
        contentType: "text/markdown",
        findingId,
      });
      const verifierLogArtifact = input.verifierLogTail
        ? await this.putArtifact({
            name: `${safeId}-verifier.log`,
            kind: "verifier-logs",
            content: input.verifierLogTail,
            contentType: "text/plain",
            findingId,
          })
        : null;

      const detail = input.detail ?? null;
      const findingKey = `${this.keys.findings_prefix}/${safeId}.json`;
      const findingRecord = {
        schema_version: 1,
        campaign_id: this.identity.campaignId,
        campaignId: this.identity.campaignId,
        jobId: this.state?.jobId ?? this.identity.campaignId,
        repo: this.state?.repo ?? this.identity.repo,
        commit: this.state?.baseSha ?? "",
        finding_id: findingId,
        slug: input.slug,
        title: input.title,
        severity: input.severity,
        status: input.status,
        verified: input.verified,
        ...(input.rejectionReason ? { rejection_reason: input.rejectionReason } : {}),
        ...(input.artifactRepo ? { artifact_repo: input.artifactRepo } : {}),
        repro_cmd: input.reproCmd,
        ...(input.suiteCmd ? { suite_cmd: input.suiteCmd } : {}),
        ...(input.lintCmd ? { lint_cmd: input.lintCmd } : {}),
        ...(input.dstVerifyCmd ? { dst_verify_cmd: input.dstVerifyCmd } : {}),
        ...(input.spockSeed !== undefined ? { spock_seed: input.spockSeed } : {}),
        ...(input.spockReplayCmd ? { spock_replay_cmd: input.spockReplayCmd } : {}),
        evidence: {
          report_md: input.reportMd ?? "",
          verifier_log_tail: input.verifierLogTail ?? "",
        },
        verification: {
          verified: input.verified,
          status: input.status,
          ...(input.rejectionReason ? { rejection_reason: input.rejectionReason } : {}),
          ...(input.artifactRepo ? { artifact_repo: input.artifactRepo } : {}),
          verifier_log_tail: input.verifierLogTail ?? "",
        },
        patches: {
          repro_patch_key: reproPatchArtifact?.key,
          fix_patch_key: fixPatchArtifact?.key,
          report_key: reportArtifact?.key,
          verifier_log_key: verifierLogArtifact?.key,
        },
        ...(detail ? { detail } : {}),
        triage: detail?.securityTriage ?? null,
        created_at: this.now(),
      };
      await this.bucket!.put(findingKey, JSON.stringify(findingRecord, null, 2), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: this.identity.campaignId,
          kind: "campaign-finding",
          findingId,
        },
      });

      const fixKey = `${this.keys.fixes_prefix}/${safeId}.json`;
      const fixRecord = {
        schema_version: 1,
        campaign_id: this.identity.campaignId,
        finding_id: findingId,
        repo: this.state?.repo ?? this.identity.repo,
        commit: this.state?.baseSha ?? "",
        title: input.title,
        severity: input.severity,
        status: input.status,
        verified: input.verified,
        base_sha: this.state?.baseSha ?? "",
        branch_name: null,
        commit_sha: null,
        pr_url: null,
        pr_number: null,
        issue_url: null,
        issue_number: null,
        ghsa_url: null,
        repro_cmd: input.reproCmd,
        repro_patch_key: reproPatchArtifact?.key,
        fix_patch_key: fixPatchArtifact?.key,
        report_key: reportArtifact?.key,
        verifier_log_key: verifierLogArtifact?.key,
        verification: findingRecord.verification,
        updated_at: this.now(),
      };
      await this.bucket!.put(fixKey, JSON.stringify(fixRecord, null, 2), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: this.identity.campaignId,
          kind: "campaign-fix",
          findingId,
        },
      });

      const findingSummary: CampaignArchiveFindingSummary = {
        finding_id: findingId,
        slug: input.slug,
        title: input.title,
        severity: input.severity,
        status: input.status,
        verified: input.verified,
        ...(input.rejectionReason ? { rejection_reason: input.rejectionReason } : {}),
        ...(input.artifactRepo ? { artifact_repo: input.artifactRepo } : {}),
        finding_key: findingKey,
        fix_key: fixKey,
        ...(reproPatchArtifact ? { repro_patch_key: reproPatchArtifact.key } : {}),
        ...(fixPatchArtifact ? { fix_patch_key: fixPatchArtifact.key } : {}),
        ...(reportArtifact ? { report_key: reportArtifact.key } : {}),
      };
      this.findings.set(findingId, findingSummary);
      await this.persistFindingsIndex();

      const fixSummary: CampaignArchiveFixSummary = {
        finding_id: findingId,
        title: input.title,
        severity: input.severity,
        status: input.status,
        base_sha: this.state?.baseSha ?? "",
        branch_name: null,
        commit_sha: null,
        pr_url: null,
        pr_number: null,
        issue_url: null,
        issue_number: null,
        ghsa_url: null,
        ...(fixPatchArtifact ? { fix_patch_key: fixPatchArtifact.key } : {}),
        ...(reproPatchArtifact ? { repro_patch_key: reproPatchArtifact.key } : {}),
        ...(reportArtifact ? { report_key: reportArtifact.key } : {}),
        fix_key: fixKey,
        updated_at: this.now(),
      };
      this.fixes.set(findingId, fixSummary);
      await this.persistFixesIndex();
    } catch {
      // best-effort
    }
  }

  async finishIteration(state: CampaignArchiveState): Promise<void> {
    if (this.openIteration === null) return;
    const iteration = this.openIteration;
    const startedAt = this.openIterationStartedAt ?? this.now();
    const events = [...this.currentIterationEvents];
    this.openIteration = null;
    this.openIterationStartedAt = null;
    this.currentIterationEvents = [];
    if (!this.bucket || !this.keys || !this.identity) return;
    try {
      const record = {
        schema_version: 1,
        campaign_id: this.identity.campaignId,
        campaignId: this.identity.campaignId,
        jobId: this.state?.jobId ?? this.identity.campaignId,
        repo: this.state?.repo ?? this.identity.repo,
        commit: this.state?.baseSha ?? "",
        iteration,
        started_at: startedAt,
        ended_at: this.now(),
        events,
        state: snapshotState(state),
      };
      await this.bucket.put(
        `${this.keys.iterations_prefix}/iter-${padIteration(iteration)}.json`,
        JSON.stringify(record, null, 2),
        {
          httpMetadata: { contentType: "application/json" },
          customMetadata: {
            campaignId: this.identity.campaignId,
            kind: "campaign-log-iteration",
            iteration: String(iteration),
          },
        },
      );
    } catch {
      // best-effort
    }
  }

  private async updateGlobalIndex(entry: Record<string, unknown>): Promise<void> {
    if (!this.bucket || !this.keys) return;
    try {
      await this.bucket.put(this.keys.index_entry, JSON.stringify(entry, null, 2), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: String(entry.campaign_id ?? "unknown"),
          kind: "campaign-index-entry",
        },
      });
      let entries: Array<Record<string, unknown>> = [];
      try {
        const objects = await listAllObjects(this.bucket, "index/campaigns/");
        const parsed = await Promise.all(
          objects
            .filter((o) => o.key.endsWith(".json"))
            .map(async (o) => {
              try {
                const got = await this.bucket!.get(o.key);
                if (!got) return null;
                const obj = JSON.parse(await got.text());
                return obj && typeof obj === "object" ? (obj as Record<string, unknown>) : null;
              } catch {
                return null;
              }
            }),
        );
        entries = parsed.filter((e): e is Record<string, unknown> => e !== null);
      } catch {
        entries = [];
      }
      if (!entries.some((e) => e.campaign_id === entry.campaign_id)) {
        entries.push(entry);
      }
      entries.sort(
        (a, b) =>
          Number(a.started_at ?? 0) - Number(b.started_at ?? 0) ||
          String(a.campaign_id ?? "").localeCompare(String(b.campaign_id ?? "")),
      );
      const jsonl = entries.map((e) => JSON.stringify(e)).join("\n");
      await this.bucket.put(this.keys.global_index, jsonl ? `${jsonl}\n` : "", {
        httpMetadata: { contentType: "application/x-ndjson" },
        customMetadata: { kind: "campaign-global-index" },
      });
    } catch {
      // best-effort
    }
  }

  async finalize(state: CampaignArchiveState): Promise<CampaignArchiveManifest | null> {
    if (this.finalized) return null;
    this.configure(state);
    await this.finishIteration(state);
    if (!this.bucket || !this.keys || !this.identity) return null;
    this.finalized = true;
    const identity = this.identity;
    const keys = this.keys;
    const now = this.now();
    try {
      await this.ensureArtifactsLoaded();
      await this.ensureFindingsLoaded();
      await this.ensureFixesLoaded();

      let events: CampaignArchiveEvent[] = [];
      try {
        const objects = await listAllObjects(this.bucket, `${keys.events_prefix}/`);
        const sorted = objects.sort((a, b) => a.key.localeCompare(b.key));
        for (let i = 0; i < sorted.length; i += 24) {
          const batch = sorted.slice(i, i + 24);
          const parsed = await Promise.all(
            batch.map(async (obj) => {
              try {
                const got = await this.bucket!.get(obj.key);
                if (!got) return null;
                const text = await got.text();
                const event = JSON.parse(text) as CampaignArchiveEvent;
                return event && typeof event === "object" && typeof event.seq === "number"
                  ? event
                  : null;
              } catch {
                return null;
              }
            }),
          );
          for (const event of parsed) {
            if (event) events.push(event);
          }
        }
      } catch {
        events = [];
      }
      if (events.length === 0) {
        events = [...this.inMemoryEvents];
      }
      events.sort((a, b) => a.seq - b.seq);

      const logJsonl = events.length > 0 ? `${events.map((e) => JSON.stringify(e)).join("\n")}\n` : "";
      await this.bucket.put(keys.log, logJsonl, {
        httpMetadata: { contentType: "application/x-ndjson" },
        customMetadata: {
          campaignId: identity.campaignId,
          kind: "campaign-log-transcript",
        },
      });
      const logEntries = logEntriesFromEvents(events);
      await this.bucket.put(keys.logs, JSON.stringify(logEntries), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: identity.campaignId,
          kind: "campaign-log-entries",
        },
      });

      // Ensure all indexes exist even for campaigns with no findings/fixes/artifacts.
      await this.persistArtifactsIndex();
      await this.persistFindingsIndex();
      await this.persistFixesIndex();

      const findings = [...this.findings.values()].sort((a, b) =>
        a.finding_id.localeCompare(b.finding_id),
      );
      const fixes = [...this.fixes.values()].sort((a, b) =>
        a.finding_id.localeCompare(b.finding_id),
      );
      const artifacts = [...this.artifacts.values()].sort(
        (a, b) => a.created_at - b.created_at || a.key.localeCompare(b.key),
      );

      const summaryPayload = buildSummaryPayload(
        identity,
        keys,
        state,
        findings,
        fixes,
        artifacts,
        events,
        logEntries.length,
        now,
      );
      await this.bucket.put(keys.summary, JSON.stringify(summaryPayload, null, 2), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: identity.campaignId,
          kind: "campaign-summary",
          outcome: String(summaryPayload.outcome ?? ""),
        },
      });

      const manifest = buildManifest(
        identity,
        keys,
        state,
        findings,
        fixes,
        artifacts,
        events,
        logEntries.length,
        now,
      );
      await this.bucket.put(keys.manifest, JSON.stringify(manifest, null, 2), {
        httpMetadata: { contentType: "application/json" },
        customMetadata: {
          campaignId: identity.campaignId,
          kind: "campaign-log-manifest",
          outcome: manifest.outcome,
        },
      });

      await this.updateGlobalIndex({
        ...summaryPayload,
        manifest_key: keys.manifest,
        summary_key: keys.summary,
        log_key: keys.log,
        logs_key: keys.logs,
        archive_prefix: keys.prefix,
        global_index_key: keys.global_index,
      });

      return manifest;
    } catch {
      return null;
    }
  }
}

export async function readCampaignArchiveManifest(
  bucket: CampaignLogsBucket,
  identity: CampaignArchiveIdentity,
): Promise<CampaignArchiveManifest | null> {
  try {
    const keys = campaignArchiveKeys(identity);
    const obj = await bucket.get(keys.manifest);
    if (!obj) return null;
    return JSON.parse(await obj.text()) as CampaignArchiveManifest;
  } catch {
    return null;
  }
}

export async function readCampaignLogsFromArchive(
  bucket: CampaignLogsBucket,
  identity: CampaignArchiveIdentity,
  limit = 150,
  afterSeq = 0,
): Promise<{
  logs: ArchiveLogEntry[];
  manifest: CampaignArchiveManifest | null;
  source: "r2";
} | null> {
  try {
    const keys = campaignArchiveKeys(identity);
    const manifest = await readCampaignArchiveManifest(bucket, identity);
    let entries: ArchiveLogEntry[] | null = null;

    const logsObj = await bucket.get(keys.logs).catch(() => null);
    if (logsObj) {
      try {
        const parsed = JSON.parse(await logsObj.text());
        if (Array.isArray(parsed)) {
          entries = parsed
            .filter((e) => e && typeof e === "object" && typeof e.seq === "number")
            .map((e) => ({
              seq: Number(e.seq),
              ts: Number(e.ts ?? 0),
              level:
                e.level === "warn" ||
                e.level === "error" ||
                e.level === "tool" ||
                e.level === "finding"
                  ? e.level
                  : "info",
              message: String(e.message ?? ""),
            }))
            .sort((a, b) => a.seq - b.seq);
        }
      } catch {
        entries = null;
      }
    }

    if (!entries) {
      const logObj = await bucket.get(keys.log).catch(() => null);
      if (logObj) {
        try {
          const events = parseJsonLines(await logObj.text());
          if (events.length > 0) entries = logEntriesFromEvents(events);
        } catch {
          entries = null;
        }
      }
    }

    if (!entries && typeof bucket.list === "function") {
      try {
        const objects = await listAllObjects(bucket, `${keys.events_prefix}/`);
        const sorted = objects.sort((a, b) => a.key.localeCompare(b.key));
        const events: CampaignArchiveEvent[] = [];
        for (let i = 0; i < sorted.length; i += 24) {
          const batch = sorted.slice(i, i + 24);
          const parsed = await Promise.all(
            batch.map(async (obj) => {
              try {
                const got = await bucket.get(obj.key);
                if (!got) return null;
                return JSON.parse(await got.text()) as CampaignArchiveEvent;
              } catch {
                return null;
              }
            }),
          );
          for (const event of parsed) {
            if (event && typeof event.seq === "number") events.push(event);
          }
        }
        if (events.length > 0) {
          events.sort((a, b) => a.seq - b.seq);
          entries = logEntriesFromEvents(events);
        }
      } catch {
        entries = null;
      }
    }

    if (!entries) return null;
    return {
      logs: sliceLogEntries(entries, limit, afterSeq),
      manifest,
      source: "r2",
    };
  } catch {
    return null;
  }
}

export async function listCampaignArchiveObjects(
  bucket: CampaignLogsBucket,
  identity: CampaignArchiveIdentity,
): Promise<
  Array<{ key: string; relative_key: string; size: number; uploaded?: string }>
> {
  try {
    const keys = campaignArchiveKeys(identity);
    const objects = await listAllObjects(bucket, `${keys.prefix}/`);
    return objects
      .map((obj) => ({
        key: obj.key,
        relative_key: obj.key.startsWith(`${keys.prefix}/`)
          ? obj.key.slice(keys.prefix.length + 1)
          : obj.key,
        size: obj.size ?? 0,
        ...(obj.uploaded ? { uploaded: obj.uploaded.toISOString() } : {}),
      }))
      .sort((a, b) => a.key.localeCompare(b.key));
  } catch {
    return [];
  }
}

export function resolveCampaignArchiveObjectKey(
  identity: CampaignArchiveIdentity,
  relativeKey: string,
): string | null {
  const rel = relativeKey.trim().replace(/^\/+/, "");
  if (!rel || rel.includes("..") || rel.includes("\\") || rel.includes("//")) return null;
  const allowed =
    rel === "manifest.json" ||
    rel === "summary.json" ||
    rel === "log.jsonl" ||
    rel === "logs.json" ||
    rel.startsWith("events/") ||
    rel.startsWith("iterations/") ||
    rel.startsWith("blobs/") ||
    rel.startsWith("artifacts/") ||
    rel.startsWith("findings/") ||
    rel.startsWith("fixes/");
  if (!allowed) return null;
  const keys = campaignArchiveKeys(identity);
  return `${keys.prefix}/${rel}`;
}

export async function readCampaignArchiveObject(
  bucket: CampaignLogsBucket,
  identity: CampaignArchiveIdentity,
  relativeKey: string,
  maxInlineChars = 256_000,
): Promise<{
  key: string;
  relative_key: string;
  size: number;
  content_type: string;
  text: string;
  truncated: boolean;
} | null> {
  const key = resolveCampaignArchiveObjectKey(identity, relativeKey);
  if (!key) return null;
  try {
    const obj = await bucket.get(key);
    if (!obj) return null;
    const raw = await obj.text();
    const contentType =
      relativeKey.endsWith(".jsonl") || relativeKey.endsWith(".json")
        ? "application/json"
        : "text/plain; charset=utf-8";
    const truncated = raw.length > maxInlineChars;
    return {
      key,
      relative_key: relativeKey.trim().replace(/^\/+/, ""),
      size: obj.size ?? raw.length,
      content_type: contentType,
      text: truncated ? `${raw.slice(0, maxInlineChars)}\n…[truncated]` : raw,
      truncated,
    };
  } catch {
    return null;
  }
}

/**
 * Update a campaign's archived fix/PR record after a finding is published or
 * updated (PR/issue URLs, branch/commit, shepherd follow-ups). Best-effort.
 */
export async function archiveFindingPublicationToR2(
  bucket: CampaignLogsBucket | null | undefined,
  campaign: {
    id: string;
    user: string;
    repo: string;
    startedBy?: string;
    attributedTo?: string;
    createdAt?: number;
  },
  finding: Record<string, unknown>,
): Promise<void> {
  if (!bucket) return;
  try {
    const identity = campaignArchiveIdentity({
      campaignId: campaign.id,
      user: campaign.user,
      startedBy: campaign.startedBy,
      attributedTo: campaign.attributedTo,
      repo: campaign.repo,
      date: archiveDateFromMs(campaign.createdAt),
    });
    const keys = campaignArchiveKeys(identity);
    const findingId = String(finding.id ?? "");
    if (!findingId) return;
    const safeId = sanitizeArchiveSegment(findingId);
    const fixKey = `${keys.fixes_prefix}/${safeId}.json`;
    let prev: Record<string, unknown> = {};
    try {
      const existing = await bucket.get(fixKey);
      if (existing) {
        const parsed = JSON.parse(await existing.text());
        if (parsed && typeof parsed === "object") prev = parsed as Record<string, unknown>;
      }
    } catch {
      prev = {};
    }
    const updated = {
      ...prev,
      schema_version: 1,
      campaign_id: campaign.id,
      finding_id: findingId,
      repo: campaign.repo,
      title: finding.title ?? prev.title ?? "",
      severity: finding.severity ?? prev.severity ?? "",
      status: finding.status ?? prev.status ?? "",
      verified: finding.status === "verified" || finding.status === "review" || finding.status === "pr_opened" || finding.status === "merged",
      base_sha: finding.baseSha ?? prev.base_sha ?? "",
      branch_name: finding.branchName ?? finding.branch_name ?? prev.branch_name ?? null,
      commit_sha: finding.commitSha ?? finding.commit_sha ?? prev.commit_sha ?? null,
      pr_url: finding.prUrl ?? finding.pr_url ?? prev.pr_url ?? null,
      pr_number: finding.githubPrNumber ?? finding.pr_number ?? prev.pr_number ?? null,
      issue_url: finding.githubIssueUrl ?? finding.issue_url ?? prev.issue_url ?? null,
      issue_number: finding.githubIssueNumber ?? finding.issue_number ?? prev.issue_number ?? null,
      ghsa_url: finding.ghsaUrl ?? finding.ghsa_url ?? prev.ghsa_url ?? null,
      disclosure_state: finding.disclosureState ?? prev.disclosure_state ?? null,
      review_iterations: finding.reviewIterations ?? prev.review_iterations ?? null,
      last_review_summary: finding.lastReviewSummary ?? prev.last_review_summary ?? null,
      security_triage: finding.securityTriage ?? prev.security_triage ?? null,
      updated_at: Date.now(),
    };
    await bucket.put(fixKey, JSON.stringify(updated, null, 2), {
      httpMetadata: { contentType: "application/json" },
      customMetadata: {
        campaignId: campaign.id,
        kind: "campaign-fix",
        findingId,
      },
    });
    // Update the fixes index if it already exists.
    const indexObj = await bucket.get(keys.fixes_index).catch(() => null);
    if (indexObj) {
      try {
        const parsed = JSON.parse(await indexObj.text());
        if (Array.isArray(parsed)) {
          const next = parsed.map((entry) =>
            entry && entry.finding_id === findingId
              ? {
                  ...entry,
                  title: updated.title,
                  severity: updated.severity,
                  status: updated.status,
                  branch_name: updated.branch_name,
                  commit_sha: updated.commit_sha,
                  pr_url: updated.pr_url,
                  pr_number: updated.pr_number,
                  issue_url: updated.issue_url,
                  issue_number: updated.issue_number,
                  ghsa_url: updated.ghsa_url,
                  fix_key: fixKey,
                  updated_at: updated.updated_at,
                }
              : entry,
          );
          await bucket.put(keys.fixes_index, JSON.stringify(next, null, 2), {
            httpMetadata: { contentType: "application/json" },
            customMetadata: { campaignId: campaign.id, kind: "campaign-fixes-index" },
          });
        }
      } catch {
        // best-effort
      }
    }
  } catch {
    // best-effort
  }
}
