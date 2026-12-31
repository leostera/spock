// Durable R2 archival for autonomous CampaignAgent sessions.
//
// Layout (all keys live under a stable per-campaign prefix):
//   campaigns/<user>/<owner>/<repo>/<campaign-id>/events/<seq>.json   incremental append-only events
//   campaigns/<user>/<owner>/<repo>/<campaign-id>/iterations/iter-000001.json
//   campaigns/<user>/<owner>/<repo>/<campaign-id>/blobs/<seq>-<tool>.json  full large tool outputs
//   campaigns/<user>/<owner>/<repo>/<campaign-id>/logs.json            full structured log entries
//   campaigns/<user>/<owner>/<repo>/<campaign-id>/log.jsonl            final consolidated transcript
//   campaigns/<user>/<owner>/<repo>/<campaign-id>/manifest.json        final session manifest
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
}

export interface CampaignArchiveState {
  readonly campaignId: string;
  readonly user?: string;
  readonly repo: string;
  readonly baseSha: string;
  readonly visibility?: string;
  readonly ecosystem?: string;
  readonly model: string;
  readonly gatewayId?: string;
  readonly reasoningEffort?: string;
  readonly temperature?: number | null;
  readonly topP?: number | null;
  readonly maxTokens?: number;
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

export interface CampaignArchiveManifest {
  readonly schema_version: 1;
  readonly campaign_id: string;
  readonly user: string;
  readonly repo: string;
  readonly base_sha: string;
  readonly commit: string;
  readonly visibility?: string;
  readonly ecosystem?: string;
  readonly model: string;
  readonly gateway_id?: string;
  readonly reasoning_effort?: string;
  readonly started_at: number;
  readonly ended_at: number;
  readonly started_at_iso: string;
  readonly ended_at_iso: string;
  readonly duration_ms: number;
  readonly status: string;
  readonly outcome: string;
  readonly iterations: number;
  readonly max_iterations: number;
  readonly input_tokens: number;
  readonly output_tokens: number;
  readonly total_tokens: number;
  readonly spent_usd: number;
  readonly budget_usd: number | null;
  readonly max_tokens_total: number | null;
  readonly findings_submitted: number;
  readonly findings_verified: number;
  readonly finding_ids: readonly string[];
  readonly summary?: string;
  readonly last_error?: string;
  readonly started_by?: string;
  readonly attributed_to?: string;
  readonly airgapped?: boolean;
  readonly keys: {
    readonly prefix: string;
    readonly manifest: string;
    readonly log: string;
    readonly logs: string;
    readonly events_prefix: string;
    readonly iterations_prefix: string;
    readonly blobs_prefix: string;
  };
  readonly event_count: number;
  readonly log_entry_count: number;
  readonly finalized_at: number;
  readonly finalized_at_iso: string;
  readonly complete: true;
}

export interface CampaignArchiveEvent {
  readonly schema_version: 1;
  readonly campaign_id: string;
  readonly seq: number;
  readonly ts: number;
  readonly type:
    | "session_start"
    | "assistant"
    | "tool_result"
    | "log"
    | "status"
    | "error";
  readonly iteration?: number;
  readonly [key: string]: unknown;
}

export const MAX_ARCHIVED_TOOL_RESULT_CHARS = 24_000;

export function sanitizeArchiveSegment(value: string): string {
  const trimmed = value.trim();
  if (!trimmed) return "unknown";
  return encodeURIComponent(trimmed).replace(/\./g, "%2E");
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

export function campaignArchiveIdentity(input: {
  campaignId?: string;
  id?: string;
  user?: string;
  startedBy?: string;
  attributedTo?: string;
  repo: string;
}): CampaignArchiveIdentity {
  const campaignId = (input.campaignId ?? input.id ?? "unknown").trim() || "unknown";
  const user =
    (input.user ?? input.startedBy ?? input.attributedTo ?? "unknown").trim() || "unknown";
  return { campaignId, user, repo: input.repo };
}

export function campaignArchiveKeys(identity: CampaignArchiveIdentity): {
  prefix: string;
  manifest: string;
  log: string;
  logs: string;
  events_prefix: string;
  iterations_prefix: string;
  blobs_prefix: string;
} {
  const { owner, name } = splitArchiveRepo(identity.repo);
  const prefix = `campaigns/${sanitizeArchiveSegment(identity.user)}/${sanitizeArchiveSegment(owner)}/${sanitizeArchiveSegment(name)}/${sanitizeArchiveSegment(identity.campaignId)}`;
  return {
    prefix,
    manifest: `${prefix}/manifest.json`,
    log: `${prefix}/log.jsonl`,
    logs: `${prefix}/logs.json`,
    events_prefix: `${prefix}/events`,
    iterations_prefix: `${prefix}/iterations`,
    blobs_prefix: `${prefix}/blobs`,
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

function snapshotState(state: CampaignArchiveState): Record<string, unknown> {
  return {
    campaignId: state.campaignId,
    user: stateUser(state),
    repo: state.repo,
    baseSha: state.baseSha,
    model: state.model,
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

function buildManifest(
  identity: CampaignArchiveIdentity,
  keys: ReturnType<typeof campaignArchiveKeys>,
  state: CampaignArchiveState,
  events: readonly CampaignArchiveEvent[],
  logEntryCount: number,
  now: number,
): CampaignArchiveManifest {
  const startedAt = state.startedAt;
  const endedAt = state.finishedAt ?? state.updatedAt ?? now;
  const inputTokens = state.inputTokens;
  const outputTokens = state.outputTokens;
  return {
    schema_version: 1,
    campaign_id: identity.campaignId,
    user: identity.user,
    repo: state.repo,
    base_sha: state.baseSha,
    commit: state.baseSha,
    ...(state.visibility ? { visibility: state.visibility } : {}),
    ...(state.ecosystem ? { ecosystem: state.ecosystem } : {}),
    model: state.model,
    ...(state.gatewayId ? { gateway_id: state.gatewayId } : {}),
    ...(state.reasoningEffort ? { reasoning_effort: state.reasoningEffort } : {}),
    started_at: startedAt,
    ended_at: endedAt,
    started_at_iso: new Date(startedAt).toISOString(),
    ended_at_iso: new Date(endedAt).toISOString(),
    duration_ms: Math.max(0, endedAt - startedAt),
    status: state.status,
    outcome: state.status,
    iterations: state.iteration,
    max_iterations: state.maxIterations,
    input_tokens: inputTokens,
    output_tokens: outputTokens,
    total_tokens: inputTokens + outputTokens,
    spent_usd: state.spentUsd,
    budget_usd: state.budgetUsd,
    max_tokens_total: state.maxTokensTotal,
    findings_submitted: state.findingsSubmitted,
    findings_verified: state.findingsVerified,
    finding_ids: [...(state.findingIds ?? [])],
    ...(state.summary ? { summary: state.summary } : {}),
    ...(state.lastError ? { last_error: state.lastError } : {}),
    ...(state.startedBy ? { started_by: state.startedBy } : {}),
    ...(state.attributedTo ? { attributed_to: state.attributedTo } : {}),
    ...(state.airgapped !== undefined ? { airgapped: state.airgapped } : {}),
    keys,
    event_count: events.length,
    log_entry_count: logEntryCount,
    finalized_at: now,
    finalized_at_iso: new Date(now).toISOString(),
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
      prefix: `${prefix}/`,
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
  private keys: ReturnType<typeof campaignArchiveKeys> | null = null;
  private state: CampaignArchiveState | null = null;
  private seqLoaded = false;
  private eventSeq = 0;
  private openIteration: number | null = null;
  private openIterationStartedAt: number | null = null;
  private currentIterationEvents: CampaignArchiveEvent[] = [];
  private readonly inMemoryEvents: CampaignArchiveEvent[] = [];
  private readonly keepAllInMemory: boolean;
  private finalized = false;

  constructor(options: CampaignLogArchiverOptions = {}) {
    this.bucket = options.bucket ?? null;
    this.storage = options.storage;
    this.now = options.now ?? (() => Date.now());
    this.keepAllInMemory = !this.bucket || typeof this.bucket.list !== "function";
  }

  configure(state: CampaignArchiveState): void {
    this.state = state;
    this.identity = campaignArchiveIdentity(state);
    this.keys = campaignArchiveKeys(this.identity);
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
        model: state.model,
        gateway_id: state.gatewayId,
        reasoning_effort: state.reasoningEffort,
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
      if (serialized.length > MAX_ARCHIVED_TOOL_RESULT_CHARS) {
        truncated = true;
        const blobKey = `${this.keys.blobs_prefix}/${padSeq(seq)}-${sanitizeArchiveSegment(
          input.toolCallId || input.name,
        ).slice(0, 80)}.json`;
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
          } catch {
            fullOutputKey = undefined;
          }
        }
        const omitted = serialized.length - MAX_ARCHIVED_TOOL_RESULT_CHARS;
        const marker = `\n…[truncated ${omitted} chars; full output ${
          fullOutputKey ? `stored at ${fullOutputKey}` : "unavailable"
        }]`;
        resultValue = `${serialized.slice(0, MAX_ARCHIVED_TOOL_RESULT_CHARS)}${marker}`;
      }
      const record: CampaignArchiveEvent = {
        schema_version: 1,
        campaign_id: this.identity.campaignId,
        seq,
        ts: this.now(),
        type: "tool_result",
        iteration: input.iteration,
        tool_call_id: input.toolCallId,
        tool: input.name,
        arguments: input.argumentsRaw,
        result: resultValue,
        truncated,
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
      let events: CampaignArchiveEvent[] = [];
      try {
        const objects = await listAllObjects(this.bucket, keys.events_prefix);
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
      const manifest = buildManifest(
        identity,
        keys,
        state,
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
        const objects = await listAllObjects(bucket, keys.events_prefix);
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
    const objects = await listAllObjects(bucket, keys.prefix);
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
    rel === "log.jsonl" ||
    rel === "logs.json" ||
    rel.startsWith("events/") ||
    rel.startsWith("iterations/") ||
    rel.startsWith("blobs/");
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
