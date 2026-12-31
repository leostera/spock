// Shared protocol types, auth helpers, seed sharding, and deterministic aggregation
// for spock cloud Workers + Containers.

export interface ArtifactRef {
  path: string;
  hash: string;
  /** Optional artifact kind (e.g. `"wasm"`, `"spock"`, `"tar"`, `"file"`). */
  kind?: string;
  /** When true, the artifact is a POSIX ustar `.tar` bundle extracted into `jobDir` (under `path` if not "."). */
  extract?: boolean;
}

export interface TestShardRequest {
  files: ArtifactRef[];
  spec: string;
  test_name: string;
  seed_start: number;
  seed_end: number;
  steps?: number;
  root?: string | null;
  single_seed?: boolean;
  instance_type?: string;
  snapshot_id?: string | null;
  cwasm_snapshot_id?: string | null;
  entry_bins?: string[];
  runtime_cmds?: string[];
  shard_timeout_ms?: number;
  /** Opt-in: run containers with no outbound network (default false = internet enabled). */
  airgapped?: boolean;
}

export interface CloudTestRequest {
  files: ArtifactRef[];
  spec: string;
  test_name: string;
  runtime?: string;
  mode?: string;
  seed_start?: number;
  seed_end: number;
  steps?: number;
  root?: string | null;
  shards?: number;
  stop_on_fail?: boolean;
  expect?: string;
  coverage?: "strict" | "partial";
  single_seed?: boolean;
  instance_type?: string;
  snapshot_id?: string | null;
  entry_bins?: string[];
  runtime_cmds?: string[];
  /** Optional isolation pool tag for concurrent campaigns (default shares warm per-instance-type pool). */
  pool?: string;
  /** Run asynchronously in background (202 Accepted + poll `GET /v1/jobs/:id`) to avoid edge HTTP timeouts. */
  async?: boolean;
  /** Optional bounded per-shard timeout in ms (clamped to 10s..60m, default 15m). */
  shard_timeout_ms?: number;
  /** Opt-in: run containers with no outbound network (default false = internet enabled). */
  airgapped?: boolean;
}

export interface SnapshotCaptureRequest {
  files?: ArtifactRef[];
  wasm_path?: string;
  wasm_hash: string;
  kind?: "wasi-state" | "cwasm";
  seed?: number;
  steps?: number;
  extra_args?: string[];
  label?: string;
  instance_type?: string;
  /** Opt-in: run containers with no outbound network (default false = internet enabled). */
  airgapped?: boolean;
}

export interface TestResultJson {
  spec: string;
  name: string;
  model: string;
  runtime: string;
  entry: string;
  mode: string;
  passed: boolean;
  expected: string;
  actual: string;
  seeds_run: number;
  failed_seed: number | null;
  original_steps?: number;
  shrunk_steps?: number;
  seconds: number;
  seeds_per_sec: number;
  actions_covered: number;
  actions_total: number;
  fields_covered: number;
  fields_total: number;
  missing_actions: string[];
  missing_fields: string[];
  replay?: string;
  detail?: string;
}

export interface ShardResponse {
  result: TestResultJson;
  seed_start: number;
  seed_end: number;
  elapsed_ms: number;
  runner_id: string;
  exit_code: number;
}

export interface CloudTestResponse {
  result: TestResultJson;
  cloud: {
    shards_requested: number;
    shards_completed: number;
    stopped_early: boolean;
    wall_ms: number;
    runner_ids: string[];
  };
}

export interface CloudCheckRequest {
  files: ArtifactRef[];
  paths?: string[];
  model?: string | null;
  filter?: string | null;
  root?: string | null;
  json?: boolean;
  quiet?: boolean;
  ignore_expect?: boolean;
  no_cache?: boolean;
  workers?: number | null;
  max_distinct?: number | null;
  max_memory?: string | null;
  auto_symmetry?: boolean;
  symbolic?: boolean;
  depth?: number | null;
  solver?: string | null;
  timeout?: number | null;
  dump_smt?: boolean;
  no_coi?: boolean;
  no_por?: boolean;
  exact?: boolean;
  instance_type?: string;
  /** Opt-in: run containers with no outbound network (default false = internet enabled). */
  airgapped?: boolean;
}

export interface CloudProveRequest {
  files: ArtifactRef[];
  paths?: string[];
  model?: string | null;
  filter?: string | null;
  root?: string | null;
  json?: boolean;
  quiet?: boolean;
  ignore_expect?: boolean;
  no_cache?: boolean;
  workers?: number | null;
  solver?: string | null;
  timeout?: number | null;
  no_vacuity?: boolean;
  dump_smt?: boolean;
  triage_depth?: number | null;
  instance_type?: string;
  /** Opt-in: run containers with no outbound network (default false = internet enabled). */
  airgapped?: boolean;
}

export interface CommandRunResponse {
  exit_code: number;
  stdout: string;
  stderr: string;
  elapsed_ms: number;
  runner_id: string;
}

export const HEX_SHA256 = /^[0-9a-f]{64}$/;
export const SAFE_MAX_MEMORY = /^[0-9]{1,9}(?:[KMGTP]i?B?|B)?$/i;

export function isValidMaxMemory(val: unknown): val is string {
  return typeof val === "string" && SAFE_MAX_MEMORY.test(val);
}

/** Constant-time string comparison to avoid timing side-channels on bearer tokens. */
export function constantTimeEqual(a: string, b: string): boolean {
  const enc = new TextEncoder();
  const ab = enc.encode(a);
  const bb = enc.encode(b);
  const len = Math.max(ab.length, bb.length);
  let diff = ab.length ^ bb.length;
  for (let i = 0; i < len; i++) {
    diff |= (ab[i] ?? 0) ^ (bb[i] ?? 0);
  }
  return diff === 0;
}

export function extractBearerToken(header: string | null): string | null {
  if (!header) return null;
  const match = /^Bearer\s+(.+)$/i.exec(header.trim());
  return match ? match[1].trim() : null;
}

export function verifyBearerAuth(
  authHeader: string | null,
  expectedToken: string | undefined,
): { required: boolean; provided: boolean; valid: boolean } {
  if (!expectedToken || expectedToken.length === 0) {
    return { required: false, provided: authHeader !== null, valid: true };
  }
  const token = extractBearerToken(authHeader);
  if (token === null) {
    return { required: true, provided: false, valid: false };
  }
  return {
    required: true,
    provided: true,
    valid: constantTimeEqual(token, expectedToken),
  };
}

export async function sha256Hex(data: ArrayBuffer | Uint8Array): Promise<string> {
  const view = data instanceof Uint8Array ? data : new Uint8Array(data);
  const digest = await crypto.subtle.digest("SHA-256", view as BufferSource);
  const bytes = new Uint8Array(digest);
  let out = "";
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i].toString(16).padStart(2, "0");
  }
  return out;
}

export interface SeedShard {
  index: number;
  seed_start: number;
  seed_end: number;
}

/** Partition [seedStart, seedEnd) into balanced shards, capped by maxInstances only when non-null. */
export function partitionSeeds(
  seedStart: number,
  seedEnd: number,
  requestedShards: number,
  maxInstances: number | null = null,
): SeedShard[] {
  const start = Number.isFinite(seedStart) ? Math.floor(seedStart) : 0;
  const end = Number.isFinite(seedEnd) ? Math.floor(seedEnd) : 0;
  const total = end - start;
  if (!Number.isFinite(total) || total <= 0) return [];
  const reqShards =
    Number.isFinite(requestedShards) && requestedShards >= 1 ? Math.floor(requestedShards) : 1;
  const cap =
    maxInstances !== null && Number.isFinite(maxInstances) && maxInstances > 0
      ? Math.floor(maxInstances)
      : total;
  const count = Math.max(1, Math.min(total, reqShards, cap));
  const base = Math.floor(total / count);
  const rem = total % count;
  const shards: SeedShard[] = [];
  let cursor = start;
  for (let i = 0; i < count; i++) {
    const size = base + (i < rem ? 1 : 0);
    shards.push({ index: i, seed_start: cursor, seed_end: cursor + size });
    cursor += size;
  }
  return shards;
}

/** True when a shard terminated on a semantic failure or runtime error (not just strict coverage). */
export function isSemanticFailure(result: TestResultJson): boolean {
  return (
    result.actual === "error" ||
    (result.failed_seed !== null &&
      result.actual !== "ok" &&
      result.actual !== "coverage")
  );
}

/** Matches Spock's TestExpect grading rules (crates/spock/src/test_cmd.rs). */
export function matchesExpect(expected: string, actual: string): boolean {
  if (expected === "ok") return actual === "ok";
  if (expected === "diverges") return actual === "diverges";
  if (expected === "refused_enabled") return actual === "refused_enabled";
  if (expected === "coverage") return actual === "coverage";
  if (expected === "invariant") return actual.startsWith("invariant(");
  if (expected === "property") return actual.startsWith("property(");
  const invMatch = /^invariant\((.+)\)$/.exec(expected);
  if (invMatch) {
    const gotMatch = /^invariant\((.+)\)$/.exec(actual);
    if (!gotMatch) return false;
    return gotMatch[1] === invMatch[1] || gotMatch[1].endsWith(`::${invMatch[1]}`);
  }
  const propMatch = /^property\((.+)\)$/.exec(expected);
  if (propMatch) {
    const gotMatch = /^property\((.+)\)$/.exec(actual);
    if (!gotMatch) return false;
    return gotMatch[1] === propMatch[1] || gotMatch[1].endsWith(`::${propMatch[1]}`);
  }
  return expected === actual;
}

function intersectStrings(lists: string[][]): string[] {
  if (lists.length === 0) return [];
  let acc = new Set(lists[0]);
  for (let i = 1; i < lists.length; i++) {
    const next = new Set(lists[i]);
    for (const item of acc) {
      if (!next.has(item)) acc.delete(item);
    }
  }
  return Array.from(acc);
}

/**
 * Deterministically aggregate completed shard results into a single TestResultJson
 * matching local `spock test` semantics:
 * - Semantic failures: pick lowest failed_seed across shards, preserve exact trace & replay cmd.
 * - All seeds passed: take union of observed coverage (= intersection of missing lists) and
 *   evaluate the strict coverage gate and `expect` once across the full sweep.
 */
export function aggregateTestShards(
  req: CloudTestRequest,
  shards: ShardResponse[],
  shardsRequested: number,
  stoppedEarly: boolean,
  wallMs: number,
): CloudTestResponse {
  if (shards.length === 0) {
    throw new Error("no test shards completed");
  }

  const secs = Math.max(wallMs / 1000, 1e-6);
  const totalSeedsRun = shards.reduce((acc, s) => acc + s.result.seeds_run, 0);
  const runnerIds = shards.map((s) => s.runner_id);

  // Check for semantic violations / errors first; pick deterministic lowest failed_seed.
  const semanticFailures = shards
    .filter((s) => isSemanticFailure(s.result))
    .sort((a, b) => (a.result.failed_seed ?? Infinity) - (b.result.failed_seed ?? Infinity));

  if (semanticFailures.length > 0) {
    const winner = semanticFailures[0].result;
    // Merge observed coverage across all completed shards that have valid totals.
    const validCov = shards.filter((s) => s.result.actions_total > 0 || s.result.fields_total > 0);
    const missingActions = validCov.length > 0
      ? intersectStrings(validCov.map((s) => s.result.missing_actions))
      : winner.missing_actions;
    const missingFields = validCov.length > 0
      ? intersectStrings(validCov.map((s) => s.result.missing_fields))
      : winner.missing_fields;
    const actionsTotal = validCov.length > 0 ? validCov[0].result.actions_total : winner.actions_total;
    const fieldsTotal = validCov.length > 0 ? validCov[0].result.fields_total : winner.fields_total;
    const actionsCovered = Math.max(0, actionsTotal - missingActions.length);
    const fieldsCovered = Math.max(0, fieldsTotal - missingFields.length);

    const expected = req.expect ?? winner.expected;
    const passed = winner.actual === "error" ? false : matchesExpect(expected, winner.actual);
    const replay = !passed && winner.failed_seed !== null
      ? `spock test ${req.spec} --filter ${winner.name} --seed ${winner.failed_seed}`
      : undefined;

    const { replay: _prevReplay, detail: _prevDetail, ...winnerBase } = winner;
    const merged: TestResultJson = {
      ...winnerBase,
      spec: req.spec,
      passed,
      expected,
      actual: winner.actual,
      seeds_run: totalSeedsRun,
      failed_seed: winner.failed_seed,
      seconds: secs,
      seeds_per_sec: totalSeedsRun / secs,
      actions_covered: actionsCovered,
      actions_total: actionsTotal,
      fields_covered: fieldsCovered,
      fields_total: fieldsTotal,
      missing_actions: missingActions,
      missing_fields: missingFields,
      ...(replay !== undefined ? { replay } : {}),
      ...(!passed && winner.detail !== undefined ? { detail: winner.detail } : {}),
    };

    return {
      result: merged,
      cloud: {
        shards_requested: shardsRequested,
        shards_completed: shards.length,
        stopped_early: stoppedEarly,
        wall_ms: wallMs,
        runner_ids: runnerIds,
      },
    };
  }

  // All seeds passed without semantic violations. Merge coverage across all shards.
  const base = shards[0].result;
  const missingActions = intersectStrings(shards.map((s) => s.result.missing_actions));
  const missingFields = intersectStrings(shards.map((s) => s.result.missing_fields));
  const actionsTotal = base.actions_total;
  const fieldsTotal = base.fields_total;
  const actionsCovered = Math.max(0, actionsTotal - missingActions.length);
  const fieldsCovered = Math.max(0, fieldsTotal - missingFields.length);

  const singleSeed = Boolean(req.single_seed);
  const coverageMode = req.coverage ?? "strict";
  const strictFailed =
    !singleSeed &&
    coverageMode === "strict" &&
    (missingActions.length > 0 || missingFields.length > 0);

  const actual = strictFailed ? "coverage" : "ok";
  const expected = req.expect ?? base.expected;
  const passed = matchesExpect(expected, actual);

  let detail: string | undefined;
  if (!passed && strictFailed) {
    const parts: string[] = [];
    if (missingActions.length > 0) {
      parts.push(`missing actions: [${missingActions.join(", ")}]`);
    }
    if (missingFields.length > 0) {
      parts.push(`missing fields: [${missingFields.join(", ")}]`);
    }
    detail = `coverage gate failed (${parts.join("; ")}); use \`coverage = partial;\` to opt out`;
  } else if (!passed) {
    detail = `expected \`${expected}\`, but all ${totalSeedsRun} seeds matched (\`${actual}\`)`;
  }

  const merged: TestResultJson = {
    ...base,
    spec: req.spec,
    passed,
    expected,
    actual,
    seeds_run: totalSeedsRun,
    failed_seed: null,
    seconds: secs,
    seeds_per_sec: totalSeedsRun / secs,
    actions_covered: actionsCovered,
    actions_total: actionsTotal,
    fields_covered: fieldsCovered,
    fields_total: fieldsTotal,
    missing_actions: missingActions,
    missing_fields: missingFields,
    ...(detail !== undefined ? { detail } : {}),
  };

  return {
    result: merged,
    cloud: {
      shards_requested: shardsRequested,
      shards_completed: shards.length,
      stopped_early: stoppedEarly,
      wall_ms: wallMs,
      runner_ids: runnerIds,
    },
  };
}

const SAFE_POOL_TAG = /^[A-Za-z0-9_-]{1,32}$/;

export function parseInstanceTypeOrThrow<T extends string>(
  raw: string | undefined,
  fallback: T,
  allowed: ReadonlySet<T>,
): T {
  if (raw === undefined || raw === null || raw === "") return fallback;
  if (allowed.has(raw as T)) {
    return raw as T;
  }
  throw new Error(`invalid instance_type '${raw}'; allowed: ${Array.from(allowed).join(", ")}`);
}

/**
 * Derive a non-colliding shard pool tag that preserves warm `.cwasm` disk cache locality:
 * - Explicit `pool` isolates concurrent runs of the same artifact.
 * - Otherwise default to an 8-hex affinity prefix of the primary `.wasm` (or first artifact)
 *   so different runtimes/specs never fight over `shard-0..N` while repeat runs hit warm caches.
 */
/** Locate the primary WASM artifact (matches explicit `kind: "wasm"` or `.wasm` suffix, e.g. Ruby's `usr/local/bin/ruby`). */
export function findPrimaryWasmArtifact(files: readonly ArtifactRef[]): ArtifactRef | undefined {
  return files.find((f) => !f.extract && (f.kind === "wasm" || f.path.endsWith(".wasm")));
}

export function resolveShardPoolTag(
  explicitPool: string | undefined,
  files: readonly ArtifactRef[],
): string {
  if (explicitPool) {
    const trimmed = explicitPool.trim();
    if (SAFE_POOL_TAG.test(trimmed)) return `${trimmed}-`;
  }
  const primary = findPrimaryWasmArtifact(files) ?? files[0];
  if (primary && typeof primary.hash === "string" && /^[0-9a-f]{8,64}$/i.test(primary.hash)) {
    return `w-${primary.hash.slice(0, 8).toLowerCase()}-`;
  }
  return "";
}

/** Valid snapshot ID pattern (alphanumeric, `_`, `-`, 8..128 chars). */
export const SAFE_SNAPSHOT_ID_RE = /^[A-Za-z0-9_-]{8,128}$/;

/** Valid GitHub `owner/repo` slug rejecting `.` and `..` path segments. */
export const GITHUB_REPO_RE = /^(?!\.{1,2}\/)[A-Za-z0-9_.-]+\/(?!\.{1,2}$)[A-Za-z0-9_.-]+$/;

/** Validate that a PR URL uses `https:` on `github.com`. */
export function isValidGithubPrUrl(raw: string): boolean {
  try {
    const u = new URL(raw.trim());
    return u.protocol === "https:" && u.hostname.toLowerCase() === "github.com";
  } catch {
    return false;
  }
}

/** Sanitize post-login redirect paths strictly to same-origin relative non-API paths. */
export function sanitizePortalNext(raw: string | undefined | null, fallback: string): string {
  if (!raw) return fallback;
  const trimmed = raw.trim();
  if (!trimmed || trimmed.length > 512) return fallback;
  if (trimmed.includes("\\") || /[\u0000-\u001f\u007f]/.test(trimmed)) return fallback;
  if (!trimmed.startsWith("/") || trimmed.startsWith("//")) return fallback;
  let parsed: URL;
  try {
    parsed = new URL(trimmed, "https://spock.invalid");
  } catch {
    return fallback;
  }
  if (parsed.origin !== "https://spock.invalid") return fallback;
  if (
    parsed.pathname.startsWith("/portal/api/") ||
    parsed.pathname.startsWith("/api/") ||
    parsed.pathname.startsWith("/v1/")
  ) {
    return fallback;
  }
  return `${parsed.pathname}${parsed.search}${parsed.hash}`.slice(0, 512);
}

/** Safely read and URL-decode a named cookie from a Cookie header without throwing on malformed encodings. */
export function readCookie(cookieHeader: string | undefined, name: string): string | null {
  if (!cookieHeader) return null;
  for (const part of cookieHeader.split(";")) {
    const eq = part.indexOf("=");
    if (eq === -1) continue;
    if (part.slice(0, eq).trim() === name) {
      const raw = part.slice(eq + 1).trim();
      try {
        return decodeURIComponent(raw);
      } catch {
        return null;
      }
    }
  }
  return null;
}

/** Reject cross-origin WebSocket upgrades (if Origin header is present, it must match request origin). */
export function isSameOriginWebSocket(request: Request): boolean {
  const origin = request.headers.get("origin");
  if (!origin) return true;
  try {
    const originUrl = new URL(origin);
    const reqUrl = new URL(request.url);
    return originUrl.origin === reqUrl.origin;
  } catch {
    return false;
  }
}

/** Validate Origin/Referer on cookie-authenticated mutating requests (CSRF defense). */
export function verifyCsrfOriginOrReferer(
  request: Request,
): { readonly ok: true } | { readonly ok: false; readonly reason: string } {
  const reqOrigin = new URL(request.url).origin;
  const origin = request.headers.get("origin");
  if (origin) {
    try {
      if (new URL(origin).origin === reqOrigin) return { ok: true };
    } catch {
      // fall through
    }
    return { ok: false, reason: "CSRF origin mismatch" };
  }
  const referer = request.headers.get("referer");
  if (referer) {
    try {
      if (new URL(referer).origin === reqOrigin) return { ok: true };
    } catch {
      // fall through
    }
    return { ok: false, reason: "CSRF referer mismatch" };
  }
  return { ok: false, reason: "CSRF Origin or Referer header required" };
}

/** Extract PR number from GitHub webhook payloads across pull_request, issue_comment, and check_suite events. */
export function extractWebhookPrNumber(payload: Record<string, unknown>): number | undefined {
  const prObj = payload.pull_request as { number?: number } | undefined;
  const issueObj = payload.issue as { number?: number; pull_request?: unknown } | undefined;
  const checkSuiteObj = payload.check_suite as
    | { pull_requests?: Array<{ number?: number }> }
    | undefined;
  return (
    prObj?.number ??
    (issueObj?.pull_request ? issueObj.number : checkSuiteObj?.pull_requests?.[0]?.number)
  );
}
