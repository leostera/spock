// GitHub App (`spock-for-github[bot]`, App ID 6240955) authentication, webhook HMAC verification,
// Private GHSA Draft submission, Issue creation, and exact 2-commit Git Data API PR creation.
//
// Pure WebCrypto (zero Node-only crypto deps) — runs natively in Cloudflare Workers & Node 22+.

import { constantTimeEqual } from "./protocol.ts";
import cloudPkg from "../package.json" with { type: "json" };
const CLOUD_UA_VERSION = cloudPkg.version.split(".").slice(0, 2).join(".");
import { SPOCK_CLOUD_COAUTHOR_TRAILER, SPOCK_GITHUB_APP_ID } from "./repo_vetting.ts";
import type { PortalMaintainedRepo } from "./storage.ts";

export interface GithubAppConfig {
  readonly appId: number | string;
  readonly privateKeyPem: string;
  readonly fetchImpl?: typeof fetch;
}

export interface GithubPrFeedbackSnapshot {
  readonly prState: "open" | "closed";
  readonly merged: boolean;
  readonly headSha: string;
  readonly headRef: string;
  readonly baseRef: string;
  readonly reviews: ReadonlyArray<{
    readonly id: number;
    readonly author: string;
    readonly state: string;
    readonly body: string;
    readonly submittedAt: string;
  }>;
  readonly reviewComments: ReadonlyArray<{
    readonly id: number;
    readonly author: string;
    readonly path: string;
    readonly line: number | null;
    readonly body: string;
    readonly diffHunk: string;
    readonly createdAt: string;
    readonly inReplyToId?: number;
  }>;
  readonly issueComments: ReadonlyArray<{
    readonly id: number;
    readonly author: string;
    readonly body: string;
    readonly createdAt: string;
  }>;
  readonly checkRuns: ReadonlyArray<{
    readonly id: number;
    readonly name: string;
    readonly status: string;
    readonly conclusion: string | null;
    readonly htmlUrl: string;
    readonly outputTitle: string;
    readonly outputSummary: string;
  }>;
}

function base64UrlEncode(bytes: Uint8Array): string {
  let bin = "";
  for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
  return btoa(bin).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/g, "");
}

function base64Decode(b64: string): Uint8Array {
  const clean = b64.replace(/\s+/g, "");
  const bin = atob(clean);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

function derLength(len: number): Uint8Array {
  if (len < 0x80) return new Uint8Array([len]);
  const bytes: number[] = [];
  let n = len;
  while (n > 0) {
    bytes.unshift(n & 0xff);
    n >>= 8;
  }
  return new Uint8Array([0x80 | bytes.length, ...bytes]);
}

function concatBytes(...parts: readonly Uint8Array[]): Uint8Array {
  const total = parts.reduce((acc, p) => acc + p.length, 0);
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

/**
 * Convert a GitHub App PEM private key (PKCS#1 `BEGIN RSA PRIVATE KEY` or PKCS#8 `BEGIN PRIVATE KEY`)
 * into PKCS#8 DER bytes suitable for WebCrypto `crypto.subtle.importKey("pkcs8", ...)`.
 */
export function pemToPkcs8Der(pem: string): Uint8Array {
  const trimmed = pem.replace(/\\n/g, "\n").trim();
  const isPkcs1 = trimmed.includes("BEGIN RSA PRIVATE KEY");
  const isPkcs8 = trimmed.includes("BEGIN PRIVATE KEY");
  if (!isPkcs1 && !isPkcs8) {
    throw new Error("Unsupported PEM format: expected RSA PRIVATE KEY (PKCS#1) or PRIVATE KEY (PKCS#8)");
  }
  const b64 = trimmed
    .replace(/-----BEGIN [A-Z ]+-----/g, "")
    .replace(/-----END [A-Z ]+-----/g, "")
    .replace(/\s+/g, "");
  const raw = base64Decode(b64);
  if (isPkcs8) return raw;

  // Wrap PKCS#1 RSAPrivateKey DER inside PKCS#8 PrivateKeyInfo:
  // SEQUENCE { INTEGER 0, SEQUENCE { OID rsaEncryption, NULL }, OCTET STRING <pkcs1> }
  const version = new Uint8Array([0x02, 0x01, 0x00]);
  const algId = new Uint8Array([
    0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01, 0x05, 0x00,
  ]);
  const octet = concatBytes(new Uint8Array([0x04]), derLength(raw.length), raw);
  const body = concatBytes(version, algId, octet);
  return concatBytes(new Uint8Array([0x30]), derLength(body.length), body);
}

/** Mint a short-lived RS256 JWT for GitHub App authentication (valid 9 minutes). */
export async function signGithubAppJwt(
  appId: number | string = SPOCK_GITHUB_APP_ID,
  privateKeyPem: string,
  nowSec = Math.floor(Date.now() / 1000),
): Promise<string> {
  const pkcs8 = pemToPkcs8Der(privateKeyPem);
  const keyBuf = new Uint8Array(pkcs8.byteLength);
  keyBuf.set(pkcs8);
  const key = await crypto.subtle.importKey(
    "pkcs8",
    keyBuf,
    { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" },
    false,
    ["sign"],
  );
  const enc = new TextEncoder();
  const header = base64UrlEncode(enc.encode(JSON.stringify({ alg: "RS256", typ: "JWT" })));
  const payload = base64UrlEncode(
    enc.encode(
      JSON.stringify({
        iat: nowSec - 60,
        exp: nowSec + 540,
        iss: String(appId),
      }),
    ),
  );
  const signingInput = `${header}.${payload}`;
  const sig = new Uint8Array(
    await crypto.subtle.sign("RSASSA-PKCS1-v1_5", key, enc.encode(signingInput)),
  );
  return `${signingInput}.${base64UrlEncode(sig)}`;
}

/** Constant-time verification of GitHub webhook `X-Hub-Signature-256` (`sha256=<hex>`). */
export async function verifyGithubWebhookSignature(
  payloadBytes: Uint8Array,
  signatureHeader: string | null | undefined,
  webhookSecret: string,
): Promise<boolean> {
  if (!signatureHeader || !signatureHeader.startsWith("sha256=") || !webhookSecret) {
    return false;
  }
  const providedHex = signatureHeader.slice("sha256=".length).trim().toLowerCase();
  if (!/^[0-9a-f]{64}$/.test(providedHex)) return false;

  const key = await crypto.subtle.importKey(
    "raw",
    new TextEncoder().encode(webhookSecret),
    { name: "HMAC", hash: "SHA-256" },
    false,
    ["sign"],
  );
  const bodyCopy = new Uint8Array(payloadBytes.byteLength);
  bodyCopy.set(payloadBytes);
  const mac = new Uint8Array(await crypto.subtle.sign("HMAC", key, bodyCopy));
  let expectedHex = "";
  for (let i = 0; i < mac.length; i++) expectedHex += mac[i].toString(16).padStart(2, "0");
  return constantTimeEqual(providedHex, expectedHex);
}

const installationTokenCache = new Map<string, { token: string; expiresAtMs: number }>();

const SAFE_GITHUB_REPO_RE = /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/;

export function assertValidGithubRepo(repo: string): string {
  if (typeof repo !== "string" || !SAFE_GITHUB_REPO_RE.test(repo)) {
    throw new Error(`Invalid GitHub repository identifier: ${String(repo)}`);
  }
  const [owner, name] = repo.split("/");
  if (!owner || !name || owner === "." || owner === ".." || name === "." || name === "..") {
    throw new Error(`Invalid GitHub repository identifier: ${repo}`);
  }
  return repo;
}

function assertSafeGithubRelPath(p: string): string {
  if (typeof p !== "string" || p.length === 0 || p.includes("\0") || p.includes("\\")) {
    throw new Error(`Invalid GitHub path: ${String(p)}`);
  }
  if (p.startsWith("/") || p.endsWith("/")) {
    throw new Error(`Invalid GitHub path (leading/trailing slash): ${p}`);
  }
  const segments = p.split("/");
  for (const seg of segments) {
    if (seg.length === 0 || seg === "." || seg === "..") {
      throw new Error(`Invalid GitHub path segment in: ${p}`);
    }
  }
  return p;
}

export function encodeGithubPath(p: string): string {
  const safe = assertSafeGithubRelPath(p);
  return safe.split("/").map(encodeURIComponent).join("/");
}

function ensureFixPrefix(title: string): string {
  const trimmed = title.trim();
  return /^fix(?:\([^)]*\))?:/i.test(trimmed) ? trimmed : `fix: ${trimmed}`;
}

function parseNextLinkUrl(linkHeader: string | null): string | null {
  if (!linkHeader) return null;
  const m = /<([^>]+)>;\s*rel="next"/i.exec(linkHeader);
  if (!m) return null;
  try {
    const parsed = new URL(m[1]);
    if (parsed.protocol !== "https:" || parsed.hostname !== "api.github.com") {
      return null;
    }
    return parsed.toString();
  } catch {
    return null;
  }
}

function parseRateLimitWaitSec(res: Response): number | null {
  const retryAfter = res.headers.get("retry-after");
  if (retryAfter && /^\d+$/.test(retryAfter.trim())) {
    return Math.max(1, Number(retryAfter.trim()));
  }
  const remaining = res.headers.get("x-ratelimit-remaining");
  const reset = res.headers.get("x-ratelimit-reset");
  if (remaining === "0" && reset && /^\d+$/.test(reset.trim())) {
    return Math.max(1, Math.ceil(Number(reset.trim()) - Date.now() / 1000));
  }
  return null;
}

interface GhFetchMeta<T> {
  readonly data: T;
  readonly nextUrl: string | null;
  readonly rateLimitRemaining: number | null;
}

async function ghFetchWithMeta<T>(
  url: string,
  token: string,
  opts?: { method?: string; body?: unknown; fetchImpl?: typeof fetch; accept?: string },
): Promise<GhFetchMeta<T>> {
  const fetchImpl = opts?.fetchImpl ?? fetch;
  const res = await fetchImpl(url, {
    method: opts?.method ?? "GET",
    headers: {
      accept: opts?.accept ?? "application/vnd.github+json",
      authorization: `Bearer ${token}`,
      "user-agent": `spock-for-github/${CLOUD_UA_VERSION}`,
      "x-github-api-version": "2022-11-28",
      ...(opts?.body !== undefined ? { "content-type": "application/json" } : {}),
    },
    ...(opts?.body !== undefined ? { body: JSON.stringify(opts.body) } : {}),
    signal: AbortSignal.timeout(20_000),
  });
  const text = await res.text();
  if (!res.ok) {
    const waitSec = res.status === 429 || res.status === 403 ? parseRateLimitWaitSec(res) : null;
    const rateNote = waitSec !== null ? ` [rate-limited, retry-after ${waitSec}s]` : "";
    const err = new Error(
      `GitHub API ${opts?.method ?? "GET"} ${url} failed (${res.status})${rateNote}: ${text.slice(0, 400)}`,
    ) as Error & { status?: number; retryAfterSec?: number };
    err.status = res.status;
    if (waitSec !== null) err.retryAfterSec = waitSec;
    throw err;
  }
  const remHeader = res.headers.get("x-ratelimit-remaining");
  const rateLimitRemaining = remHeader !== null && /^\d+$/.test(remHeader) ? Number(remHeader) : null;
  const nextUrl = parseNextLinkUrl(res.headers.get("link"));
  if (!text) return { data: {} as T, nextUrl, rateLimitRemaining };
  return { data: JSON.parse(text) as T, nextUrl, rateLimitRemaining };
}

async function ghFetch<T>(
  url: string,
  token: string,
  opts?: { method?: string; body?: unknown; fetchImpl?: typeof fetch; accept?: string },
): Promise<T> {
  const res = await ghFetchWithMeta<T>(url, token, opts);
  return res.data;
}

async function ghFetchAllPages<T>(
  initialUrl: string,
  token: string,
  opts?: { fetchImpl?: typeof fetch; maxPages?: number; extract?: (page: unknown) => T[] },
): Promise<T[]> {
  const maxPages = opts?.maxPages ?? 10;
  const extract = opts?.extract ?? ((p: unknown) => (Array.isArray(p) ? (p as T[]) : []));
  const out: T[] = [];
  let url: string | null = initialUrl;
  for (let page = 0; page < maxPages && url; page++) {
    const res: GhFetchMeta<unknown> = await ghFetchWithMeta<unknown>(url, token, {
      fetchImpl: opts?.fetchImpl,
    });
    out.push(...extract(res.data));
    url = res.nextUrl;
  }
  return out;
}

/** Look up the GitHub App installation ID for `owner/repo` (null if not installed). */
export async function findRepoInstallationId(
  cfg: GithubAppConfig,
  repo: string,
): Promise<number | null> {
  assertValidGithubRepo(repo);
  const jwt = await signGithubAppJwt(cfg.appId, cfg.privateKeyPem);
  const fetchImpl = cfg.fetchImpl ?? fetch;
  const res = await fetchImpl(`https://api.github.com/repos/${repo}/installation`, {
    headers: {
      accept: "application/vnd.github+json",
      authorization: `Bearer ${jwt}`,
      "user-agent": `spock-for-github/${CLOUD_UA_VERSION}`,
      "x-github-api-version": "2022-11-28",
    },
    signal: AbortSignal.timeout(15_000),
  });
  if (res.status === 404) return null;
  if (!res.ok) {
    throw new Error(`GitHub installation lookup failed (${res.status}): ${(await res.text()).slice(0, 300)}`);
  }
  const body = (await res.json()) as { id?: number };
  return typeof body.id === "number" ? body.id : null;
}

/** Mint (and briefly cache) an installation access token for `spock-for-github[bot]`. */
export async function getInstallationToken(
  cfg: GithubAppConfig,
  installationId: number,
): Promise<string> {
  const cacheKey = `${cfg.appId}:${installationId}`;
  const cached = installationTokenCache.get(cacheKey);
  if (cached && cached.expiresAtMs - Date.now() > 120_000) {
    return cached.token;
  }
  const jwt = await signGithubAppJwt(cfg.appId, cfg.privateKeyPem);
  const out = await ghFetch<{ token: string; expires_at?: string }>(
    `https://api.github.com/app/installations/${installationId}/access_tokens`,
    jwt,
    { method: "POST", fetchImpl: cfg.fetchImpl },
  );
  const exp = out.expires_at ? Date.parse(out.expires_at) : Date.now() + 50 * 60_000;
  installationTokenCache.set(cacheKey, { token: out.token, expiresAtMs: exp });
  return out.token;
}

/** Create a Private GitHub Security Advisory (GHSA) draft on `owner/repo` (never public). */
export async function createPrivateGhsaDraft(
  token: string,
  repo: string,
  payload: {
    readonly summary: string;
    readonly description: string;
    readonly severity: "low" | "medium" | "high" | "critical";
    readonly cweIds?: readonly string[];
  },
  fetchImpl?: typeof fetch,
): Promise<{ ghsaId: string; htmlUrl: string }> {
  assertValidGithubRepo(repo);
  const out = await ghFetch<{ ghsa_id: string; html_url: string }>(
    `https://api.github.com/repos/${repo}/security-advisories`,
    token,
    {
      method: "POST",
      fetchImpl,
      body: {
        summary: payload.summary.slice(0, 1024),
        description: payload.description,
        severity: payload.severity,
        ...(payload.cweIds && payload.cweIds.length > 0 ? { cwe_ids: payload.cweIds } : {}),
      },
    },
  );
  return { ghsaId: out.ghsa_id, htmlUrl: out.html_url };
}

/** Create a GitHub Issue (for App-installed repos before opening the linked fix PR). */
export async function createGithubIssue(
  token: string,
  repo: string,
  payload: { readonly title: string; readonly body: string; readonly labels?: readonly string[] },
  fetchImpl?: typeof fetch,
): Promise<{ number: number; htmlUrl: string }> {
  assertValidGithubRepo(repo);
  const makeBody = (withLabels: boolean) => ({
    title: payload.title,
    body: payload.body,
    ...(withLabels && payload.labels && payload.labels.length > 0 ? { labels: payload.labels } : {}),
  });
  try {
    const out = await ghFetch<{ number: number; html_url: string }>(
      `https://api.github.com/repos/${repo}/issues`,
      token,
      { method: "POST", fetchImpl, body: makeBody(true) },
    );
    return { number: out.number, htmlUrl: out.html_url };
  } catch (err) {
    // GitHub can reject labels that do not exist on the repo yet with 422; retry without labels.
    const status = (err as { status?: number }).status;
    if (payload.labels && payload.labels.length > 0 && status === 422 && /label/i.test(String((err as Error).message))) {
      const out = await ghFetch<{ number: number; html_url: string }>(
        `https://api.github.com/repos/${repo}/issues`,
        token,
        { method: "POST", fetchImpl, body: makeBody(false) },
      );
      return { number: out.number, htmlUrl: out.html_url };
    }
    throw err;
  }
}

/** Find an existing issue in `repo` carrying the Spock dedup marker (idempotent retries). */
export async function findExistingIssueByDedupKey(
  token: string,
  repo: string,
  dedupKey: string,
  fetchImpl?: typeof fetch,
): Promise<{ number: number; htmlUrl: string } | null> {
  assertValidGithubRepo(repo);
  if (!dedupKey.trim()) return null;
  const marker = `<!-- spock-cloud:dedup:${dedupKey} -->`;
  const issues = await ghFetchAllPages<{
    number: number;
    html_url: string;
    body?: string | null;
    pull_request?: unknown;
  }>(`https://api.github.com/repos/${repo}/issues?state=all&per_page=100`, token, {
    fetchImpl,
    maxPages: 5,
  });
  const hit = issues.find(
    (i) => !i.pull_request && typeof i.body === "string" && i.body.includes(marker),
  );
  return hit ? { number: hit.number, htmlUrl: hit.html_url } : null;
}

/** Find an existing PR (prefer open) whose head branch is `branchName` in `repo`. */
export async function findExistingPullRequestForBranch(
  token: string,
  repo: string,
  branchName: string,
  fetchImpl?: typeof fetch,
): Promise<{ prNumber: number; prUrl: string; headSha: string } | null> {
  assertValidGithubRepo(repo);
  const [owner] = repo.split("/");
  const head = `${owner}:${branchName}`;
  const prs = await ghFetch<
    Array<{ number: number; html_url: string; state?: string; head?: { sha?: string } }>
  >(
    `https://api.github.com/repos/${repo}/pulls?state=all&head=${encodeURIComponent(head)}&per_page=10`,
    token,
    { fetchImpl },
  );
  if (!Array.isArray(prs) || prs.length === 0) return null;
  const pr = prs.find((p) => p.state === "open") ?? prs[0];
  return {
    prNumber: pr.number,
    prUrl: pr.html_url,
    headSha: typeof pr.head?.sha === "string" ? pr.head.sha : "",
  };
}

/** Apply a single-file unified diff patch cleanly to `originalText` (empty string for new files). */
export function applySingleFileUnifiedDiff(originalText: string, filePatch: string): string {
  const patchLines = filePatch.replace(/\r\n/g, "\n").split("\n");
  const hasHunks = patchLines.some((l) => /^@@ -\d+(?:,\d+)? \+\d+(?:,\d+)? @@/.test(l));
  if (!hasHunks) return originalText;

  const hadTrailingNewline = originalText.endsWith("\n");
  const origLines =
    originalText.length === 0
      ? []
      : (hadTrailingNewline ? originalText.slice(0, -1) : originalText).split("\n");

  const result: string[] = [];
  let origIdx = 0;
  let i = 0;
  let newFileHasTrailingNewline = true;

  while (i < patchLines.length) {
    const line = patchLines[i];
    const m = /^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/.exec(line);
    if (!m) {
      i++;
      continue;
    }
    const oldStart = Number(m[1]);
    let oldRemaining = m[2] !== undefined ? Number(m[2]) : 1;
    let newRemaining = m[4] !== undefined ? Number(m[4]) : 1;
    const targetOrigIdx = oldStart === 0 ? 0 : oldRemaining === 0 ? oldStart : oldStart - 1;
    while (origIdx < targetOrigIdx && origIdx < origLines.length) {
      result.push(origLines[origIdx++]);
    }
    i++;
    let lastOp: "+" | "-" | " " | null = null;
    while (i < patchLines.length && (oldRemaining > 0 || newRemaining > 0 || patchLines[i] === "\\ No newline at end of file")) {
      const h = patchLines[i];
      if (h === "\\ No newline at end of file") {
        // Only suppress trailing newline in output if the preceding line belonged to the new file ('+' or ' ').
        if (lastOp === "+" || lastOp === " ") {
          newFileHasTrailingNewline = false;
        }
        i++;
        continue;
      }
      if (h.startsWith("+") && newRemaining > 0) {
        result.push(h.slice(1));
        newRemaining -= 1;
        lastOp = "+";
        newFileHasTrailingNewline = true;
      } else if (h.startsWith("-") && oldRemaining > 0) {
        const expected = h.slice(1);
        const actual = origLines[origIdx];
        if (actual !== expected) {
          throw new Error(
            `Unified diff hunk mismatch at line ${origIdx + 1}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`,
          );
        }
        origIdx++;
        oldRemaining -= 1;
        lastOp = "-";
      } else if ((h.startsWith(" ") || h === "") && oldRemaining > 0 && newRemaining > 0) {
        const expected = h.startsWith(" ") ? h.slice(1) : "";
        const actual = origLines[origIdx];
        if (actual !== expected) {
          throw new Error(
            `Unified diff context mismatch at line ${origIdx + 1}: expected ${JSON.stringify(expected)}, got ${JSON.stringify(actual)}`,
          );
        }
        result.push(actual);
        origIdx++;
        oldRemaining -= 1;
        newRemaining -= 1;
        lastOp = " ";
        newFileHasTrailingNewline = true;
      } else {
        break;
      }
      i++;
    }
  }

  const untouchedTail = origIdx < origLines.length;
  while (origIdx < origLines.length) {
    result.push(origLines[origIdx++]);
  }
  if (result.length === 0) return "";
  const finalTrailingNewline = untouchedTail ? hadTrailingNewline : newFileHasTrailingNewline;
  return finalTrailingNewline ? `${result.join("\n")}\n` : result.join("\n");
}

export interface FilePatchSection {
  readonly path: string;
  readonly isDelete: boolean;
  readonly isNew: boolean;
  readonly renameFrom?: string;
  readonly mode?: "100644" | "100755";
  readonly patchText: string;
}

/** Split a multi-file unified git diff into per-file sections (hunk-count aware). */
export function splitUnifiedDiffByFile(patchText: string): FilePatchSection[] {
  const lines = patchText.replace(/\r\n/g, "\n").split("\n");
  const sections: FilePatchSection[] = [];
  let curLines: string[] = [];
  let curHasPlusOrHunk = false;
  let oldRemaining = 0;
  let newRemaining = 0;

  const flush = () => {
    if (curLines.length === 0) return;
    let oldPath = "";
    let newPath = "";
    let renameFromRaw = "";
    let renameToRaw = "";
    let mode: "100644" | "100755" | undefined;
    let inHunkOld = 0;
    let inHunkNew = 0;
    for (const l of curLines) {
      if (inHunkOld > 0 || inHunkNew > 0) {
        if (l === "\\ No newline at end of file") continue;
        if (l.startsWith("+") && inHunkNew > 0) {
          inHunkNew -= 1;
          continue;
        }
        if (l.startsWith("-") && inHunkOld > 0) {
          inHunkOld -= 1;
          continue;
        }
        if ((l.startsWith(" ") || l === "") && inHunkOld > 0 && inHunkNew > 0) {
          inHunkOld -= 1;
          inHunkNew -= 1;
          continue;
        }
        inHunkOld = 0;
        inHunkNew = 0;
      }
      const hm = /^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/.exec(l);
      if (hm) {
        inHunkOld = hm[2] !== undefined ? Number(hm[2]) : 1;
        inHunkNew = hm[4] !== undefined ? Number(hm[4]) : 1;
        continue;
      }
      if (l.startsWith("--- ")) {
        oldPath = (l.slice(4).split("\t")[0] ?? "").trim().replace(/^"|"$/g, "");
      } else if (l.startsWith("+++ ")) {
        newPath = (l.slice(4).split("\t")[0] ?? "").trim().replace(/^"|"$/g, "");
      } else if (l.startsWith("rename from ")) {
        renameFromRaw = l.slice("rename from ".length).trim().replace(/^"|"$/g, "");
      } else if (l.startsWith("rename to ")) {
        renameToRaw = l.slice("rename to ".length).trim().replace(/^"|"$/g, "");
      } else if (l.startsWith("new file mode 100755") || l.startsWith("new mode 100755")) {
        mode = "100755";
      } else if (l.startsWith("new file mode 100644") || l.startsWith("new mode 100644")) {
        mode = "100644";
      } else {
        const idxMode = /^index\s+[0-9a-f]+\.\.[0-9a-f]+\s+(100644|100755)\b/.exec(l);
        if (idxMode && !mode) {
          mode = idxMode[1] as "100644" | "100755";
        }
      }
    }
    const isDelete = newPath === "/dev/null";
    const isNew = oldPath === "/dev/null";
    const cleanOldPath = oldPath === "/dev/null" ? oldPath : oldPath.replace(/^[ab]\//, "");
    const cleanNewPath = newPath === "/dev/null" ? newPath : newPath.replace(/^[ab]\//, "");
    const cleanPath = isDelete ? cleanOldPath : cleanNewPath || renameToRaw;
    const cleanRenameFrom = renameFromRaw;
    if (cleanPath && cleanPath !== "/dev/null") {
      const safePath = assertSafeGithubRelPath(cleanPath);
      const safeRenameFrom =
        cleanRenameFrom && cleanRenameFrom !== "/dev/null"
          ? assertSafeGithubRelPath(cleanRenameFrom)
          : undefined;
      sections.push({
        path: safePath,
        isDelete,
        isNew,
        ...(safeRenameFrom ? { renameFrom: safeRenameFrom } : {}),
        ...(mode ? { mode } : {}),
        patchText: curLines.join("\n"),
      });
    }
    curLines = [];
    curHasPlusOrHunk = false;
  };

  for (const line of lines) {
    if (oldRemaining > 0 || newRemaining > 0) {
      curLines.push(line);
      if (line === "\\ No newline at end of file") continue;
      if (line.startsWith("+") && newRemaining > 0) {
        newRemaining -= 1;
        continue;
      }
      if (line.startsWith("-") && oldRemaining > 0) {
        oldRemaining -= 1;
        continue;
      }
      if ((line.startsWith(" ") || line === "") && oldRemaining > 0 && newRemaining > 0) {
        oldRemaining -= 1;
        newRemaining -= 1;
        continue;
      }
      // Line didn't match hunk content; reprocess as non-hunk header.
      curLines.pop();
      oldRemaining = 0;
      newRemaining = 0;
    }

    const hm = /^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/.exec(line);
    if (hm) {
      oldRemaining = hm[2] !== undefined ? Number(hm[2]) : 1;
      newRemaining = hm[4] !== undefined ? Number(hm[4]) : 1;
      curHasPlusOrHunk = true;
      curLines.push(line);
      continue;
    }
    if (line.startsWith("diff --git ")) {
      if (!/^diff --git\s+(?:"?a\/(.+?)"?)\s+(?:"?b\/(.+?)"?)$/.test(line)) {
        throw new Error(`invalid diff --git header (expected a/ and b/ prefixes): ${line}`);
      }
      flush();
      curLines.push(line);
    } else if (line.startsWith("--- ") && curHasPlusOrHunk) {
      flush();
      curLines.push(line);
    } else if (curLines.length > 0 || line.startsWith("--- ")) {
      if (line.startsWith("+++ ")) {
        curHasPlusOrHunk = true;
      }
      curLines.push(line);
    }
  }
  flush();
  return sections;
}

async function fetchRepoFileAtRef(
  token: string,
  repo: string,
  path: string,
  ref: string,
  fetchImpl?: typeof fetch,
): Promise<string> {
  assertValidGithubRepo(repo);
  const fn = fetchImpl ?? fetch;
  const res = await fn(
    `https://api.github.com/repos/${repo}/contents/${encodeGithubPath(path)}?ref=${encodeURIComponent(ref)}`,
    {
      headers: {
        accept: "application/vnd.github.raw+json",
        authorization: `Bearer ${token}`,
        "user-agent": `spock-for-github/${CLOUD_UA_VERSION}`,
      },
      signal: AbortSignal.timeout(15_000),
    },
  );
  if (res.status === 404) return "";
  if (!res.ok) {
    throw new Error(`Failed reading ${repo}/${path}@${ref} (${res.status})`);
  }
  return res.text();
}

async function fetchExistingTreeModes(
  token: string,
  repo: string,
  treeSha: string,
  fetchImpl?: typeof fetch,
): Promise<Map<string, "100644" | "100755">> {
  const modes = new Map<string, "100644" | "100755">();
  try {
    const res = await ghFetch<{ tree?: Array<{ path?: string; mode?: string }> }>(
      `https://api.github.com/repos/${repo}/git/trees/${encodeURIComponent(treeSha)}?recursive=1`,
      token,
      { fetchImpl },
    );
    for (const entry of res.tree ?? []) {
      if (entry.path && (entry.mode === "100644" || entry.mode === "100755")) {
        modes.set(entry.path, entry.mode);
      }
    }
  } catch {
    // Best-effort fallback if tree lookup is unavailable in minimal mocks.
  }
  return modes;
}

async function createCommitFromPatch(
  token: string,
  repo: string,
  parentCommitSha: string,
  parentTreeSha: string,
  patchText: string,
  message: string,
  fetchImpl?: typeof fetch,
): Promise<{ commitSha: string; treeSha: string }> {
  assertValidGithubRepo(repo);
  const sections = splitUnifiedDiffByFile(patchText);
  if (sections.length === 0) throw new Error("Empty unified diff for GitHub commit");

  const needsExistingModes = sections.some((s) => !s.isDelete && !s.isNew && !s.mode);
  const existingModes = needsExistingModes
    ? await fetchExistingTreeModes(token, repo, parentTreeSha, fetchImpl)
    : new Map<string, "100644" | "100755">();

  const treeEntries: Array<{ path: string; mode: "100644" | "100755"; type: "blob"; sha: string | null }> = [];
  for (const sec of sections) {
    if (sec.isDelete) {
      treeEntries.push({ path: sec.path, mode: "100644", type: "blob", sha: null });
      continue;
    }
    const sourcePath = sec.renameFrom ?? sec.path;
    const baseText = sec.isNew
      ? ""
      : await fetchRepoFileAtRef(token, repo, sourcePath, parentCommitSha, fetchImpl);
    const updatedText = applySingleFileUnifiedDiff(baseText, sec.patchText);
    const blob = await ghFetch<{ sha: string }>(
      `https://api.github.com/repos/${repo}/git/blobs`,
      token,
      { method: "POST", fetchImpl, body: { content: updatedText, encoding: "utf-8" } },
    );
    const fileMode: "100644" | "100755" = sec.mode ?? existingModes.get(sourcePath) ?? "100644";
    treeEntries.push({ path: sec.path, mode: fileMode, type: "blob", sha: blob.sha });
    if (sec.renameFrom && sec.renameFrom !== sec.path) {
      treeEntries.push({ path: sec.renameFrom, mode: "100644", type: "blob", sha: null });
    }
  }

  const tree = await ghFetch<{ sha: string }>(
    `https://api.github.com/repos/${repo}/git/trees`,
    token,
    {
      method: "POST",
      fetchImpl,
      body: { base_tree: parentTreeSha, tree: treeEntries },
    },
  );

  const commit = await ghFetch<{ sha: string }>(
    `https://api.github.com/repos/${repo}/git/commits`,
    token,
    {
      method: "POST",
      fetchImpl,
      body: {
        message: message.includes(SPOCK_CLOUD_COAUTHOR_TRAILER)
          ? message
          : `${message.trim()}\n\n${SPOCK_CLOUD_COAUTHOR_TRAILER}`,
        tree: tree.sha,
        parents: [parentCommitSha],
      },
    },
  );
  return { commitSha: commit.sha, treeSha: tree.sha };
}

/**
 * Push an exact 2-commit branch (`Commit 1: repro test` -> `Commit 2: minimal fix`) off exact
 * upstream `baseSha` via GitHub's Git Data API and open a PR (Draft by default).
 */
export async function createTwoCommitBranchAndPr(
  token: string,
  repo: string,
  opts: {
    readonly baseSha: string;
    readonly baseBranch: string;
    readonly branchName: string;
    readonly bugSlug: string;
    readonly title: string;
    readonly reproPatch: string;
    readonly fixPatch: string;
    readonly prBody: string;
    readonly draft?: boolean;
    readonly fetchImpl?: typeof fetch;
  },
): Promise<{
  readonly prNumber: number;
  readonly prUrl: string;
  readonly headSha: string;
  readonly commit1Sha: string;
  readonly commit2Sha: string;
}> {
  assertValidGithubRepo(repo);
  const baseCommit = await ghFetch<{ sha: string; tree: { sha: string } }>(
    `https://api.github.com/repos/${repo}/git/commits/${encodeURIComponent(opts.baseSha)}`,
    token,
    { fetchImpl: opts.fetchImpl },
  );

  const c1 = await createCommitFromPatch(
    token,
    repo,
    baseCommit.sha,
    baseCommit.tree.sha,
    opts.reproPatch,
    `test: reproduce ${opts.bugSlug}`,
    opts.fetchImpl,
  );
  const c2 = await createCommitFromPatch(
    token,
    repo,
    c1.commitSha,
    c1.treeSha,
    opts.fixPatch,
    ensureFixPrefix(opts.title),
    opts.fetchImpl,
  );

  try {
    await ghFetch(
      `https://api.github.com/repos/${repo}/git/refs`,
      token,
      {
        method: "POST",
        fetchImpl: opts.fetchImpl,
        body: { ref: `refs/heads/${opts.branchName}`, sha: c2.commitSha },
      },
    );
  } catch (err) {
    // Idempotent retry: branch already exists (422) -> reuse its existing PR when present.
    if ((err as { status?: number }).status === 422) {
      const existing = await findExistingPullRequestForBranch(
        token,
        repo,
        opts.branchName,
        opts.fetchImpl,
      );
      if (existing) {
        return {
          ...existing,
          commit1Sha: existing.headSha,
          commit2Sha: existing.headSha,
        };
      }
      throw new Error(
        `branch ${opts.branchName} already exists in ${repo} but no pull request was found: ${(err as Error).message}`,
      );
    }
    throw err;
  }

  let pr: { number: number; html_url: string };
  try {
    pr = await ghFetch<{ number: number; html_url: string }>(
      `https://api.github.com/repos/${repo}/pulls`,
      token,
      {
        method: "POST",
        fetchImpl: opts.fetchImpl,
        body: {
          title: opts.title,
          head: opts.branchName,
          base: opts.baseBranch,
          body: opts.prBody,
          draft: opts.draft !== false,
        },
      },
    );
  } catch (err) {
    // Idempotent retry: a PR for this head branch already exists (422).
    if ((err as { status?: number }).status === 422) {
      const existing = await findExistingPullRequestForBranch(
        token,
        repo,
        opts.branchName,
        opts.fetchImpl,
      );
      if (existing) {
        return {
          ...existing,
          commit1Sha: c1.commitSha,
          commit2Sha: c2.commitSha,
        };
      }
    }
    throw err;
  }

  return {
    prNumber: pr.number,
    prUrl: pr.html_url,
    headSha: c2.commitSha,
    commit1Sha: c1.commitSha,
    commit2Sha: c2.commitSha,
  };
}

/** Fetch live PR reviews, inline review comments, issue comments, and check runs for `PrShepherd` (paginated). */
export async function fetchPrFeedbackSnapshot(
  token: string,
  repo: string,
  prNumber: number,
  fetchImpl?: typeof fetch,
): Promise<GithubPrFeedbackSnapshot> {
  assertValidGithubRepo(repo);
  const pr = await ghFetch<{
    state: "open" | "closed";
    merged?: boolean;
    head: { sha: string; ref: string };
    base: { ref: string };
  }>(`https://api.github.com/repos/${repo}/pulls/${prNumber}`, token, { fetchImpl });

  const [reviews, reviewComments, issueComments, checkRuns] = await Promise.all([
    ghFetchAllPages<{
      id: number;
      user?: { login?: string };
      state?: string;
      body?: string;
      submitted_at?: string;
    }>(`https://api.github.com/repos/${repo}/pulls/${prNumber}/reviews?per_page=100`, token, {
      fetchImpl,
    }),
    ghFetchAllPages<{
      id: number;
      user?: { login?: string };
      path?: string;
      line?: number | null;
      original_line?: number | null;
      body?: string;
      diff_hunk?: string;
      created_at?: string;
      in_reply_to_id?: number;
    }>(`https://api.github.com/repos/${repo}/pulls/${prNumber}/comments?per_page=100`, token, {
      fetchImpl,
    }),
    ghFetchAllPages<{
      id: number;
      user?: { login?: string };
      body?: string;
      created_at?: string;
    }>(`https://api.github.com/repos/${repo}/issues/${prNumber}/comments?per_page=100`, token, {
      fetchImpl,
    }),
    ghFetchAllPages<{
      id: number;
      name?: string;
      status?: string;
      conclusion?: string | null;
      html_url?: string;
      output?: { title?: string; summary?: string };
    }>(
      `https://api.github.com/repos/${repo}/commits/${encodeURIComponent(pr.head.sha)}/check-runs?per_page=100`,
      token,
      {
        fetchImpl,
        extract: (page) => {
          const obj = page as { check_runs?: unknown[] };
          return Array.isArray(obj?.check_runs) ? (obj.check_runs as never[]) : [];
        },
      },
    ),
  ]);

  return {
    prState: pr.state,
    merged: Boolean(pr.merged),
    headSha: pr.head.sha,
    headRef: pr.head.ref,
    baseRef: pr.base.ref,
    reviews: reviews.map((r) => ({
      id: r.id,
      author: r.user?.login ?? "unknown",
      state: r.state ?? "",
      body: r.body ?? "",
      submittedAt: r.submitted_at ?? "",
    })),
    reviewComments: reviewComments.map((c) => ({
      id: c.id,
      author: c.user?.login ?? "unknown",
      path: c.path ?? "",
      line: c.line ?? c.original_line ?? null,
      body: c.body ?? "",
      diffHunk: c.diff_hunk ?? "",
      createdAt: c.created_at ?? "",
      ...(c.in_reply_to_id ? { inReplyToId: c.in_reply_to_id } : {}),
    })),
    issueComments: issueComments.map((c) => ({
      id: c.id,
      author: c.user?.login ?? "unknown",
      body: c.body ?? "",
      createdAt: c.created_at ?? "",
    })),
    checkRuns: checkRuns.map((cr) => ({
      id: cr.id,
      name: cr.name ?? "",
      status: cr.status ?? "",
      conclusion: cr.conclusion ?? null,
      htmlUrl: cr.html_url ?? "",
      outputTitle: cr.output?.title ?? "",
      outputSummary: cr.output?.summary ?? "",
    })),
  };
}

/** Push a verified follow-up commit onto an existing PR branch via Git Data API. */
export async function pushFollowupCommitToBranch(
  token: string,
  repo: string,
  branchName: string,
  headSha: string,
  patchText: string,
  message: string,
  fetchImpl?: typeof fetch,
): Promise<{ commitSha: string }> {
  assertValidGithubRepo(repo);
  const headCommit = await ghFetch<{ sha: string; tree: { sha: string } }>(
    `https://api.github.com/repos/${repo}/git/commits/${encodeURIComponent(headSha)}`,
    token,
    { fetchImpl },
  );
  const next = await createCommitFromPatch(
    token,
    repo,
    headCommit.sha,
    headCommit.tree.sha,
    patchText,
    message,
    fetchImpl,
  );
  await ghFetch(
    `https://api.github.com/repos/${repo}/git/refs/heads/${encodeGithubPath(branchName)}`,
    token,
    { method: "PATCH", fetchImpl, body: { sha: next.commitSha, force: false } },
  );
  return { commitSha: next.commitSha };
}

/** Post a concise reply to a PR review comment or issue thread. */
export async function replyToPrFeedback(
  token: string,
  repo: string,
  prNumber: number,
  body: string,
  replyToCommentId?: number,
  fetchImpl?: typeof fetch,
): Promise<void> {
  assertValidGithubRepo(repo);
  if (replyToCommentId) {
    await ghFetch(
      `https://api.github.com/repos/${repo}/pulls/${prNumber}/comments/${replyToCommentId}/replies`,
      token,
      { method: "POST", fetchImpl, body: { body } },
    );
    return;
  }
  await ghFetch(
    `https://api.github.com/repos/${repo}/issues/${prNumber}/comments`,
    token,
    { method: "POST", fetchImpl, body: { body } },
  );
}

/** Exchange a GitHub OAuth / GitHub App user-authorization `code` for an access token. */
export async function exchangeGithubOAuthCode(
  clientId: string,
  clientSecret: string,
  code: string,
  redirectUri?: string,
  fetchImpl?: typeof fetch,
): Promise<{ accessToken: string }> {
  const fn = fetchImpl ?? fetch;
  const res = await fn("https://github.com/login/oauth/access_token", {
    method: "POST",
    headers: {
      accept: "application/json",
      "content-type": "application/json",
      "user-agent": `spock-for-github/${CLOUD_UA_VERSION}`,
    },
    body: JSON.stringify({
      client_id: clientId,
      client_secret: clientSecret,
      code,
      ...(redirectUri ? { redirect_uri: redirectUri } : {}),
    }),
    signal: AbortSignal.timeout(15_000),
  });
  const body = (await res.json()) as { access_token?: string; error?: string; error_description?: string };
  if (!res.ok || !body.access_token) {
    throw new Error(
      `GitHub OAuth token exchange failed: ${body.error_description || body.error || res.status}`,
    );
  }
  return { accessToken: body.access_token };
}

/** Fetch the authenticated GitHub user profile. */
export async function fetchGithubOAuthUser(
  userAccessToken: string,
  fetchImpl?: typeof fetch,
): Promise<{ id: number; login: string; avatarUrl?: string; email?: string }> {
  const u = await ghFetch<{ id: number; login: string; avatar_url?: string; email?: string | null }>(
    "https://api.github.com/user",
    userAccessToken,
    { fetchImpl },
  );
  return {
    id: u.id,
    login: u.login,
    ...(u.avatar_url ? { avatarUrl: u.avatar_url } : {}),
    ...(u.email ? { email: u.email } : {}),
  };
}

function normalizeLanguage(lang?: string | null): string {
  if (!lang) return "rust";
  const l = lang.toLowerCase();
  if (l === "typescript") return "ts";
  if (l === "javascript") return "js";
  if (l === "c++") return "cpp";
  return l;
}

/**
 * Fetch repositories the authenticated GitHub user maintains (`admin` or `maintain`) across all
 * organizations — combining `spock-for-github` App installations and direct maintained repos
 * (paginated up to 500 repos for multi-org users).
 */
/** Return the effective permission a GitHub user has on `owner/repo` (admin/maintain/write/read/none). */
export async function fetchGithubRepoCollaboratorPermission(
  token: string,
  repo: string,
  login: string,
  fetchImpl?: typeof fetch,
): Promise<"admin" | "maintain" | "write" | "triage" | "read" | "none"> {
  assertValidGithubRepo(repo);
  const data = await ghFetch<{ permission?: string }>(
    `https://api.github.com/repos/${repo}/collaborators/${encodeURIComponent(login)}/permission`,
    token,
    { fetchImpl },
  );
  const perm = String(data.permission ?? "none");
  if (perm === "admin" || perm === "maintain" || perm === "write" || perm === "triage" || perm === "read") {
    return perm;
  }
  return "none";
}

export async function fetchGithubUserMaintainedRepos(
  userAccessToken: string,
  fetchImpl?: typeof fetch,
): Promise<PortalMaintainedRepo[]> {
  const byRepo = new Map<string, PortalMaintainedRepo>();

  // 1. Repositories accessible through spock-for-github GitHub App installations.
  try {
    const instRes = await ghFetch<{
      installations?: Array<{ id: number; account?: { login?: string } }>;
    }>("https://api.github.com/user/installations?per_page=100", userAccessToken, { fetchImpl });
    for (const inst of instRes.installations ?? []) {
      for (let page = 1; page <= 3; page++) {
        const rr = await ghFetch<{
          repositories?: Array<{
            full_name: string;
            name: string;
            private?: boolean;
            owner?: { login?: string };
            language?: string | null;
            default_branch?: string;
            pushed_at?: string;
            permissions?: { admin?: boolean; maintain?: boolean; push?: boolean };
            security_and_analysis?: {
              private_vulnerability_reporting?: { status?: string };
            };
          }>;
        }>(
          `https://api.github.com/user/installations/${inst.id}/repositories?per_page=100&page=${page}`,
          userAccessToken,
          { fetchImpl },
        ).catch(() => ({ repositories: [] }));
        const list = rr.repositories ?? [];
        for (const r of list) {
          const isAdmin = Boolean(r.permissions?.admin);
          const isMaintain = Boolean(r.permissions?.maintain);
          if (!isAdmin && !isMaintain) continue;
          const org = r.owner?.login ?? r.full_name.split("/")[0] ?? "";
          byRepo.set(r.full_name.toLowerCase(), {
            repo: r.full_name,
            org,
            name: r.name,
            ecosystem: normalizeLanguage(r.language),
            role: isAdmin ? "admin" : "maintain",
            installationId: inst.id,
            private: Boolean(r.private),
            pvrEnabled:
              r.security_and_analysis?.private_vulnerability_reporting?.status === "enabled",
            hasSecurityMd: false,
            defaultBranch: r.default_branch ?? "main",
            ...(r.pushed_at ? { updatedAt: r.pushed_at } : {}),
          });
        }
        if (list.length < 100) break;
      }
    }
  } catch {
    // Non-fatal if user hasn't installed the GitHub App yet.
  }

  // 2. Directly maintained repos across all orgs (handles users claiming an outbound GHSA before App install).
  for (let page = 1; page <= 5; page++) {
    const list = await ghFetch<
      Array<{
        full_name: string;
        name: string;
        private?: boolean;
        owner?: { login?: string };
        language?: string | null;
        default_branch?: string;
        pushed_at?: string;
        permissions?: { admin?: boolean; maintain?: boolean };
        security_and_analysis?: {
          private_vulnerability_reporting?: { status?: string };
        };
      }>
    >(
      `https://api.github.com/user/repos?affiliation=owner,collaborator,organization_member&sort=pushed&per_page=100&page=${page}`,
      userAccessToken,
      { fetchImpl },
    ).catch(() => []);
    for (const r of list) {
      if (!r.permissions?.admin && !r.permissions?.maintain) continue;
      const key = r.full_name.toLowerCase();
      if (byRepo.has(key)) continue;
      const org = r.owner?.login ?? r.full_name.split("/")[0] ?? "";
      byRepo.set(key, {
        repo: r.full_name,
        org,
        name: r.name,
        ecosystem: normalizeLanguage(r.language),
        role: r.permissions.admin ? "admin" : "maintain",
        private: Boolean(r.private),
        pvrEnabled: r.security_and_analysis?.private_vulnerability_reporting?.status === "enabled",
        hasSecurityMd: false,
        defaultBranch: r.default_branch ?? "main",
        ...(r.pushed_at ? { updatedAt: r.pushed_at } : {}),
      });
    }
    if (list.length < 100) break;
  }

  return Array.from(byRepo.values());
}
