// Authentication for spock cloud:
// 1. Native Cloudflare Access (`ctx.access.getIdentity()`) — zero secrets or config needed
//    when deployed behind default Cloudflare Access.
// 2. Optional explicit Cloudflare Access JWT (`Cf-Access-Jwt-Assertion`) verified via JWKS
//    if `CF_ACCESS_TEAM_DOMAIN` + `CF_ACCESS_AUD` are manually configured.
// 3. Bearer token (`Authorization: Bearer ...`) matching either static `SPOCK_CLOUD_TOKEN`
//    or a KeystoneDB-backed device token minted via `POST /v1/auth/login`.
// 4. Loopback local-dev bypass on 127.0.0.1 / localhost when no auth is active.
// Fails closed on non-loopback hosts when unauthenticated.

import { constantTimeEqual, extractBearerToken, sha256Hex } from "./protocol.ts";

export interface AuthEnv {
  readonly CF_ACCESS_TEAM_DOMAIN?: string;
  readonly CF_ACCESS_AUD?: string;
  readonly SPOCK_CLOUD_TOKEN?: string;
}

export interface AccessContextLike {
  readonly aud?: string;
  getIdentity(): Promise<Record<string, unknown> | undefined>;
}

export interface AuthIdentity {
  readonly authMode: "cloudflare-access" | "device-token" | "bearer" | "local-dev";
  readonly user: string;
  readonly email?: string;
  readonly scope?: "user" | "operator";
  readonly githubUserId?: number;
  readonly allowedRepos?: readonly string[];
  /** Resolved admin status (portal session tier admin, operator scope, or bootstrap allowlist). */
  readonly isAdmin?: boolean;
}

export interface AdminPolicyEnv {
  /** Comma-separated GitHub logins automatically granted admin access. */
  readonly SPOCK_ADMIN_GITHUB_LOGINS?: string;
  /** Comma-separated numeric GitHub user IDs automatically granted admin access. */
  readonly SPOCK_ADMIN_GITHUB_IDS?: string;
}

export function isBootstrapAdmin(
  env: AdminPolicyEnv,
  login?: string,
  githubUserId?: number,
): boolean {
  const logins = (env.SPOCK_ADMIN_GITHUB_LOGINS ?? "")
    .split(",")
    .map((s) => s.trim().toLowerCase())
    .filter(Boolean);
  if (login && logins.includes(login.trim().toLowerCase())) return true;
  const ids = (env.SPOCK_ADMIN_GITHUB_IDS ?? "")
    .split(",")
    .map((s) => Number(s.trim()))
    .filter((n) => Number.isFinite(n) && n > 0);
  if (typeof githubUserId === "number" && ids.includes(githubUserId)) return true;
  return false;
}

/**
 * Single source of truth for admin authorization across REST, MCP and the web portal.
 * Admins are: explicit `isAdmin` identities (portal users with UserTier "admin" or
 * resolved admin device tokens), `scope === "operator"` tokens, and bootstrap admins
 * configured via SPOCK_ADMIN_GITHUB_LOGINS / SPOCK_ADMIN_GITHUB_IDS.
 * With none of those configured the default is fail-closed: nobody is an admin.
 */
export function isAdmin(
  identity: Pick<AuthIdentity, "user" | "scope" | "githubUserId" | "isAdmin">,
  env: AdminPolicyEnv,
): boolean {
  if (identity.isAdmin === true) return true;
  if (identity.scope === "operator") return true;
  return isBootstrapAdmin(env, identity.user, identity.githubUserId);
}

export interface DeviceTokenLookupResult {
  readonly user: string;
  readonly email?: string;
  readonly revoked?: boolean;
  readonly expiresAt?: number;
  readonly scope?: "user" | "operator";
  readonly githubUserId?: number;
  readonly allowedRepos?: readonly string[];
}

export interface DeviceTokenLookup {
  lookupDeviceToken(tokenHash: string): Promise<DeviceTokenLookupResult | null>;
  lookupDeviceTokenFull?(tokenHash: string): Promise<DeviceTokenLookupResult | null>;
}

interface JwksCacheEntry {
  readonly keys: readonly JsonWebKey[];
  readonly fetchedAt: number;
}

const JWKS_CACHE_TTL_MS = 5 * 60_000;
const JWKS_FORCE_REFRESH_COOLDOWN_MS = 30_000;
const CLOCK_SKEW_SECONDS = 60;
const jwksCache = new Map<string, JwksCacheEntry>();
const jwksForceRefreshAt = new Map<string, number>();

export function clearJwksCache(): void {
  jwksCache.clear();
  jwksForceRefreshAt.clear();
}

export function isLoopbackHostname(hostname: string): boolean {
  const h = hostname.toLowerCase();
  return h === "localhost" || h === "127.0.0.1" || h === "::1" || h === "[::1]";
}

function normalizeTeamDomain(raw: string | undefined): string {
  if (!raw) return "";
  return raw
    .trim()
    .replace(/^https?:\/\//i, "")
    .replace(/\/+$/, "");
}

function parseAllowedAuds(raw: string | undefined): string[] {
  if (!raw) return [];
  return raw
    .split(",")
    .map((s) => s.trim())
    .filter(Boolean);
}

export function hasCloudflareAccessConfig(env: AuthEnv): boolean {
  return Boolean(
    normalizeTeamDomain(env.CF_ACCESS_TEAM_DOMAIN) && parseAllowedAuds(env.CF_ACCESS_AUD).length > 0,
  );
}

export function isAuthRequired(env: AuthEnv, url: URL): boolean {
  if (hasCloudflareAccessConfig(env)) return true;
  if (env.SPOCK_CLOUD_TOKEN && env.SPOCK_CLOUD_TOKEN.trim().length > 0) return true;
  return !isLoopbackHostname(url.hostname);
}

function base64UrlDecode(segment: string): Uint8Array {
  const padded = segment
    .replace(/-/g, "+")
    .replace(/_/g, "/")
    .padEnd(segment.length + ((4 - (segment.length % 4)) % 4), "=");
  const bin = atob(padded);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) {
    out[i] = bin.charCodeAt(i);
  }
  return out;
}

function decodeJwtJson(segment: string, label: string): Record<string, unknown> {
  try {
    const text = new TextDecoder().decode(base64UrlDecode(segment));
    const parsed: unknown = JSON.parse(text);
    if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) {
      throw new Error("not an object");
    }
    return parsed as Record<string, unknown>;
  } catch {
    throw new AuthError(401, `Malformed Cloudflare Access JWT ${label}`);
  }
}

export class AuthError extends Error {
  readonly status: number;
  constructor(status: number, message: string) {
    super(message);
    this.status = status;
  }
}

async function fetchJwksKeys(
  teamDomain: string,
  forceRefresh: boolean,
  fetchImpl: typeof fetch,
): Promise<readonly JsonWebKey[]> {
  const certsUrl = `https://${teamDomain}/cdn-cgi/access/certs`;
  const now = Date.now();
  const cached = jwksCache.get(certsUrl);
  if (!forceRefresh && cached && now - cached.fetchedAt < JWKS_CACHE_TTL_MS) {
    return cached.keys;
  }
  if (forceRefresh && cached) {
    const lastForced = jwksForceRefreshAt.get(certsUrl) ?? 0;
    if (now - lastForced < JWKS_FORCE_REFRESH_COOLDOWN_MS) {
      return cached.keys;
    }
    jwksForceRefreshAt.set(certsUrl, now);
  }
  const res = await fetchImpl(certsUrl, { signal: AbortSignal.timeout(10_000) });
  if (!res.ok) {
    throw new AuthError(502, `Failed to fetch Cloudflare Access JWKS (HTTP ${res.status})`);
  }
  const body = (await res.json()) as { keys?: unknown };
  if (!body || !Array.isArray(body.keys)) {
    throw new AuthError(502, "Invalid Cloudflare Access JWKS response");
  }
  const keys = body.keys.filter((k): k is JsonWebKey => typeof k === "object" && k !== null);
  jwksCache.set(certsUrl, { keys, fetchedAt: Date.now() });
  return keys;
}

async function tryVerifyWithKeys(
  keys: readonly JsonWebKey[],
  kid: string | undefined,
  signingInput: Uint8Array,
  signature: Uint8Array,
): Promise<boolean> {
  const candidates = kid
    ? keys.filter((k) => (k as unknown as Record<string, unknown>).kid === kid)
    : keys;
  const toTry = candidates.length > 0 ? candidates : keys;

  const sigBuf = new Uint8Array(signature.byteLength);
  sigBuf.set(signature);
  const inputBuf = new Uint8Array(signingInput.byteLength);
  inputBuf.set(signingInput);

  const results = await Promise.all(
    toTry.map(async (jwk) => {
      try {
        const key = await crypto.subtle.importKey(
          "jwk",
          jwk,
          { name: "RSASSA-PKCS1-v1_5", hash: "SHA-256" },
          false,
          ["verify"],
        );
        return await crypto.subtle.verify("RSASSA-PKCS1-v1_5", key, sigBuf, inputBuf);
      } catch {
        return false;
      }
    }),
  );
  return results.some(Boolean);
}

export async function verifyAccessJwt(
  token: string,
  teamDomain: string,
  allowedAuds: readonly string[],
  fetchImpl: typeof fetch = fetch,
): Promise<{ user: string; email?: string }> {
  const normalizedTeam = normalizeTeamDomain(teamDomain);
  if (!normalizedTeam) {
    throw new AuthError(401, "Cloudflare Access team domain must be configured");
  }
  if (!Array.isArray(allowedAuds) || allowedAuds.length === 0) {
    throw new AuthError(401, "Cloudflare Access allowed audiences must be configured");
  }
  const parts = token.split(".");
  if (parts.length !== 3 || !parts[0] || !parts[1] || !parts[2]) {
    throw new AuthError(401, "Invalid Cloudflare Access JWT format");
  }
  const [headerB64, payloadB64, sigB64] = parts;
  const header = decodeJwtJson(headerB64, "header");
  const payload = decodeJwtJson(payloadB64, "payload");
  if (header.alg !== "RS256") {
    throw new AuthError(401, `Unsupported Access JWT algorithm: ${String(header.alg ?? "")}`);
  }

  const expectedIss = `https://${normalizedTeam}`;
  if (payload.iss !== expectedIss) {
    throw new AuthError(401, "Cloudflare Access JWT issuer mismatch");
  }
  const audList =
    typeof payload.aud === "string"
      ? [payload.aud]
      : Array.isArray(payload.aud)
        ? payload.aud.filter((a): a is string => typeof a === "string")
        : [];
  if (audList.length === 0) {
    throw new AuthError(401, "Cloudflare Access JWT missing audience");
  }
  if (!audList.some((a) => allowedAuds.includes(a))) {
    throw new AuthError(401, "Cloudflare Access JWT audience mismatch");
  }
  const nowSec = Math.floor(Date.now() / 1000);
  if (typeof payload.exp !== "number" || payload.exp <= nowSec - CLOCK_SKEW_SECONDS) {
    throw new AuthError(401, "Cloudflare Access JWT has expired");
  }
  if (typeof payload.nbf === "number" && payload.nbf > nowSec + CLOCK_SKEW_SECONDS) {
    throw new AuthError(401, "Cloudflare Access JWT is not yet valid");
  }

  const kid = typeof header.kid === "string" ? header.kid : undefined;
  const sigBytes = base64UrlDecode(sigB64);
  const signingInput = new TextEncoder().encode(`${headerB64}.${payloadB64}`);

  const keys = await fetchJwksKeys(normalizedTeam, false, fetchImpl);
  let verified = await tryVerifyWithKeys(keys, kid, signingInput, sigBytes);
  if (!verified) {
    const freshKeys = await fetchJwksKeys(normalizedTeam, true, fetchImpl);
    if (freshKeys !== keys) {
      verified = await tryVerifyWithKeys(freshKeys, kid, signingInput, sigBytes);
    }
  }
  if (!verified) {
    throw new AuthError(401, "Invalid Cloudflare Access JWT signature");
  }

  const email =
    typeof payload.email === "string" && payload.email.trim().length > 0
      ? payload.email.trim().toLowerCase()
      : undefined;
  const commonName =
    typeof payload.common_name === "string" && payload.common_name.trim().length > 0
      ? payload.common_name.trim()
      : undefined;
  const user =
    email ??
    commonName ??
    (typeof payload.sub === "string" && payload.sub.length > 0
      ? payload.sub
      : "cloudflare-access-user");
  return { user, ...(email ? { email } : {}) };
}

function readAccessAssertion(request: Request): string | null {
  const fromHeader =
    request.headers.get("cf-access-jwt-assertion")?.trim() ||
    request.headers.get("cf-access-token")?.trim();
  if (fromHeader) return fromHeader;
  const cookie = request.headers.get("cookie");
  if (!cookie) return null;
  for (const part of cookie.split(";")) {
    const eq = part.indexOf("=");
    if (eq <= 0) continue;
    if (part.slice(0, eq).trim() === "CF_Authorization") {
      const v = part.slice(eq + 1).trim();
      if (v) return v;
    }
  }
  return null;
}

export async function authenticateRequest(
  request: Request,
  env: AuthEnv,
  url: URL,
  deviceStore?: DeviceTokenLookup,
  accessCtx?: AccessContextLike,
  fetchImpl: typeof fetch = fetch,
): Promise<AuthIdentity> {
  const teamDomain = normalizeTeamDomain(env.CF_ACCESS_TEAM_DOMAIN);
  const allowedAuds = parseAllowedAuds(env.CF_ACCESS_AUD);
  const staticToken = env.SPOCK_CLOUD_TOKEN?.trim() ?? "";

  const hasExplicitAccess = Boolean(teamDomain && allowedAuds.length > 0);
  const hasStaticToken = staticToken.length > 0;

  // 1. Native Cloudflare Workers Access context (ctx.access) — zero secrets needed.
  if (accessCtx) {
    if (allowedAuds.length > 0 && (!accessCtx.aud || !allowedAuds.includes(accessCtx.aud))) {
      throw new AuthError(403, "Cloudflare Access audience not allowed");
    }
    let id: Record<string, unknown> | undefined;
    try {
      id = await accessCtx.getIdentity();
    } catch {
      // Service-token (non_identity) requests have no interactive user identity.
      id = undefined;
    }
    const email =
      (typeof id?.email === "string" && id.email.trim()) ||
      request.headers.get("cf-access-authenticated-user-email")?.trim() ||
      undefined;
    const user =
      email ||
      (typeof id?.name === "string" && id.name.trim()) ||
      (typeof id?.common_name === "string" && id.common_name.trim()) ||
      (typeof id?.user_uuid === "string" && id.user_uuid.trim()) ||
      request.headers.get("cf-access-client-id")?.trim() ||
      "cloudflare-access";
    return {
      authMode: "cloudflare-access",
      user,
      ...(email ? { email } : {}),
    };
  }

  // 2. Explicit Cloudflare Access JWT (`Cf-Access-Jwt-Assertion` or `CF_Authorization` cookie):
  //    ONLY accepted when BOTH `CF_ACCESS_TEAM_DOMAIN` and non-empty `CF_ACCESS_AUD` are explicitly configured.
  const assertion = readAccessAssertion(request);
  if (assertion && hasExplicitAccess) {
    const claims = await verifyAccessJwt(assertion, teamDomain, allowedAuds, fetchImpl);
    return {
      authMode: "cloudflare-access",
      user: claims.user,
      ...(claims.email ? { email: claims.email } : {}),
    };
  }

  // 3. Bearer token: static secret OR KeystoneDB minted device token.
  const bearer = extractBearerToken(request.headers.get("authorization"));
  if (bearer) {
    if (hasStaticToken && constantTimeEqual(bearer, staticToken)) {
      return { authMode: "bearer", user: "token" };
    }
    if (deviceStore) {
      const hash = await sha256Hex(new TextEncoder().encode(bearer));
      const rec = deviceStore.lookupDeviceTokenFull
        ? await deviceStore.lookupDeviceTokenFull(hash)
        : await deviceStore.lookupDeviceToken(hash);
      const notExpired =
        typeof rec?.expiresAt !== "number" || Date.now() <= rec.expiresAt;
      if (rec && !rec.revoked && notExpired) {
        return {
          authMode: "device-token",
          user: rec.user,
          ...(rec.email ? { email: rec.email } : {}),
          ...(rec.scope ? { scope: rec.scope } : {}),
          ...(typeof rec.githubUserId === "number" ? { githubUserId: rec.githubUserId } : {}),
          ...(Array.isArray(rec.allowedRepos) ? { allowedRepos: rec.allowedRepos } : {}),
        };
      }
    }
    throw new AuthError(401, "invalid bearer token");
  }

  // 4. Local dev loopback fallback when no auth is active.
  if (!hasExplicitAccess && !hasStaticToken && isLoopbackHostname(url.hostname)) {
    return { authMode: "local-dev", user: "local-dev" };
  }

  throw new AuthError(401, "unauthorized: Cloudflare Access or Bearer token required");
}

/** Generate a cryptographically random device bearer token (spock_<hex>). */
export function generateDeviceToken(): string {
  const bytes = new Uint8Array(32);
  crypto.getRandomValues(bytes);
  let hex = "";
  for (let i = 0; i < bytes.length; i++) {
    hex += bytes[i].toString(16).padStart(2, "0");
  }
  return `spock_${hex}`;
}
