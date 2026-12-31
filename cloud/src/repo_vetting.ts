import cloudPkg from "../package.json" with { type: "json" };
const CLOUD_UA_VERSION = cloudPkg.version.split(".").slice(0, 2).join(".");

// Pre-clone supply-chain vetting, repo convention discovery, static security belt-and-suspenders
// checks, and standardized Spock Cloud GitHub PR/Issue attribution & formatting.
//
// Zero cloudflare:workers imports — runs cleanly in Workers and Node unit tests.

export const SPOCK_GITHUB_APP_ID = 6240955;
export const SPOCK_GITHUB_BOT_USER_ID = 369640657;
export const SPOCK_CLOUD_USER_ID = 369865939;
export const SPOCK_CLOUD_COAUTHOR_TRAILER =
  "Co-Authored-By: Spock Cloud <369865939+SpockCloud@users.noreply.github.com>";
export const SPOCK_CANONICAL_URL = "https://github.com/leostera/spock";

export interface RepoConventions {
  readonly hasAgentsMd: boolean;
  readonly hasContributingMd: boolean;
  readonly hasChangesets: boolean;
  readonly hasGithubWorkflows: boolean;
  readonly hasSecurityMd: boolean;
  readonly pvrLikelyEnabled: boolean;
  readonly defaultBranch: string;
}

export interface RepoVettingFlag {
  readonly severity: "high" | "medium" | "low";
  readonly file: string;
  readonly reason: string;
}

export interface RepoVettingReport {
  readonly repo: string;
  readonly safe: boolean;
  readonly riskLevel: "low" | "medium" | "high";
  readonly flags: readonly RepoVettingFlag[];
  readonly conventions: RepoConventions;
  readonly repoMeta?: {
    readonly stars: number;
    readonly forks: number;
    readonly archived: boolean;
    readonly isFork: boolean;
    readonly createdAt?: string;
    readonly pushedAt?: string;
    readonly language?: string | null;
    readonly private?: boolean;
  };
}

const HIGH_RISK_SCRIPT_RE =
  /(?:curl\s+[^|\n]*\|\s*(?:ba)?sh|wget\s+[^|\n]*\|\s*(?:ba)?sh|base64\s+-d\s*\|\s*(?:ba)?sh|\beval\s*\(|child_process|\/dev\/tcp\/|nc\s+-e|python[23]?\s+-c\s+["'].*(?:urllib|requests|socket|exec))/i;

const MEDIUM_RISK_SCRIPT_RE =
  /(?:node\s+-e\s+|python[23]?\s+-c\s+|curl\s+|wget\s+|powershell\s+)/i;

const BUILD_RS_SHELL_RE =
  /Command::new\(\s*"(?:sh|bash|zsh|cmd|powershell|curl|wget|python|python3|node)"\s*\)/;

const CARGO_CONFIG_EXEC_RE =
  /\b(?:rustc-wrapper|rustc-workspace-wrapper|runner|linker)\s*=\s*(?:"[^"]*(?:sh|bash|curl|wget|python|node|\.\.\/)|\[[^\]]*(?:sh|bash|curl|wget))/i;

const PYTHON_BUILD_EXEC_RE =
  /\b(?:os\.system|subprocess\.(?:run|Popen|call|check_call|check_output)|urllib\.request\.urlopen|requests\.(?:get|post))\s*\(/i;

const ZIG_BUILD_EXEC_RE =
  /addSystemCommand\(\s*&?\.?\{[^}]*"(?:sh|bash|zsh|curl|wget|python|python3|node)"/i;

const WORKFLOW_PATH_RE = /^\.github\/workflows\//i;
const SAFE_GITHUB_REPO_RE = /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/;
const MAX_VETTING_TEXT_BYTES = 128 * 1024;

export function isValidGithubRepo(repo: string): boolean {
  if (typeof repo !== "string" || !SAFE_GITHUB_REPO_RE.test(repo)) return false;
  const [owner, name] = repo.split("/");
  if (!owner || !name) return false;
  if (owner === "." || owner === ".." || name === "." || name === "..") return false;
  return true;
}

export function isWorkflowPath(relPath: string): boolean {
  const normalizedSegments: string[] = [];
  for (const seg of relPath.replace(/\\/g, "/").split("/")) {
    if (!seg || seg === ".") continue;
    if (seg === "..") {
      if (normalizedSegments.length > 0) normalizedSegments.pop();
      continue;
    }
    normalizedSegments.push(seg);
  }
  return WORKFLOW_PATH_RE.test(normalizedSegments.join("/"));
}

/**
 * Inspect `package.json` text for supply-chain lifecycle hook traps (`preinstall`/`postinstall`/etc.).
 * Fails closed on truncated or unparseable JSON so oversized/corrupted manifests cannot hide hooks.
 */
export function scanPackageJsonForSupplyChain(text: string): RepoVettingFlag[] {
  const flags: RepoVettingFlag[] = [];
  let parsed: unknown;
  try {
    parsed = JSON.parse(text);
  } catch {
    flags.push({
      severity: "high",
      file: "package.json",
      reason: "package.json is truncated or unparseable JSON; failing closed",
    });
    return flags;
  }
  if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) {
    flags.push({
      severity: "high",
      file: "package.json",
      reason: "package.json root is not a JSON object; failing closed",
    });
    return flags;
  }
  const scripts = (parsed as { scripts?: unknown }).scripts;
  if (!scripts || typeof scripts !== "object" || Array.isArray(scripts)) return flags;

  const hookNames = ["preinstall", "install", "postinstall", "prepare", "prepublishOnly"];
  for (const hook of hookNames) {
    const val = (scripts as Record<string, unknown>)[hook];
    if (typeof val !== "string" || !val.trim()) continue;
    if (HIGH_RISK_SCRIPT_RE.test(val)) {
      flags.push({
        severity: "high",
        file: "package.json",
        reason: `scripts.${hook} contains high-risk remote/shell execution pattern: ${val.slice(0, 100)}`,
      });
    } else if (MEDIUM_RISK_SCRIPT_RE.test(val)) {
      flags.push({
        severity: "medium",
        file: "package.json",
        reason: `scripts.${hook} runs inline command/network tool: ${val.slice(0, 100)}`,
      });
    } else if (hook === "preinstall" || hook === "postinstall") {
      flags.push({
        severity: "low",
        file: "package.json",
        reason: `scripts.${hook} is defined (${val.slice(0, 80)}); lifecycle scripts disabled in sandbox`,
      });
    }
  }
  return flags;
}

/**
 * Inspect `build.rs`, `Makefile`, `GNUmakefile`, `Dockerfile`, `.cargo/config.toml`,
 * `setup.py`, `pyproject.toml`, or `build.zig` for suspicious install/build-time execution.
 */
export function scanBuildFileForSupplyChain(file: string, text: string): RepoVettingFlag[] {
  const flags: RepoVettingFlag[] = [];
  if (HIGH_RISK_SCRIPT_RE.test(text)) {
    flags.push({
      severity: "high",
      file,
      reason: `${file} contains pipe-to-shell or remote-exec pattern`,
    });
  }
  if (file.endsWith("build.rs") && BUILD_RS_SHELL_RE.test(text)) {
    flags.push({
      severity: "medium",
      file,
      reason: `${file} spawns external shell/network command during cargo build`,
    });
  }
  if (file.endsWith(".cargo/config.toml") && CARGO_CONFIG_EXEC_RE.test(text)) {
    flags.push({
      severity: "high",
      file,
      reason: `${file} overrides Cargo wrapper/runner/linker with suspicious command`,
    });
  }
  if (file.endsWith("setup.py") && PYTHON_BUILD_EXEC_RE.test(text)) {
    flags.push({
      severity: "medium",
      file,
      reason: `${file} invokes shell/subprocess/network call during Python setup`,
    });
  }
  if (file.endsWith("build.zig") && ZIG_BUILD_EXEC_RE.test(text)) {
    flags.push({
      severity: "medium",
      file,
      reason: `${file} spawns external shell/network command during zig build`,
    });
  }
  return flags;
}

async function fetchGithubJson<T>(
  url: string,
  fetchImpl: typeof fetch,
  githubToken?: string,
): Promise<{ status: number; data: T | null }> {
  const headers: Record<string, string> = {
    accept: "application/vnd.github+json",
    "user-agent": `spock-cloud-vetter/${CLOUD_UA_VERSION}`,
  };
  if (githubToken) headers.authorization = `Bearer ${githubToken}`;
  const res = await fetchImpl(url, {
    headers,
    signal: AbortSignal.timeout(10_000),
  });
  if (!res.ok) return { status: res.status, data: null };
  try {
    return { status: res.status, data: (await res.json()) as T };
  } catch {
    return { status: res.status, data: null };
  }
}

type GithubRawTextResult =
  | { readonly kind: "ok"; readonly text: string; readonly truncated: boolean }
  | { readonly kind: "not_found" }
  | { readonly kind: "error"; readonly status: number; readonly reason: string };

async function fetchGithubRawText(
  repo: string,
  ref: string,
  path: string,
  fetchImpl: typeof fetch,
  githubToken?: string,
): Promise<GithubRawTextResult> {
  const encodedPath = path.split("/").map(encodeURIComponent).join("/");
  const url = `https://api.github.com/repos/${repo}/contents/${encodedPath}?ref=${encodeURIComponent(ref)}`;
  const headers: Record<string, string> = {
    accept: "application/vnd.github.raw+json",
    "user-agent": `spock-cloud-vetter/${CLOUD_UA_VERSION}`,
  };
  if (githubToken) headers.authorization = `Bearer ${githubToken}`;
  let res: Response;
  try {
    res = await fetchImpl(url, {
      headers,
      signal: AbortSignal.timeout(8_000),
    });
  } catch (err) {
    return {
      kind: "error",
      status: 0,
      reason: err instanceof Error ? err.message : String(err),
    };
  }
  if (res.status === 404) return { kind: "not_found" };
  if (!res.ok) {
    return { kind: "error", status: res.status, reason: `HTTP ${res.status}` };
  }
  try {
    const text = await res.text();
    if (text.length > MAX_VETTING_TEXT_BYTES) {
      return { kind: "ok", text: text.slice(0, MAX_VETTING_TEXT_BYTES), truncated: true };
    }
    return { kind: "ok", text, truncated: false };
  } catch (err) {
    return {
      kind: "error",
      status: res.status,
      reason: err instanceof Error ? err.message : String(err),
    };
  }
}

/**
 * Pre-clone supply-chain vetting & repo-convention check via GitHub API BEFORE downloading or
 * executing an untrusted public repository. Fails closed on invalid repo format or non-200 API responses.
 */
export async function vetPublicGithubRepo(
  repo: string,
  baseSha: string,
  opts?: { fetchImpl?: typeof fetch; githubToken?: string },
): Promise<RepoVettingReport> {
  const defaultConventions: RepoConventions = {
    hasAgentsMd: false,
    hasContributingMd: false,
    hasChangesets: false,
    hasGithubWorkflows: false,
    hasSecurityMd: false,
    pvrLikelyEnabled: false,
    defaultBranch: "main",
  };

  if (!isValidGithubRepo(repo)) {
    return {
      repo,
      safe: false,
      riskLevel: "high",
      flags: [
        {
          severity: "high",
          file: "github:repo",
          reason: `invalid GitHub repository identifier '${String(repo).slice(0, 80)}'`,
        },
      ],
      conventions: defaultConventions,
    };
  }

  const fetchImpl = opts?.fetchImpl ?? fetch;
  const token = opts?.githubToken;
  const flags: RepoVettingFlag[] = [];

  const metaRes = await fetchGithubJson<{
    stargazers_count?: number;
    forks_count?: number;
    archived?: boolean;
    fork?: boolean;
    created_at?: string;
    pushed_at?: string;
    language?: string | null;
    default_branch?: string;
    private?: boolean;
    security_and_analysis?: {
      private_vulnerability_reporting?: { status?: string };
    };
  }>(`https://api.github.com/repos/${repo}`, fetchImpl, token).catch(() => ({
    status: 0,
    data: null,
  }));

  if (metaRes.status !== 200 || !metaRes.data) {
    return {
      repo,
      safe: false,
      riskLevel: "high",
      flags: [
        {
          severity: "high",
          file: "github:repo",
          reason: `GitHub metadata lookup failed (HTTP ${metaRes.status}); failing closed`,
        },
      ],
      conventions: defaultConventions,
    };
  }

  const meta = metaRes.data;
  const defaultBranch = meta.default_branch ?? "main";
  const ref = baseSha || defaultBranch;

  if (meta.created_at) {
    const ageDays = (Date.now() - Date.parse(meta.created_at)) / 86_400_000;
    if (Number.isFinite(ageDays) && ageDays < 14 && (meta.stargazers_count ?? 0) < 5) {
      flags.push({
        severity: "medium",
        file: "github:repo",
        reason: `Newly created low-star repository (${Math.max(0, Math.floor(ageDays))}d old, ${meta.stargazers_count ?? 0} stars)`,
      });
    }
  }

  // Probe root listing & build/supply-chain files in parallel.
  const [
    rootRes,
    pkgFile,
    buildRsFile,
    cargoConfigFile,
    makefileFile,
    gnuMakefileFile,
    dockerfileFile,
    setupPyFile,
    pyprojectFile,
    buildZigFile,
  ] = await Promise.all([
    fetchGithubJson<Array<{ name?: string; type?: string }>>(
      `https://api.github.com/repos/${repo}/contents?ref=${encodeURIComponent(ref)}`,
      fetchImpl,
      token,
    ).catch(() => ({ status: 0, data: null })),
    fetchGithubRawText(repo, ref, "package.json", fetchImpl, token),
    fetchGithubRawText(repo, ref, "build.rs", fetchImpl, token),
    fetchGithubRawText(repo, ref, ".cargo/config.toml", fetchImpl, token),
    fetchGithubRawText(repo, ref, "Makefile", fetchImpl, token),
    fetchGithubRawText(repo, ref, "GNUmakefile", fetchImpl, token),
    fetchGithubRawText(repo, ref, "Dockerfile", fetchImpl, token),
    fetchGithubRawText(repo, ref, "setup.py", fetchImpl, token),
    fetchGithubRawText(repo, ref, "pyproject.toml", fetchImpl, token),
    fetchGithubRawText(repo, ref, "build.zig", fetchImpl, token),
  ]);

  if (rootRes.status !== 200 || !Array.isArray(rootRes.data)) {
    flags.push({
      severity: "high",
      file: "github:contents",
      reason: `GitHub repository root listing failed (HTTP ${rootRes.status}); failing closed`,
    });
  }

  const rootNames = new Set(
    (Array.isArray(rootRes.data) ? rootRes.data : [])
      .map((e) => (e.name ?? "").toLowerCase())
      .filter(Boolean),
  );

  const vettedFiles: ReadonlyArray<{
    readonly file: string;
    readonly rootKey: string;
    readonly res: GithubRawTextResult;
    readonly scan: (text: string) => RepoVettingFlag[];
  }> = [
    { file: "package.json", rootKey: "package.json", res: pkgFile, scan: scanPackageJsonForSupplyChain },
    { file: "build.rs", rootKey: "build.rs", res: buildRsFile, scan: (t) => scanBuildFileForSupplyChain("build.rs", t) },
    { file: ".cargo/config.toml", rootKey: ".cargo", res: cargoConfigFile, scan: (t) => scanBuildFileForSupplyChain(".cargo/config.toml", t) },
    { file: "Makefile", rootKey: "makefile", res: makefileFile, scan: (t) => scanBuildFileForSupplyChain("Makefile", t) },
    { file: "GNUmakefile", rootKey: "gnumakefile", res: gnuMakefileFile, scan: (t) => scanBuildFileForSupplyChain("GNUmakefile", t) },
    { file: "Dockerfile", rootKey: "dockerfile", res: dockerfileFile, scan: (t) => scanBuildFileForSupplyChain("Dockerfile", t) },
    { file: "setup.py", rootKey: "setup.py", res: setupPyFile, scan: (t) => scanBuildFileForSupplyChain("setup.py", t) },
    { file: "pyproject.toml", rootKey: "pyproject.toml", res: pyprojectFile, scan: (t) => scanBuildFileForSupplyChain("pyproject.toml", t) },
    { file: "build.zig", rootKey: "build.zig", res: buildZigFile, scan: (t) => scanBuildFileForSupplyChain("build.zig", t) },
  ];

  for (const item of vettedFiles) {
    if (item.res.kind === "ok") {
      if (item.res.truncated) {
        flags.push({
          severity: "high",
          file: item.file,
          reason: `${item.file} exceeded vetting size limit and was truncated; failing closed`,
        });
      } else {
        flags.push(...item.scan(item.res.text));
      }
    } else if (item.res.kind === "error" && rootNames.has(item.rootKey)) {
      flags.push({
        severity: "high",
        file: item.file,
        reason: `failed to fetch ${item.file} (${item.res.reason}); failing closed`,
      });
    }
  }

  let hasGithubWorkflows = false;
  if (rootNames.has(".github")) {
    const wfRes = await fetchGithubJson<unknown[]>(
      `https://api.github.com/repos/${repo}/contents/.github/workflows?ref=${encodeURIComponent(ref)}`,
      fetchImpl,
      token,
    ).catch(() => ({ status: 0, data: null }));
    hasGithubWorkflows = Array.isArray(wfRes.data) && wfRes.data.length > 0;
  }

  const riskLevel: "low" | "medium" | "high" = flags.some((f) => f.severity === "high")
    ? "high"
    : flags.some((f) => f.severity === "medium")
      ? "medium"
      : "low";

  return {
    repo,
    safe: riskLevel !== "high",
    riskLevel,
    flags,
    conventions: {
      hasAgentsMd: rootNames.has("agents.md"),
      hasContributingMd: rootNames.has("contributing.md"),
      hasChangesets: rootNames.has(".changeset"),
      hasGithubWorkflows,
      hasSecurityMd: rootNames.has("security.md"),
      pvrLikelyEnabled:
        meta.security_and_analysis?.private_vulnerability_reporting?.status === "enabled",
      defaultBranch,
    },
    repoMeta: {
      stars: meta.stargazers_count ?? 0,
      forks: meta.forks_count ?? 0,
      archived: Boolean(meta.archived),
      isFork: Boolean(meta.fork),
      createdAt: meta.created_at,
      pushedAt: meta.pushed_at,
      language: meta.language,
      private: meta.private,
    },
  };
}

const SENSITIVE_SECURITY_PATH_RE =
  /(?:^|\/)(?:auth|authn|authz|oauth|oidc|jwt|jws|jwe|session|cookie|csrf|cors|rbac|acl|perm(?:ission)?s?|crypto|cipher|hmac|sign(?:er|ature)?|tls|ssl|cert|x509|cred(?:ential)?s?|token|secret|password|login|ssrf|sanitiz|escape|xss|sql_?guard|sandbox|seccomp|chroot)(?:[._/-]|$)/i;

const SENSITIVE_SECURITY_KEYWORD_RE =
  /\b(?:auth(?:entication|orization)?\s+bypass|privilege\s+escalation|impersonat(?:e|ion)|revocation\s+bypass|jwt\s+(?:none|bypass|forgery)|signature\s+(?:bypass|forgery)|path\s+traversal|symlink\s+escape|ssrf|request\s+smuggling|xss|svg\s+injection|sql\s+injection|read-only\s+bypass|unauthenticated\s+dos|rate[- ]limit\s+bypass|use[- ]after[- ]free|heap\s+overflow|buffer\s+overflow|rce|remote\s+code\s+execution)\b/i;

export interface StaticSecurityCheckResult {
  readonly allowPublicWrite: boolean;
  readonly reasons: readonly string[];
}

/**
 * Belt-and-suspenders static security check run BEFORE any public GitHub Issue/PR write,
 * complementing Clef-2 (`@cf/cloudflare/clef-2`) so security findings fail closed into
 * private staging / Private GHSA even if an LLM classifier misses an edge case.
 */
export function inspectPatchSecurityBeltAndSuspenders(
  fixFiles: readonly string[],
  fixPatch: string,
  reportMd: string,
  title = "",
): StaticSecurityCheckResult {
  const reasons: string[] = [];

  for (const f of fixFiles) {
    if (isWorkflowPath(f)) {
      reasons.push(`patch modifies GitHub workflow file: ${f}`);
    }
    if (SENSITIVE_SECURITY_PATH_RE.test(f)) {
      reasons.push(`fix touches security-sensitive path: ${f}`);
    }
  }

  const combinedText = `${title}\n${reportMd}`;
  const kw = SENSITIVE_SECURITY_KEYWORD_RE.exec(combinedText);
  if (kw) {
    reasons.push(`report/title references security vulnerability class: "${kw[0]}"`);
  }

  if (/\.github[/\\]+(?:\.[/\\]+)*workflows[/\\]/i.test(fixPatch)) {
    const msg = "patch diff references .github/workflows/";
    if (!reasons.includes(msg)) reasons.push(msg);
  }

  return {
    allowPublicWrite: reasons.length === 0,
    reasons,
  };
}

/**
 * Format a concise, human-paced GitHub PR/Issue body matching the Spock Cloud quality bar
 * (always linking Spock to https://github.com/leostera/spock and including SpockCloud attribution).
 */
export function formatGithubPrBody(opts: {
  readonly title: string;
  readonly summary: string;
  readonly reproCmd: string;
  readonly suiteCmd?: string;
  readonly spockSeed?: number;
  readonly issueNumber?: number;
}): string {
  const lines: string[] = [];
  if (opts.issueNumber) {
    lines.push(`Fixes #${opts.issueNumber}`, "");
  }
  lines.push("## Summary", opts.summary.trim(), "");
  lines.push(
    "## Verification",
    "- **Commit 1**: Standalone failing regression test (zero Spock dependency) verified to fail on upstream `HEAD`.",
    "- **Commit 2**: Minimal surgical fix verified to pass the new test and existing test suite.",
  );
  if (opts.spockSeed !== undefined) {
    lines.push(`- **Discovery**: Deterministic simulation testing (seed \`${opts.spockSeed}\`).`);
  }
  lines.push("", "```bash", opts.reproCmd.trim());
  if (opts.suiteCmd?.trim()) {
    lines.push(opts.suiteCmd.trim());
  }
  lines.push("```", "");
  lines.push(
    `Found and verified with [Spock](${SPOCK_CANONICAL_URL}).`,
    "",
    SPOCK_CLOUD_COAUTHOR_TRAILER,
  );
  return lines.join("\n");
}
