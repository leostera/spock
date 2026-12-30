import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";

export const REPO = "leostera/spock";
export const NPM = ["spock-cli", "vitest-spock", "tear-spock"] as const;
export const NPM_DIRS: Record<(typeof NPM)[number], string> = {
  "spock-cli": "npm/spock-cli",
  "vitest-spock": "plugins/npm/vitest-spock",
  "tear-spock": "plugins/npm/tear-spock",
};
// Cargo remains responsible for dependency order, including target-specific edges.
export const CRATES = [
  "spock_cache", "spock_ir", "spock_syntax", "spock_engine", "spock_smt",
  "spock_types", "spock_check", "spock_gpu", "spock_lint", "spock_lsp",
  "spock_migrate", "spock_report", "spock_diff", "spock-cli", "spock_trace", "tear_spock",
] as const;
// Every target has a release archive. A null vendor directory means GitHub only.
export const TARGETS = {
  "aarch64-apple-darwin": "darwin-arm64",
  "x86_64-apple-darwin": "darwin-x64",
  "x86_64-unknown-linux-musl": "linux-x64",
  "aarch64-unknown-linux-musl": "linux-arm64",
  "x86_64-pc-windows-msvc": "win32-x64",
  "x86_64-unknown-linux-gnu": null,
  "aarch64-unknown-linux-gnu": null,
} as const;
export const OUTPUT = "target/release-ci";
export const archiveName = (target: string) =>
  `spock-${target}.${target.includes("windows") ? "zip" : "tar.gz"}`;
export const ARCHIVES = [...Object.keys(TARGETS).map(archiveName), "SHA256SUMS.txt"];

export function requireThat(value: unknown, message: string): asserts value {
  if (!value) throw new Error(message);
}
export function object(value: unknown, label: string): Record<string, unknown> {
  requireThat(value !== null && typeof value === "object" && !Array.isArray(value), `invalid ${label}`);
  return value as Record<string, unknown>;
}
export function parseVersion(value: string): string {
  requireThat(/^(0|[1-9]\d*)\.(0|[1-9]\d*)\.0$/.test(value), "expected canonical MAJOR.MINOR.0");
  return value;
}
export function parseTag(tag: string): { tag: string; version: string } {
  requireThat(tag.startsWith("v"), "release tag must start with v");
  return { tag, version: parseVersion(tag.slice(1)) };
}
export function parseSha(value: string): string {
  requireThat(/^[a-f0-9]{40}$/.test(value), "expected full lowercase source SHA");
  return value;
}
export function positiveId(value: unknown): string {
  requireThat(typeof value === "string" && /^[1-9]\d*$/.test(value), "invalid run identity");
  return value;
}
export function minorRequirement(version: string): string {
  return parseVersion(version).split(".").slice(0, 2).join(".");
}

/** Also usable by the local coordinator before a tag exists. No Cargo/network effects. */
export function checkVersions(root: string, expected: string): void {
  const version = parseVersion(expected);
  const cargo = object(Bun.TOML.parse(readFileSync(join(root, "Cargo.toml"), "utf8")), "Cargo.toml");
  const workspace = object(cargo.workspace, "workspace");
  requireThat(object(workspace.package, "workspace.package").version === version, "workspace version differs");
  const dependencies = object(workspace.dependencies, "workspace.dependencies");
  const memberNames: string[] = [];
  for (const dir of readdirSync(join(root, "crates"), { withFileTypes: true })) {
    if (!dir.isDirectory()) continue;
    const doc = object(Bun.TOML.parse(readFileSync(join(root, "crates", dir.name, "Cargo.toml"), "utf8")), dir.name);
    const pkg = object(doc.package, "package");
    const inherited = typeof pkg.version === "object" && object(pkg.version, "package.version").workspace === true;
    requireThat(inherited || pkg.version === version, `wrong package version: ${String(pkg.name)}`);
    if (pkg.publish !== false) {
      requireThat(typeof pkg.name === "string", "missing crate name");
      memberNames.push(pkg.name);
    }
    const groups = [doc, ...Object.values(object(doc.target ?? {}, "target")).map(v => object(v, "target group"))];
    for (const group of groups) {
      for (const kind of ["dependencies", "build-dependencies", "dev-dependencies"]) {
        for (const [name, raw] of Object.entries(object(group[kind] ?? {}, kind))) {
          if (typeof raw !== "object" || raw === null) continue;
          const dep = object(raw, name);
          const resolvedValue = dep.workspace === true ? dependencies[name] : dep;
          requireThat(resolvedValue !== undefined, `missing inherited dependency: ${name}`);
          if (typeof resolvedValue !== "object" || resolvedValue === null) continue;
          const resolved = object(resolvedValue, name);
          if (resolved.path !== undefined && resolved.version !== undefined) {
            requireThat(resolved.version === minorRequirement(version), `wrong internal requirement: ${name}`);
          }
        }
      }
    }
  }
  requireThat(sameNames(memberNames, CRATES), "publishable crate inventory changed; review release contract");
  const lock = object(Bun.TOML.parse(readFileSync(join(root, "Cargo.lock"), "utf8")), "Cargo.lock");
  requireThat(Array.isArray(lock.package), "missing lock packages");
  for (const name of CRATES) {
    const entries = lock.package.map(p => object(p, "lock package")).filter(p => p.name === name && p.source === undefined);
    requireThat(entries.length === 1 && entries[0]!.version === version, `wrong lock version: ${name}`);
  }
  for (const name of NPM) {
    const pkg = object(JSON.parse(readFileSync(join(root, NPM_DIRS[name], "package.json"), "utf8")), name);
    requireThat(pkg.name === name && pkg.version === version, `wrong npm source identity: ${name}`);
    const repo = object(pkg.repository, "npm repository");
    requireThat(repo.url === "git+https://github.com/leostera/spock.git", `wrong npm repository: ${name}`);
  }
}

export function sameNames(actual: readonly string[], expected: readonly string[]): boolean {
  return actual.length === expected.length && [...actual].sort().join("\n") === [...expected].sort().join("\n");
}
export interface FileIdentity { path: string; size: number; sha256: string }
export interface Manifest {
  schema: 1;
  tag: string;
  version: string;
  source: string;
  runId: string;
  stagingAttempt: string;
  archives: Record<string, FileIdentity>;
  npm: Record<string, FileIdentity>;
  crates: Record<string, FileIdentity>;
}

function parseFile(raw: unknown, expected: string): FileIdentity {
  const data = object(raw, "file identity");
  requireThat(data.path === expected, `unexpected artifact path: ${String(data.path)}`);
  requireThat(typeof data.size === "number" && Number.isSafeInteger(data.size) && data.size > 0 && data.size <= 96 * 1024 * 1024, "invalid artifact size");
  requireThat(typeof data.sha256 === "string" && /^[a-f0-9]{64}$/.test(data.sha256), "invalid artifact digest");
  return { path: expected, size: data.size, sha256: data.sha256 };
}
function parseInventory(raw: unknown, names: readonly string[], path: (name: string) => string): Record<string, FileIdentity> {
  const entries = object(raw, "inventory");
  requireThat(sameNames(Object.keys(entries), names), "artifact inventory differs");
  return Object.fromEntries(names.map(name => [name, parseFile(entries[name], path(name))]));
}
export function parseManifest(raw: unknown): Manifest {
  const data = object(raw, "release manifest");
  requireThat(data.schema === 1 && typeof data.tag === "string", "unknown manifest schema");
  const { tag, version } = parseTag(data.tag);
  requireThat(data.version === version && typeof data.source === "string", "manifest version/source differs");
  const npm = parseInventory(data.npm, NPM, n => `${OUTPUT}/npm-tarballs/${n}.tgz`);
  requireThat(Object.values(npm).reduce((sum, file) => sum + file.size, 0) <= 95 * 1024 * 1024,
    "tested npm ZIP would exceed verifier size contract");
  return {
    schema: 1, tag, version, source: parseSha(data.source),
    runId: positiveId(data.runId), stagingAttempt: positiveId(data.stagingAttempt),
    archives: parseInventory(data.archives, ARCHIVES, n => `${OUTPUT}/archives/${n}`),
    npm,
    crates: parseInventory(data.crates, CRATES, n => `${OUTPUT}/crates/${n}-${version}.crate`),
  };
}

export type RegistryResult = { kind: "absent" } | { kind: "present"; bytes: Uint8Array };
export type Decision = "publish" | "verified";
export function reconcileBytes(expected: FileIdentity, result: RegistryResult, hash: (bytes: Uint8Array) => string): Decision {
  if (result.kind === "absent") return "publish";
  requireThat(result.bytes.byteLength === expected.size && hash(result.bytes) === expected.sha256,
    `published artifact conflicts: ${expected.path}`);
  return "verified";
}
export function latestDecision(version: string, latest: unknown): "keep" | "advance" {
  if (latest === undefined) return "advance";
  requireThat(typeof latest === "string" && /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/.test(latest), "invalid current latest");
  const left = version.split(".").map(Number), right = latest.split(".").map(Number);
  const index = left.findIndex((n, i) => n !== right[i]);
  if (index < 0) return "keep";
  requireThat(left[index]! > right[index]!, "a later version already exists; never downgrade latest");
  return "advance";
}
