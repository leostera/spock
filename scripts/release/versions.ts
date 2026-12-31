import { existsSync, lstatSync, readFileSync, readdirSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { CRATES, NPM, NPM_DIRS, checkVersions, minorRequirement, object, parseVersion, requireThat, sameNames } from "../../.github/scripts/release/model.ts";

export interface VersionEdit {
  /** Repository-relative path; before/after are complete file contents, not fragments. */
  path: string;
  before: string;
  after: string;
}

const UNPUBLISHED: readonly string[] = ["spock_oracle", "spock_wasm"];
const MEMBERS: readonly string[] = [...CRATES, ...UNPUBLISHED];
const DEPENDENCY_KINDS = ["dependencies", "dev-dependencies", "build-dependencies"];
function read(root: string, path: string): string {
  requireThat(lstatSync(join(root, path)).isFile(), `${path}: release inputs must be regular files, not symlinks`);
  return readFileSync(join(root, path), "utf8");
}
const toml = (text: string, label: string) => object(Bun.TOML.parse(text), label);
const escape = (text: string) => text.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");

/** Wording promotion is a reviewed input, never a global version substitution. */
export class ManualPromotionRequired extends Error {
  constructor(public readonly paths: string[], reason: string) {
    super(`manual release-copy promotion required (${paths.join(", ")}): ${reason}`);
    this.name = "ManualPromotionRequired";
  }
}

export function currentVersion(root: string): string {
  const workspace = object(toml(read(root, "Cargo.toml"), "Cargo.toml").workspace, "workspace");
  const version = object(workspace.package, "workspace.package").version;
  requireThat(typeof version === "string", "workspace.package.version must be a string");
  return parseVersion(version);
}

class FilePlan implements VersionEdit {
  readonly before: string;
  after: string;
  constructor(root: string, public readonly path: string) {
    this.before = this.after = read(root, path);
  }
  replace(pattern: RegExp, count: number, update: (match: RegExpExecArray) => string): void {
    const matches = [...this.after.matchAll(pattern)];
    requireThat(matches.length === count, `${this.path}: expected ${count} catalog matches for ${pattern}, got ${matches.length}`);
    for (const match of matches.reverse()) {
      this.after = this.after.slice(0, match.index!) + update(match) + this.after.slice(match.index! + match[0].length);
    }
  }
}

function changeField(file: FilePlan, pattern: RegExp, before: string, after: string, count = 1): void {
  file.replace(pattern, count, match => {
    requireThat(match[2] === before, `${file.path}: version drift, expected ${before}, got ${match[2]}`);
    return match[1] + after + match[3];
  });
}

function parseDate(date: string): string {
  requireThat(/^\d{4}-\d{2}-\d{2}$/.test(date) && !date.startsWith("0000-"), "expected release date YYYY-MM-DD");
  const parsed = new Date(`${date}T00:00:00Z`);
  requireThat(Number.isFinite(parsed.getTime()) && parsed.toISOString().slice(0, 10) === date, "invalid release calendar date");
  return date;
}

function requireForward(current: string, next: string): void {
  const [major, minor] = current.split(".").map(BigInt);
  const [nextMajor, nextMinor] = next.split(".").map(BigInt);
  requireThat(nextMajor! > major! || (nextMajor === major && nextMinor! >= minor!), "release version must not decrease");
}

interface Member { name: string; path: string; doc: Record<string, unknown> }
function workspaceMembers(root: string, version: string): Member[] {
  const members = readdirSync(join(root, "crates"), { withFileTypes: true }).filter(entry => entry.isDirectory()).map(entry => {
    const path = `crates/${entry.name}/Cargo.toml`;
    const doc = toml(read(root, path), path);
    const pkg = object(doc.package, path);
    const expectedName = entry.name === "spock" ? "spock-cli" : entry.name;
    requireThat(pkg.name === expectedName && MEMBERS.includes(expectedName), `${path}: workspace member inventory changed`);
    requireThat((pkg.publish === false) === UNPUBLISHED.includes(expectedName), `${path}: publish policy changed`);
    const inherited = typeof pkg.version === "object" && pkg.version !== null && object(pkg.version, path).workspace === true;
    requireThat(inherited || pkg.version === version, `${path}: package version differs`);
    return { name: expectedName, path, doc };
  });
  requireThat(sameNames(members.map(member => member.name), MEMBERS), "workspace member inventory changed (including unpublished members)");
  return members;
}

/** Only inline path requirements are rewritten; a new TOML layout requires catalog review. */
function planRequirements(file: FilePlan, groups: Array<{ kind: string; deps: Record<string, unknown> }>, root: string, members: Member[], current: string, next: string): void {
  const counts = new Map<string, number>();
  for (const { kind, deps } of groups) {
    for (const [alias, raw] of Object.entries(deps)) {
      if (typeof raw !== "object" || raw === null) {
        requireThat(!MEMBERS.includes(alias), `${file.path}: internal dependency ${alias} needs an explicit workspace/path contract`);
        continue;
      }
      const dep = object(raw, alias);
      if (dep.workspace === true) continue;
      const name = typeof dep.package === "string" ? dep.package : alias;
      if (dep.path === undefined) {
        requireThat(!MEMBERS.includes(name), `${file.path}: internal dependency ${alias} has no local path`);
        continue;
      }
      const member = members.find(candidate => candidate.name === name);
      requireThat(member && typeof dep.path === "string", `${file.path}: unknown local dependency ${alias}`);
      requireThat(resolve(root, dirname(file.path), dep.path) === resolve(root, dirname(member.path)), `${file.path}: unexpected dependency path for ${alias}`);
      // Path-only dev-dependencies (without `version`) are stripped by Cargo on package/publish
      // to break cyclic dev-dependency edges across workspace crates.
      if (kind === "dev-dependencies" && dep.version === undefined) continue;
      requireThat(dep.version === minorRequirement(current), `${file.path}: wrong internal requirement for ${alias}`);
      counts.set(alias, (counts.get(alias) ?? 0) + 1);
    }
  }
  for (const [alias, count] of counts) {
    changeField(file, new RegExp(`^([ \\t]*${escape(alias)}[ \\t]*=[ \\t]*\\{[^\\r\\n]*?\\bversion[ \\t]*=[ \\t]*")([^"]+)("[^\\r\\n]*)$`, "gm"), minorRequirement(current), minorRequirement(next), count);
  }
}

function dependencyGroups(doc: Record<string, unknown>): Array<{ kind: string; deps: Record<string, unknown> }> {
  const targets = Object.values(object(doc.target ?? {}, "target")).map(value => object(value, "target group"));
  return [doc, ...targets].flatMap(group => DEPENDENCY_KINDS.map(kind => ({ kind, deps: object(group[kind] ?? {}, kind) })));
}

function planCargo(root: string, current: string, next: string): FilePlan[] {
  const rootFile = new FilePlan(root, "Cargo.toml");
  const workspace = object(toml(rootFile.before, rootFile.path).workspace, "workspace");
  requireThat(Array.isArray(workspace.members) && workspace.members.every(member => typeof member === "string") &&
    sameNames(workspace.members, ["crates/*"]) && workspace.exclude === undefined, "workspace membership layout changed");
  const members = workspaceMembers(root, current);
  const requirements = object(workspace.dependencies, "workspace.dependencies");
  const names = new Set(members.map(member => member.name));
  for (const member of members) {
    for (const { deps } of dependencyGroups(member.doc)) {
      for (const [alias, raw] of Object.entries(deps)) {
        if (typeof raw !== "object" || raw === null || object(raw, alias).workspace !== true) continue;
        requireThat(requirements[alias] !== undefined, `${member.path}: missing workspace dependency ${alias}`);
        if (names.has(alias)) requireThat(object(requirements[alias], alias).path !== undefined, `internal workspace dependency ${alias} has no path`);
      }
    }
  }
  changeField(rootFile, /(^\[workspace\.package\]\r?\nversion\s*=\s*")([^"]+)(")/gm, current, next);
  planRequirements(rootFile, [{ kind: "dependencies", deps: requirements }], root, members, current, next);
  const files = [rootFile];
  for (const member of members) {
    const file = new FilePlan(root, member.path);
    if (typeof object(member.doc.package, member.path).version === "string") {
      changeField(file, /(^version\s*=\s*")([^"]+)(")/gm, current, next);
    }
    planRequirements(file, dependencyGroups(member.doc), root, members, current, next);
    files.push(file);
  }
  return [...files, planCargoLock(root, current, next)];
}

function planCargoLock(root: string, current: string, next: string): FilePlan {
  const file = new FilePlan(root, "Cargo.lock");
  const packages = toml(file.before, file.path).package;
  requireThat(Array.isArray(packages), "Cargo.lock: missing packages");
  const local = packages.map(raw => object(raw, "lock package")).filter(pkg => pkg.source === undefined);
  requireThat(sameNames(local.map(pkg => String(pkg.name)), MEMBERS), `Cargo.lock: source-less inventory changed (expected all ${MEMBERS.length} workspace packages)`);
  for (const pkg of local) requireThat(pkg.version === current, `Cargo.lock: wrong workspace version for ${pkg.name}`);
  let changed = 0;
  file.after = file.before.replace(/^\[\[package\]\][\s\S]*?(?=^\[\[package\]\]|$(?![\s\S]))/gm, block => {
    const parsed = toml(block, "lock block").package as Record<string, unknown>[];
    const pkg = parsed[0]!;
    if (pkg.source !== undefined) return block;
    changed++;
    return block.replace(/^(version\s*=\s*")[^"]+(".*)$/m, (_, prefix, suffix) => prefix + next + suffix);
  });
  requireThat(changed === MEMBERS.length, "Cargo.lock: unsupported package layout");
  return file;
}

function planPackages(root: string, current: string, next: string): FilePlan[] {
  return NPM.map(name => {
    const dir = NPM_DIRS[name];
    const lockPath = `${dir}/package-lock.json`;
    if (existsSync(join(root, lockPath))) throw new ManualPromotionRequired([lockPath], "new source-package lock needs an explicit version policy");
    const file = new FilePlan(root, `${dir}/package.json`);
    const pkg = object(JSON.parse(file.before), file.path);
    requireThat(pkg.name === name && pkg.version === current, `${file.path}: source package identity/version differs`);
    changeField(file, /(^\s*"version"\s*:\s*")([^"]+)(")/gm, current, next);
    return file;
  });
}

function planCloud(root: string, current: string, next: string): FilePlan[] {
  const pkgFile = new FilePlan(root, "cloud/package.json");
  const pkg = object(JSON.parse(pkgFile.before), pkgFile.path);
  requireThat(pkg.name === "spock-cloud" && pkg.version === current, `${pkgFile.path}: cloud package identity/version differs`);
  changeField(pkgFile, /(^\s*"version"\s*:\s*")([^"]+)(")/gm, current, next);

  const lockFile = new FilePlan(root, "cloud/package-lock.json");
  const lock = object(JSON.parse(lockFile.before), lockFile.path);
  const lockPackages = object(lock.packages, "cloud/package-lock.json packages");
  const lockRoot = object(lockPackages[""], "cloud/package-lock.json root package");
  requireThat(
    lock.name === "spock-cloud" && lock.version === current && lockRoot.name === "spock-cloud" && lockRoot.version === current,
    `${lockFile.path}: cloud lockfile root identity/version differs`,
  );
  changeField(lockFile, /(^  "name": "spock-cloud",\r?\n  "version": ")([^"]+)(")/gm, current, next);
  changeField(lockFile, /(^      "name": "spock-cloud",\r?\n      "version": ")([^"]+)(")/gm, current, next);

  const dstCargo = new FilePlan(root, "dst/spock-dst-wasm/Cargo.toml");
  const dstDoc = toml(dstCargo.before, dstCargo.path);
  const dstPkg = object(dstDoc.package, dstCargo.path);
  requireThat(dstPkg.name === "spock-dst-wasm" && dstPkg.version === current, `${dstCargo.path}: dst package identity/version differs`);
  changeField(dstCargo, /(^name = "spock-dst-wasm"\r?\nversion = ")([^"]+)(")/gm, current, next);

  const dstLock = new FilePlan(root, "dst/spock-dst-wasm/Cargo.lock");
  const dstLockPackages = toml(dstLock.before, dstLock.path).package;
  requireThat(Array.isArray(dstLockPackages), `${dstLock.path}: missing packages`);
  const dstLocal = dstLockPackages.map(raw => object(raw, "dst lock package")).filter(entry => entry.source === undefined);
  requireThat(
    dstLocal.length === 1 && dstLocal[0]!.name === "spock-dst-wasm" && dstLocal[0]!.version === current,
    `${dstLock.path}: wrong source-less spock-dst-wasm version`,
  );
  changeField(dstLock, /(^name = "spock-dst-wasm"\r?\nversion = ")([^"]+)(")/gm, current, next);

  return [pkgFile, lockFile, dstCargo, dstLock];
}

function planCitation(root: string, current: string, next: string, date: string): FilePlan {
  const file = new FilePlan(root, "CITATION.cff");
  changeField(file, /(^version:\s*")([^"]+)(")/gm, current, next);
  file.replace(/(^date-released:\s*")([^"]+)(")/gm, 1, match => {
    parseDate(match[2]!);
    return match[1] + date + match[3];
  });
  return file;
}

// Registry fixtures are evidence, not release-owned versions. Rewriting their versions
// would retain stale tarball integrity. Local/file/tarball fixtures need manual regeneration.
function requirePinnedConsumers(root: string): void {
  const fixtures = [
    { dir: "npm/e2e/consumer", packages: { "spock-cli": "0.12.0", "vitest-spock": "0.12.0" } },
    { dir: "examples/reset-cause", packages: { "spock-cli": "0.13.0" } },
    { dir: "examples/write-options", packages: { "spock-cli": "0.13.0" } },
  ];
  for (const { dir, packages } of fixtures) {
    const manifest = `${dir}/package.json`, lockPath = `${dir}/package-lock.json`;
    const deps = object(object(JSON.parse(read(root, manifest)), manifest).devDependencies, "devDependencies");
    const lock = object(JSON.parse(read(root, lockPath)), lockPath);
    const entries = object(lock.packages, "lock packages");
    const lockedDeps = object(object(entries[""], "lock root").devDependencies, "locked dependencies");
    for (const [name, version] of Object.entries(packages)) {
      const entry = object(entries[`node_modules/${name}`], name);
      if (deps[name] !== version || lockedDeps[name] !== version || entry.version !== version || entry.link !== undefined ||
          entry.resolved !== `https://registry.npmjs.org/${name}/-/${name}-${version}.tgz` || typeof entry.integrity !== "string" || !/^sha512-[A-Za-z0-9+/]+={0,2}$/.test(entry.integrity)) {
        throw new ManualPromotionRequired([manifest, lockPath], `review ${name} fixture; never synthesize registry integrity or bump a historical control`);
      }
    }
  }
}

const CURRENT_GUIDES = [
  "README.md", "crates/spock/SKILL.md", "docs/install.md", "docs/bug_hunting.md", "examples/README.md", "specs/README.md", "plugins/README.md",
  "crates/tear_spock/README.md", "npm/spock-cli/README.md", "plugins/npm/vitest-spock/README.md", "plugins/npm/tear-spock/README.md",
  "sites/spock.leostera.dev/src/onboarding.ts", "sites/spock.leostera.dev/src/book/render.ts",
];
export const SITE_PROMOTION_PATHS = [
  "sites/spock.leostera.dev/src/preview.ts", "sites/spock.leostera.dev/src/onboarding.ts",
  "sites/spock.leostera.dev/src/book/render.ts", "sites/spock.leostera.dev/test/site.test.ts",
  "sites/spock.leostera.dev/test/book.test.ts", "sites/spock.leostera.dev/test/unreleased.test.ts",
];

function requireReviewedPromotion(root: string, next: string): void {
  const unresolved = CURRENT_GUIDES.filter(path => /\bunreleased main\b|\bon (?:current )?main\b|\bnot yet released\b/i.test(read(root, path)));
  if (unresolved.length) throw new ManualPromotionRequired(unresolved, "classify main-only claims as release copy or explicitly dated history");
  // The site includes feature-introduction prose and executable assertions, not just
  // an install version. Humans must promote these together before this planner runs.
  const preview = read(root, SITE_PROMOTION_PATHS[0]!);
  const book = read(root, "sites/spock.leostera.dev/src/book/render.ts");
  if (!preview.includes(`export const EXAMPLES_VERSION = '${next}';`) ||
      !book.includes(`>Spock ${next}</a>`) || !book.includes(`/tree/v${next}`)) {
    throw new ManualPromotionRequired([...SITE_PROMOTION_PATHS], `review site/book sources and assertions for ${next}; automatic feature promotion is unsafe`);
  }
}

interface DocField { path: string; pattern: RegExp; count?: number; minor?: boolean }
// Only these stable install/consumer fields advance automatically. Feature-introduction
// versions, migration comparisons, paper/formal/bench evidence and pinned recipes stay put.
export const DOC_FIELDS: DocField[] = [
  { path: "README.md", pattern: /(Install \*\*)(\d+\.\d+\.0)(\*\* and keep its examples at the same tag:)/g },
  { path: "README.md", pattern: /(cargo install --locked spock-cli --version )(\d+\.\d+\.0)()/g },
  { path: "README.md", pattern: /(npm install -D spock-cli@)(\d+\.\d+\.0)()/g },
  { path: "README.md", pattern: /(git clone --branch v)(\d+\.\d+\.0)( https:\/\/github\.com\/leostera\/spock)/g, count: 2 },
  { path: "examples/README.md", pattern: /(Use the \*\*)(\d+\.\d+\.0)( CLI and )/g },
  { path: "examples/README.md", pattern: /( CLI and `v)(\d+\.\d+\.0)(` examples together\*\*)/g },
  { path: "specs/README.md", pattern: /(Use the )(\d+\.\d+\.0)( CLI with the )/g },
  { path: "specs/README.md", pattern: /( CLI with the `v)(\d+\.\d+\.0)(` corpus)/g },
  { path: "plugins/README.md", pattern: /(Use the Spock )(\d+\.\d+\.0)( CLI with these plugins)/g },
  { path: "plugins/README.md", pattern: /(these plugins from `v)(\d+\.\d+\.0)(`)/g },
  { path: "crates/spock/SKILL.md", pattern: /(This skill targets Spock )(\d+\.\d+\.0)(\.)/g },
  { path: "npm/spock-cli/README.md", pattern: /(This guide describes \*\*)(\d+\.\d+\.0)(\*\*)/g },
  { path: "plugins/npm/vitest-spock/README.md", pattern: /(This guide targets )(\d+\.\d+\.0)(\.)/g },
  { path: "plugins/npm/tear-spock/README.md", pattern: /(This guide targets )(\d+\.\d+\.0)(\.)/g },
  { path: "crates/spock_trace/README.md", pattern: /(spock_trace = \{ version = ")(\d+\.\d+)(")/g, count: 3, minor: true },
  { path: "crates/tear_spock/README.md", pattern: /(tear_spock = \{ version = ")(\d+\.\d+)(")/g, minor: true },
  { path: "crates/tear_spock/README.md", pattern: /(This guide targets )(\d+\.\d+\.0)(\.)/g },
  { path: "crates/spock/SKILL.md", pattern: /(spock_trace = ")(\d+\.\d+)(")/g, minor: true },
  ...["docs/bug_hunting.md", "sites/spock.leostera.dev/src/book/chapters/ch8.ts"].map(path => ({
    path, pattern: /(spock_trace = \{ version = ")(\d+\.\d+)(")/g, minor: true,
  })),
];

function planStableDocs(root: string, current: string, next: string): FilePlan[] {
  const files = new Map<string, FilePlan>();
  for (const field of DOC_FIELDS) {
    let file = files.get(field.path);
    if (!file) files.set(field.path, file = new FilePlan(root, field.path));
    const from = field.minor ? minorRequirement(current) : current;
    const to = field.minor ? minorRequirement(next) : next;
    file.replace(field.pattern, field.count ?? 1, match => {
      requireThat(match[2] === from || match[2] === to, `${field.path}: unclassified current install version ${match[2]}; expected ${from} or ${to}`);
      return match[1] + to + match[3];
    });
  }
  return [...files.values()];
}

/** No writes, subprocesses or network. The coordinator must CAS before applying a plan. */
export function planVersionEdits(root: string, next: string, date: string): VersionEdit[] {
  next = parseVersion(next);
  date = parseDate(date);
  const current = currentVersion(root);
  requireForward(current, next);
  requirePinnedConsumers(root);
  requireReviewedPromotion(root, next);
  checkVersions(root, current);
  return [
    ...planCargo(root, current, next), ...planPackages(root, current, next),
    ...planCloud(root, current, next),
    planCitation(root, current, next, date), ...planStableDocs(root, current, next),
  ].filter(file => file.before !== file.after).map(({ path, before, after }) => ({ path, before, after }))
    .sort((left, right) => left.path < right.path ? -1 : left.path > right.path ? 1 : 0);
}
