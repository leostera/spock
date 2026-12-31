import { afterEach, describe, expect, test } from "bun:test";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { NPM, NPM_DIRS, checkVersions } from "../../.github/scripts/release/model.ts";
import { currentVersion, DOC_FIELDS, ManualPromotionRequired, planVersionEdits, SITE_PROMOTION_PATHS, type VersionEdit } from "./versions.ts";

// Integration tests read the checkout, but all mutations happen in fresh fixture roots.
const source = process.env.SPOCK_VERSION_FIXTURE_ROOT ?? resolve(import.meta.dir, "../..");
const roots: string[] = [];
const paths = [
  "Cargo.toml", "Cargo.lock", "CITATION.cff", "README.md", "crates/spock/SKILL.md",
  "docs/install.md", "docs/bug_hunting.md", "docs/migration.md", "formal/TypedTLA/README.md", "paper/README.md",
  "crates/spock_trace/README.md", "crates/tear_spock/README.md", "examples/README.md", "specs/README.md", "plugins/README.md",
  "npm/spock-cli/package.json", "plugins/npm/vitest-spock/package.json", "plugins/npm/tear-spock/package.json",
  "cloud/package.json", "cloud/package-lock.json", "dst/spock-dst-wasm/Cargo.toml", "dst/spock-dst-wasm/Cargo.lock",
  "npm/spock-cli/README.md", "plugins/npm/vitest-spock/README.md", "plugins/npm/tear-spock/README.md",
  "sites/spock.leostera.dev/src/landing.ts", "sites/spock.leostera.dev/src/book/chapters/ch8.ts", ...SITE_PROMOTION_PATHS,
  ...["npm/e2e/consumer", "examples/reset-cause", "examples/write-options"].flatMap(dir => [`${dir}/package.json`, `${dir}/package-lock.json`]),
  ...readdirSync(join(source, "crates")).map(dir => `crates/${dir}/Cargo.toml`),
];
const read = (root: string, path: string) => readFileSync(join(root, path), "utf8");
const write = (root: string, path: string, text: string) => writeFileSync(join(root, path), text);

function fixture(reviewed = true): string {
  const root = mkdtempSync(join(tmpdir(), "spock-version-plan-"));
  roots.push(root);
  for (const path of new Set(paths)) {
    mkdirSync(dirname(join(root, path)), { recursive: true });
    cpSync(join(source, path), join(root, path));
  }
  normalizeCoreFixture(root);
  const skill = read(root, "crates/spock/SKILL.md");
  write(root, "crates/spock/SKILL.md", reviewed ? skill.replace("On current main,", "In 0.14.0,") : skill + "\nOn current main, this claim still needs review.\n");
  return root;
}

// Keep the fixture at 0.13 even when these tests run after the coordinated bump.
// Only metadata/path requirements are normalized, never historical prose or registry locks.
function normalizeCoreFixture(root: string): void {
  for (const path of paths.filter(path => path === "Cargo.toml" || /^crates\/[^/]+\/Cargo.toml$/.test(path))) {
    const text = read(root, path).replace(/^(version\s*=\s*")[^"]+(".*)$/gm, '$10.13.0$2')
      .replace(/^.*\bpath\s*=.*$/gm, line => line.replace(/(\bversion\s*=\s*")[^"]+(".*)/, '$10.13$2'));
    write(root, path, text);
  }
  write(root, "Cargo.lock", read(root, "Cargo.lock").replace(/^\[\[package\]\][\s\S]*?(?=^\[\[package\]\]|$(?![\s\S]))/gm, block => {
    const parsed = Bun.TOML.parse(block) as { package: { source?: string }[] };
    return parsed.package[0]!.source === undefined ? block.replace(/^(version = ")[^"]+(".*)$/m, '$10.13.0$2') : block;
  }));
  for (const name of NPM) {
    const path = `${NPM_DIRS[name]}/package.json`;
    const pkg = JSON.parse(read(root, path));
    pkg.version = "0.13.0";
    write(root, path, JSON.stringify(pkg, null, 2) + "\n");
  }
  write(root, "CITATION.cff", read(root, "CITATION.cff").replace(/^version: "[^"]+"/m, 'version: "0.13.0"'));
  const cloudPkg = JSON.parse(read(root, "cloud/package.json"));
  cloudPkg.version = "0.13.0";
  write(root, "cloud/package.json", JSON.stringify(cloudPkg, null, 2) + "\n");
  write(
    root,
    "cloud/package-lock.json",
    read(root, "cloud/package-lock.json")
      .replace(/(^  "name": "spock-cloud",\r?\n  "version": ")[^"]+(")/m, "$10.13.0$2")
      .replace(/(^      "name": "spock-cloud",\r?\n      "version": ")[^"]+(")/m, "$10.13.0$2"),
  );
  write(
    root,
    "dst/spock-dst-wasm/Cargo.toml",
    read(root, "dst/spock-dst-wasm/Cargo.toml").replace(/(^name = "spock-dst-wasm"\r?\nversion = ")[^"]+(")/m, "$10.13.0$2"),
  );
  write(
    root,
    "dst/spock-dst-wasm/Cargo.lock",
    read(root, "dst/spock-dst-wasm/Cargo.lock").replace(/(^name = "spock-dst-wasm"\r?\nversion = ")[^"]+(")/m, "$10.13.0$2"),
  );
  // Live docs and site carry whatever release is current; the fixture's are pinned to 0.14.0.
  for (const field of DOC_FIELDS) {
    write(root, field.path, read(root, field.path).replace(field.pattern,
      (_, before: string, __: string, after: string) => before + (field.minor ? "0.14" : "0.14.0") + after));
  }
  const preview = "sites/spock.leostera.dev/src/preview.ts", book = "sites/spock.leostera.dev/src/book/render.ts";
  write(root, preview, read(root, preview).replace(/(export const EXAMPLES_VERSION = ')[^']+(';)/, "$10.14.0$2"));
  write(root, book, read(root, book).replace(/>Spock \d+\.\d+\.0<\/a>/g, ">Spock 0.14.0</a>")
    .replace(/\/tree\/v\d+\.\d+\.0/g, "/tree/v0.14.0"));
}
function replace(root: string, path: string, before: string, after: string): void {
  const text = read(root, path);
  expect(text.split(before).length).toBe(2);
  write(root, path, text.replace(before, after));
}
function apply(root: string, edits: VersionEdit[]): void {
  for (const edit of edits) {
    expect(read(root, edit.path)).toBe(edit.before);
    write(root, edit.path, edit.after);
  }
}
function snapshot(root: string): string[] {
  return [...new Set(paths)].map(path => read(root, path));
}
function json(root: string, path: string): { devDependencies: Record<string, string>; [key: string]: unknown } {
  return JSON.parse(read(root, path));
}
function manualError(run: () => unknown): ManualPromotionRequired {
  try { run(); } catch (error) {
    expect(error).toBeInstanceOf(ManualPromotionRequired);
    return error as ManualPromotionRequired;
  }
  throw new Error("expected manual promotion requirement");
}
afterEach(() => { for (const root of roots.splice(0)) rmSync(root, { recursive: true, force: true }); });

describe("coordinated release version plans", () => {
  test("reads the canonical root version and plans without changing any file", () => {
    const root = fixture();
    expect(currentVersion(root)).toBe("0.13.0");
    const before = snapshot(root);
    const edits = planVersionEdits(root, "0.14.0", "2026-12-08");
    expect(snapshot(root)).toEqual(before);
    expect(edits.map(edit => edit.path).sort()).toEqual([
      "Cargo.toml", "Cargo.lock", "CITATION.cff",
      "cloud/package.json", "cloud/package-lock.json",
      "dst/spock-dst-wasm/Cargo.toml", "dst/spock-dst-wasm/Cargo.lock",
      "npm/spock-cli/package.json", "plugins/npm/vitest-spock/package.json", "plugins/npm/tear-spock/package.json",
    ].sort());
    expect(edits.every(edit => !edit.path.startsWith("/") && edit.before !== edit.after)).toBe(true);
    expect(new Set(edits.map(edit => edit.path)).size).toBe(edits.length);
  });

  test("updates all 18 source-less lock packages, including unpublished oracle and wasm", () => {
    const root = fixture();
    const original = Bun.TOML.parse(read(root, "Cargo.lock")) as { package: Record<string, unknown>[] };
    apply(root, planVersionEdits(root, "0.14.0", "2026-12-08"));
    const lock = Bun.TOML.parse(read(root, "Cargo.lock")) as { package: Record<string, unknown>[] };
    const workspace = lock.package.filter(pkg => pkg.source === undefined);
    expect(workspace).toHaveLength(18);
    expect(workspace.map(pkg => pkg.name)).toContain("spock_diff");
    expect(workspace.map(pkg => pkg.name)).toContain("spock_oracle");
    expect(workspace.map(pkg => pkg.name)).toContain("spock_wasm");
    expect(workspace.every(pkg => pkg.version === "0.14.0")).toBe(true);
    expect(lock.package.filter(pkg => pkg.source !== undefined)).toEqual(original.package.filter(pkg => pkg.source !== undefined));
    expect(read(root, "CITATION.cff")).toContain('version: "0.14.0"');
    expect(read(root, "CITATION.cff")).toContain('date-released: "2026-12-08"');
    expect(JSON.parse(read(root, "cloud/package.json")).version).toBe("0.14.0");
    const cloudLock = JSON.parse(read(root, "cloud/package-lock.json"));
    expect(cloudLock.version).toBe("0.14.0");
    expect(cloudLock.packages[""].version).toBe("0.14.0");
    expect(read(root, "dst/spock-dst-wasm/Cargo.toml")).toContain("name = \"spock-dst-wasm\"\nversion = \"0.14.0\"");
    expect(read(root, "dst/spock-dst-wasm/Cargo.lock")).toContain("name = \"spock-dst-wasm\"\nversion = \"0.14.0\"");
    checkVersions(root, "0.14.0");
    expect(planVersionEdits(root, "0.14.0", "2026-12-08")).toEqual([]);
  });

  test("updates workspace and direct/aliased target-specific trace requirements, preserving unrelated dependencies", () => {
    const root = fixture();
    write(root, "crates/spock_engine/Cargo.toml", read(root, "crates/spock_engine/Cargo.toml") + '\n[target.\'cfg(test)\'.dev-dependencies]\ntrace_alias = { package = "spock_trace", path = "../spock_trace", version = "0.13", features = ["tracing"] }\n');
    replace(root, "crates/spock_trace/Cargo.toml", "\nversion.workspace = true", '\nversion = "0.13.0"');
    const edits = planVersionEdits(root, "0.14.0", "2026-12-08");
    apply(root, edits);
    expect(read(root, "Cargo.toml")).toContain('spock_trace = { path = "crates/spock_trace", version = "0.14" }');
    expect(read(root, "Cargo.toml")).toContain('cranelift-codegen = "0.138.0"');
    expect(read(root, "crates/spock_engine/Cargo.toml")).toContain('trace_alias = { package = "spock_trace", path = "../spock_trace", version = "0.14", features = ["tracing"] }');
    expect(read(root, "crates/spock_trace/Cargo.toml")).toContain('version = "0.14.0"');
    checkVersions(root, "0.14.0");
  });

  test("stable install examples and trace requirements advance, but historical comparisons and pins do not", () => {
    const root = fixture();
    const historical = ["docs/migration.md", "formal/TypedTLA/README.md", "paper/README.md",
      "npm/e2e/consumer/package.json", "npm/e2e/consumer/package-lock.json", "examples/reset-cause/package-lock.json", "examples/write-options/package-lock.json"];
    const beforeHistory = historical.map(path => read(root, path));
    write(root, "README.md", read(root, "README.md")
      .replace("Install **0.14.0**", "Install **0.13.0**")
      .replace("--version 0.14.0", "--version 0.13.0")
      .replace("spock-cli@0.14.0", "spock-cli@0.13.0")
      .replaceAll("git clone --branch v0.14.0", "git clone --branch v0.13.0"));
    replace(root, "examples/README.md", "Use the **0.14.0 CLI and `v0.14.0` examples together**", "Use the **0.13.0 CLI and `v0.13.0` examples together**");
    const tracePaths = ["crates/spock_trace/README.md", "crates/spock/SKILL.md", "docs/bug_hunting.md",
      "sites/spock.leostera.dev/src/book/chapters/ch8.ts"];
    for (const path of tracePaths) write(root, path, read(root, path).replace(/(spock_trace = (?:\{ version = )?")0\.14(".*)/g, "$10.13$2"));
    const edits = planVersionEdits(root, "0.14.0", "2026-12-08");
    expect(edits.map(edit => edit.path)).toContain("README.md");
    expect(edits.map(edit => edit.path)).toContain("examples/README.md");
    for (const path of tracePaths) expect(edits.map(edit => edit.path)).toContain(path);
    apply(root, edits);
    expect(read(root, "README.md")).toContain("cargo install --locked spock-cli --version 0.14.0");
    expect(read(root, "README.md")).toContain("Version 0.13.0 had the older separate command behavior");
    expect(read(root, "examples/README.md")).toContain("Use the **0.14.0 CLI and `v0.14.0` examples together**");
    expect(read(root, "examples/README.md")).toContain("`spock-cli@0.13.0` installation");
    expect(historical.map(path => read(root, path))).toEqual(beforeHistory);
    for (const path of tracePaths) expect(read(root, path)).toMatch(/spock_trace = (?:\{ version = )?"0\.14"/);
  });

  test("a registry package sharing the old version is unchanged", () => {
    const root = fixture();
    const registry = '\n[[package]]\nname = "historic_control"\nversion = "0.13.0"\nsource = "registry+https://github.com/rust-lang/crates.io-index"\nchecksum = "evidence"\n';
    write(root, "Cargo.lock", read(root, "Cargo.lock") + registry);
    const edit = planVersionEdits(root, "0.14.0", "2026-12-08").find(edit => edit.path === "Cargo.lock")!;
    expect(edit.after.endsWith(registry)).toBe(true);
  });

  test("unreleased fair wording blocks planning and lists a manual decision path", () => {
    const root = fixture(false);
    const before = snapshot(root);
    const error = manualError(() => planVersionEdits(root, "0.14.0", "2026-12-08"));
    expect(error.paths).toEqual(["crates/spock/SKILL.md"]);
    expect(error.message).toContain("classify main-only claims");
    expect(snapshot(root)).toEqual(before);
  });

  test("a later site promotion must be reviewed, not a global replacement of feature claims", () => {
    const root = fixture();
    apply(root, planVersionEdits(root, "0.14.0", "2026-12-08"));
    const before = snapshot(root);
    const error = manualError(() => planVersionEdits(root, "0.15.0", "2027-01-02"));
    expect(error.paths).toEqual(SITE_PROMOTION_PATHS);
    expect(error.message).toContain("automatic feature promotion is unsafe");
    expect(snapshot(root)).toEqual(before);
  });

  test("local consumer references require regenerating the fixture, never editing integrity", () => {
    const root = fixture();
    const path = "npm/e2e/consumer/package.json";
    const pkg = json(root, path);
    pkg.devDependencies["spock-cli"] = "file:../../spock-cli";
    write(root, path, JSON.stringify(pkg, null, 2));
    const error = manualError(() => planVersionEdits(root, "0.14.0", "2026-12-08"));
    expect(error.paths).toContain(path);
    expect(error.paths).toContain("npm/e2e/consumer/package-lock.json");
  });

  test.each([
    ["0.14.1", "2026-12-08", "MAJOR.MINOR.0"],
    ["v0.14.0", "2026-12-08", "MAJOR.MINOR.0"],
    ["0.014.0", "2026-12-08", "MAJOR.MINOR.0"],
    ["0.12.0", "2026-12-08", "must not decrease"],
    ["0.14.0", "2026-02-29", "calendar date"],
    ["0.14.0", "2026-12-08T00:00:00Z", "YYYY-MM-DD"],
  ])("rejects invalid release input %s / %s before any write", (version, date, error) => {
    const root = fixture();
    const before = snapshot(root);
    expect(() => planVersionEdits(root, version, date)).toThrow(error);
    expect(snapshot(root)).toEqual(before);
  });

  test("allows a real leap-day release date", () => {
    const root = fixture();
    const citation = planVersionEdits(root, "0.14.0", "2028-02-29").find(edit => edit.path === "CITATION.cff")!;
    expect(citation.after).toContain('date-released: "2028-02-29"');
  });

  test("missing unpublished lock entries fail closed", () => {
    const root = fixture();
    write(root, "Cargo.lock", read(root, "Cargo.lock").replace(/^\[\[package\]\]\nname = "spock_oracle"[\s\S]*?(?=^\[\[package\]\]|$(?![\s\S]))/gm, ""));
    expect(() => planVersionEdits(root, "0.14.0", "2026-12-08")).toThrow("source-less inventory changed");
  });

  test("unknown workspace members fail closed", () => {
    const root = fixture();
    mkdirSync(join(root, "crates/new_member"));
    write(root, "crates/new_member/Cargo.toml", '[package]\nname = "new_member"\nversion.workspace = true\n');
    expect(() => planVersionEdits(root, "0.14.0", "2026-12-08")).toThrow("inventory changed");
  });

  test("internal requirement drift and unexpected local paths fail closed", () => {
    const root = fixture();
    replace(root, "Cargo.toml", 'spock_ir = { path = "crates/spock_ir", version = "0.13" }', 'spock_ir = { path = "crates/spock_ir", version = "0.12" }');
    expect(() => planVersionEdits(root, "0.14.0", "2026-12-08")).toThrow("wrong internal requirement");
    replace(root, "Cargo.toml", 'spock_ir = { path = "crates/spock_ir", version = "0.12" }', 'spock_ir = { path = "../outside", version = "0.13" }');
    expect(() => planVersionEdits(root, "0.14.0", "2026-12-08")).toThrow("unexpected dependency path");
  });

  test("new source-package locks require an explicit policy", () => {
    const root = fixture();
    const path = "npm/spock-cli/package-lock.json";
    write(root, path, '{"lockfileVersion":3}\n');
    const error = manualError(() => planVersionEdits(root, "0.14.0", "2026-12-08"));
    expect(error.paths).toEqual([path]);
  });

  test("mismatched npm source identity fails closed", () => {
    const root = fixture();
    const path = "npm/spock-cli/package.json";
    const pkg = json(root, path);
    pkg.version = "0.12.0";
    write(root, path, JSON.stringify(pkg));
    expect(() => planVersionEdits(root, "0.14.0", "2026-12-08")).toThrow("wrong npm source identity");
  });

  test("symlinked version inputs are refused", () => {
    const root = fixture();
    const path = "CITATION.cff";
    const copy = "citation-target.cff";
    write(root, copy, read(root, path));
    rmSync(join(root, path));
    symlinkSync(copy, join(root, path));
    expect(() => planVersionEdits(root, "0.14.0", "2026-12-08")).toThrow("regular files, not symlinks");
  });

  test("duplicate unpublished local lock packages fail closed", () => {
    const root = fixture();
    write(root, "Cargo.lock", read(root, "Cargo.lock") + '\n[[package]]\nname = "spock_oracle"\nversion = "0.13.0"\n');
    expect(() => planVersionEdits(root, "0.14.0", "2026-12-08")).toThrow("source-less inventory changed");
  });

  test("missing or unfamiliar stable install snippets need catalog review", () => {
    const root = fixture();
    replace(root, "README.md", "--version 0.14.0", "--version 0.12.0");
    expect(() => planVersionEdits(root, "0.14.0", "2026-12-08")).toThrow("unclassified current install version");
    replace(root, "README.md", "cargo install --locked spock-cli --version 0.12.0", "cargo install spock-cli");
    expect(() => planVersionEdits(root, "0.14.0", "2026-12-08")).toThrow("catalog matches");
  });
});
