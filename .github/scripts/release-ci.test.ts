import { afterAll, describe, expect, test } from "bun:test";
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, cpSync, rmSync } from "node:fs";
import { join, resolve } from "node:path";
import { tmpdir } from "node:os";
import { ARCHIVES, CRATES, NPM, OUTPUT, TARGETS, parseVersion, parseTag, parseSha,
  parseManifest, checkVersions, reconcileBytes, latestDecision, object, type Manifest, type FileIdentity } from "./release/model";
import { hash, identity, integrity, localFile, readRemote, requirePublisher, sourceGuard, tarMember, verifyFiles } from "./release/io";
import { gcAsset, GC_ASSETS } from "./release/bootstrap";
import { crateState, npmState, publishCrates, publishGithub, publishNpm,
  requireNpmOidc, requireExistingCrates, type Providers } from "./release/publish";

import { assertReleaseEnvironment, assertSourceCi } from "./release/environment";
import { assertCredentialIsolation, credentialPaths } from "./release/credentials";

const roots: string[] = [];
function temporary() { const root = mkdtempSync(join(tmpdir(), "spock-release-ci-")); roots.push(root); return root; }
afterAll(() => { for (const root of roots) rmSync(root, { recursive: true, force: true }); });
const source = "a".repeat(40), version = "0.14.0", tag = "v" + version;
const bytes = new TextEncoder().encode("tested artifact");
function makeManifest(root: string): Manifest {
  const file = (path: string): FileIdentity => {
    mkdirSync(resolve(root, path, ".."), { recursive: true });
    writeFileSync(join(root, path), bytes);
    return identity(root, path);
  };
  return parseManifest({
    schema: 1, tag, version, source, runId: "41", stagingAttempt: "1",
    archives: Object.fromEntries(ARCHIVES.map(n => [n, file(`${OUTPUT}/archives/${n}`)])),
    npm: Object.fromEntries(NPM.map(n => [n, file(`${OUTPUT}/npm-tarballs/${n}.tgz`)])),
    crates: Object.fromEntries(CRATES.map(n => [n, file(`${OUTPUT}/crates/${n}-${version}.crate`)])),
  });
}
function mockIo(documents: Map<string, unknown | Uint8Array | null>, env: Providers["env"] = {}) {
  const calls: string[][] = [];
  const io: Providers = {
    env, sleep: async () => {},
    read: async url => {
      if (!documents.has(url)) throw Error("unmocked URL: " + url);
      const value = documents.get(url);
      return value === null ? null : value instanceof Uint8Array ? value : new TextEncoder().encode(JSON.stringify(value));
    },
    run: async args => { calls.push(args); return { exitCode: 0, stdout: args[0] === "npm" ? "11.21.0" : "" }; },
  };
  return { io, calls };
}
function npmDocs(manifest: Manifest, present: boolean, latest = version) {
  const docs = new Map<string, unknown | Uint8Array | null>();
  for (const name of NPM) {
    const url = `https://registry.npmjs.org/${name}/-/${name}-${version}.tgz`;
    docs.set(`https://registry.npmjs.org/${name}/${version}`, present ? {
      name, version, dist: { tarball: url, integrity: integrity(bytes) },
    } : null);
    docs.set(url, bytes);
    docs.set(`https://registry.npmjs.org/-/package/${name}/dist-tags`, { latest });
  }
  return docs;
}
const oidc = { ACTIONS_ID_TOKEN_REQUEST_TOKEN: "fixture-only", ACTIONS_ID_TOKEN_REQUEST_URL: "https://fixture.actions.githubusercontent.com" };

describe("release boundary parsers", () => {
  for (const valid of ["0.0.0", "0.14.0", "1.0.0", "21.92.0"]) {
    test("accept " + valid, () => { expect(parseVersion(valid)).toBe(valid); expect(parseTag("v" + valid)).toEqual({ tag: "v" + valid, version: valid }); });
  }
  for (const invalid of ["0.14.1", "01.2.0", "1.02.0", "1.2", "v1.2.0", "1.2.0-rc", "1.2.0\n", "", "1.2.0;echo unsafe"]) {
    test("reject " + JSON.stringify(invalid), () => expect(() => parseVersion(invalid)).toThrow());
  }
  test("reject unprefixed tag", () => expect(() => parseTag(version)).toThrow());
  for (const invalid of ["abc", "A".repeat(40), "a".repeat(39), source + "\n"]) {
    test("reject source " + JSON.stringify(invalid), () => expect(() => parseSha(invalid)).toThrow());
  }
  test("seven release archives and checksums, five bundled binaries", () => {
    expect(CRATES).toHaveLength(15);
    expect(CRATES).not.toContain("spock_wasm");
    expect(CRATES).not.toContain("spock_dst_wasm");
    expect(CRATES).not.toContain("spock_diff");
    expect(NPM).toHaveLength(3);
    expect(ARCHIVES).toHaveLength(8);
    expect(Object.values(TARGETS).filter(Boolean).sort()).toEqual([
      "darwin-arm64", "darwin-x64", "linux-arm64", "linux-x64", "win32-x64",
    ]);
    for (const arch of ["x86_64", "aarch64"]) {
      const name = `spock-${arch}-unknown-linux-gnu.tar.gz`;
      expect(ARCHIVES).toContain(name);
      const manifest = makeManifest(temporary());
      delete manifest.archives[name];
      expect(() => parseManifest(manifest)).toThrow("inventory");
    }
  });
  test("check actual source without git/network or version relabel", () => {
    const root = resolve(import.meta.dir, "../..");
    const cargo = object(Bun.TOML.parse(readFileSync(join(root, "Cargo.toml"), "utf8")), "test Cargo");
    const current = String(object(object(cargo.workspace, "test workspace").package, "test package").version);
    expect(() => checkVersions(root, current)).not.toThrow();
    expect(() => checkVersions(root, "999.0.0")).toThrow("workspace");
  });
  test("compiled/source package mismatch rejected before staging", () => {
    const original = resolve(import.meta.dir, "../.."), fixture = temporary();
    for (const path of ["Cargo.toml", "Cargo.lock", "crates", "npm"]) cpSync(join(original, path), join(fixture, path), { recursive: true });
    const pkg = join(fixture, "npm/spock-cli/package.json");
    const data = JSON.parse(readFileSync(pkg, "utf8")); data.version = "999.0.0"; writeFileSync(pkg, JSON.stringify(data));
    const cargo = object(Bun.TOML.parse(readFileSync(join(fixture, "Cargo.toml"), "utf8")), "test Cargo");
    const current = String(object(object(cargo.workspace, "test workspace").package, "test package").version);
    expect(() => checkVersions(fixture, current)).toThrow("npm source");
  });
});
describe("immutable manifest", () => {
  test("stage attempt independent of successful apply retry", () => {
    const manifest = makeManifest(temporary());
    expect(() => requirePublisher(manifest, {
      GITHUB_ACTIONS: "true", GITHUB_REPOSITORY: "leostera/spock", GITHUB_EVENT_NAME: "push",
      GITHUB_REF: "refs/tags/" + tag, GITHUB_SHA: source, GITHUB_RUN_ID: "41", GITHUB_RUN_ATTEMPT: "2",
    })).not.toThrow();
  });
  for (const mutation of ["source", "tag", "version", "runId", "schema"]) {
    test("reject bad manifest " + mutation, () => {
      const manifest: any = makeManifest(temporary()); manifest[mutation] = "wrong";
      expect(() => parseManifest(manifest)).toThrow();
    });
  }
  for (const field of ["archives", "npm", "crates"]) {
    test("reject missing/extra " + field, () => {
      const manifest: any = makeManifest(temporary()); manifest[field].unexpected = manifest.npm["spock-cli"];
      expect(() => parseManifest(manifest)).toThrow("inventory");
    });
  }
  test("reject traversal", () => {
    const manifest = makeManifest(temporary()); manifest.npm["spock-cli"]!.path = "../payload";
    expect(() => parseManifest(manifest)).toThrow("path");
  });
  test("reject local mutation", () => {
    const root = temporary(), manifest = makeManifest(root);
    verifyFiles(root, manifest); writeFileSync(join(root, manifest.npm["spock-cli"]!.path), "changed");
    expect(() => verifyFiles(root, manifest)).toThrow("changed");
  });
  test("local reads cannot escape output", () => expect(() => localFile(temporary(), "../../Cargo.toml")).toThrow("outside"));
  test("tar reader returns exact bytes without extraction", async () => {
    const tar = await new Bun.Archive({ "package/package.json": JSON.stringify({ version }) }).bytes();
    const gzip = Bun.gzipSync(tar);
    expect(JSON.parse(new TextDecoder().decode(await tarMember(gzip, "package/package.json"))).version).toBe(version);
  });
});
describe("source lease", () => {
  const replies: Record<string, string> = {
    "rev-parse HEAD": source, ["cat-file -t refs/tags/" + tag]: "tag",
    ["rev-parse refs/tags/" + tag + "^{commit}"]: source,
    "rev-parse refs/remotes/origin/main": source, "status --porcelain --untracked-files=all": "",
    "remote get-url origin": "https://github.com/leostera/spock",
    [`fetch --force --no-tags origin +refs/tags/${tag}:refs/tags/${tag} +refs/heads/main:refs/remotes/origin/main`]: "",
  };
  test("re-fetches the published tag before reading it", async () => {
    const calls: string[] = [];
    await sourceGuard(tag, source, async args => { calls.push(args.slice(1).join(" ")); return { exitCode: 0, stdout: replies[args.slice(1).join(" ")]! }; });
    expect(calls.findIndex(c => c.startsWith("fetch "))).toBeLessThan(calls.indexOf("cat-file -t refs/tags/" + tag));
  });
  test("exact clean annotated source accepted", async () => {
    await sourceGuard(tag, source, async args => ({ exitCode: 0, stdout: replies[args.slice(1).join(" ")]! }));
  });
  for (const [key, value] of [
    ["rev-parse HEAD", "b".repeat(40)], ["cat-file -t refs/tags/" + tag, "commit"],
    ["rev-parse refs/tags/" + tag + "^{commit}", "b".repeat(40)],
    ["rev-parse refs/remotes/origin/main", "b".repeat(40)],
    ["status --porcelain --untracked-files=all", "?? pending"],
    ["remote get-url origin", "https://github.com/other/spock"],
  ]) {
    test("refuse changed " + key, async () => {
      await expect(sourceGuard(tag, source, async args => ({ exitCode: 0, stdout: ({ ...replies, [key!]: value })[args.slice(1).join(" ")]! }))).rejects.toThrow();
    });
  }
  for (const field of ["GITHUB_ACTIONS", "GITHUB_REPOSITORY", "GITHUB_EVENT_NAME", "GITHUB_REF", "GITHUB_SHA", "GITHUB_RUN_ID"]) {
    test("publisher refuses wrong " + field, () => {
      const env = { GITHUB_ACTIONS: "true", GITHUB_REPOSITORY: "leostera/spock", GITHUB_EVENT_NAME: "push", GITHUB_REF: "refs/tags/" + tag, GITHUB_SHA: source, GITHUB_RUN_ID: "41", [field]: "bad" };
      expect(() => requirePublisher(makeManifest(temporary()), env)).toThrow();
    });
  }
});
describe("reconcile, never existence-only", () => {
  const expected = { path: "fixture", size: bytes.length, sha256: hash(bytes) };
  test("absent", () => expect(reconcileBytes(expected, { kind: "absent" }, hash)).toBe("publish"));
  test("exact bytes", () => expect(reconcileBytes(expected, { kind: "present", bytes }, hash)).toBe("verified"));
  test("conflicting bytes", () => expect(() => reconcileBytes(expected, { kind: "present", bytes: new Uint8Array([1]) }, hash)).toThrow());
  test("latest advance", () => expect(latestDecision(version, "0.13.0")).toBe("advance"));
  test("latest keep", () => expect(latestDecision(version, version)).toBe("keep"));
  test("never downgrade latest", () => expect(() => latestDecision(version, "0.15.0")).toThrow("later"));
  test("missing npm auth is failure not successful skip", async () => {
    const root = temporary(), manifest = makeManifest(root), { io, calls } = mockIo(npmDocs(manifest, false), {});
    await expect(publishNpm(manifest, root, io)).rejects.toThrow("OIDC");
    expect(calls).toHaveLength(0);
  });
  test("legacy token fallback refused", () => expect(() => requireNpmOidc({ ...oidc, NODE_AUTH_TOKEN: "fixture-only" })).toThrow("legacy"));
  test("already published exact pair needs no publication auth", async () => {
    const root = temporary(), manifest = makeManifest(root), { io, calls } = mockIo(npmDocs(manifest, true));
    await publishNpm(manifest, root, io); expect(calls).toHaveLength(0);
  });
  test("conflict in second npm package prevents first publish", async () => {
    const root = temporary(), manifest = makeManifest(root), docs = npmDocs(manifest, false);
    docs.set(`https://registry.npmjs.org/vitest-spock/${version}`, { name: "vitest-spock", version, dist: { integrity: "wrong" } });
    const { io, calls } = mockIo(docs, oidc);
    await expect(publishNpm(manifest, root, io)).rejects.toThrow("conflicts"); expect(calls).toHaveLength(0);
  });
  test("public tarball bytes are checked after matching metadata", async () => {
    const root = temporary(), manifest = makeManifest(root), docs = npmDocs(manifest, true);
    docs.set(`https://registry.npmjs.org/spock-cli/-/spock-cli-${version}.tgz`, new Uint8Array([3]));
    await expect(npmState(manifest, root, "spock-cli", mockIo(docs).io)).rejects.toThrow("conflicts");
  });
  test("Cargo absent token fails before any Cargo command", async () => {
    const manifest = makeManifest(temporary()), docs = new Map(CRATES.map(n => [`https://crates.io/api/v1/crates/${n}/${version}`, null]));
    const { io, calls } = mockIo(docs);
    await expect(publishCrates(manifest, io)).rejects.toThrow("token absent"); expect(calls).toHaveLength(0);
  });
  test("existing Cargo checksum conflicts refuse", async () => {
    const manifest = makeManifest(temporary()), docs = new Map<string, unknown>();
    docs.set(`https://crates.io/api/v1/crates/spock_ir/${version}`, { version: { crate: "spock_ir", num: version, yanked: false, checksum: "0".repeat(64) } });
    await expect(crateState(manifest, "spock_ir", mockIo(docs).io)).rejects.toThrow("conflicts");
  });
  test("GitHub unexpected assets refuse without delete or clobber", async () => {
    const manifest = makeManifest(temporary()), docs = new Map<string, unknown>();
    docs.set(RELEASES, [{ id: 1, tag_name: tag, draft: false, prerelease: false, assets: [{ name: "unexpected" }] }]);
    const { io, calls } = mockIo(docs, { GH_TOKEN: "fixture-only" });
    await expect(publishGithub(manifest, io)).rejects.toThrow("unexpected"); expect(calls).toHaveLength(0);
  });
  test("GitHub absent token refuses creation", async () => {
    const manifest = makeManifest(temporary()), docs = new Map<string, unknown>([[RELEASES, []]]);
    const { io, calls } = mockIo(docs);
    await expect(publishGithub(manifest, io)).rejects.toThrow("token absent"); expect(calls).toHaveLength(0);
  });
});
const RELEASES = "https://api.github.com/repos/leostera/spock/releases?per_page=100";
/** A fake GitHub whose releases become immutable once published, like the real repository. */
function fakeGithub(manifest: Manifest, initial: { draft: boolean; assets: string[] } | null) {
  const docs = new Map<string, unknown | Uint8Array | null>();
  let release = initial ? { ...initial, assets: [...initial.assets] } : null;
  const asset = (name: string) => ({ name, state: "uploaded", size: manifest.archives[name]!.size,
    digest: "sha256:" + manifest.archives[name]!.sha256,
    browser_download_url: `https://github.com/leostera/spock/releases/download/${tag}/${name}` });
  const sync = () => {
    docs.set(RELEASES, release ? [{ id: 7, tag_name: tag, draft: release.draft, prerelease: false, assets: release.assets.map(asset) }] : []);
    for (const name of Object.keys(manifest.archives)) docs.set(`https://github.com/leostera/spock/releases/download/${tag}/${name}`, bytes);
  };
  sync();
  const { io, calls } = mockIo(docs, { GH_TOKEN: "fixture-only" });
  const nameOf = (path: string) => Object.keys(manifest.archives).find(n => manifest.archives[n]!.path === path)!;
  io.run = async args => {
    calls.push(args);
    if (args[2] === "create") {
      expect(args).toContain("--draft");
      release = { draft: true, assets: args.filter(a => a.includes("/archives/")).map(nameOf) };
    } else if (args[2] === "upload") {
      if (!release!.draft) throw new Error("HTTP 422: Cannot upload assets to an immutable release");
      release!.assets.push(nameOf(args[4]!));
    } else if (args[2] === "edit") {
      expect(args).toContain("--draft=false"); release!.draft = false;
    }
    sync();
    return { exitCode: 0, stdout: "" };
  };
  return { io, calls, state: () => release };
}
describe("GitHub release is complete before it becomes immutable", () => {
  test("fresh release attaches every asset to a draft, then publishes", async () => {
    const manifest = makeManifest(temporary()), gh = fakeGithub(manifest, null);
    await publishGithub(manifest, gh.io);
    expect(gh.calls.map(c => c[2])).toEqual(["create", "edit"]);
    expect(gh.state()).toEqual({ draft: false, assets: Object.keys(manifest.archives) });
    gh.calls.length = 0; await publishGithub(manifest, gh.io); expect(gh.calls).toHaveLength(0);
  });
  test("interrupted draft uploads only missing assets, then publishes", async () => {
    const manifest = makeManifest(temporary()), names = Object.keys(manifest.archives);
    const gh = fakeGithub(manifest, { draft: true, assets: names.slice(0, 1) });
    await publishGithub(manifest, gh.io);
    expect(gh.calls.map(c => c[2])).toEqual([...names.slice(1).map(() => "upload"), "edit"]);
    expect(gh.state()!.draft).toBe(false);
  });
  test("published release missing assets stops: immutable releases cannot gain assets", async () => {
    const manifest = makeManifest(temporary()), gh = fakeGithub(manifest, { draft: false, assets: [] });
    await expect(publishGithub(manifest, gh.io)).rejects.toThrow("cut a new version"); expect(gh.calls).toHaveLength(0);
  });
});
describe("transport failure is never absence", () => {
  for (const status of [401, 403, 429, 500, 503]) {
    test("HTTP " + status, async () => {
      const original = globalThis.fetch;
      globalThis.fetch = Object.assign(async () => new Response("failed", { status }), { preconnect: () => {} });
      try { await expect(readRemote("https://registry.npmjs.org/spock-cli/0.14.0", true)).rejects.toThrow("HTTP " + status); }
      finally { globalThis.fetch = original; }
    });
  }
  test("only explicit HTTP404 can mean missing", async () => {
    const original = globalThis.fetch;
    globalThis.fetch = Object.assign(async () => new Response("", { status: 404 }), { preconnect: () => {} });
    try {
      expect(await readRemote("https://registry.npmjs.org/spock-cli/0.14.0", true)).toBeNull();
      await expect(readRemote("https://registry.npmjs.org/spock-cli/0.14.0")).rejects.toThrow("HTTP 404");
    } finally { globalThis.fetch = original; }
  });
  test("unapproved host refused", async () => await expect(readRemote("https://example.com")).rejects.toThrow("host"));
});
describe("reviewed cargo-gc bootstrap inventory", () => {
  for (const [platform, arch] of [["darwin", "arm64"], ["darwin", "x64"], ["linux", "arm64"], ["linux", "x64"], ["win32", "x64"]]) {
    test(platform + "/" + arch, () => expect(gcAsset(platform!, arch!).sha256).toMatch(/^[a-f0-9]{64}$/));
  }
  test("all five unique pins", () => expect(new Set(Object.values(GC_ASSETS).map(a => a.sha256)).size).toBe(5));
  test("unknown host refuses", () => expect(() => gcAsset("win32", "arm64")).toThrow());
});
describe("successful mocked publication and retry", () => {
  test("partial npm pair resumes only missing exact tarball", async () => {
    const root = temporary(), manifest = makeManifest(root), docs = npmDocs(manifest, true);
    const name = "vitest-spock", endpoint = `https://registry.npmjs.org/${name}/${version}`;
    docs.set(endpoint, null); docs.set(`https://registry.npmjs.org/-/package/${name}/dist-tags`, { latest: "0.13.0" });
    const { io, calls } = mockIo(docs, oidc);
    io.run = async args => {
      calls.push(args);
      if (args[1] === "publish") {
        expect(args[2]).toBe(manifest.npm[name]!.path);
        const url = `https://registry.npmjs.org/${name}/-/${name}-${version}.tgz`;
        docs.set(endpoint, { name, version, dist: { tarball: url, integrity: integrity(bytes) } });
        docs.set(`https://registry.npmjs.org/-/package/${name}/dist-tags`, { latest: version });
      }
      return { exitCode: 0, stdout: "11.21.0" };
    };
    await publishNpm(manifest, root, io);
    expect(calls.filter(a => a[1] === "publish")).toHaveLength(1);
    expect(calls.flat()).not.toContain("--clobber");
    calls.length = 0; await publishNpm(manifest, root, io); expect(calls).toHaveLength(0);
  });
  test("a changed Cargo repack stops before any upload", async () => {
    const root = temporary(), manifest = makeManifest(root), docs = new Map<string, unknown | Uint8Array | null>();
    mkdirSync(join(root, "target/package"), { recursive: true });
    for (const name of CRATES) {
      docs.set(`https://crates.io/api/v1/crates/${name}/${version}`, name === "spock_cache" ? null
        : { version: { crate: name, num: version, yanked: false, checksum: hash(bytes) } });
      docs.set(`https://static.crates.io/crates/${name}/${name}-${version}.crate`, bytes);
      docs.set(`https://crates.io/api/v1/crates/${name}`, { crate: { id: name } });
    }
    const { io } = mockIo(docs, { CARGO_REGISTRY_TOKEN: "fixture-oidc" });
    const commands: string[][] = [];
    io.run = async args => {
      commands.push(args);
      if (args[2] === "package") writeFileSync(join(root, `target/package/spock_cache-${version}.crate`), "changed");
      return { exitCode: 0, stdout: "" };
    };
    const cwd = process.cwd();
    try {
      process.chdir(root);
      await expect(publishCrates(manifest, io)).rejects.toThrow("Cargo repack differs");
    } finally { process.chdir(cwd); }
    expect(commands.map(args => args[2])).toEqual(["package"]);
  });
  test("all missing crates publish in one OIDC upload; a rerun uploads nothing", async () => {
    const root = temporary(), manifest = makeManifest(root), docs = new Map<string, unknown | Uint8Array | null>();
    mkdirSync(join(root, "target/package"), { recursive: true });
    for (const name of CRATES) {
      docs.set(`https://crates.io/api/v1/crates/${name}/${version}`, null);
      docs.set(`https://crates.io/api/v1/crates/${name}`, { crate: { id: name } });
    }
    const { io } = mockIo(docs, { CARGO_REGISTRY_TOKEN: "fixture-oidc" });
    const uploads: { selected: string[]; token: string | undefined }[] = [];
    io.run = async (args, env) => {
      expect(args).not.toContain("--dry-run");
      const excluded = args.flatMap((a, i) => a === "--exclude" ? [args[i + 1]!] : []);
      const selected = CRATES.filter(n => !excluded.includes(n));
      if (args[2] === "package") {
        expect(excluded).toContain("spock_oracle"); expect(excluded).toContain("spock_wasm"); expect(excluded).toContain("spock_dst_wasm"); expect(excluded).toContain("spock_diff");
        expect(env?.CARGO_REGISTRY_TOKEN).toBeUndefined();
        for (const name of selected) writeFileSync(join(root, `target/package/${name}-${version}.crate`), bytes);
      } else if (args[2] === "publish") {
        uploads.push({ selected, token: env?.CARGO_REGISTRY_TOKEN });
        for (const name of selected) {
          docs.set(`https://crates.io/api/v1/crates/${name}/${version}`, { version: { crate: name, num: version, yanked: false, checksum: hash(bytes) } });
          docs.set(`https://static.crates.io/crates/${name}/${name}-${version}.crate`, bytes);
        }
      }
      return { exitCode: 0, stdout: "" };
    };
    const cwd = process.cwd();
    try { process.chdir(root); await publishCrates(manifest, io); } finally { process.chdir(cwd); }
    expect(uploads).toEqual([{ selected: [...CRATES], token: "fixture-oidc" }]);
    uploads.length = 0;
    try { process.chdir(root); await publishCrates(manifest, io); } finally { process.chdir(cwd); }
    expect(uploads).toHaveLength(0);
  });
});
describe("release environment never auto-created", () => {
  const env = () => ({
    name: "release",
    protection_rules: [{ type: "branch_policy" }],
    deployment_branch_policy: { protected_branches: false, custom_branch_policies: true },
  });
  const policies = () => ({ total_count: 1, branch_policies: [{ name: "v*", type: "tag" }] });
  test("no reviewer and only tag v*", () => expect(() => assertReleaseEnvironment(env(), policies())).not.toThrow());
  for (const kind of ["all-branches", "main-policy", "extra-policy", "missing-env"]) {
    test("refuse " + kind, () => {
      const e: any = env(), p: any = policies();
      if (kind === "all-branches") e.deployment_branch_policy = null;
      if (kind === "main-policy") p.branch_policies[0] = { name: "main", type: "branch" };
      if (kind === "extra-policy") { p.total_count = 2; p.branch_policies.push({ name: "*", type: "branch" }); }
      if (kind === "missing-env") e.name = "other";
      expect(() => assertReleaseEnvironment(e, p)).toThrow();
    });
  }
});
describe("workflow permission and ordering contract", () => {
  const workflow = object(Bun.YAML.parse(readFileSync(resolve(import.meta.dir, "../workflows/release.yml"), "utf8")), "release workflow");
  const jobs = object(workflow.jobs, "jobs");
  const apply = object(jobs.apply, "apply");
  const rawSteps = apply.steps;
  if (!Array.isArray(rawSteps)) throw Error("missing apply steps");
  const steps = rawSteps.map(s => object(s, "step"));
  test("native CUDA builds produce archives but never overwrite the npm musl binaries", () => {
    const build = object(jobs.build, "build");
    const matrix = object(object(build.strategy, "strategy").matrix, "matrix");
    const rows = (matrix.include as unknown[]).map(row => object(row, "target"));
    expect(rows.map(row => row.target).sort()).toEqual(Object.keys(TARGETS).sort());
    expect(rows.filter(row => row.cuda)).toEqual([
      { target: "x86_64-unknown-linux-gnu", os: "ubuntu-24.04", bin: "spock", arch: "X64", cuda: true },
      { target: "aarch64-unknown-linux-gnu", os: "ubuntu-24.04-arm", bin: "spock", arch: "ARM64", cuda: true },
    ]);
    const buildSteps = (build.steps as unknown[]).map(step => object(step, "step"));
    expect(buildSteps.find(step => String(step.run).includes("npm/scripts/stage.mjs"))?.if).toBe("${{ !matrix.cuda }}");
    for (const path of ["npm", "archives"]) {
      const upload = buildSteps.find(s => (s.with as { path?: string })?.path === `${OUTPUT}/${path}`);
      expect(upload).toBeDefined();
      expect(upload!.if).toEqual(path === "npm" ? "${{ !matrix.cuda }}" : undefined);
    }
  });
  test("only tag push; no publishing dispatch", () => {
    const events = object(workflow.on, "events");
    expect(Object.keys(events)).toEqual(["push"]);
    expect(object(events.push, "push").tags).toEqual(["v*"]);
  });
  test("required protected release environment", () => expect(apply.environment).toBe("release"));
  test("every provider is reconciled before the first publication", () => {
    const reconcile = steps.findIndex(s => typeof s.run === "string" && s.run.includes("release-ci.ts reconcile"));
    const publish = steps.findIndex(s => typeof s.run === "string" && s.run.includes("--channel crates"));
    expect(reconcile).toBeGreaterThanOrEqual(0); expect(publish).toBeGreaterThan(reconcile);
  });
  test("stage and apply keep verified .crate files; publish --dry-run deletes them", () => {
    const text = JSON.stringify(workflow);
    expect(text).not.toContain("--dry-run");
    expect(text.split("cargo gc package --workspace --exclude spock_oracle --exclude spock_wasm --exclude spock_dst_wasm --exclude spock_diff --locked")).toHaveLength(3);
  });
  test("the release publishes packages only; the site is deployed separately", () => {
    expect(jobs.site).toBeUndefined();
    expect(JSON.stringify(workflow)).not.toContain("CLOUDFLARE_API_TOKEN");
    expect(JSON.stringify(workflow)).not.toContain("release-site");
  });
  test("build and staging have no publication permissions/secrets", () => {
    for (const name of ["build", "stage"]) {
      const job = object(jobs[name], name);
      expect(job.environment).toBeUndefined();
      const permissions = object(job.permissions ?? workflow.permissions, "permissions");
      expect(Object.values(permissions).every(value => value === "read")).toBe(true);
      expect(JSON.stringify(job)).not.toContain("secrets.");
    }
    expect(object(workflow.permissions, "permissions")).toEqual({ contents: "read" });
  });
  test("every preflight call has authenticated read access to CI and environment", () => {
    for (const name of ["source", "stage", "apply"]) {
      const job = object(jobs[name], name);
      const permissions = object(job.permissions, "permissions");
      expect(permissions.actions).toBe("read"); expect(permissions.deployments).toBe("read");
      for (const raw of job.steps as unknown[]) {
        const step = object(raw, "step");
        if (typeof step.run !== "string" || !/release-ci.ts (preflight|manifest|reconcile|apply)\b/.test(step.run)) continue;
        expect(object(step.env, "env").GH_TOKEN).toBe("${{ github.token }}");
      }
    }
  });
  test("Cargo packaging and exact hashes checked before OIDC mint", () => {
    const warm = steps.findIndex(s => typeof s.run === "string" && s.run.includes("cargo-packages"));
    const mint = steps.findIndex(s => typeof s.uses === "string" && s.uses.startsWith("rust-lang/crates-io-auth-action@"));
    expect(warm).toBeGreaterThanOrEqual(0); expect(mint).toBeGreaterThan(warm);
  });
  test("original tested npm ZIP name preserved", () => {
    expect(JSON.stringify(jobs.stage)).toContain("npm-tested-tarballs");
    expect(JSON.stringify(workflow)).not.toContain("inputs.version");
    expect(JSON.stringify(workflow)).not.toContain('"overwrite":true');
  });
});
describe("required exact-source CI before tagged build/publication", () => {
  const run = () => ({
    head_sha: source, head_branch: "main", event: "push", path: ".github/workflows/ci.yml",
    status: "completed", conclusion: "success", repository: { full_name: "leostera/spock" },
    head_repository: { full_name: "leostera/spock" },
  });
  test("latest completed CI at exact source", () => expect(() => assertSourceCi({ workflow_runs: [run()] }, source)).not.toThrow());
  test("missing CI never counts as success", () => expect(() => assertSourceCi({ workflow_runs: [] }, source)).toThrow("missing"));
  for (const field of ["head_sha", "head_branch", "event", "path", "status", "conclusion", "repository", "head_repository"]) {
    test("refuse wrong CI " + field, () => {
      expect(() => assertSourceCi({ workflow_runs: [{ ...run(), [field]: "wrong" }] }, source)).toThrow();
    });
  }
  test("do not hide latest failure behind an older passing run", () => {
    expect(() => assertSourceCi({ workflow_runs: [{ ...run(), conclusion: "failure" }, run()] }, source)).toThrow();
  });
});
describe("trusted publishing cannot create crates", () => {
  test("a never-published crate stops with owner instructions", async () => {
    const { io, calls } = mockIo(new Map([["https://crates.io/api/v1/crates/spock_lsp", null]]));
    await expect(requireExistingCrates({ spock_lsp: "publish" }, io)).rejects.toThrow("owner must publish it once");
    expect(calls).toHaveLength(0);
  });
  test("an existing crate with a new version uses normal OIDC", async () => {
    const { io } = mockIo(new Map([["https://crates.io/api/v1/crates/spock_lsp", { crate: { id: "spock_lsp" } }]]));
    await expect(requireExistingCrates({ spock_lsp: "publish" }, io)).resolves.toBeUndefined();
  });
});
describe("no persisted authentication fallback", () => {
  test("fresh exact public-registry configuration accepts no legacy credentials", () => {
    const temp = temporary(), paths = credentialPaths(temp);
    mkdirSync(paths.cargo);
    writeFileSync(paths.npmUser, "registry=https://registry.npmjs.org/\n");
    writeFileSync(paths.npmGlobal, "# No global credential fallback.\n");
    expect(() => assertCredentialIsolation({
      RUNNER_TEMP: temp, CARGO_HOME: paths.cargo, NPM_CONFIG_USERCONFIG: paths.npmUser,
      NPM_CONFIG_GLOBALCONFIG: paths.npmGlobal,
    })).not.toThrow();
    writeFileSync(paths.npmUser, "_authToken=fixture-only");
    expect(() => assertCredentialIsolation({
      RUNNER_TEMP: temp, CARGO_HOME: paths.cargo, NPM_CONFIG_USERCONFIG: paths.npmUser,
      NPM_CONFIG_GLOBALCONFIG: paths.npmGlobal,
    })).toThrow("changed");
  });
  test("wrong/absent isolated config refuses", () => expect(() => assertCredentialIsolation({ RUNNER_TEMP: temporary() })).toThrow("configuration"));
  for (const key of ["NODE_AUTH_TOKEN", "NPM_TOKEN", "NPM_CONFIG__AUTH", "npm_config__authToken", "CARGO_REGISTRIES_CRATES_IO_TOKEN", "CARGO_REGISTRY_CREDENTIAL_PROVIDER", "CARGO_REGISTRIES_CRATES_IO_INDEX", "CARGO_REGISTRY_DEFAULT"]) {
    test("refuse " + key, () => {
      const temp = temporary(), paths = credentialPaths(temp);
      expect(() => assertCredentialIsolation({
        RUNNER_TEMP: temp, CARGO_HOME: paths.cargo, NPM_CONFIG_USERCONFIG: paths.npmUser,
        NPM_CONFIG_GLOBALCONFIG: paths.npmGlobal, [key]: "fixture-only",
      })).toThrow("fallback");
    });
  }
  test("persisted Cargo credentials refuse without reading/logging token", () => {
    const temp = temporary(), paths = credentialPaths(temp);
    mkdirSync(paths.cargo); writeFileSync(join(paths.cargo, "credentials.toml"), "fixture-only");
    expect(() => assertCredentialIsolation({
      RUNNER_TEMP: temp, CARGO_HOME: paths.cargo, NPM_CONFIG_USERCONFIG: paths.npmUser,
      NPM_CONFIG_GLOBALCONFIG: paths.npmGlobal,
    })).toThrow("persisted");
  });
});
