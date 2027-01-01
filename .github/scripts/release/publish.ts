import { REPO, NPM, CRATES, type Manifest, type Decision, object, requireThat, reconcileBytes, latestDecision } from "./model";
import { hash, integrity, localFile, jsonRemote, type ReadRemote, type Runner, readRemote, run, verifyCargoPackages } from "./io";

export interface Providers { read: ReadRemote; run: Runner; env: Record<string, string | undefined>; sleep: (ms: number) => Promise<void> }
export const providers: Providers = { read: readRemote, run, env: Bun.env, sleep: ms => Bun.sleep(ms) };
const API = `https://api.github.com/repos/${REPO}`;

export async function npmState(manifest: Manifest, root: string, name: string, io: Providers): Promise<Decision> {
  return readNpmState(manifest, root, name, io, "reconcile");
}
async function readNpmState(manifest: Manifest, root: string, name: string, io: Providers,
  phase: "reconcile" | "confirm-upload"): Promise<Decision> {
  const data = await io.read(`https://registry.npmjs.org/${name}/${manifest.version}`, true);
  if (data === null) return "publish"; // Transport HTTP404, not a JSON null document.
  const doc = object(JSON.parse(new TextDecoder().decode(data)), "npm version"), dist = object(doc.dist, "npm dist");
  const url = `https://registry.npmjs.org/${name}/-/${name}-${manifest.version}.tgz`;
  requireThat(doc.name === name && doc.version === manifest.version && dist.tarball === url
    && dist.integrity === integrity(localFile(root, manifest.npm[name]!.path)), `npm metadata conflicts: ${name}`);
  // Only a successful upload may enter the tarball-visibility retry path.
  // Pre-mutation checks still fail if metadata exists but its tarball is missing.
  const bytes = await io.read(url, phase === "confirm-upload");
  if (bytes === null && phase === "confirm-upload") return "publish";
  requireThat(bytes, "missing published npm tarball");
  return reconcileBytes(manifest.npm[name]!, { kind: "present", bytes }, hash);
}
export async function npmLatest(manifest: Manifest, name: string, io: Providers): Promise<"keep" | "advance"> {
  const data = await jsonRemote(io.read, `https://registry.npmjs.org/-/package/${name}/dist-tags`, true);
  return latestDecision(manifest.version, data === null ? undefined : object(data, "npm tags").latest);
}
export async function crateState(manifest: Manifest, name: string, io: Providers): Promise<Decision> {
  const raw = await jsonRemote(io.read, `https://crates.io/api/v1/crates/${name}/${manifest.version}`, true);
  if (raw === null) return "publish";
  const doc = object(object(raw, "crate response").version, "crate version");
  requireThat(doc.crate === name && doc.num === manifest.version && doc.yanked === false
    && doc.checksum === manifest.crates[name]!.sha256, `crate identity/checksum conflicts: ${name}`);
  const url = `https://static.crates.io/crates/${name}/${name}-${manifest.version}.crate`;
  const bytes = await io.read(url);
  requireThat(bytes, "missing published crate bytes");
  return reconcileBytes(manifest.crates[name]!, { kind: "present", bytes }, hash);
}
interface Release { id: number; draft: boolean; assets: Record<string, unknown>[] }
/** Finds the tag's release, including a draft (drafts are invisible to /releases/tags). */
export async function githubState(manifest: Manifest, io: Providers): Promise<Release | null> {
  const raw = await jsonRemote(io.read, `${API}/releases?per_page=100`);
  requireThat(Array.isArray(raw), "GitHub releases list missing");
  const matches = raw.map(r => object(r, "GitHub release")).filter(r => r.tag_name === manifest.tag);
  if (matches.length === 0) return null;
  requireThat(matches.length === 1, `several GitHub releases claim ${manifest.tag}; never delete automatically`);
  const doc = matches[0]!;
  requireThat(typeof doc.draft === "boolean" && doc.prerelease === false
    && typeof doc.id === "number" && Array.isArray(doc.assets), "GitHub release identity differs");
  const assets = doc.assets.map(a => object(a, "release asset"));
  const seen = new Set<string>();
  for (const asset of assets) {
    requireThat(typeof asset.name === "string" && !seen.has(asset.name), "duplicate asset name");
    seen.add(asset.name);
    const expected = manifest.archives[asset.name];
    requireThat(expected, "unexpected GitHub release asset; never delete automatically");
    requireThat(asset.state === "uploaded" && asset.size === expected.size
      && asset.digest === "sha256:" + expected.sha256, `GitHub asset conflicts: ${asset.name}`);
    if (doc.draft) continue; // Draft downloads are private; GitHub's server-side digest is checked above.
    const url = `https://github.com/${REPO}/releases/download/${manifest.tag}/${asset.name}`;
    requireThat(asset.browser_download_url === url, `GitHub asset URL differs: ${asset.name}`);
    const bytes = await io.read(url);
    requireThat(bytes, "missing GitHub asset bytes");
    reconcileBytes(expected, { kind: "present", bytes }, hash);
  }
  return { id: doc.id, draft: doc.draft, assets };
}
/** Trusted publishing cannot create crates. A new crate is published once by its owner first. */
export async function requireExistingCrates(states: Record<string, Decision>, io: Providers): Promise<void> {
  for (const name of CRATES) {
    if (states[name] !== "publish") continue;
    const crate = await jsonRemote(io.read, `https://crates.io/api/v1/crates/${name}`, true);
    requireThat(crate !== null, `${name} has never been published; its owner must publish it once and configure trusted publishing`);
  }
}
export async function reconcile(manifest: Manifest, root: string, io: Providers = providers) {
  const crates: Record<string, Decision> = {}, npm: Record<string, Decision> = {};
  // Inspect ALL required channels before mutating the first one.
  for (const name of CRATES) crates[name] = await crateState(manifest, name, io);
  await requireExistingCrates(crates, io);
  for (const name of NPM) {
    npm[name] = await npmState(manifest, root, name, io);
    await npmLatest(manifest, name, io); // Never repair a superseded release backwards.
  }
  const latestRelease = await jsonRemote(io.read, `${API}/releases/latest`, true);
  if (latestRelease !== null) {
    const latest = object(latestRelease, "latest GitHub release").tag_name;
    requireThat(typeof latest === "string" && latest.startsWith("v"), "invalid latest GitHub tag");
    latestDecision(manifest.version, latest.slice(1));
  }
  const github = await githubState(manifest, io);
  return { crates, npm, githubAssets: github?.assets.map(a => a.name) ?? [] };
}
// crates.io accepts an upload before serving it. Retain its existing polling policy.
async function pollVerified(check: () => Promise<Decision>, io: Providers): Promise<void> {
  for (let attempt = 0; attempt < 180; attempt++) {
    if (await check() === "verified") return;
    await io.sleep(5_000);
  }
  throw new Error("registry still not serving the upload after 15 minutes; rerun the failed job to resume");
}
/** Only explicit metadata/tarball HTTP404 is pending; all other errors escape immediately. */
async function confirmNpmUpload(manifest: Manifest, root: string, name: string, io: Providers): Promise<void> {
  const attempts = 32;
  let delay = 1_000;
  // 31 waits: 1, 2, 4, 8, 16, then 26 x 30 seconds (811 seconds total).
  // Reads retain the transport's own timeout; this is a retry budget, not a wall-clock deadline.
  for (let attempt = 1; attempt <= attempts; attempt++) {
    if (await readNpmState(manifest, root, name, io, "confirm-upload") === "verified") return;
    if (attempt === attempts) break;
    await io.sleep(delay);
    delay = Math.min(delay * 2, 30_000);
  }
  throw new Error(`npm upload not visible: ${name}@${manifest.version} after ${attempts} verification attempts; rerun the failed job to resume`);
}
const noOtherCredentials = {
  GH_TOKEN: undefined, NODE_AUTH_TOKEN: undefined, NPM_TOKEN: undefined, CARGO_REGISTRY_TOKEN: undefined,
  CLOUDFLARE_API_TOKEN: undefined,
};
export async function publishCrates(manifest: Manifest, io: Providers = providers): Promise<void> {
  const states: Record<string, Decision> = {};
  for (const name of CRATES) states[name] = await crateState(manifest, name, io);
  const missing = CRATES.filter(name => states[name] === "publish");
  if (missing.length === 0) return;
  requireThat(io.env.CARGO_REGISTRY_TOKEN?.trim(), "crates.io OIDC token absent; publication is not complete");
  await requireExistingCrates(states, io);
  const args = ["cargo", "gc", "publish", "--workspace", "--locked", "--registry", "crates-io"];
  for (const name of CRATES) if (!missing.includes(name)) args.push("--exclude", name);
  // publish --dry-run removes its .crate files. package verifies and retains the
  // exact selection for comparison; unlike publish it also selects unpublished members.
  await io.run(["cargo", "gc", "package", ...args.slice(3), "--exclude", "spock_oracle", "--exclude", "spock_wasm", "--exclude", "spock_dst_wasm", "--exclude", "spock_diff"],
    noOtherCredentials);
  // Cargo repackages during publish. Compare this exact selection BEFORE upload,
  // then verify remote bytes afterwards; never allow dirty/no-verify packing.
  verifyCargoPackages(process.cwd(), manifest, missing);
  await io.run(args, { ...noOtherCredentials, CARGO_REGISTRY_TOKEN: io.env.CARGO_REGISTRY_TOKEN });
  for (const name of missing) await pollVerified(() => crateState(manifest, name, io), io);
}
export function requireNpmOidc(env: Record<string, string | undefined>): void {
  requireThat(env.ACTIONS_ID_TOKEN_REQUEST_TOKEN && env.ACTIONS_ID_TOKEN_REQUEST_URL,
    "npm OIDC unavailable; publication is not complete");
  requireThat(!env.NODE_AUTH_TOKEN && !env.NPM_TOKEN, "legacy npm token fallback is forbidden");
}
export async function publishNpm(manifest: Manifest, root: string, io: Providers = providers): Promise<void> {
  // Check the whole pair before publishing either one.
  const states = await Promise.all(NPM.map(async name => ({
    name, state: await npmState(manifest, root, name, io), latest: await npmLatest(manifest, name, io),
  })));
  if (states.every(s => s.state === "verified" && s.latest === "keep")) return;
  requireNpmOidc(io.env);
  requireThat((await io.run(["npm", "--version"], noOtherCredentials)).stdout === "11.21.0", "publisher requires pinned npm 11.21.0");
  for (const { name, state } of states) {
    if (state === "publish") {
      await io.run(["npm", "publish", manifest.npm[name]!.path, "--ignore-scripts", "--access", "public", "--provenance", "--registry=https://registry.npmjs.org/"], noOtherCredentials);
      await confirmNpmUpload(manifest, root, name, io);
    }
    if (await npmLatest(manifest, name, io) === "advance") {
      await io.run(["npm", "dist-tag", "add", `${name}@${manifest.version}`, "latest", "--registry=https://registry.npmjs.org/"], noOtherCredentials);
    }
    requireThat(await npmLatest(manifest, name, io) === "keep", `npm latest not verified: ${name}`);
  }
}
/**
 * Immutable releases lock assets at publication, so assets go onto a draft first
 * and the draft is published only once every asset matches the manifest.
 */
export async function publishGithub(manifest: Manifest, io: Providers = providers): Promise<void> {
  const names = Object.keys(manifest.archives);
  const complete = (r: Release | null) => r !== null && r.assets.length === names.length;
  let release = await githubState(manifest, io);
  if (release && !release.draft) {
    requireThat(complete(release), `${manifest.tag} is published without all assets; immutable releases cannot gain assets, so cut a new version`);
    return;
  }
  requireThat(io.env.GH_TOKEN?.trim(), "GitHub release token absent");
  if (!release) {
    await io.run(["gh", "release", "create", manifest.tag, ...names.map(n => manifest.archives[n]!.path),
      "--repo", REPO, "--verify-tag", "--draft", "--title", manifest.tag,
      "--notes", `Spock ${manifest.version}\nSource: ${manifest.source}\nBuild: https://github.com/${REPO}/actions/runs/${manifest.runId}`]);
  } else {
    const existing = new Set(release.assets.map(a => a.name));
    // No --clobber: a name race must fail, not overwrite.
    for (const name of names) if (!existing.has(name)) {
      await io.run(["gh", "release", "upload", manifest.tag, manifest.archives[name]!.path, "--repo", REPO]);
    }
  }
  release = await githubState(manifest, io);
  requireThat(release?.draft && complete(release), "draft GitHub release assets not complete");
  await io.run(["gh", "release", "edit", manifest.tag, "--repo", REPO, "--draft=false"]);
  release = await githubState(manifest, io);
  requireThat(release && !release.draft && complete(release), "published GitHub release not verified");
}
