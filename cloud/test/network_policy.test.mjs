// Container network policy: internet by default, `airgapped: true` opt-in => enableInternet: false.
import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { describe, it } from "node:test";

import {
  DEFAULT_AIRGAPPED,
  containerEnableInternet,
  containerNeedsNetworkRestart,
  containerNetworkEnv,
  exploreRunCmdMaxTimeoutSec,
  parseAirgapped,
  runnerPoolName,
  verifierSandboxName,
} from "../src/network_policy.ts";
import { JobCoordinatorCore } from "../src/coordinator.ts";
import {
  CAMPAIGN_TOOLS,
  CampaignAgentCore,
  buildCampaignSystemPrompt,
  campaignToolsFor,
  isDstProbeCommand,
} from "../src/campaign_agent.ts";
import { handleMcpRequest } from "../src/mcp.ts";
import { MemoryKeystoneTable, SpockStorage } from "../src/storage.ts";

const INDEX_SRC = readFileSync(resolve(import.meta.dirname, "../src/index.ts"), "utf8");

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

function makeAlarmStorage() {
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

/** Extract the source of `export class <name> ... {` up to the next top-level `export class`. */
function classSource(name) {
  const start = INDEX_SRC.indexOf(`export class ${name} `);
  assert.ok(start >= 0, `class ${name} not found in index.ts`);
  const next = INDEX_SRC.indexOf("\nexport class ", start + 1);
  return INDEX_SRC.slice(start, next === -1 ? undefined : next);
}

describe("network policy: default is internet-enabled, airgapped is opt-in", () => {
  it("only a literal `true` opts in to airgapped", () => {
    assert.equal(DEFAULT_AIRGAPPED, false);
    for (const v of [undefined, null, false, 0, 1, "true", "1", "yes", {}, []]) {
      assert.equal(parseAirgapped(v), false, `parseAirgapped(${JSON.stringify(v)})`);
    }
    assert.equal(parseAirgapped(true), true);
  });

  it("maps airgapped => enableInternet:false and default => enableInternet:true", () => {
    assert.equal(containerEnableInternet(parseAirgapped(undefined)), true);
    assert.equal(containerEnableInternet(false), true);
    assert.equal(containerEnableInternet(true), false);
    assert.deepEqual(containerNetworkEnv(true), { SPOCK_AIRGAPPED: "1" });
    assert.deepEqual(containerNetworkEnv(false), { SPOCK_AIRGAPPED: "0" });
  });

  it("partitions Durable Object names by network mode (airgapped keeps legacy names)", () => {
    const hash = "abcdef0123456789".repeat(4);
    assert.equal(verifierSandboxName("standard-2", hash, true), "verifier-v2-standard-2-abcdef01");
    assert.equal(
      verifierSandboxName("standard-2", hash, false),
      "net-verifier-v2-standard-2-abcdef01",
    );
    assert.equal(runnerPoolName("check-standard-1-0", true), "check-standard-1-0");
    assert.equal(runnerPoolName("check-standard-1-0", false), "net-check-standard-1-0");
  });

  it("restarts a running container whose recorded mode differs; reuses unknown (legacy airgapped) ones", () => {
    assert.equal(containerNeedsNetworkRestart(true, true), false);
    assert.equal(containerNeedsNetworkRestart(false, false), false);
    assert.equal(containerNeedsNetworkRestart(false, true), true, "internet -> airgapped must restart");
    assert.equal(containerNeedsNetworkRestart(true, false), true);
    // Legacy containers (no recorded mode) were all airgapped: reuse is always at least as strict.
    assert.equal(containerNeedsNetworkRestart(undefined, true), false);
    assert.equal(containerNeedsNetworkRestart(undefined, false), false);
  });

  it("allows longer explore commands only when internet is enabled", () => {
    assert.equal(exploreRunCmdMaxTimeoutSec(true), 60);
    assert.equal(exploreRunCmdMaxTimeoutSec(false), 300);
  });
});

describe("network policy: both container start sites honour the mode", () => {
  it("never hardcodes enableInternet: false", () => {
    assert.doesNotMatch(INDEX_SRC, /enableInternet:\s*false\s*,/);
  });

  for (const cls of ["VerifierSandbox", "SpockRunner"]) {
    it(`${cls} starts with enableInternet derived from the reconciled airgapped flag`, () => {
      const src = classSource(cls);
      const starts = src.match(/container\.start\(\{/g) ?? [];
      assert.equal(starts.length, 1, `${cls} must have exactly one container.start site`);
      assert.match(src, /enableInternet:\s*containerEnableInternet\(airgapped\)/);
      assert.match(src, /\.\.\.containerNetworkEnv\(airgapped\)/);
      assert.match(
        src,
        /const airgapped = await reconcileContainerNetworkMode\(/,
        `${cls} must reconcile the running container's mode before starting`,
      );
      // The stored mode is written before start so a later request can detect a mismatch.
      const putIdx = src.indexOf("this.ctx.storage.put(CONTAINER_AIRGAPPED_KEY, airgapped)");
      const startIdx = src.indexOf("container.start({");
      assert.ok(putIdx > 0 && putIdx < startIdx, `${cls} must persist mode before container.start`);
      assert.match(src, /parseAirgapped\((parsed|payload)\.airgapped\)/);
    });
  }
});

describe("network policy: option round-trips through storage", () => {
  it("campaigns default to non-airgapped and persist airgapped: true", async () => {
    const storage = makeMemoryStorage();
    const base = { repo: "demo/repo", baseSha: "a".repeat(40), visibility: "public", user: "u" };
    const dflt = await storage.createCampaign({ id: "c-default", ...base });
    assert.equal(dflt.airgapped, false);
    assert.equal((await storage.getCampaign("c-default"))?.airgapped, false);

    await storage.createCampaign({ id: "c-air", ...base, repo: "demo/other", airgapped: true });
    assert.equal((await storage.getCampaign("c-air"))?.airgapped, true);

    // Updates never drop the flag.
    const updated = await storage.updateCampaign("c-air", { status: "running" });
    assert.equal(updated?.airgapped, true);
    assert.equal((await storage.getCampaign("c-air"))?.airgapped, true);
  });

  it("jobs record the network mode", async () => {
    const storage = makeMemoryStorage();
    const job = { kind: "check", spec: "a.spock", user: "u", shardsRequested: 1 };
    await storage.createJob({ id: "j-default", ...job });
    await storage.createJob({ id: "j-air", ...job, airgapped: true });
    assert.equal((await storage.getJob("j-default"))?.airgapped, false);
    assert.equal((await storage.getJob("j-air"))?.airgapped, true);
  });
});

describe("network policy: test-job shards carry the mode to SpockRunner", () => {
  async function runOneShard(airgapped) {
    const storage = makeMemoryStorage();
    const jobId = `job-${String(airgapped)}`;
    await storage.createJob({
      id: jobId,
      kind: "test",
      spec: "spec.spock",
      testName: "t",
      user: "u",
      shardsRequested: 1,
    });
    const dispatched = [];
    const core = new JobCoordinatorCore({
      storage,
      publish: () => undefined,
      alarmStorage: makeAlarmStorage(),
      dispatchShard: async (runnerName, req) => {
        dispatched.push({ runnerName, req });
        return new Response("boom", { status: 500 });
      },
    });
    await core.run({
      jobId,
      body: {
        files: [{ path: "spec.spock", hash: "a".repeat(64) }],
        spec: "spec.spock",
        test_name: "t",
        seed_start: 0,
        seed_end: 10,
        ...(airgapped === undefined ? {} : { airgapped }),
      },
      shards: [{ index: 0, seed_start: 0, seed_end: 10 }],
      effectiveInstanceType: "standard-1",
      poolTag: "",
      cwasmSnapId: null,
      shardTimeoutMs: 60_000,
      stopOnFail: true,
      started: Date.now(),
    });
    assert.equal(dispatched.length, 1);
    return dispatched[0];
  }

  it("defaults to internet-enabled runners", async () => {
    const { runnerName, req } = await runOneShard(undefined);
    assert.equal(runnerName, "net-shard-standard-1-0");
    assert.equal(req.airgapped, false);
  });

  it("routes airgapped jobs to airgapped runners", async () => {
    const { runnerName, req } = await runOneShard(true);
    assert.equal(runnerName, "shard-standard-1-0");
    assert.equal(req.airgapped, true);
  });

  it("does not treat truthy non-boolean values as airgapped", async () => {
    const { req } = await runOneShard("true");
    assert.equal(req.airgapped, false);
  });
});

describe("network policy: campaign agent prompt, tools, and executor", () => {
  function fakeAiOnce(toolName, args) {
    let n = 0;
    return {
      async run() {
        n += 1;
        const name = n === 1 ? toolName : "finish_campaign";
        const a = n === 1 ? args : { summary: "done" };
        return {
          choices: [
            {
              message: {
                content: "",
                tool_calls: [{ id: `c${n}`, type: "function", function: { name, arguments: JSON.stringify(a) } }],
              },
            },
          ],
          usage: { prompt_tokens: 10, completion_tokens: 10 },
        };
      },
    };
  }

  async function runCampaign(airgapped) {
    const store = makeAlarmStorage();
    const explored = [];
    const core = new CampaignAgentCore(
      store,
      fakeAiOnce("run_sandbox_cmd", { cmd: "pip install --user -e . && pytest" }),
      {
        explore: async (input) => {
          explored.push(input);
          return { ok: true, exit_code: 0, stdout: "", stderr: "" };
        },
        runSpockCheck: async () => ({ ok: true, exit_code: 0, stdout: "", stderr: "", duration_ms: 1 }),
        submitAndVerifyFinding: async () => {
          throw new Error("unused");
        },
        syncCampaignRecord: async () => undefined,
      },
      (() => {
        let t = 1_700_000_000_000;
        return () => (t += 100);
      })(),
    );
    const state = await core.start({
      campaignId: `camp-${String(airgapped)}`,
      repo: "demo/repo",
      baseSha: "a".repeat(40),
      visibility: "public",
      ecosystem: "python",
      repoArtifactHash: "b".repeat(64),
      budgetUsd: 1,
      durationMs: 600_000,
      ...(airgapped === undefined ? {} : { airgapped }),
    });
    await core.step();
    return { state, explored };
  }

  it("default campaigns are internet-enabled end to end", async () => {
    const { state, explored } = await runCampaign(undefined);
    assert.equal(state.airgapped, false);
    assert.equal(explored.length, 1);
    assert.equal(explored[0].airgapped, false);
    const prompt = buildCampaignSystemPrompt(state);
    assert.match(prompt, /INTERNET ENABLED/);
    assert.match(prompt, /MAY install the dependencies/);
    assert.doesNotMatch(prompt, /ZERO internet access/);
  });

  it("airgapped campaigns keep the strict no-internet prompt and executor flag", async () => {
    const { state, explored } = await runCampaign(true);
    assert.equal(state.airgapped, true);
    assert.equal(explored[0].airgapped, true);
    const prompt = buildCampaignSystemPrompt(state);
    assert.match(prompt, /AIRGAPPED SANDBOX ENVIRONMENT \(NO INTERNET\)/);
    assert.match(prompt, /NEVER run `pip install`/);
    assert.doesNotMatch(prompt, /INTERNET ENABLED/);
  });

  it("campaign system prompt enforces recon budget, early probes, anti-loop, and budget discipline", async () => {
    const { state } = await runCampaign(undefined);
    const prompt = buildCampaignSystemPrompt(state);
    assert.match(prompt, /GOAL & DEFINITION OF DONE/);
    assert.match(prompt, /Recon budget \(iters 1-4\): at most 6/);
    assert.match(prompt, /Probe by iter 5/);
    assert.match(prompt, /NEVER read the same file more than 3 times total/);
    assert.match(prompt, /NEVER repeat an identical or near-identical command/);
    assert.match(prompt, /At most 2 consecutive exploration-only calls/);
    assert.match(prompt, /Breadth first/);
    assert.match(prompt, /At ~50% budget/);
    assert.match(prompt, /At ~75% budget/);
    assert.match(prompt, /At ~90% budget/);
    assert.match(prompt, /run_spock_check/);
    assert.match(prompt, /complete `\.spock` `spec_source`/);
    assert.match(prompt, /Discover the stack from manifests/);
    assert.match(prompt, /If the repo has `\.spock` specs, run `spock check`\/`spock prove`\/`spock test`/);
    assert.match(prompt, /fast module\/crate test before a full workspace suite/);
    assert.match(prompt, /one of the first probes MUST be a spec check/);
    assert.match(prompt, /make your FIRST probe a fast spec check/);
    assert.match(prompt, /ANTI-LOOP/);
    assert.match(prompt, /DEEP BUGS ONLY/);
    assert.match(prompt, /file:line/);
    assert.match(prompt, /expected vs actual behavior/);
    assert.match(prompt, /evidence command \+ output/);
    assert.match(prompt, /No interactive human is watching/);
    assert.match(prompt, /publishable/);
  });

  it("classifies active probes distinctly from read-only shell exploration", () => {
    // Read-only inspection and heredoc file creation alone must NOT count as probes.
    assert.equal(isDstProbeCommand("sed -n '1,80p' crates/spock_engine/src/trace.rs"), false);
    assert.equal(isDstProbeCommand("grep -n 'fn push' crates/spock/src/daemon/server.rs"), false);
    assert.equal(isDstProbeCommand("cat crates/spock_cache/src/store.rs; echo ===; wc -l crates/spock_cache/src/*.rs"), false);
    assert.equal(isDstProbeCommand("mkdir -p crates/x/tests && cat > crates/x/tests/probe_store.rs <<'EOF'\nuse spock_cache::Store;\nEOF"), false);
    // Actual execution / checks / tests / inline probes count.
    assert.equal(isDstProbeCommand("export PATH=/opt/rustup/toolchains/stable/bin:$PATH; cargo test -p spock_cache"), true);
    assert.equal(isDstProbeCommand("PYTHONPATH=src:. python3 -c 'import model; model.fuzz()'"), true);
    assert.equal(isDstProbeCommand("python3 probe_store.py"), true);
    assert.equal(isDstProbeCommand("pytest -q tests/test_store.py"), true);
    assert.equal(isDstProbeCommand("spock check spec.spock --exact"), true);
    assert.equal(isDstProbeCommand("mkdir -p crates/x/tests && cat > crates/x/tests/probe_store.rs <<'EOF'\nuse spock_cache::Store;\nEOF\ncargo test -p spock_cache --test probe_store"), true);
  });

  it("tool descriptions are honest about network access", () => {
    const desc = (tools, name) => tools.find((t) => t.function.name === name).function.description;
    assert.equal(campaignToolsFor(false), CAMPAIGN_TOOLS);
    assert.match(desc(campaignToolsFor(false), "run_sandbox_cmd"), /HAS internet access/);
    assert.doesNotMatch(desc(campaignToolsFor(false), "list_files"), /airgapped/);
    assert.match(desc(campaignToolsFor(true), "run_sandbox_cmd"), /airgapped .*no internet/);
    assert.match(desc(campaignToolsFor(true), "list_files"), /airgapped/);
    assert.equal(campaignToolsFor(true).length, CAMPAIGN_TOOLS.length);
  });
});

describe("network policy: MCP tools expose an optional airgapped flag (default false)", () => {
  async function call(deps, name, args) {
    const res = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          jsonrpc: "2.0",
          id: 1,
          method: "tools/call",
          params: { name, arguments: args },
        }),
      }),
      deps,
    ).then((r) => r.json());
    return JSON.parse(res.result.content[0].text);
  }

  function makeDeps(storage, extra = {}) {
    return {
      storage,
      user: "leo@example.com",
      version: "0.21.0",
      runtimes: ["wasm"],
      runInlineCommand: async () => {
        throw new Error("unused");
      },
      ...extra,
    };
  }

  it("lists airgapped as an optional boolean defaulting to false", async () => {
    const storage = makeMemoryStorage();
    const res = await handleMcpRequest(
      new Request("http://127.0.0.1/mcp", {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "tools/list" }),
      }),
      makeDeps(storage),
    ).then((r) => r.json());
    for (const name of [
      "spock_cloud_campaign_create",
      "spock_cloud_repo_scan",
      "spock_cloud_finding_submit",
      "spock_cloud_finding_verify",
    ]) {
      const tool = res.result.tools.find((t) => t.name === name);
      assert.ok(tool, `missing tool ${name}`);
      const prop = tool.inputSchema.properties.airgapped;
      assert.equal(prop?.type, "boolean", `${name}.airgapped`);
      assert.equal(prop.default, false, `${name}.airgapped default`);
      assert.ok(!(tool.inputSchema.required ?? []).includes("airgapped"));
    }
  });

  it("campaign_create persists the flag and defaults to false", async () => {
    const storage = makeMemoryStorage();
    const deps = makeDeps(storage);
    const dflt = await call(deps, "spock_cloud_campaign_create", {
      repo: "demo/a",
      base_sha: "a".repeat(40),
    });
    assert.equal(dflt.campaign.airgapped, false);
    const air = await call(deps, "spock_cloud_campaign_create", {
      repo: "demo/b",
      base_sha: "a".repeat(40),
      airgapped: true,
    });
    assert.equal(air.campaign.airgapped, true);
    assert.equal((await storage.getCampaign(air.campaign.id))?.airgapped, true);
  });

  it("repo_scan and finding_verify forward the flag", async () => {
    const storage = makeMemoryStorage();
    const seen = [];
    const deps = makeDeps(storage, {
      scanRepo: async (repo, opts) => {
        seen.push(["scan", repo, opts?.airgapped]);
        return { ok: true };
      },
      verifyFinding: async (id, opts) => {
        seen.push(["verify", id, opts?.airgapped]);
        return { ok: true };
      },
    });
    await call(deps, "spock_cloud_repo_scan", { repo: "demo/a" });
    await call(deps, "spock_cloud_repo_scan", { repo: "demo/a", airgapped: true });
    await call(deps, "spock_cloud_finding_verify", { finding_id: "f1" });
    await call(deps, "spock_cloud_finding_verify", { finding_id: "f1", airgapped: true });
    assert.deepEqual(seen, [
      ["scan", "demo/a", false],
      ["scan", "demo/a", true],
      ["verify", "f1", false],
      ["verify", "f1", true],
    ]);
  });
});

describe("network policy: verifier container controller", () => {
  // verifier.mjs creates its work dirs at import time; point them at a temp dir.
  async function importVerifier(tag) {
    const tmp = mkdtempSync(join(tmpdir(), "verify-netpolicy-"));
    const prev = {
      art: process.env.SPOCK_ARTIFACT_DIR,
      work: process.env.SPOCK_WORK_DIR,
      ctrl: process.env.SPOCK_CTRL_DIR,
    };
    process.env.SPOCK_ARTIFACT_DIR = join(tmp, "artifacts");
    process.env.SPOCK_WORK_DIR = join(tmp, "work");
    process.env.SPOCK_CTRL_DIR = join(tmp, "ctrl");
    try {
      return await import(`../runner/verifier.mjs?${tag}=${Date.now()}`);
    } finally {
      for (const [k, v] of [
        ["SPOCK_ARTIFACT_DIR", prev.art],
        ["SPOCK_WORK_DIR", prev.work],
        ["SPOCK_CTRL_DIR", prev.ctrl],
      ]) {
        if (v === undefined) delete process.env[k];
        else process.env[k] = v;
      }
      rmSync(tmp, { recursive: true, force: true });
    }
  }

  it("treats a missing SPOCK_AIRGAPPED as airgapped and only '0' as internet", async () => {
    const mod = await importVerifier("netpolicy");
    assert.equal(mod.isAirgappedEnv(undefined), true);
    assert.equal(mod.isAirgappedEnv("1"), true);
    assert.equal(mod.isAirgappedEnv(""), true);
    assert.equal(mod.isAirgappedEnv("0"), false);
  });

  it("keeps airgapped explore limits and env unchanged; widens them only with internet", async () => {
    const mod = await importVerifier("netpolicy2");
    assert.equal(mod.exploreRunCmdTimeoutMs(45, true), 45_000);
    assert.equal(mod.exploreRunCmdTimeoutMs(300, true), 60_000);
    assert.equal(mod.exploreRunCmdTimeoutMs(300, false), 300_000);
    assert.equal(mod.exploreRunCmdTimeoutMs(9999, false), 300_000);
    assert.equal(mod.exploreRunCmdTimeoutMs(undefined, false), 45_000);

    assert.deepEqual(mod.sandboxNetworkEnv("/h", "/usr/bin", true), {});
    const net = mod.sandboxNetworkEnv("/h", "/usr/bin", false);
    assert.equal(net.PATH, "/h/.local/bin:/usr/bin");
    assert.equal(net.PIP_BREAK_SYSTEM_PACKAGES, "1");
    for (const v of Object.values(net)) {
      assert.doesNotMatch(String(v), /TOKEN|SECRET/i, "network env must not carry secrets");
    }
  });
});
