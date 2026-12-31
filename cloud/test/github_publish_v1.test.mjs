import { describe, it } from "node:test";
import assert from "node:assert/strict";

import {
  createGithubIssue,
  createTwoCommitBranchAndPr,
  findExistingIssueByDedupKey,
  findExistingPullRequestForBranch,
} from "../src/github_app.ts";
import {
  evaluateIssuePublishEligibility,
  evaluatePublishEligibility,
  formatGithubIssueBody,
  issueDedupMarker,
  publishFindingToGithub,
} from "../src/github_publisher.ts";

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

const secTriage = {
  ...cleanTriage,
  isSecurityConcern: true,
  disclosurePath: "private_advisory",
  securityProbability: 0.97,
  advisoryProbability: 0.96,
  vulnerabilityClass: "auth_crypto_access",
  severityLabel: "critical",
  tags: ["security"],
};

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

function finding(overrides = {}) {
  return {
    id: "fnd-v1-1",
    repo: "acme/tiny-http",
    baseSha: "1".repeat(40),
    bugSlug: "chunked-crlf-drop",
    title: "Fix chunked CRLF boundary drop",
    severity: "high",
    ecosystem: "rust",
    visibility: "public",
    status: "verified",
    dedupKey: "dedup-key-123",
    reproCmd: "cargo test repro",
    reproFiles: ["tests/repro_test.rs"],
    fixFiles: ["src/chunked.rs"],
    r2Prefix: "findings/fnd-v1-1",
    hasBundle: true,
    user: "lostera",
    securityTriage: cleanTriage,
    createdAt: 1,
    updatedAt: 1,
    ...overrides,
  };
}

describe("v1 finding -> GitHub issue/PR publisher", () => {
  it("gates issue publishing on verification, clean triage, repro command, and static security guard", () => {
    assert.equal(
      evaluateIssuePublishEligibility(finding(), reproPatch, fixPatch, "desc").allowPublicIssue,
      true,
    );
    assert.equal(
      evaluateIssuePublishEligibility(finding({ securityTriage: undefined }), reproPatch, fixPatch, "desc")
        .recommendedRoute,
      "private_advisory",
    );
    assert.equal(
      evaluateIssuePublishEligibility(finding({ securityTriage: secTriage }), reproPatch, fixPatch, "desc")
        .recommendedRoute,
      "private_advisory",
    );
    assert.equal(
      evaluateIssuePublishEligibility(finding({ status: "pending_verify" }), reproPatch, fixPatch, "desc")
        .recommendedRoute,
      "blocked",
    );
    assert.equal(
      evaluateIssuePublishEligibility(finding({ reproCmd: "" }), reproPatch, fixPatch, "desc")
        .recommendedRoute,
      "blocked",
    );
    // Belt-and-suspenders: security-sensitive path fails closed even with clean triage.
    assert.equal(
      evaluateIssuePublishEligibility(
        finding({ fixFiles: ["src/auth.rs"] }),
        reproPatch,
        fixPatch,
        "desc",
      ).recommendedRoute,
      "private_advisory",
    );
  });

  it("publishes an accepted finding as an issue with title/body, labels, dedup marker, evidence and repro", async () => {
    const calls = [];
    const persisted = [];
    const res = await publishFindingToGithub({
      token: "tok",
      finding: finding(),
      reproPatch,
      fixPatch,
      reportMd: "Fixes chunked decoder boundary advance.",
      baseBranch: "main",
      mode: "issue",
      dedupSearch: true,
      onIssueCreated: async (issue) => persisted.push(issue),
      fetchImpl: async (url, init) => {
        const s = String(url);
        const body = init?.body ? JSON.parse(String(init.body)) : {};
        calls.push({ url: s, method: init?.method ?? "GET", body });
        if (s.includes("/issues?state=all")) return new Response("[]", { status: 200 });
        if (s.endsWith("/issues") && init?.method === "POST") {
          assert.equal(body.title, "Fix chunked CRLF boundary drop");
          assert.ok(body.body.includes("Fixes chunked decoder boundary advance."));
          assert.ok(body.body.includes("cargo test repro"));
          assert.ok(body.body.includes("dedup-key-123"));
          assert.ok(body.body.includes(issueDedupMarker("dedup-key-123")));
          assert.deepEqual(body.labels, ["spock"]);
          return new Response(
            JSON.stringify({ number: 77, html_url: "https://github.com/acme/tiny-http/issues/77" }),
            { status: 201 },
          );
        }
        throw new Error(`unexpected ${s}`);
      },
    });
    assert.equal(res.route, "public_issue");
    assert.equal(res.issueNumber, 77);
    assert.equal(res.issueUrl, "https://github.com/acme/tiny-http/issues/77");
    assert.equal(persisted.length, 1);
    assert.equal(persisted[0].url, res.issueUrl);
    assert.equal(persisted[0].reused, false);
    assert.equal(calls.filter((c) => c.method === "POST").length, 1);
  });

  it("is idempotent for issue publishing: reuses stored URL or existing dedup issue without creating a duplicate", async () => {
    let fetchCalls = 0;
    const stored = await publishFindingToGithub({
      token: "tok",
      finding: finding({ githubIssueUrl: "https://github.com/acme/tiny-http/issues/12" }),
      reproPatch,
      fixPatch,
      reportMd: "desc",
      baseBranch: "main",
      mode: "issue",
      dedupSearch: true,
      fetchImpl: async () => {
        fetchCalls += 1;
        throw new Error("must not call GitHub when githubIssueUrl is stored");
      },
    });
    assert.equal(stored.route, "public_issue");
    assert.equal(stored.issueNumber, 12);
    assert.equal(stored.reusedExisting, true);
    assert.equal(fetchCalls, 0);

    const persisted = [];
    let issueCreates = 0;
    const deduped = await publishFindingToGithub({
      token: "tok",
      finding: finding(),
      reproPatch,
      fixPatch,
      reportMd: "desc",
      baseBranch: "main",
      mode: "issue",
      dedupSearch: true,
      onIssueCreated: async (i) => persisted.push(i),
      fetchImpl: async (url, init) => {
        const s = String(url);
        if (s.includes("/issues?state=all")) {
          return new Response(
            JSON.stringify([
              {
                number: 55,
                html_url: "https://github.com/acme/tiny-http/issues/55",
                body: `${formatGithubIssueBody({ finding: finding(), reportMd: "desc" })}`,
              },
            ]),
            { status: 200 },
          );
        }
        if (s.endsWith("/issues") && init?.method === "POST") {
          issueCreates += 1;
        }
        throw new Error(`unexpected ${s}`);
      },
    });
    assert.equal(deduped.issueNumber, 55);
    assert.equal(deduped.reusedExisting, true);
    assert.equal(issueCreates, 0, "must reuse existing issue found by dedup marker");
    assert.equal(persisted[0].reused, true);
  });

  it("refuses to publish a security finding as a public issue", async () => {
    await assert.rejects(
      () =>
        publishFindingToGithub({
          token: "tok",
          finding: finding({ securityTriage: secTriage }),
          reproPatch,
          fixPatch,
          reportMd: "Auth bypass",
          baseBranch: "main",
          mode: "issue",
        }),
      /hard-blocked by security disclosure gate/i,
    );
  });

  it("retries issue creation without labels when GitHub rejects unknown labels (422)", async () => {
    const bodies = [];
    const issue = await createGithubIssue(
      "tok",
      "acme/tiny-http",
      { title: "t", body: "b", labels: ["spock"] },
      async (_url, init) => {
        const body = init?.body ? JSON.parse(String(init.body)) : {};
        bodies.push(body);
        if (bodies.length === 1) {
          return new Response(JSON.stringify({ message: "Label does not exist" }), { status: 422 });
        }
        return new Response(
          JSON.stringify({ number: 9, html_url: "https://github.com/acme/tiny-http/issues/9" }),
          { status: 201 },
        );
      },
    );
    assert.equal(issue.number, 9);
    assert.equal(bodies.length, 2);
    assert.deepEqual(bodies[0].labels, ["spock"]);
    assert.equal("labels" in bodies[1], false);
  });

  it("handles 422 already-exists idempotently for PR branch and PR creation", async () => {
    const calls = [];
    const pr = await createTwoCommitBranchAndPr("tok", "acme/tiny-http", {
      baseSha: "1".repeat(40),
      baseBranch: "main",
      branchName: "fix/chunked-crlf-drop",
      bugSlug: "chunked-crlf-drop",
      title: "Fix chunked CRLF boundary drop",
      reproPatch,
      fixPatch,
      prBody: "body",
      fetchImpl: async (url, init) => {
        const s = String(url);
        const body = init?.body ? JSON.parse(String(init.body)) : {};
        calls.push(`${init?.method ?? "GET"} ${s}`);
        if (s.includes("/git/commits/1111")) {
          return new Response(JSON.stringify({ sha: "1".repeat(40), tree: { sha: "t0" } }), { status: 200 });
        }
        if (s.includes("/contents/src/chunked.rs")) {
          return new Response("pub fn step(p: usize) -> usize {\n    p + 2\n}\n", { status: 200 });
        }
        if (s.includes("/git/trees/t0?recursive=1") || s.includes("/git/trees/tree_") ) {
          return new Response(JSON.stringify({ tree: [] }), { status: 200 });
        }
        if (s.endsWith("/git/blobs")) return new Response(JSON.stringify({ sha: "b1" }), { status: 201 });
        if (s.endsWith("/git/trees")) return new Response(JSON.stringify({ sha: "t1" }), { status: 201 });
        if (s.endsWith("/git/commits")) return new Response(JSON.stringify({ sha: "c1" }), { status: 201 });
        if (s.endsWith("/git/refs")) {
          return new Response(JSON.stringify({ message: "Reference already exists" }), { status: 422 });
        }
        if (s.includes("/pulls?state=all&head=")) {
          return new Response(
            JSON.stringify([
              {
                number: 31,
                html_url: "https://github.com/acme/tiny-http/pull/31",
                state: "open",
                head: { sha: "existing_sha" },
              },
            ]),
            { status: 200 },
          );
        }
        throw new Error(`unexpected ${init?.method ?? "GET"} ${s}`);
      },
    });
    assert.equal(pr.prNumber, 31);
    assert.equal(pr.prUrl, "https://github.com/acme/tiny-http/pull/31");
    assert.equal(pr.headSha, "existing_sha");
    assert.ok(calls.some((c) => c.includes("/pulls?state=all&head=")));
    assert.equal(calls.filter((c) => c.startsWith("POST ") && c.endsWith("/pulls")).length, 0);
  });

  it("returns existing PR when POST /pulls fails 422 (already exists)", async () => {
    const pr = await createTwoCommitBranchAndPr("tok", "acme/tiny-http", {
      baseSha: "1".repeat(40),
      baseBranch: "main",
      branchName: "fix/chunked-crlf-drop",
      bugSlug: "chunked-crlf-drop",
      title: "Fix",
      reproPatch,
      fixPatch,
      prBody: "body",
      fetchImpl: async (url, init) => {
        const s = String(url);
        if (s.includes("/git/commits/1111")) {
          return new Response(JSON.stringify({ sha: "1".repeat(40), tree: { sha: "t0" } }), { status: 200 });
        }
        if (s.includes("/contents/src/chunked.rs")) {
          return new Response("pub fn step(p: usize) -> usize {\n    p + 2\n}\n", { status: 200 });
        }
        if (s.includes("/git/trees/")) return new Response(JSON.stringify({ tree: [] }), { status: 200 });
        if (s.endsWith("/git/blobs")) return new Response(JSON.stringify({ sha: "b1" }), { status: 201 });
        if (s.endsWith("/git/trees")) return new Response(JSON.stringify({ sha: "t1" }), { status: 201 });
        if (s.endsWith("/git/commits")) return new Response(JSON.stringify({ sha: "c1" }), { status: 201 });
        if (s.endsWith("/git/refs")) return new Response(JSON.stringify({ ref: "refs/heads/fix/x" }), { status: 201 });
        if (s.endsWith("/pulls") && init?.method === "POST") {
          return new Response(JSON.stringify({ message: "A pull request already exists" }), { status: 422 });
        }
        if (s.includes("/pulls?state=all&head=")) {
          return new Response(
            JSON.stringify([
              { number: 32, html_url: "https://github.com/acme/tiny-http/pull/32", state: "open", head: { sha: "sha32" } },
            ]),
            { status: 200 },
          );
        }
        throw new Error(`unexpected ${init?.method ?? "GET"} ${s}`);
      },
    });
    assert.equal(pr.prNumber, 32);
    assert.equal(pr.prUrl, "https://github.com/acme/tiny-http/pull/32");
  });

  it("propagates GitHub 404 and rate-limit errors with status/retry metadata", async () => {
    await assert.rejects(
      () =>
        createGithubIssue("tok", "acme/missing", { title: "t", body: "b" }, async () =>
          new Response("Not Found", { status: 404 }),
        ),
      (err) => err.status === 404 && /failed \(404\)/.test(err.message),
    );
    await assert.rejects(
      () =>
        createGithubIssue("tok", "acme/tiny-http", { title: "t", body: "b" }, async () =>
          new Response("rate limited", { status: 429, headers: { "retry-after": "30" } }),
        ),
      (err) => err.status === 429 && err.retryAfterSec === 30 && /retry-after 30s/.test(err.message),
    );
  });

  it("finds existing dedup issues and branch PRs via exported helpers", async () => {
    const foundIssue = await findExistingIssueByDedupKey("tok", "acme/tiny-http", "dk", async () =>
      new Response(
        JSON.stringify([
          { number: 1, html_url: "u1", body: "unrelated" },
          { number: 2, html_url: "u2", body: `x\n${issueDedupMarker("dk")}\ny` },
        ]),
        { status: 200 },
      ),
    );
    assert.deepEqual(foundIssue, { number: 2, htmlUrl: "u2" });
    const foundPr = await findExistingPullRequestForBranch("tok", "acme/tiny-http", "fix/x", async () =>
      new Response(
        JSON.stringify([
          { number: 3, html_url: "p3", state: "closed", head: { sha: "s3" } },
          { number: 4, html_url: "p4", state: "open", head: { sha: "s4" } },
        ]),
        { status: 200 },
      ),
    );
    assert.deepEqual(foundPr, { prNumber: 4, prUrl: "p4", headSha: "s4" });
  });

  it("keeps public PR eligibility separate from issue eligibility", () => {
    const clean = evaluatePublishEligibility(finding(), reproPatch, fixPatch, "desc");
    assert.equal(clean.allowPublicPr, true);
    assert.equal(clean.allowPublicIssue, true);
    assert.equal(clean.recommendedRoute, "public_pr");
  });
});
