// Fail-Closed GitHub Publishing Gate & Orchestrator:
// - Enforces ALL preconditions before ANY public GitHub write:
//   1. `finding.status === "verified"` (or reviewed with `verifiedAt`) — VerifierSandbox passed all gates
//   2. For PRs: `validateTwoCommitPatches(...)` passes (zero workflow edits, zero Spock refs)
//   3. Clef-2 security triage ran cleanly and returned `disclosurePath === "public_pr"`
//   4. Static belt-and-suspenders security check passes (unless explicitly overridden by an operator)
// - Routes `private_advisory` strictly to Private GHSA Draft (NEVER public issue or PR).
// - Public issues include title/body, labels, dedup marker, evidence and repro command.
// - Public PRs are an exact 2-commit branch (`repro test` -> `minimal fix`) with
//   `Co-Authored-By: Spock Cloud <369865939+SpockCloud@users.noreply.github.com>`.
// - Idempotent: reuses stored issue/PR/GHSA links, searches dedup markers when asked,
//   and handles 422 branch/PR-already-exists by returning the existing PR.

import {
  createGithubIssue,
  createPrivateGhsaDraft,
  createTwoCommitBranchAndPr,
  findExistingIssueByDedupKey,
} from "./github_app.ts";
import {
  SPOCK_CANONICAL_URL,
  formatGithubPrBody,
  inspectPatchSecurityBeltAndSuspenders,
} from "./repo_vetting.ts";
import type { FindingRecord } from "./storage.ts";
import { validateTwoCommitPatches } from "./verifier.ts";

export type PublishMode = "auto" | "issue" | "pr" | "ghsa";
export type PublishRoute = "public_pr" | "public_issue" | "private_advisory";

export interface PublishEligibilityResult {
  readonly allowPublicPr: boolean;
  readonly allowPublicIssue: boolean;
  readonly recommendedRoute: "public_pr" | "public_issue" | "private_advisory" | "blocked";
  readonly reasons: readonly string[];
}

function isVerifiedFinding(finding: FindingRecord): boolean {
  return (
    finding.status === "verified" ||
    (finding.status === "review" && typeof finding.verifiedAt === "number" && finding.verifiedAt > 0)
  );
}

function securityTriageDecision(finding: FindingRecord): PublishEligibilityResult | null {
  // Clef-2 security triage MUST have run without error before any public write.
  const triage = finding.securityTriage;
  if (!triage || triage.error) {
    return {
      allowPublicPr: false,
      allowPublicIssue: false,
      recommendedRoute: "private_advisory",
      reasons: [
        triage?.error
          ? `Clef-2 security triage errored (${triage.error}); failing closed to private_advisory`
          : "Clef-2 security triage has not run yet; failing closed to private_advisory",
      ],
    };
  }
  if (triage.disclosurePath !== "public_pr" || (triage.isSecurityConcern && !triage.overriddenBy)) {
    return {
      allowPublicPr: false,
      allowPublicIssue: false,
      recommendedRoute: "private_advisory",
      reasons: [
        `Clef-2 classified finding as private_advisory (sec=${(triage.securityProbability * 100).toFixed(1)}%, class=${triage.vulnerabilityClass})`,
      ],
    };
  }
  return null;
}

/**
 * Fail-closed eligibility gate run before EVERY public GitHub PR write operation.
 */
export function evaluatePublishEligibility(
  finding: FindingRecord,
  reproPatch: string,
  fixPatch: string,
  reportMd: string,
): PublishEligibilityResult {
  const reasons: string[] = [];

  if (!isVerifiedFinding(finding)) {
    reasons.push(`finding status is '${finding.status}' (must be 'verified' or reviewed with verifiedAt)`);
  }
  const patchCheck = validateTwoCommitPatches(
    reproPatch,
    fixPatch,
    finding.reproCmd,
    finding.suiteCmd,
    finding.lintCmd,
    finding.dstVerifyCmd,
  );
  if (!patchCheck.ok) {
    reasons.push(`2-commit patch policy failed: ${patchCheck.reason}`);
  }
  if (reasons.length > 0 || !patchCheck.ok) {
    return { allowPublicPr: false, allowPublicIssue: false, recommendedRoute: "blocked", reasons };
  }

  const triageBlock = securityTriageDecision(finding);
  if (triageBlock) return triageBlock;

  // Static belt-and-suspenders guard on BOTH fix & repro files and patches (honored unless overridden).
  const allTouchedFiles = [...patchCheck.fixFiles, ...patchCheck.reproFiles];
  const staticGuard = inspectPatchSecurityBeltAndSuspenders(
    allTouchedFiles,
    `${fixPatch}\n${reproPatch}`,
    reportMd,
    finding.title,
  );
  if (!staticGuard.allowPublicWrite && !finding.securityTriage?.overriddenBy) {
    return {
      allowPublicPr: false,
      allowPublicIssue: false,
      recommendedRoute: "private_advisory",
      reasons: staticGuard.reasons,
    };
  }

  return { allowPublicPr: true, allowPublicIssue: true, recommendedRoute: "public_pr", reasons: [] };
}

/**
 * Fail-closed eligibility gate for publishing a verified finding as a public GitHub Issue.
 * Does NOT require the 2-commit fix PR patch policy; still requires verification, clean
 * Clef-2 public_pr triage, a repro command, and the static security guard.
 */
export function evaluateIssuePublishEligibility(
  finding: FindingRecord,
  reproPatch: string,
  fixPatch: string,
  reportMd: string,
): PublishEligibilityResult {
  const reasons: string[] = [];
  if (!isVerifiedFinding(finding)) {
    reasons.push(`finding status is '${finding.status}' (must be 'verified' or reviewed with verifiedAt)`);
  }
  if (typeof finding.reproCmd !== "string" || !finding.reproCmd.trim()) {
    reasons.push("finding has no repro_cmd for issue evidence");
  }
  if (reasons.length > 0) {
    return { allowPublicPr: false, allowPublicIssue: false, recommendedRoute: "blocked", reasons };
  }

  const triageBlock = securityTriageDecision(finding);
  if (triageBlock) return triageBlock;

  const touchedFiles = Array.from(new Set([...(finding.fixFiles ?? []), ...(finding.reproFiles ?? [])]));
  const staticGuard = inspectPatchSecurityBeltAndSuspenders(
    touchedFiles,
    `${fixPatch}\n${reproPatch}`,
    reportMd,
    finding.title,
  );
  if (!staticGuard.allowPublicWrite && !finding.securityTriage?.overriddenBy) {
    return {
      allowPublicPr: false,
      allowPublicIssue: false,
      recommendedRoute: "private_advisory",
      reasons: staticGuard.reasons,
    };
  }

  return { allowPublicPr: false, allowPublicIssue: true, recommendedRoute: "public_issue", reasons: [] };
}

export interface PublishFindingResult {
  readonly route: PublishRoute;
  readonly ghsaId?: string;
  readonly ghsaUrl?: string;
  readonly issueNumber?: number;
  readonly issueUrl?: string;
  readonly prNumber?: number;
  readonly prUrl?: string;
  readonly branchName?: string;
  readonly headSha?: string;
  readonly reusedExisting?: boolean;
}

export function issueDedupMarker(dedupKey: string): string {
  return `<!-- spock-cloud:dedup:${dedupKey} -->`;
}

function parseIssueNumberFromUrl(url: string | undefined): number | undefined {
  if (!url) return undefined;
  const m = /\/issues\/(\d+)(?:[/?#]|$)/.exec(url);
  return m ? Number(m[1]) : undefined;
}

function parsePrNumberFromUrl(url: string | undefined): number | undefined {
  if (!url) return undefined;
  const m = /\/pulls\/(\d+)(?:[/?#]|$)/.exec(url);
  return m ? Number(m[1]) : undefined;
}

/** Format the public GitHub Issue body with evidence, repro command, and dedup marker. */
export function formatGithubIssueBody(opts: {
  readonly finding: FindingRecord;
  readonly reportMd: string;
  readonly dedupKey?: string;
}): string {
  const f = opts.finding;
  const lines: string[] = [];
  lines.push("## Summary");
  lines.push(opts.reportMd.trim() || f.summary || f.title);
  lines.push("");
  lines.push("## Evidence");
  lines.push(`- **Repo**: \`${f.repo}\` @ \`${f.baseSha}\``);
  lines.push(`- **Finding**: \`${f.id}\` (\`${f.bugSlug}\`)`);
  lines.push(`- **Severity**: \`${f.severity}\``);
  lines.push(`- **Dedup key**: \`${opts.dedupKey ?? f.dedupKey}\``);
  if (f.spockSeed !== undefined) {
    lines.push(`- **Discovery**: deterministic simulation testing (seed \`${f.spockSeed}\`)`);
  }
  if (f.reproFiles.length > 0 || f.fixFiles.length > 0) {
    lines.push(
      `- **Files**: repro \`${f.reproFiles.join(", ") || "none"}\`; fix \`${f.fixFiles.join(", ") || "none"}\``,
    );
  }
  lines.push("");
  lines.push("## Reproduce");
  lines.push("```bash");
  lines.push(f.reproCmd.trim());
  if (f.suiteCmd?.trim()) lines.push(f.suiteCmd.trim());
  if (f.lintCmd?.trim()) lines.push(f.lintCmd.trim());
  lines.push("```");
  lines.push("");
  lines.push(
    "Mechanically verified by Spock Cloud: the standalone regression test fails on upstream `HEAD`, the minimal fix passes it plus the existing suite.",
  );
  lines.push("");
  lines.push(issueDedupMarker(opts.dedupKey ?? f.dedupKey));
  lines.push("");
  lines.push(`Found and verified with [Spock](${SPOCK_CANONICAL_URL}).`);
  return lines.join("\n");
}

/**
 * Publish a verified finding to GitHub using the fail-closed security gate:
 * - `mode === "issue"` -> Public Issue ONLY (fail-closed to error if private_advisory).
 * - `mode === "ghsa"` OR `recommendedRoute === "private_advisory"` -> Private GHSA Draft ONLY.
 * - `mode === "pr"` AND `allowPublicPr === true` -> Optional Issue + exact 2-commit PR.
 * - `mode === "auto"` -> PR when allowed, otherwise Private GHSA Draft.
 */
export async function publishFindingToGithub(opts: {
  readonly token: string;
  readonly finding: FindingRecord;
  readonly reproPatch: string;
  readonly fixPatch: string;
  readonly reportMd: string;
  readonly baseBranch: string;
  readonly mode: PublishMode;
  readonly openIssueFirst?: boolean;
  readonly draftPr?: boolean;
  readonly portalClaimUrl?: string;
  readonly labels?: readonly string[];
  /** Search existing repo issues for the dedup marker before creating a new issue. */
  readonly dedupSearch?: boolean;
  /** Invoked as soon as an issue is created/found so callers can persist githubIssueUrl before PR creation. */
  readonly onIssueCreated?: (issue: { number: number; url: string; reused: boolean }) => Promise<void> | void;
  readonly fetchImpl?: typeof fetch;
}): Promise<PublishFindingResult> {
  const branchName = `fix/${opts.finding.bugSlug.slice(0, 60)}`;

  // Idempotent retry checks run BEFORE the verified-status gate because a published
  // finding moves to status "pr_opened" (or keeps its stored GHSA link).
  if (opts.mode !== "ghsa" && opts.finding.prUrl) {
    const existingPrNumber =
      opts.finding.githubPrNumber ?? parsePrNumberFromUrl(opts.finding.prUrl);
    const existingIssueUrl = opts.finding.githubIssueUrl;
    const existingIssueNumber = parseIssueNumberFromUrl(existingIssueUrl);
    return {
      route: opts.mode === "issue" ? "public_issue" : "public_pr",
      ...(existingIssueNumber ? { issueNumber: existingIssueNumber } : {}),
      ...(existingIssueUrl ? { issueUrl: existingIssueUrl } : {}),
      ...(existingPrNumber ? { prNumber: existingPrNumber } : {}),
      ...(opts.mode === "issue" ? {} : { prUrl: opts.finding.prUrl }),
      branchName,
      reusedExisting: true,
    };
  }
  if (opts.mode === "issue" && opts.finding.githubIssueUrl) {
    const existingNumber = parseIssueNumberFromUrl(opts.finding.githubIssueUrl);
    return {
      route: "public_issue",
      ...(existingNumber ? { issueNumber: existingNumber } : {}),
      issueUrl: opts.finding.githubIssueUrl,
      reusedExisting: true,
    };
  }
  if (
    (opts.mode === "ghsa" || opts.mode === "auto") &&
    opts.finding.ghsaId &&
    opts.finding.ghsaUrl
  ) {
    return {
      route: "private_advisory",
      ghsaId: opts.finding.ghsaId,
      ghsaUrl: opts.finding.ghsaUrl,
      reusedExisting: true,
    };
  }

  const elig = evaluatePublishEligibility(
    opts.finding,
    opts.reproPatch,
    opts.fixPatch,
    opts.reportMd,
  );
  const issueElig = evaluateIssuePublishEligibility(
    opts.finding,
    opts.reproPatch,
    opts.fixPatch,
    opts.reportMd,
  );

  // Explicit issue-only publish path (accepted finding -> GitHub Issue, no PR).
  if (opts.mode === "issue") {
    if (issueElig.recommendedRoute === "blocked") {
      throw new Error(`Finding cannot be published as an issue: ${issueElig.reasons.join("; ")}`);
    }
    if (!issueElig.allowPublicIssue) {
      throw new Error(
        `Public issue hard-blocked by security disclosure gate: ${issueElig.reasons.join("; ")}. Use private GHSA instead.`,
      );
    }
    if (opts.dedupSearch) {
      const found = await findExistingIssueByDedupKey(
        opts.token,
        opts.finding.repo,
        opts.finding.dedupKey,
        opts.fetchImpl,
      );
      if (found) {
        await opts.onIssueCreated?.({ number: found.number, url: found.htmlUrl, reused: true });
        return { route: "public_issue", issueNumber: found.number, issueUrl: found.htmlUrl, reusedExisting: true };
      }
    }
    const issue = await createGithubIssue(
      opts.token,
      opts.finding.repo,
      {
        title: opts.finding.title,
        body: formatGithubIssueBody({
          finding: opts.finding,
          reportMd: opts.reportMd,
        }),
        labels: opts.labels ?? ["spock"],
      },
      opts.fetchImpl,
    );
    await opts.onIssueCreated?.({ number: issue.number, url: issue.htmlUrl, reused: false });
    return { route: "public_issue", issueNumber: issue.number, issueUrl: issue.htmlUrl };
  }

  if (elig.recommendedRoute === "blocked") {
    throw new Error(`Finding cannot be published: ${elig.reasons.join("; ")}`);
  }

  const mustBePrivate = opts.mode === "ghsa" || !elig.allowPublicPr;
  if (opts.mode === "pr" && !elig.allowPublicPr) {
    throw new Error(
      `Public PR hard-blocked by security disclosure gate: ${elig.reasons.join("; ")}. Use private GHSA instead.`,
    );
  }

  if (mustBePrivate) {
    if (opts.finding.ghsaId && opts.finding.ghsaUrl) {
      return {
        route: "private_advisory",
        ghsaId: opts.finding.ghsaId,
        ghsaUrl: opts.finding.ghsaUrl,
        reusedExisting: true,
      };
    }
    const sevMap: Record<string, "low" | "medium" | "high" | "critical"> = {
      critical: "critical",
      high: "high",
      medium: "medium",
      low: "low",
    };
    const severity =
      sevMap[opts.finding.securityTriage?.severityLabel ?? ""] ??
      sevMap[opts.finding.severity] ??
      "high";
    const claimNote = opts.portalClaimUrl
      ? `\n\n### Verified Reproducer & Patch\nReview the minimal diff, deterministic reproducer, and read-only verification repository in the Spock Maintainer Portal (GitHub repo-scoped access):\n${opts.portalClaimUrl}\n`
      : "";
    const description = `${opts.reportMd.trim()}${claimNote}\n\n---\nFound and verified with [Spock](${SPOCK_CANONICAL_URL}). Coordinated 90-day disclosure window.`;

    const ghsa = await createPrivateGhsaDraft(
      opts.token,
      opts.finding.repo,
      {
        summary: opts.finding.title,
        description,
        severity,
      },
      opts.fetchImpl,
    );
    return {
      route: "private_advisory",
      ghsaId: ghsa.ghsaId,
      ghsaUrl: ghsa.htmlUrl,
    };
  }

  // Public PR flow (guaranteed Clef-2 public_pr + static security guard clear).
  let issueNumber: number | undefined;
  let issueUrl: string | undefined;
  if (opts.openIssueFirst) {
    if (opts.finding.githubIssueUrl) {
      issueUrl = opts.finding.githubIssueUrl;
      issueNumber = parseIssueNumberFromUrl(opts.finding.githubIssueUrl);
    } else {
      let existingIssue: { number: number; htmlUrl: string } | null = null;
      if (opts.dedupSearch) {
        existingIssue = await findExistingIssueByDedupKey(
          opts.token,
          opts.finding.repo,
          opts.finding.dedupKey,
          opts.fetchImpl,
        );
      }
      if (existingIssue) {
        issueNumber = existingIssue.number;
        issueUrl = existingIssue.htmlUrl;
        await opts.onIssueCreated?.({ number: existingIssue.number, url: existingIssue.htmlUrl, reused: true });
      } else {
        const issue = await createGithubIssue(
          opts.token,
          opts.finding.repo,
          {
            title: opts.finding.title,
            body: formatGithubIssueBody({
              finding: opts.finding,
              reportMd: opts.reportMd,
            }),
            labels: opts.labels ?? ["spock"],
          },
          opts.fetchImpl,
        );
        issueNumber = issue.number;
        issueUrl = issue.htmlUrl;
        await opts.onIssueCreated?.({ number: issue.number, url: issue.htmlUrl, reused: false });
      }
    }
  }

  const prBody = formatGithubPrBody({
    title: opts.finding.title,
    summary: opts.finding.summary || opts.reportMd.slice(0, 1200),
    reproCmd: opts.finding.reproCmd,
    suiteCmd: opts.finding.suiteCmd,
    spockSeed: opts.finding.spockSeed,
    issueNumber,
  });

  const trimmedTitle = opts.finding.title.trim();
  const prTitle = /^fix(?:\([^)]*\))?:/i.test(trimmedTitle) ? trimmedTitle : `fix: ${trimmedTitle}`;

  const pr = await createTwoCommitBranchAndPr(opts.token, opts.finding.repo, {
    baseSha: opts.finding.baseSha,
    baseBranch: opts.baseBranch,
    branchName,
    bugSlug: opts.finding.bugSlug,
    title: prTitle,
    reproPatch: opts.reproPatch,
    fixPatch: opts.fixPatch,
    prBody,
    draft: opts.draftPr !== false,
    fetchImpl: opts.fetchImpl,
  });

  return {
    route: "public_pr",
    ...(issueNumber ? { issueNumber, issueUrl } : {}),
    prNumber: pr.prNumber,
    prUrl: pr.prUrl,
    branchName,
    headSha: pr.headSha,
  };
}
