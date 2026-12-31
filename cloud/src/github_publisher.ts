// Fail-Closed GitHub Publishing Gate & Orchestrator:
// - Enforces ALL preconditions before ANY public GitHub write:
//   1. `finding.status === "verified"` (VerifierSandbox passed all gates, zero Spock files in diff)
//   2. `validateTwoCommitPatches(...)` passes (zero workflow edits, zero Spock refs)
//   3. Clef-2 security triage ran cleanly and returned `disclosurePath === "public_pr"`
//   4. Static belt-and-suspenders security check passes (unless explicitly overridden by an operator)
// - Routes `private_advisory` strictly to Private GHSA Draft (NEVER public issue or PR).
// - On App-installed repos: `spock-for-github[bot]` opens optional Issue + 2-commit PR with
//   `Co-Authored-By: Spock Cloud <369865939+SpockCloud@users.noreply.github.com>`.

import {
  createGithubIssue,
  createPrivateGhsaDraft,
  createTwoCommitBranchAndPr,
} from "./github_app.ts";
import {
  SPOCK_CANONICAL_URL,
  formatGithubPrBody,
  inspectPatchSecurityBeltAndSuspenders,
} from "./repo_vetting.ts";
import type { FindingRecord } from "./storage.ts";
import { validateTwoCommitPatches } from "./verifier.ts";

export interface PublishEligibilityResult {
  readonly allowPublicPr: boolean;
  readonly recommendedRoute: "public_pr" | "private_advisory" | "blocked";
  readonly reasons: readonly string[];
}

/**
 * Fail-closed eligibility gate run before EVERY GitHub write operation.
 */
export function evaluatePublishEligibility(
  finding: FindingRecord,
  reproPatch: string,
  fixPatch: string,
  reportMd: string,
): PublishEligibilityResult {
  const reasons: string[] = [];

  const isVerified =
    finding.status === "verified" ||
    (finding.status === "review" && typeof finding.verifiedAt === "number" && finding.verifiedAt > 0);
  if (!isVerified) {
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
    return { allowPublicPr: false, recommendedRoute: "blocked", reasons };
  }

  // Clef-2 security triage MUST have run without error before any public write.
  const triage = finding.securityTriage;
  if (!triage || triage.error) {
    return {
      allowPublicPr: false,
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
      recommendedRoute: "private_advisory",
      reasons: [
        `Clef-2 classified finding as private_advisory (sec=${(triage.securityProbability * 100).toFixed(1)}%, class=${triage.vulnerabilityClass})`,
      ],
    };
  }

  // Static belt-and-suspenders guard on BOTH fix & repro files and patches (honored unless overridden).
  const allTouchedFiles = [...patchCheck.fixFiles, ...patchCheck.reproFiles];
  const staticGuard = inspectPatchSecurityBeltAndSuspenders(
    allTouchedFiles,
    `${fixPatch}\n${reproPatch}`,
    reportMd,
    finding.title,
  );
  if (!staticGuard.allowPublicWrite && !triage.overriddenBy) {
    return {
      allowPublicPr: false,
      recommendedRoute: "private_advisory",
      reasons: staticGuard.reasons,
    };
  }

  return { allowPublicPr: true, recommendedRoute: "public_pr", reasons: [] };
}

export interface PublishFindingResult {
  readonly route: "public_pr" | "private_advisory";
  readonly ghsaId?: string;
  readonly ghsaUrl?: string;
  readonly issueNumber?: number;
  readonly issueUrl?: string;
  readonly prNumber?: number;
  readonly prUrl?: string;
  readonly branchName?: string;
  readonly headSha?: string;
}

/**
 * Publish a verified finding to GitHub using the fail-closed security gate:
 * - `mode === "ghsa"` OR `recommendedRoute === "private_advisory"` -> Private GHSA Draft ONLY.
 * - `mode === "pr"` AND `allowPublicPr === true` -> Optional Issue + exact 2-commit PR.
 */
export async function publishFindingToGithub(opts: {
  readonly token: string;
  readonly finding: FindingRecord;
  readonly reproPatch: string;
  readonly fixPatch: string;
  readonly reportMd: string;
  readonly baseBranch: string;
  readonly mode: "auto" | "pr" | "ghsa";
  readonly openIssueFirst?: boolean;
  readonly draftPr?: boolean;
  readonly portalClaimUrl?: string;
  readonly fetchImpl?: typeof fetch;
}): Promise<PublishFindingResult> {
  // Idempotent retry: an already-published finding (status "pr_opened") must return
  // its existing PR/issue links without re-running the verified-status gate.
  if (opts.mode !== "ghsa" && opts.finding.prUrl) {
    const issueMatch = /\/issues\/(\d+)(?:[/?#]|$)/.exec(opts.finding.githubIssueUrl ?? "");
    const prMatch = /\/pulls\/(\d+)(?:[/?#]|$)/.exec(opts.finding.prUrl);
    const existingPrNumber = opts.finding.githubPrNumber ?? (prMatch ? Number(prMatch[1]) : undefined);
    const existingIssueNumber = issueMatch ? Number(issueMatch[1]) : undefined;
    return {
      route: "public_pr",
      ...(existingIssueNumber ? { issueNumber: existingIssueNumber } : {}),
      ...(opts.finding.githubIssueUrl ? { issueUrl: opts.finding.githubIssueUrl } : {}),
      ...(existingPrNumber ? { prNumber: existingPrNumber } : {}),
      prUrl: opts.finding.prUrl,
      branchName: `fix/${opts.finding.bugSlug.slice(0, 60)}`,
    };
  }

  const elig = evaluatePublishEligibility(
    opts.finding,
    opts.reproPatch,
    opts.fixPatch,
    opts.reportMd,
  );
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
      const m = /\/issues\/(\d+)(?:[/?#]|$)/.exec(opts.finding.githubIssueUrl);
      if (m) issueNumber = Number(m[1]);
    } else {
      const issue = await createGithubIssue(
        opts.token,
        opts.finding.repo,
        {
          title: opts.finding.title,
          body: `${opts.reportMd.trim()}\n\n---\nFound and verified with [Spock](${SPOCK_CANONICAL_URL}).`,
        },
        opts.fetchImpl,
      );
      issueNumber = issue.number;
      issueUrl = issue.htmlUrl;
    }
  }

  const branchName = `fix/${opts.finding.bugSlug.slice(0, 60)}`;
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
