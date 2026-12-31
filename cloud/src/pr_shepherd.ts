// Automated PR Feedback Loop (`PrShepherdCore`):
// Watches opened PRs (via instant GitHub webhooks on installed repos AND scheduled DO alarm polling
// for external OSS PRs) for actionable automated bot feedback (`chatgpt-codex-connector`,
// `coderabbitai`, `changeset-bot`, CI check-run failures) and human maintainer comments.
//
// Safety guarantees:
// - Never blindly applies bot suggestions: every follow-up patch MUST pass VerifierSandbox
//   re-verification + static security belt-and-suspenders check before pushing.
// - Hard-capped at MAX_SHEPHERD_ITERATIONS (3) automated follow-up rounds per PR.
// - Every follow-up commit includes `Co-Authored-By: Spock Cloud <369865939+SpockCloud@users.noreply.github.com>`.

import type { GithubPrFeedbackSnapshot } from "./github_app.ts";
import { inspectPatchSecurityBeltAndSuspenders } from "./repo_vetting.ts";
import { findSpockReferenceInAddedLines, parseUnifiedDiff } from "./verifier.ts";

export const MAX_SHEPHERD_ITERATIONS = 3;
export const SHEPHERD_MAX_WATCH_MS = 24 * 60 * 60 * 1000;
export const SHEPHERD_FIXING_STALE_MS = 5 * 60 * 1000;
export const SHEPHERD_POLL_SCHEDULE_MS: readonly number[] = [
  2 * 60_000,
  5 * 60_000,
  12 * 60_000,
  30 * 60_000,
  60 * 60_000,
];

const KNOWN_REVIEW_BOTS = new Set([
  "chatgpt-codex-connector[bot]",
  "chatgpt-codex-connector",
  "coderabbitai[bot]",
  "coderabbitai",
  "github-copilot[bot]",
  "copilot-pull-request-reviewer[bot]",
  "sourcery-ai[bot]",
  "cursor[bot]",
]);

const CHANGESET_BOTS = new Set(["changeset-bot[bot]", "changeset-bot"]);

const SELF_AUTHORS = new Set([
  "spock-for-github[bot]",
  "spock-for-github",
  "spockcloud",
  "spock-bot",
]);

const NOISE_COMMENT_RE =
  /^(?:<!--\s*This is an auto-generated comment: summarize by coderabbit\.ai|## Walkthrough|Summary by CodeRabbit|Thank you for your contribution|CLAassistant|All contributors have signed)/i;

export type PrFeedbackKind =
  | "missing_changeset"
  | "bot_code_review"
  | "ci_failure"
  | "maintainer_comment";

export interface ActionablePrFeedbackItem {
  readonly id: string;
  readonly kind: PrFeedbackKind;
  readonly source: string;
  readonly commentId?: number;
  readonly path?: string;
  readonly line?: number | null;
  readonly summary: string;
  readonly diffHunk?: string;
}

export interface PrShepherdState {
  readonly findingId: string;
  readonly repo: string;
  readonly prNumber: number;
  readonly branchName: string;
  readonly headSha: string;
  readonly status: "watching" | "fixing" | "pr_ready" | "needs_human" | "merged" | "closed";
  readonly fixingStartedAt?: number;
  readonly iterations: number;
  readonly pollAttempt: number;
  readonly handledItemIds: readonly string[];
  readonly startedAt: number;
  readonly updatedAt: number;
  readonly lastSummary?: string;
}

export interface PrShepherdAlarmStorage {
  get<T = unknown>(key: string): Promise<T | undefined>;
  put<T = unknown>(key: string, value: T): Promise<void>;
  setAlarm(scheduledTime: number): Promise<void>;
  deleteAlarm(): Promise<void>;
}

export interface PrShepherdDeps {
  readonly storage: PrShepherdAlarmStorage;
  readonly now?: () => number;
  readonly fetchFeedback: (repo: string, prNumber: number) => Promise<GithubPrFeedbackSnapshot>;
  readonly proposeAndVerifyFollowup: (input: {
    readonly state: PrShepherdState;
    readonly items: readonly ActionablePrFeedbackItem[];
    readonly snapshot: GithubPrFeedbackSnapshot;
  }) => Promise<
    | {
        readonly action: "apply_patch";
        readonly patchText: string;
        readonly commitMessage: string;
        readonly replyBody: string;
        readonly replyToCommentId?: number;
      }
    | {
        readonly action: "reply_only";
        readonly replyBody: string;
        readonly replyToCommentId?: number;
      }
    | {
        readonly action: "escalate";
        readonly reason: string;
      }
  >;
  readonly pushCommit: (
    repo: string,
    branchName: string,
    headSha: string,
    patchText: string,
    commitMessage: string,
  ) => Promise<{ commitSha: string }>;
  readonly reply: (
    repo: string,
    prNumber: number,
    body: string,
    replyToCommentId?: number,
  ) => Promise<void>;
  readonly onStateChange?: (state: PrShepherdState) => Promise<void>;
}

function isBotLogin(login: string): boolean {
  const l = login.toLowerCase();
  return l.endsWith("[bot]") || KNOWN_REVIEW_BOTS.has(l) || CHANGESET_BOTS.has(l);
}

/**
 * Filter a raw PR snapshot down to unhandled, genuinely actionable feedback items
 * (ignoring walkthrough boilerplate, self replies, and already-handled comment IDs).
 */
export function classifyPrFeedbackItems(
  snapshot: GithubPrFeedbackSnapshot,
  handledIds: ReadonlySet<string>,
): {
  readonly actionable: ActionablePrFeedbackItem[];
  readonly checksPending: boolean;
  readonly checksAllGreen: boolean;
} {
  const actionable: ActionablePrFeedbackItem[] = [];

  // 0. Pull request reviews (CHANGES_REQUESTED and non-empty COMMENTED reviews).
  for (const r of snapshot.reviews) {
    const author = r.author.toLowerCase();
    if (SELF_AUTHORS.has(author)) continue;
    const itemId = `rv:${r.id}`;
    if (handledIds.has(itemId)) continue;
    const reviewState = (r.state ?? "").toUpperCase();
    const body = (r.body ?? "").trim();
    if (reviewState !== "CHANGES_REQUESTED" && !(reviewState === "COMMENTED" && body.length > 0)) {
      continue;
    }
    if (reviewState === "COMMENTED") {
      if (NOISE_COMMENT_RE.test(body)) continue;
      if (/^(?:lgtm|looks good|nice catch|thanks|👍)[\s!.]*$/i.test(body)) continue;
    }
    const kind: PrFeedbackKind =
      KNOWN_REVIEW_BOTS.has(author) || isBotLogin(author)
        ? "bot_code_review"
        : "maintainer_comment";
    actionable.push({
      id: itemId,
      kind,
      source: r.author,
      summary: (body || "Review requested changes.").slice(0, 1200),
    });
  }

  // 1. Inline code review comments (Codex, CodeRabbit, human maintainers).
  for (const c of snapshot.reviewComments) {
    const author = c.author.toLowerCase();
    if (SELF_AUTHORS.has(author)) continue;
    const itemId = `rc:${c.id}`;
    if (handledIds.has(itemId)) continue;
    const body = c.body.trim();
    if (!body || NOISE_COMMENT_RE.test(body)) continue;

    // Skip trivial positive / nitpick-only acknowledgements.
    if (/^(?:lgtm|looks good|nice catch|thanks|👍)[\s!.]*$/i.test(body)) continue;

    const kind: PrFeedbackKind = KNOWN_REVIEW_BOTS.has(author) || isBotLogin(author)
      ? "bot_code_review"
      : "maintainer_comment";
    actionable.push({
      id: itemId,
      kind,
      source: c.author,
      commentId: c.id,
      path: c.path,
      line: c.line,
      summary: body.slice(0, 1200),
      ...(c.diffHunk ? { diffHunk: c.diffHunk.slice(0, 800) } : {}),
    });
  }

  // 2. Issue comments (`changeset-bot` missing changeset, or direct human maintainer requests).
  for (const c of snapshot.issueComments) {
    const author = c.author.toLowerCase();
    if (SELF_AUTHORS.has(author)) continue;
    const itemId = `ic:${c.id}`;
    if (handledIds.has(itemId)) continue;
    const body = c.body.trim();
    if (!body || NOISE_COMMENT_RE.test(body)) continue;

    if (CHANGESET_BOTS.has(author)) {
      if (/no changeset|missing changeset|changesets.*not found/i.test(body)) {
        actionable.push({
          id: itemId,
          kind: "missing_changeset",
          source: c.author,
          commentId: c.id,
          summary: body.slice(0, 800),
        });
      }
      continue;
    }

    if (!isBotLogin(author) && !/^(?:lgtm|looks good|thanks)[\s!.]*$/i.test(body)) {
      actionable.push({
        id: itemId,
        kind: "maintainer_comment",
        source: c.author,
        commentId: c.id,
        summary: body.slice(0, 1200),
      });
    }
  }

  // 3. Check runs (GitHub Actions CI failures vs pending vs all green).
  let checksPending = false;
  let hasFailedCheck = false;
  for (const cr of snapshot.checkRuns) {
    if (cr.status !== "completed") {
      checksPending = true;
      continue;
    }
    const concl = (cr.conclusion ?? "").toLowerCase();
    if (concl === "failure" || concl === "timed_out" || concl === "action_required") {
      hasFailedCheck = true;
      const itemId = `cr:${snapshot.headSha.slice(0, 12)}:${cr.name}`;
      if (!handledIds.has(itemId)) {
        actionable.push({
          id: itemId,
          kind: "ci_failure",
          source: `ci:${cr.name}`,
          summary: `${cr.name} failed (${concl}): ${cr.outputTitle || cr.outputSummary || cr.htmlUrl}`.slice(
            0,
            1000,
          ),
        });
      }
    }
  }

  return {
    actionable,
    checksPending,
    checksAllGreen: !checksPending && !hasFailedCheck && snapshot.checkRuns.length > 0,
  };
}

export class PrShepherdCore {
  private readonly deps: PrShepherdDeps;
  private readonly now: () => number;
  private stepInFlight = false;

  constructor(deps: PrShepherdDeps) {
    this.deps = deps;
    this.now = deps.now ?? (() => Date.now());
  }

  async getState(): Promise<PrShepherdState | null> {
    return (await this.deps.storage.get<PrShepherdState>("state")) ?? null;
  }

  private async save(state: PrShepherdState): Promise<PrShepherdState> {
    await this.deps.storage.put("state", state);
    if (this.deps.onStateChange) {
      try {
        await this.deps.onStateChange(state);
      } catch {
        // Best-effort KeystoneDB mirror: never skip alarm scheduling on transient storage failures.
      }
    }
    return state;
  }

  private nextPollDelayMs(attempt: number): number {
    const idx = Math.min(SHEPHERD_POLL_SCHEDULE_MS.length - 1, Math.max(0, attempt));
    return SHEPHERD_POLL_SCHEDULE_MS[idx];
  }

  async start(input: {
    readonly findingId: string;
    readonly repo: string;
    readonly prNumber: number;
    readonly branchName: string;
    readonly headSha: string;
  }): Promise<PrShepherdState> {
    const t = this.now();
    const state: PrShepherdState = {
      findingId: input.findingId,
      repo: input.repo,
      prNumber: input.prNumber,
      branchName: input.branchName,
      headSha: input.headSha,
      status: "watching",
      iterations: 0,
      pollAttempt: 0,
      handledItemIds: [],
      startedAt: t,
      updatedAt: t,
      lastSummary: "Watching PR for automated bot reviews and CI checks.",
    };
    await this.save(state);
    await this.deps.storage.setAlarm(t + this.nextPollDelayMs(0));
    return state;
  }

  /** Run one feedback inspection + bounded auto-fix pass (invoked by webhook OR alarm). */
  async step(reason = "poll"): Promise<PrShepherdState | null> {
    if (this.stepInFlight) {
      return this.getState();
    }
    this.stepInFlight = true;
    try {
      return await this.runStepSerialized(reason);
    } finally {
      this.stepInFlight = false;
    }
  }

  private async runStepSerialized(reason: string): Promise<PrShepherdState | null> {
    let state = await this.getState();
    if (!state) return null;
    if (state.status === "merged" || state.status === "closed" || state.status === "needs_human") {
      await this.deps.storage.deleteAlarm();
      return state;
    }

    const t = this.now();
    // Persistent "fixing" lock prevents overlapping webhook/alarm runs across isolate restarts,
    // with automatic stale-lock recovery after SHEPHERD_FIXING_STALE_MS.
    if (state.status === "fixing") {
      const lockStartedAt = state.fixingStartedAt ?? state.updatedAt;
      const lockAge = t - lockStartedAt;
      if (lockAge < SHEPHERD_FIXING_STALE_MS) {
        await this.deps.storage.setAlarm(lockStartedAt + SHEPHERD_FIXING_STALE_MS + 1_000);
        return state;
      }
      state = {
        ...state,
        status: "watching",
        fixingStartedAt: undefined,
        updatedAt: t,
        lastSummary: "Recovered stale fixing lock; resuming PR watch.",
      };
      await this.save(state);
    }

    if (t - state.startedAt > SHEPHERD_MAX_WATCH_MS) {
      await this.deps.storage.deleteAlarm();
      return this.save({
        ...state,
        status: "pr_ready",
        fixingStartedAt: undefined,
        updatedAt: t,
        lastSummary: "24h automated watch window completed.",
      });
    }

    let snapshot: GithubPrFeedbackSnapshot;
    try {
      snapshot = await this.deps.fetchFeedback(state.repo, state.prNumber);
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      const nextAttempt = state.pollAttempt + 1;
      await this.deps.storage.setAlarm(t + this.nextPollDelayMs(nextAttempt));
      return this.save({
        ...state,
        status: "watching",
        fixingStartedAt: undefined,
        pollAttempt: nextAttempt,
        updatedAt: t,
        lastSummary: `Transient feedback fetch error (retrying): ${msg.slice(0, 200)}`,
      });
    }

    if (snapshot.merged) {
      await this.deps.storage.deleteAlarm();
      return this.save({
        ...state,
        status: "merged",
        fixingStartedAt: undefined,
        headSha: snapshot.headSha,
        updatedAt: t,
        lastSummary: "PR merged.",
      });
    }
    if (snapshot.prState === "closed") {
      await this.deps.storage.deleteAlarm();
      return this.save({
        ...state,
        status: "closed",
        fixingStartedAt: undefined,
        headSha: snapshot.headSha,
        updatedAt: t,
        lastSummary: "PR closed.",
      });
    }

    const handled = new Set(state.handledItemIds);
    const { actionable, checksPending, checksAllGreen } = classifyPrFeedbackItems(snapshot, handled);

    if (actionable.length === 0) {
      if (checksAllGreen && state.pollAttempt >= 1) {
        await this.deps.storage.deleteAlarm();
        return this.save({
          ...state,
          status: "pr_ready",
          fixingStartedAt: undefined,
          headSha: snapshot.headSha,
          updatedAt: t,
          lastSummary: `All ${snapshot.checkRuns.length} CI checks green; zero unresolved bot comments (${reason}).`,
        });
      }
      const nextAttempt = state.pollAttempt + 1;
      await this.deps.storage.setAlarm(t + this.nextPollDelayMs(nextAttempt));
      return this.save({
        ...state,
        status: "watching",
        fixingStartedAt: undefined,
        headSha: snapshot.headSha,
        pollAttempt: nextAttempt,
        updatedAt: t,
        lastSummary: checksPending
          ? "Waiting for CI checks / review bots to finish."
          : "No actionable feedback yet; continuing watch.",
      });
    }

    // Hard iteration cap: escalate to operator instead of looping indefinitely.
    if (state.iterations >= MAX_SHEPHERD_ITERATIONS) {
      await this.deps.storage.deleteAlarm();
      return this.save({
        ...state,
        status: "needs_human",
        fixingStartedAt: undefined,
        headSha: snapshot.headSha,
        updatedAt: t,
        lastSummary: `Reached max ${MAX_SHEPHERD_ITERATIONS} automated follow-up rounds with ${actionable.length} new feedback item(s); escalated to operator.`,
      });
    }

    // ALWAYS pause for human review whenever a human maintainer commented/requested changes,
    // regardless of whether bots also commented in the same snapshot.
    const humanComments = actionable.filter((i) => i.kind === "maintainer_comment");
    if (humanComments.length > 0) {
      await this.deps.storage.deleteAlarm();
      return this.save({
        ...state,
        status: "needs_human",
        fixingStartedAt: undefined,
        headSha: snapshot.headSha,
        updatedAt: t,
        lastSummary: `Maintainer ${humanComments[0].source} commented; paused automated loop for human review.`,
      });
    }

    // Acquire persistent "fixing" lock before proposing/verifying/pushing and arm a recovery
    // alarm so DO eviction/crash mid-fix cannot permanently wedge the shepherd.
    state = await this.save({
      ...state,
      status: "fixing",
      fixingStartedAt: t,
      headSha: snapshot.headSha,
      updatedAt: t,
    });
    await this.deps.storage.setAlarm(t + SHEPHERD_FIXING_STALE_MS + 1_000);

    const targetItems = actionable;
    let outcome: Awaited<ReturnType<PrShepherdDeps["proposeAndVerifyFollowup"]>>;
    try {
      outcome = await this.deps.proposeAndVerifyFollowup({
        state,
        items: targetItems,
        snapshot,
      });
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      const nextAttempt = state.pollAttempt + 1;
      await this.deps.storage.setAlarm(this.now() + this.nextPollDelayMs(nextAttempt));
      return this.save({
        ...state,
        status: "watching",
        fixingStartedAt: undefined,
        pollAttempt: nextAttempt,
        updatedAt: this.now(),
        lastSummary: `Follow-up proposal error (will retry): ${msg.slice(0, 200)}`,
      });
    }

    const nextHandled = Array.from(new Set([...state.handledItemIds, ...targetItems.map((i) => i.id)]));

    if (outcome.action === "escalate") {
      await this.deps.storage.deleteAlarm();
      return this.save({
        ...state,
        status: "needs_human",
        fixingStartedAt: undefined,
        headSha: snapshot.headSha,
        handledItemIds: nextHandled,
        updatedAt: this.now(),
        lastSummary: `Escalated: ${outcome.reason}`,
      });
    }

    if (outcome.action === "reply_only") {
      const nextAttempt = state.pollAttempt + 1;
      const saved = await this.save({
        ...state,
        status: "watching",
        fixingStartedAt: undefined,
        headSha: snapshot.headSha,
        iterations: state.iterations + 1,
        pollAttempt: nextAttempt,
        handledItemIds: nextHandled,
        updatedAt: this.now(),
        lastSummary: `Replied to ${targetItems[0].source} without modifying code.`,
      });
      await this.deps.storage.setAlarm(this.now() + this.nextPollDelayMs(nextAttempt));
      try {
        await this.deps.reply(state.repo, state.prNumber, outcome.replyBody, outcome.replyToCommentId);
      } catch {
        // Best-effort reply; state already persisted to avoid retry storms.
      }
      return saved;
    }

    // Full patch policy + security belt-and-suspenders check before pushing ANY follow-up patch!
    const parsedFollowup = parseUnifiedDiff(outcome.patchText);
    const patchPolicyViolations: string[] = [];
    if (parsedFollowup.invalidPath) {
      patchPolicyViolations.push(`disallowed path: ${parsedFollowup.invalidPath}`);
    }
    if (parsedFollowup.hasSymlinkMode) {
      patchPolicyViolations.push("symlink mode 120000 is forbidden");
    }
    if (parsedFollowup.hasBinaryPatch) {
      patchPolicyViolations.push("binary patches are forbidden");
    }
    if (parsedFollowup.files.length === 0) {
      patchPolicyViolations.push("follow-up patch touched no files");
    }
    const spockRef = findSpockReferenceInAddedLines(parsedFollowup.addedLines);
    if (spockRef) {
      patchPolicyViolations.push(`Spock reference forbidden in PR diff: ${spockRef}`);
    }
    const secCheck = inspectPatchSecurityBeltAndSuspenders(
      parsedFollowup.files,
      outcome.patchText,
      outcome.replyBody,
      outcome.commitMessage,
    );
    if (!secCheck.allowPublicWrite) {
      patchPolicyViolations.push(...secCheck.reasons);
    }
    if (patchPolicyViolations.length > 0) {
      await this.deps.storage.deleteAlarm();
      return this.save({
        ...state,
        status: "needs_human",
        fixingStartedAt: undefined,
        headSha: snapshot.headSha,
        handledItemIds: nextHandled,
        updatedAt: this.now(),
        lastSummary: `Blocked follow-up push (patch/security policy): ${patchPolicyViolations.join("; ")}`,
      });
    }

    let pushed: { commitSha: string };
    try {
      pushed = await this.deps.pushCommit(
        state.repo,
        state.branchName,
        snapshot.headSha,
        outcome.patchText,
        outcome.commitMessage,
      );
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      const nextAttempt = state.pollAttempt + 1;
      await this.deps.storage.setAlarm(this.now() + this.nextPollDelayMs(nextAttempt));
      return this.save({
        ...state,
        status: "watching",
        fixingStartedAt: undefined,
        pollAttempt: nextAttempt,
        updatedAt: this.now(),
        lastSummary: `Follow-up push failed (will retry): ${msg.slice(0, 200)}`,
      });
    }

    // Persist headSha, iterations, and handledItemIds IMMEDIATELY after pushCommit succeeds!
    const afterPush = await this.save({
      ...state,
      status: "watching",
      fixingStartedAt: undefined,
      headSha: pushed.commitSha,
      iterations: state.iterations + 1,
      pollAttempt: 0,
      handledItemIds: nextHandled,
      updatedAt: this.now(),
      lastSummary: `Pushed verified follow-up ${pushed.commitSha.slice(0, 12)} addressing ${targetItems.map((i) => i.source).join(", ")}.`,
    });
    await this.deps.storage.setAlarm(this.now() + this.nextPollDelayMs(0));

    // Run reply() best-effort so a comment API failure NEVER causes duplicate-push storms.
    try {
      await this.deps.reply(
        state.repo,
        state.prNumber,
        `${outcome.replyBody}\n\nVerified in commit \`${pushed.commitSha.slice(0, 12)}\`.`,
        outcome.replyToCommentId,
      );
    } catch {
      // Non-fatal: commit is already pushed and recorded.
    }

    return afterPush;
  }
}
