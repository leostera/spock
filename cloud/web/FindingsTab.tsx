import { Banner, Button, ClipboardText, Empty, Loader } from "@cloudflare/kumo";
import {
  BugIcon,
  CheckCircleIcon,
  CheckIcon,
  ClockIcon,
  CopyIcon,
  FileTextIcon,
  GitDiffIcon,
  GitMergeIcon,
  MinusCircleIcon,
  PlayIcon,
  ShieldCheckIcon,
  ShieldWarningIcon,
  TerminalWindowIcon,
  UserIcon,
  XCircleIcon,
  XIcon,
} from "@phosphor-icons/react";
import { useEffect, useMemo, useState } from "react";
import { DiffViewer, diffStats } from "./DiffViewer.tsx";
import { GITHUB_HOSTS, safeHttpsUrl } from "./helpers.ts";
import { LangIcon } from "./LangIcon.tsx";
import { MarkdownView } from "./MarkdownView.tsx";
import { SpockSelect } from "./SpockSelect.tsx";
import type { FindingDetailResponse, FindingRecord, FindingStatus } from "./types.ts";

type DetailTab = "report" | "diff" | "log";
type DiffSubTab = "both" | "repro" | "fix";

function formatAgo(ts: number): string {
  const sec = Math.max(0, Math.floor((Date.now() - ts) / 1000));
  if (sec < 60) return `${sec}s`;
  if (sec < 3600) return `${Math.floor(sec / 60)}m`;
  if (sec < 86400) return `${Math.floor(sec / 3600)}h`;
  return `${Math.floor(sec / 86400)}d`;
}

function shortActor(v?: string | null): string {
  if (!v) return "";
  const at = v.indexOf("@");
  return at > 0 ? v.slice(0, at) : v;
}

function tagClass(tag: string): string {
  switch (tag) {
    case "security":
      return "bg-rose-50 text-rose-700 border-rose-200 dark:bg-rose-950/40 dark:text-rose-300 dark:border-rose-800/60";
    case "safety":
      return "bg-amber-50 text-amber-800 border-amber-200 dark:bg-amber-950/40 dark:text-amber-300 dark:border-amber-800/60";
    case "concurrency":
    case "protocol":
      return "bg-sky-50 text-sky-800 border-sky-200 dark:bg-sky-950/40 dark:text-sky-300 dark:border-sky-800/60";
    case "performance":
      return "bg-violet-50 text-violet-800 border-violet-200 dark:bg-violet-950/40 dark:text-violet-300 dark:border-violet-800/60";
    default:
      return "bg-[var(--spock-paper)] text-[var(--spock-ink-2)] border-[var(--spock-hair)]";
  }
}

function statusLabel(status: FindingStatus): string {
  return status === "pending_verify" ? "pending" : status.replace("_", " ");
}

function FindingStatusIcon({
  status,
  size = 13,
}: {
  status: FindingStatus;
  size?: number;
}) {
  const label = statusLabel(status);
  switch (status) {
    case "verified":
      return (
        <span
          title="Verified"
          aria-label="Verified"
          className="inline-flex items-center justify-center text-emerald-600 dark:text-emerald-400 shrink-0"
        >
          <CheckIcon size={size} weight="bold" />
        </span>
      );
    case "merged":
      return (
        <span
          title="Merged"
          aria-label="Merged"
          className="inline-flex items-center justify-center text-emerald-600 dark:text-emerald-400 shrink-0"
        >
          <GitMergeIcon size={size} weight="bold" />
        </span>
      );
    case "rejected":
      return (
        <span
          title="Rejected"
          aria-label="Rejected"
          className="inline-flex items-center justify-center text-rose-600 dark:text-rose-400 shrink-0"
        >
          <XIcon size={size} weight="bold" />
        </span>
      );
    case "review":
    case "pr_opened":
      return (
        <span
          title={label}
          aria-label={label}
          className="inline-flex items-center justify-center text-[var(--spock-teal)] shrink-0"
        >
          <CheckCircleIcon size={size} weight="fill" />
        </span>
      );
    case "verifying":
      return (
        <span title="Verifying" aria-label="Verifying" className="inline-flex items-center shrink-0">
          <Loader size="sm" />
        </span>
      );
    case "pending_verify":
      return (
        <span
          title="Pending verification"
          aria-label="Pending verification"
          className="inline-flex items-center justify-center text-amber-500 shrink-0"
        >
          <ClockIcon size={size} weight="bold" />
        </span>
      );
    case "dismissed":
    default:
      return (
        <span
          title={label}
          aria-label={label}
          className="inline-flex items-center justify-center text-[var(--spock-ink-3)] shrink-0"
        >
          <MinusCircleIcon size={size} />
        </span>
      );
  }
}

function PriorityBadge({ severity }: { severity: FindingRecord["severity"] }) {
  const cfg =
    severity === "critical"
      ? {
          code: "P0",
          cls: "bg-rose-500/12 text-rose-700 dark:text-rose-300 border-rose-500/30",
        }
      : severity === "high"
        ? {
            code: "P1",
            cls: "bg-orange-500/12 text-orange-700 dark:text-orange-300 border-orange-500/30",
          }
        : severity === "medium"
          ? {
              code: "P2",
              cls: "bg-amber-500/10 text-amber-700 dark:text-amber-300 border-amber-500/30",
            }
          : {
              code: "P3",
              cls: "bg-zinc-500/10 text-zinc-600 dark:text-zinc-400 border-zinc-500/20",
            };
  return (
    <span
      title={`${cfg.code} · ${severity}`}
      className={`inline-flex items-center justify-center px-1.5 py-[1px] rounded border text-[10px] font-mono font-semibold leading-tight tracking-tight shrink-0 ${cfg.cls}`}
    >
      {cfg.code}
    </span>
  );
}

function VerifierLogView({ log }: { log: string }) {
  const [copied, setCopied] = useState(false);
  if (!log.trim()) {
    return (
      <div className="py-10 text-center text-xs font-mono text-[var(--spock-ink-3)]">
        No verifier log yet. Run Verify to execute the 2-commit check.
      </div>
    );
  }
  const lines = log.replace(/\r\n/g, "\n").split("\n");
  return (
    <div className="rounded-md border border-[var(--spock-hair)] bg-[var(--spock-code-bg)] overflow-hidden">
      <div className="h-8 px-3 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] flex items-center justify-between text-[11px] font-mono text-[var(--spock-ink-2)]">
        <span className="inline-flex items-center gap-1.5 font-medium">
          <TerminalWindowIcon size={13} className="text-[var(--spock-ink-3)]" />
          verifier.log
          <span className="text-[var(--spock-ink-3)] font-normal">· {lines.length} lines</span>
        </span>
        <button
          type="button"
          onClick={() => {
            void navigator.clipboard.writeText(log).then(() => {
              setCopied(true);
              setTimeout(() => setCopied(false), 1500);
            });
          }}
          className="inline-flex items-center gap-1 px-1.5 py-0.5 rounded hover:bg-[var(--spock-sidebar-hover)] text-[var(--spock-ink-2)] transition-colors"
        >
          {copied ? <CheckIcon size={12} className="text-emerald-600" /> : <CopyIcon size={12} />}
          <span>{copied ? "Copied" : "Copy"}</span>
        </button>
      </div>
      <div className="overflow-x-auto p-3 font-mono text-[12px] leading-[1.55]">
        {lines.map((line, i) => {
          const isSection = line.startsWith("===") && line.endsWith("===");
          const isPass = /\b(PASSED|PASS|passed|ok)\b/.test(line) && !/\b(FAIL|FAILED|error)\b/.test(line);
          const isFail = /\b(FAILED|ERROR|REJECTED|AssertionError|AttributeError|Traceback)\b/.test(line);
          const cls = isSection
            ? "text-[var(--spock-teal)] font-semibold pt-2 first:pt-0"
            : isFail
              ? "text-rose-700 dark:text-rose-400"
              : isPass
                ? "text-emerald-700 dark:text-emerald-400"
                : "text-[var(--spock-ink)]";
          return (
            <div key={i} className={`whitespace-pre-wrap break-words ${cls}`}>
              {line || "\u00A0"}
            </div>
          );
        })}
      </div>
    </div>
  );
}

const STATUS_OPTIONS: readonly { value: string; label: string }[] = [
  { value: "all", label: "All statuses" },
  { value: "verified", label: "Verified" },
  { value: "review", label: "Review" },
  { value: "pending_verify", label: "Pending" },
  { value: "rejected", label: "Rejected" },
  { value: "dismissed", label: "Dismissed" },
];

export function FindingsTab({
  findings,
  selectedId,
  onSelectId,
  onFindingUpdated,
}: {
  findings: FindingRecord[];
  selectedId: string | null;
  onSelectId: (id: string) => void;
  onFindingUpdated: (f: FindingRecord) => void;
}) {
  const [filterStatus, setFilterStatus] = useState<string>("all");
  const [repoQuery, setRepoQuery] = useState("");
  const [detail, setDetail] = useState<FindingDetailResponse | null>(null);
  const [loadingDetail, setLoadingDetail] = useState(false);
  const [busy, setBusy] = useState(false);
  const [publishBusy, setPublishBusy] = useState(false);
  const [actionError, setActionError] = useState<string | null>(null);

  const [detailTab, setDetailTab] = useState<DetailTab>("report");
  const [diffSubTab, setDiffSubTab] = useState<DiffSubTab>("both");

  const [promptBusy, setPromptBusy] = useState(false);
  const [promptCopied, setPromptCopied] = useState(false);
  const [promptNotice, setPromptNotice] = useState<string | null>(null);
  const [triageBusy, setTriageBusy] = useState(false);
  const [batchProgress, setBatchProgress] = useState<{ done: number; total: number; label: string } | null>(null);
  const [editingAttr, setEditingAttr] = useState(false);
  const [attrDraft, setAttrDraft] = useState("");

  const counts = useMemo(() => {
    const map: Record<string, number> = { all: findings.length };
    for (const f of findings) map[f.status] = (map[f.status] ?? 0) + 1;
    return map;
  }, [findings]);

  const pendingToVerify = useMemo(
    () =>
      findings.filter(
        (f) =>
          (f.status === "pending_verify" || f.status === "verifying") &&
          (Boolean(f.repoArtifactHash) || f.visibility === "public"),
      ),
    [findings],
  );
  const untriagedFindings = useMemo(
    () =>
      findings.filter(
        (f) =>
          f.status !== "dismissed" &&
          f.status !== "rejected" &&
          (!f.securityTriage || Boolean(f.securityTriage.error)),
      ),
    [findings],
  );
  const allTriageableFindings = useMemo(
    () => findings.filter((f) => f.status !== "dismissed" && f.status !== "rejected"),
    [findings],
  );
  const pendingPrivateNoTarCount = useMemo(
    () =>
      findings.filter(
        (f) =>
          (f.status === "pending_verify" || f.status === "verifying") &&
          f.visibility === "private" &&
          !f.repoArtifactHash,
      ).length,
    [findings],
  );
  const pendingCount = pendingToVerify.length + untriagedFindings.length;

  const filtered = useMemo(() => {
    const q = repoQuery.trim().toLowerCase();
    return findings.filter((f) => {
      if (filterStatus !== "all" && f.status !== filterStatus) return false;
      if (
        q &&
        !f.repo.toLowerCase().includes(q) &&
        !f.title.toLowerCase().includes(q) &&
        !f.bugSlug.toLowerCase().includes(q) &&
        !(f.attributedTo ?? f.user).toLowerCase().includes(q) &&
        !(f.tags ?? f.securityTriage?.tags ?? []).some((t) => t.toLowerCase().includes(q)) &&
        !(q === "advisory" && f.securityTriage?.disclosurePath === "private_advisory")
      ) {
        return false;
      }
      return true;
    });
  }, [findings, filterStatus, repoQuery]);

  const selected = useMemo(
    () => filtered.find((f) => f.id === selectedId) ?? filtered[0] ?? null,
    [filtered, selectedId],
  );

  useEffect(() => {
    if (selected && selected.id !== selectedId) {
      onSelectId(selected.id);
    }
  }, [selected, selectedId, onSelectId]);

  useEffect(() => {
    setPromptCopied(false);
    setPromptNotice(null);
    setActionError(null);
    setEditingAttr(false);
  }, [selected?.id]);

  useEffect(() => {
    if (!selected) {
      setDetail(null);
      return;
    }
    let cancelled = false;
    setLoadingDetail(true);
    setActionError(null);
    fetch(`/api/findings/${encodeURIComponent(selected.id)}`)
      .then((res) =>
        res.ok
          ? (res.json() as Promise<FindingDetailResponse>)
          : Promise.reject(new Error(`HTTP ${res.status}`)),
      )
      .then((data) => {
        if (!cancelled) setDetail(data);
      })
      .catch((err) => {
        if (!cancelled) setActionError(err instanceof Error ? err.message : String(err));
      })
      .finally(() => {
        if (!cancelled) setLoadingDetail(false);
      });
    return () => {
      cancelled = true;
    };
  }, [selected?.id, selected?.updatedAt]);

  async function triage(id: string, status: FindingStatus) {
    setBusy(true);
    setActionError(null);
    try {
      const res = await fetch(`/api/findings/${encodeURIComponent(id)}`, {
        method: "PATCH",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ status }),
      });
      const json = (await res.json()) as { finding?: FindingRecord; error?: string };
      if (!res.ok || !json.finding) throw new Error(json.error ?? `HTTP ${res.status}`);
      onFindingUpdated(json.finding);
      if (detail && detail.finding.id === id) {
        setDetail({ ...detail, finding: json.finding });
      }
    } catch (err) {
      setActionError(err instanceof Error ? err.message : String(err));
    } finally {
      setBusy(false);
    }
  }

  async function publishToGithub(finding: FindingRecord, mode: "issue" | "pr" | "ghsa") {
    setPublishBusy(true);
    setActionError(null);
    setPromptNotice(null);
    try {
      const res = await fetch(`/api/findings/${encodeURIComponent(finding.id)}/publish`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ mode, draft: true }),
      });
      const json = (await res.json()) as {
        finding?: FindingRecord;
        published?: {
          route?: string;
          issueUrl?: string;
          issueNumber?: number;
          prUrl?: string;
          ghsaId?: string;
          ghsaUrl?: string;
        };
        error?: string;
      };
      if (!res.ok || !json.finding) throw new Error(json.error ?? `HTTP ${res.status}`);
      onFindingUpdated(json.finding);
      if (detail && detail.finding.id === finding.id) {
        setDetail({ ...detail, finding: json.finding });
      }
      setPromptNotice(
        json.published?.ghsaId
          ? `Created Private GHSA Draft ${json.published.ghsaId}`
          : json.published?.prUrl
            ? `Opened Draft PR: ${json.published.prUrl}`
            : json.published?.issueUrl
              ? `Published GitHub Issue: ${json.published.issueUrl}`
              : "Published to GitHub.",
      );
    } catch (err) {
      setActionError(err instanceof Error ? err.message : String(err));
    } finally {
      setPublishBusy(false);
    }
  }

  async function runVerify(id: string) {
    setBusy(true);
    setActionError(null);
    try {
      const res = await fetch(`/api/findings/${encodeURIComponent(id)}/verify`, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({}),
      });
      const json = (await res.json()) as {
        finding?: FindingRecord;
        verifier_log?: string;
        error?: string;
      };
      if (!res.ok || !json.finding) throw new Error(json.error ?? `HTTP ${res.status}`);
      onFindingUpdated(json.finding);
      if (detail && detail.finding.id === id) {
        setDetail({
          ...detail,
          finding: json.finding,
          verifier_log: json.verifier_log ?? detail.verifier_log,
        });
      }
    } catch (err) {
      setActionError(err instanceof Error ? err.message : String(err));
    } finally {
      setBusy(false);
    }
  }

  async function runBatchPending(retriageAll = false) {
    if (batchProgress) return;
    setActionError(null);
    setPromptNotice(null);
    const verifyQueue = retriageAll ? [] : [...pendingToVerify];
    const triageQueue = retriageAll ? [...allTriageableFindings] : [...untriagedFindings];
    const total = verifyQueue.length + triageQueue.length;
    if (total === 0) return;

    let done = 0;
    let verified = 0;
    let rejected = 0;
    let triaged = 0;
    let failed = 0;

    setBatchProgress({
      done: 0,
      total,
      label: retriageAll ? "Re-triaging" : "Processing",
    });

    try {
      for (const f of verifyQueue) {
        try {
          const res = await fetch(`/api/findings/${encodeURIComponent(f.id)}/verify`, {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({}),
          });
          const json = (await res.json()) as { finding?: FindingRecord; verified?: boolean };
          if (res.ok && json.finding) {
            onFindingUpdated(json.finding);
            if (json.verified || json.finding.status === "verified") verified += 1;
            else rejected += 1;
          } else {
            failed += 1;
          }
        } catch {
          failed += 1;
        }
        done += 1;
        setBatchProgress({ done, total, label: "Processing" });
      }

      for (const f of triageQueue) {
        try {
          const res = await fetch(`/api/findings/${encodeURIComponent(f.id)}/triage`, {
            method: "POST",
            headers: { "content-type": "application/json" },
          });
          const json = (await res.json()) as { finding?: FindingRecord };
          if (res.ok && json.finding) {
            onFindingUpdated(json.finding);
            triaged += 1;
          } else {
            failed += 1;
          }
        } catch {
          failed += 1;
        }
        done += 1;
        setBatchProgress({
          done,
          total,
          label: retriageAll ? "Re-triaging" : "Processing",
        });
      }

      const parts: string[] = [];
      if (verified > 0) parts.push(`${verified} verified`);
      if (rejected > 0) parts.push(`${rejected} rejected`);
      if (triaged > 0) parts.push(`${triaged} triaged`);
      if (failed > 0) parts.push(`${failed} failed`);
      setPromptNotice(`Batch complete: ${parts.join(", ") || "0 updated"}`);
    } finally {
      setBatchProgress(null);
    }
  }

  async function runClefTriage(id: string) {
    setTriageBusy(true);
    setActionError(null);
    try {
      const res = await fetch(`/api/findings/${encodeURIComponent(id)}/triage`, {
        method: "POST",
        headers: { "content-type": "application/json" },
      });
      const json = (await res.json()) as { finding?: FindingRecord; error?: string };
      if (!res.ok || !json.finding) throw new Error(json.error ?? `HTTP ${res.status}`);
      onFindingUpdated(json.finding);
      if (detail && detail.finding.id === id) {
        setDetail({ ...detail, finding: json.finding });
      }
    } catch (err) {
      setActionError(err instanceof Error ? err.message : String(err));
    } finally {
      setTriageBusy(false);
    }
  }

  async function patchFinding(
    id: string,
    payload: { attributed_to?: string; disclosure_path?: "private_advisory" | "public_pr" },
  ) {
    setBusy(true);
    setActionError(null);
    try {
      const res = await fetch(`/api/findings/${encodeURIComponent(id)}`, {
        method: "PATCH",
        headers: { "content-type": "application/json" },
        body: JSON.stringify(payload),
      });
      const json = (await res.json()) as { finding?: FindingRecord; error?: string };
      if (!res.ok || !json.finding) throw new Error(json.error ?? `HTTP ${res.status}`);
      onFindingUpdated(json.finding);
      if (detail && detail.finding.id === id) {
        setDetail({ ...detail, finding: json.finding });
      }
      setEditingAttr(false);
    } catch (err) {
      setActionError(err instanceof Error ? err.message : String(err));
    } finally {
      setBusy(false);
    }
  }

  async function copyReproPrompt(id: string) {
    setPromptBusy(true);
    setActionError(null);
    setPromptNotice(null);
    try {
      const res = await fetch(`/api/findings/${encodeURIComponent(id)}/repro-prompt`, {
        method: "POST",
        headers: { "content-type": "application/json" },
      });
      const json = (await res.json()) as {
        prompt?: string;
        source?: "artifacts" | "github-fallback";
        repo_name?: string | null;
        warning?: string;
        error?: string;
      };
      if (!res.ok || !json.prompt) throw new Error(json.error ?? `HTTP ${res.status}`);
      await navigator.clipboard.writeText(json.prompt);
      setPromptCopied(true);
      setPromptNotice(
        json.source === "artifacts"
          ? `Copied agent prompt with read-only git clone URL (spock-findings/${json.repo_name}, 24h token)`
          : json.warning
            ? `Copied agent prompt (re-verify to publish Artifacts git repo: ${json.warning})`
            : "Copied agent prompt (upstream git clone + patches)",
      );
      setTimeout(() => setPromptCopied(false), 2600);
    } catch (err) {
      setActionError(err instanceof Error ? err.message : String(err));
    } finally {
      setPromptBusy(false);
    }
  }

  const active = detail?.finding ?? selected;
  const safeGhsaUrl = safeHttpsUrl(active?.ghsaUrl, GITHUB_HOSTS);
  const safePrUrl = safeHttpsUrl(active?.prUrl, GITHUB_HOSTS);
  const safeIssueUrl = safeHttpsUrl(active?.githubIssueUrl, GITHUB_HOSTS);
  const reproStats = useMemo(() => diffStats(detail?.repro_patch ?? ""), [detail?.repro_patch]);
  const fixStats = useMemo(() => diffStats(detail?.fix_patch ?? ""), [detail?.fix_patch]);
  const totalAdd = reproStats.additions + fixStats.additions;
  const totalDel = reproStats.deletions + fixStats.deletions;

  return (
    <div className="flex-1 min-h-0 flex flex-col lg:flex-row overflow-hidden bg-[var(--spock-surface)]">
      {/* Dense Findings List */}
      <div className="w-full lg:w-[330px] xl:w-[360px] shrink-0 border-b lg:border-b-0 lg:border-r border-[var(--spock-hair)] bg-[var(--spock-surface)] flex flex-col min-h-0 max-h-[38vh] lg:max-h-none">
        <div className="px-2.5 py-2 border-b border-[var(--spock-hair)] flex items-center gap-1.5 shrink-0">
          <input
            type="text"
            value={repoQuery}
            onChange={(e) => setRepoQuery(e.target.value)}
            placeholder="Filter findings…"
            className="flex-1 min-w-0 h-7 px-2 rounded-md border border-[var(--spock-hair)] bg-[var(--spock-surface)] text-xs text-[var(--spock-ink)] placeholder:text-[var(--spock-ink-3)] focus:outline-none focus:border-[var(--spock-teal)]"
          />
          <SpockSelect
            aria-label="Status filter"
            value={filterStatus}
            onChange={setFilterStatus}
            size="sm"
            className="w-36 shrink-0"
            options={STATUS_OPTIONS.map((opt) => ({
              value: opt.value,
              label: `${opt.label} (${counts[opt.value] ?? 0})`,
            }))}
          />
        </div>

        {(pendingCount > 0 || allTriageableFindings.length > 0) && (
          <div className="px-2.5 py-2 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] flex flex-wrap items-center gap-1.5 shrink-0">
            {pendingCount > 0 && (
              <Button
                size="sm"
                variant="primary"
                disabled={Boolean(batchProgress) || busy}
                icon={<PlayIcon size={12} weight="fill" />}
                onClick={() => void runBatchPending(false)}
              >
                {batchProgress && batchProgress.label !== "Re-triaging"
                  ? `${batchProgress.label} ${batchProgress.done}/${batchProgress.total}…`
                  : pendingToVerify.length > 0 && untriagedFindings.length > 0
                    ? `Verify (${pendingToVerify.length}) & triage (${untriagedFindings.length})`
                    : pendingToVerify.length > 0
                      ? `Verify pending (${pendingToVerify.length})`
                      : `Triage pending (${untriagedFindings.length})`}
              </Button>
            )}
            {allTriageableFindings.length > 0 && (
              <Button
                size="sm"
                variant="secondary"
                disabled={Boolean(batchProgress) || busy}
                icon={<ShieldCheckIcon size={12} />}
                onClick={() => void runBatchPending(true)}
              >
                {batchProgress?.label === "Re-triaging"
                  ? `Re-triaging ${batchProgress.done}/${batchProgress.total}…`
                  : "Re-triage all"}
              </Button>
            )}
            {pendingPrivateNoTarCount > 0 && (
              <span
                title="Private repos without an uploaded repo_artifact_hash cannot be fetched by the VerifierSandbox (it holds no GitHub credentials); Clef-2 triage still runs on their patches/report."
                className="text-[10px] font-mono text-[var(--spock-ink-3)] ml-auto"
              >
                {pendingPrivateNoTarCount} private (no tarball)
              </span>
            )}
          </div>
        )}

        <div className="flex-1 min-h-0 overflow-y-auto divide-y divide-[var(--spock-hair)]">
          {filtered.length === 0 ? (
            <div className="p-4">
              <Empty
                size="sm"
                icon={<BugIcon size={20} />}
                title="No findings"
                commandLine="spock cloud findings submit"
              />
            </div>
          ) : (
            filtered.map((f) => {
              const isSel = f.id === selected?.id;
              return (
                <button
                  key={f.id}
                  type="button"
                  onClick={() => onSelectId(f.id)}
                  className={`w-full text-left px-3 py-2.5 transition-colors border-l-2 ${
                    isSel
                      ? "bg-[var(--spock-row-selected)] border-l-[var(--spock-teal)]"
                      : "bg-[var(--spock-surface)] border-l-transparent hover:bg-[var(--spock-paper)]"
                  }`}
                >
                  <div className="flex items-center gap-2 min-w-0">
                    <FindingStatusIcon status={f.status} size={13} />
                    <span className="font-medium text-[13px] text-[var(--spock-ink)] truncate">
                      {f.title}
                    </span>
                    <span className="text-[11px] font-mono text-[var(--spock-ink-3)] ml-auto shrink-0">
                      {formatAgo(f.createdAt)}
                    </span>
                  </div>
                  <div className="flex items-center gap-2 mt-1.5 pl-5 text-[11px] font-mono text-[var(--spock-ink-3)] min-w-0">
                    <LangIcon value={f.ecosystem} size={14} />
                    <span className="truncate">{f.repo}</span>
                    <span className="ml-auto shrink-0 inline-flex items-center gap-1">
                      {f.securityTriage?.disclosurePath === "private_advisory" && (
                        <span
                          title="Clef-2 recommends private Security Advisory disclosure first"
                          className="inline-flex items-center gap-0.5 px-1 py-0.5 rounded text-[9px] font-semibold uppercase tracking-wide bg-rose-50 text-rose-700 border border-rose-200 dark:bg-rose-950/40 dark:text-rose-300 dark:border-rose-800/60"
                        >
                          <ShieldWarningIcon size={10} weight="fill" />
                          ADV
                        </span>
                      )}
                      <PriorityBadge severity={f.severity} />
                    </span>
                  </div>
                  {((f.tags ?? f.securityTriage?.tags ?? []).length > 0 || (f.attributedTo ?? f.user)) && (
                    <div className="flex items-center gap-1 mt-1 pl-5 flex-wrap">
                      {(f.tags ?? f.securityTriage?.tags ?? []).slice(0, 3).map((tag) => (
                        <span
                          key={tag}
                          className={`px-1.5 py-0 rounded border text-[9px] font-mono leading-[1.45] ${tagClass(tag)}`}
                        >
                          {tag}
                        </span>
                      ))}
                      <span className="ml-auto text-[10px] font-mono text-[var(--spock-ink-3)] truncate max-w-[110px]">
                        @{shortActor(f.attributedTo ?? f.user)}
                      </span>
                    </div>
                  )}
                </button>
              );
            })
          )}
        </div>
      </div>

      {/* Clean White Tabbed Detail Pane */}
      <div className="flex-1 min-w-0 min-h-0 flex flex-col overflow-hidden bg-[var(--spock-surface)]">
        {!active ? (
          <div className="h-full flex items-center justify-center">
            <Empty size="sm" icon={<ShieldCheckIcon size={22} />} title="Select a finding" />
          </div>
        ) : (
          <>
            {/* Title + Actions Header */}
            <div className="px-5 py-3.5 border-b border-[var(--spock-hair)] flex flex-wrap items-center justify-between gap-3 shrink-0">
              <div className="min-w-0">
                <div className="flex items-center gap-2 min-w-0">
                  <FindingStatusIcon status={active.status} size={15} />
                  <h2 className="font-display text-base font-bold tracking-tight text-[var(--spock-ink)] truncate">
                    {active.title}
                  </h2>
                </div>
                <div className="flex flex-wrap items-center gap-2 mt-1.5 pl-6 text-xs font-mono text-[var(--spock-ink-2)]">
                  <PriorityBadge severity={active.severity} />
                  {active.securityTriage?.disclosurePath === "private_advisory" && (
                    <span className="inline-flex items-center gap-1 px-1.5 py-0.5 rounded text-[10px] font-semibold uppercase tracking-wide bg-rose-50 text-rose-700 border border-rose-200 dark:bg-rose-950/40 dark:text-rose-300 dark:border-rose-800/60">
                      <ShieldWarningIcon size={11} weight="fill" />
                      Advisory First
                    </span>
                  )}
                  <LangIcon value={active.ecosystem} size={15} />
                  <span>
                    {active.repo}@{active.baseSha.slice(0, 10)}
                  </span>
                  <span className="text-[var(--spock-hair-strong)]">/</span>
                  <span className="text-[var(--spock-ink-3)]">{active.bugSlug}</span>
                  <span className="text-[var(--spock-hair-strong)]">·</span>
                  {editingAttr ? (
                    <form
                      className="inline-flex items-center gap-1"
                      onSubmit={(e) => {
                        e.preventDefault();
                        if (attrDraft.trim()) {
                          void patchFinding(active.id, { attributed_to: attrDraft.trim() });
                        }
                      }}
                    >
                      <input
                        type="text"
                        value={attrDraft}
                        onChange={(e) => setAttrDraft(e.target.value)}
                        className="h-5 px-1.5 rounded border border-[var(--spock-teal)] bg-[var(--spock-surface)] text-[11px] font-mono text-[var(--spock-ink)] w-44 focus:outline-none"
                        autoFocus
                      />
                      <button
                        type="submit"
                        disabled={busy}
                        className="text-[10px] px-1.5 py-0.5 rounded bg-[var(--spock-teal)] text-white"
                      >
                        Save
                      </button>
                      <button
                        type="button"
                        onClick={() => setEditingAttr(false)}
                        className="text-[10px] text-[var(--spock-ink-3)]"
                      >
                        Cancel
                      </button>
                    </form>
                  ) : (
                    <button
                      type="button"
                      title={`Attributed to ${active.attributedTo ?? active.user}${active.submittedBy && active.submittedBy !== (active.attributedTo ?? active.user) ? ` (submitted by ${active.submittedBy})` : ""} — click to change attribution`}
                      onClick={() => {
                        setAttrDraft(active.attributedTo ?? active.user);
                        setEditingAttr(true);
                      }}
                      className="inline-flex items-center gap-1 px-1.5 py-0.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[11px] text-[var(--spock-ink-2)] hover:border-[var(--spock-teal)] hover:text-[var(--spock-teal)] transition-colors cursor-pointer"
                    >
                      <UserIcon size={12} />
                      <span>{active.attributedTo ?? active.user}</span>
                    </button>
                  )}
                  {active.submittedBy &&
                    active.submittedBy !== (active.attributedTo ?? active.user) && (
                      <span className="text-[11px] text-[var(--spock-ink-3)]">
                        via {active.submittedBy}
                      </span>
                    )}
                </div>
                {(active.tags ?? active.securityTriage?.tags ?? []).length > 0 && (
                  <div className="flex flex-wrap items-center gap-1 mt-1.5 pl-6">
                    {(active.tags ?? active.securityTriage?.tags ?? []).map((tag) => (
                      <span
                        key={tag}
                        className={`px-1.5 py-0.5 rounded border text-[10px] font-mono leading-none ${tagClass(tag)}`}
                      >
                        {tag}
                      </span>
                    ))}
                  </div>
                )}
              </div>

              <div className="flex flex-wrap items-center gap-1.5 shrink-0">
                <Button
                  size="sm"
                  variant="secondary"
                  disabled={promptBusy}
                  icon={
                    promptCopied ? (
                      <CheckIcon size={13} className="text-emerald-600" />
                    ) : (
                      <CopyIcon size={13} />
                    )
                  }
                  onClick={() => void copyReproPrompt(active.id)}
                >
                  {promptCopied ? "Copied Prompt" : "Reproduce"}
                </Button>
                {!active.securityTriage && (
                  <Button
                    size="sm"
                    variant="secondary"
                    disabled={triageBusy}
                    icon={<ShieldCheckIcon size={13} />}
                    onClick={() => void runClefTriage(active.id)}
                  >
                    {triageBusy ? "Triaging…" : "Clef-2 Triage"}
                  </Button>
                )}
                {(active.repoArtifactHash || active.visibility === "public") && (
                  <Button
                    size="sm"
                    variant="secondary"
                    disabled={busy}
                    icon={<PlayIcon size={13} />}
                    onClick={() => void runVerify(active.id)}
                  >
                    {active.status === "verified" ? "Re-verify" : "Verify"}
                  </Button>
                )}
                {(active.status === "verified" || active.status === "review") &&
                  active.visibility === "public" &&
                  active.securityTriage?.disclosurePath === "public_pr" &&
                  !active.securityTriage?.error &&
                  !active.githubIssueUrl &&
                  !active.ghsaId && (
                    <Button
                      size="sm"
                      variant="secondary"
                      disabled={publishBusy || busy}
                      icon={<BugIcon size={13} />}
                      onClick={() => void publishToGithub(active, "issue")}
                    >
                      {publishBusy ? "Publishing…" : "Publish Issue"}
                    </Button>
                  )}
                {(active.status === "verified" || active.status === "review") &&
                  active.visibility === "public" &&
                  active.securityTriage?.disclosurePath === "public_pr" &&
                  !active.securityTriage?.error &&
                  !active.prUrl &&
                  !active.ghsaId && (
                    <Button
                      size="sm"
                      variant="secondary"
                      disabled={publishBusy || busy}
                      icon={<GitMergeIcon size={13} />}
                      onClick={() => void publishToGithub(active, "pr")}
                    >
                      {publishBusy ? "Publishing…" : "Open Draft PR"}
                    </Button>
                  )}
                {(active.status === "verified" || active.status === "review") &&
                  active.visibility === "public" &&
                  (active.securityTriage?.disclosurePath !== "public_pr" ||
                    Boolean(active.securityTriage?.error)) &&
                  !active.prUrl &&
                  !active.ghsaId && (
                    <Button
                      size="sm"
                      variant="secondary"
                      disabled={publishBusy || busy}
                      icon={<ShieldWarningIcon size={13} />}
                      onClick={() => void publishToGithub(active, "ghsa")}
                    >
                      {publishBusy ? "Publishing…" : "Create Private GHSA"}
                    </Button>
                  )}
                {safeIssueUrl && (
                  <a
                    href={safeIssueUrl}
                    target="_blank"
                    rel="noreferrer"
                    className="inline-flex items-center gap-1 h-7 px-2.5 rounded border border-sky-200 dark:border-sky-800/60 bg-sky-50 dark:bg-sky-950/30 text-[11px] font-mono text-sky-700 dark:text-sky-300 hover:underline"
                  >
                    <BugIcon size={12} />
                    <span>Issue #{active.githubIssueUrl?.match(/\/issues\/(\d+)/)?.[1] ?? ""}</span>
                  </a>
                )}
                {safeGhsaUrl && (
                  <a
                    href={safeGhsaUrl}
                    target="_blank"
                    rel="noreferrer"
                    className="inline-flex items-center gap-1 h-7 px-2.5 rounded border border-rose-200 dark:border-rose-800/60 bg-rose-50 dark:bg-rose-950/30 text-[11px] font-mono text-rose-700 dark:text-rose-300 hover:underline"
                  >
                    <ShieldWarningIcon size={12} />
                    <span>{active.ghsaId ?? "GHSA"}</span>
                  </a>
                )}
                {safePrUrl && (
                  <a
                    href={safePrUrl}
                    target="_blank"
                    rel="noreferrer"
                    className="inline-flex items-center gap-1 h-7 px-2.5 rounded border border-emerald-200 dark:border-emerald-800/60 bg-emerald-50 dark:bg-emerald-950/30 text-[11px] font-mono text-emerald-700 dark:text-emerald-300 hover:underline"
                  >
                    <GitMergeIcon size={12} />
                    <span>PR #{active.githubPrNumber ?? ""}</span>
                  </a>
                )}
                <Button
                  size="sm"
                  variant="primary"
                  disabled={busy || active.status === "review"}
                  icon={<CheckCircleIcon size={13} />}
                  onClick={() => void triage(active.id, "review")}
                >
                  {active.status === "review" ? "In Review" : "Mark Ready"}
                </Button>
                <Button
                  size="sm"
                  variant="ghost"
                  disabled={busy || active.status === "dismissed"}
                  icon={<XCircleIcon size={13} />}
                  onClick={() => void triage(active.id, "dismissed")}
                >
                  Dismiss
                </Button>
              </div>
            </div>

            {/* Inline Telemetry + Detail Tabs Bar */}
            <div className="px-5 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] flex flex-wrap items-center justify-between gap-x-4 gap-y-1 shrink-0">
              <div className="flex items-center gap-1 -mb-px">
                <button
                  type="button"
                  onClick={() => setDetailTab("report")}
                  className={`h-9 px-2.5 inline-flex items-center gap-1.5 text-xs font-medium border-b-2 transition-colors ${
                    detailTab === "report"
                      ? "border-[var(--spock-teal)] text-[var(--spock-ink)] font-semibold"
                      : "border-transparent text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)]"
                  }`}
                >
                  <FileTextIcon size={13} />
                  <span>Report</span>
                </button>
                <button
                  type="button"
                  onClick={() => setDetailTab("diff")}
                  className={`h-9 px-2.5 inline-flex items-center gap-1.5 text-xs font-medium border-b-2 transition-colors ${
                    detailTab === "diff"
                      ? "border-[var(--spock-teal)] text-[var(--spock-ink)] font-semibold"
                      : "border-transparent text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)]"
                  }`}
                >
                  <GitDiffIcon size={13} />
                  <span>Diff</span>
                  {(totalAdd > 0 || totalDel > 0) && (
                    <span className="font-mono text-[10px] inline-flex items-center gap-1 ml-0.5">
                      <span className="text-emerald-600 dark:text-emerald-400">+{totalAdd}</span>
                      <span className="text-rose-600 dark:text-rose-400">−{totalDel}</span>
                    </span>
                  )}
                </button>
                <button
                  type="button"
                  onClick={() => setDetailTab("log")}
                  className={`h-9 px-2.5 inline-flex items-center gap-1.5 text-xs font-medium border-b-2 transition-colors ${
                    detailTab === "log"
                      ? "border-[var(--spock-teal)] text-[var(--spock-ink)] font-semibold"
                      : "border-transparent text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)]"
                  }`}
                >
                  <TerminalWindowIcon size={13} />
                  <span>Verifier Log</span>
                </button>
              </div>

              <div className="flex flex-wrap items-center gap-x-4 gap-y-1 py-1.5 text-[11px] font-mono">
                <span>
                  <span className="text-[var(--spock-ink-3)]">Commit 1 </span>
                  <span className="text-[var(--spock-ink)] font-medium">
                    {active.reproExitCode !== undefined
                      ? active.reproExitCode !== 0
                        ? `FAIL (${active.reproExitCode})`
                        : "PASS (invalid)"
                      : "pending"}
                  </span>
                </span>
                <span>
                  <span className="text-[var(--spock-ink-3)]">Commit 2 </span>
                  <span className="text-[var(--spock-ink)] font-medium">
                    {active.fixExitCode !== undefined
                      ? active.fixExitCode === 0
                        ? "PASS (0)"
                        : `FAIL (${active.fixExitCode})`
                      : "pending"}
                  </span>
                </span>
                <span>
                  <span className="text-[var(--spock-ink-3)]">Verify </span>
                  <span className="text-[var(--spock-ink)] font-medium">
                    {active.verifierDurationMs !== undefined
                      ? `${(active.verifierDurationMs / 1000).toFixed(2)}s`
                      : "—"}
                  </span>
                </span>
                {active.spockSeed !== undefined && (
                  <span>
                    <span className="text-[var(--spock-ink-3)]">Seed </span>
                    <span className="text-[var(--spock-ink)] font-medium">{active.spockSeed}</span>
                  </span>
                )}
              </div>
            </div>

            {/* Scrollable Tab Content */}
            <div className="flex-1 min-h-0 overflow-y-auto p-5 space-y-4">
              {actionError && <Banner variant="error">{actionError}</Banner>}
              {promptNotice && (
                <div className="px-3 py-2 rounded-md border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-xs font-mono text-[var(--spock-ink-2)] flex items-center justify-between gap-2">
                  <span className="inline-flex items-center gap-1.5">
                    <CheckIcon size={13} className="text-emerald-600 shrink-0" />
                    <span>{promptNotice}</span>
                  </span>
                  <button
                    type="button"
                    onClick={() => setPromptNotice(null)}
                    className="text-[var(--spock-ink-3)] hover:text-[var(--spock-ink)]"
                    aria-label="Dismiss notice"
                  >
                    <XIcon size={12} />
                  </button>
                </div>
              )}
              {active.rejectionReason && (
                <Banner variant="error">
                  <strong>Rejected:</strong> {active.rejectionReason}
                </Banner>
              )}

              {active.securityTriage && (
                active.securityTriage.disclosurePath === "private_advisory" ? (
                  <div className="rounded-md border border-rose-200 dark:border-rose-800/60 bg-rose-50/70 dark:bg-rose-950/30 px-3.5 py-2.5 flex flex-wrap items-start justify-between gap-2.5">
                    <div className="min-w-0 space-y-1">
                      <div className="flex flex-wrap items-center gap-2 text-xs font-semibold text-rose-800 dark:text-rose-200">
                        <ShieldWarningIcon size={15} weight="fill" className="shrink-0" />
                        <span>Security Concern — Private Advisory First</span>
                        <span className="font-mono text-[11px] font-normal text-rose-700/90 dark:text-rose-300">
                          {active.securityTriage.vulnerabilityClass} · {active.securityTriage.severityLabel}
                        </span>
                      </div>
                      <div className="text-xs text-rose-800/90 dark:text-rose-200/90">
                        Do not open a public PR or issue first. Disclose privately via GitHub Security Advisory or the maintainer&apos;s security contact.
                      </div>
                      <div className="text-[11px] font-mono text-rose-700/80 dark:text-rose-300/80">
                        {active.securityTriage.model} · advisory {Math.round(active.securityTriage.advisoryProbability * 100)}% · security {Math.round(active.securityTriage.securityProbability * 100)}% · severity {active.securityTriage.severityScore.toFixed(1)}/4
                        {active.securityTriage.overriddenBy ? ` · overridden by ${active.securityTriage.overriddenBy}` : ""}
                      </div>
                    </div>
                    <div className="flex items-center gap-1.5 shrink-0">
                      <Button
                        size="sm"
                        variant="secondary"
                        disabled={busy}
                        onClick={() => void patchFinding(active.id, { disclosure_path: "public_pr" })}
                      >
                        Mark Public PR
                      </Button>
                      <Button
                        size="sm"
                        variant="secondary"
                        disabled={triageBusy}
                        icon={<ShieldCheckIcon size={12} />}
                        onClick={() => void runClefTriage(active.id)}
                      >
                        {triageBusy ? "Triaging…" : "Re-triage"}
                      </Button>
                    </div>
                  </div>
                ) : (
                  <div className="rounded-md border border-[var(--spock-hair)] bg-[var(--spock-paper)] px-3 py-2 flex flex-wrap items-center justify-between gap-2 text-[11px] font-mono text-[var(--spock-ink-2)]">
                    <span className="inline-flex flex-wrap items-center gap-2">
                      <ShieldCheckIcon size={14} className="text-emerald-600 shrink-0" />
                      <span className="font-semibold text-[var(--spock-ink)]">
                        {active.securityTriage.error ? "Clef-2 triage error" : "Public PR safe"}
                      </span>
                      {active.securityTriage.error ? (
                        <span className="text-rose-600">{active.securityTriage.error}</span>
                      ) : (
                        <span className="text-[var(--spock-ink-3)]">
                          {active.securityTriage.model} · security {Math.round(active.securityTriage.securityProbability * 100)}% · advisory {Math.round(active.securityTriage.advisoryProbability * 100)}%
                          {active.securityTriage.overriddenBy ? ` · overridden by ${active.securityTriage.overriddenBy}` : ""}
                        </span>
                      )}
                    </span>
                    <div className="flex items-center gap-1.5 shrink-0">
                      <Button
                        size="sm"
                        variant="secondary"
                        disabled={busy}
                        icon={<ShieldWarningIcon size={12} />}
                        onClick={() => void patchFinding(active.id, { disclosure_path: "private_advisory" })}
                      >
                        Flag Advisory
                      </Button>
                      <Button
                        size="sm"
                        variant="secondary"
                        disabled={triageBusy}
                        icon={<ShieldCheckIcon size={12} />}
                        onClick={() => void runClefTriage(active.id)}
                      >
                        {triageBusy ? "Triaging…" : "Re-triage"}
                      </Button>
                    </div>
                  </div>
                )
              )}

              {(active.status === "pending_verify" || active.status === "verifying") &&
                active.visibility === "private" &&
                !active.repoArtifactHash && (
                  <div className="rounded-md border border-amber-200 dark:border-amber-800/60 bg-amber-50/70 dark:bg-amber-950/30 px-3 py-2 text-xs text-amber-900 dark:text-amber-200 flex items-center justify-between gap-2">
                    <span>
                      <strong>Pending sandbox verification:</strong> private repo submitted without a source tarball (<code>repo_artifact_hash</code>). Upload a repo tarball to verify in the sandbox, or click <strong>Mark Ready</strong> after local verification.
                    </span>
                  </div>
                )}

              {loadingDetail && !detail ? (
                <div className="py-10 flex justify-center">
                  <Loader />
                </div>
              ) : detailTab === "report" ? (
                <div className="space-y-5">
                  <div className="grid grid-cols-1 xl:grid-cols-2 gap-3">
                    <div>
                      <div className="text-[11px] font-mono text-[var(--spock-ink-3)] mb-1">
                        Repro command
                      </div>
                      <ClipboardText size="sm" text={active.reproCmd} />
                    </div>
                    {active.spockReplayCmd && (
                      <div>
                        <div className="text-[11px] font-mono text-[var(--spock-ink-3)] mb-1">
                          Spock replay
                        </div>
                        <ClipboardText size="sm" text={active.spockReplayCmd} />
                      </div>
                    )}
                  </div>

                  {detail?.report_md ? (
                    <div className="pt-2 border-t border-[var(--spock-hair)]">
                      <MarkdownView
                        content={detail.report_md}
                        defaultCodeLang={active.ecosystem}
                      />
                    </div>
                  ) : (
                    <div className="py-6 text-xs font-mono text-[var(--spock-ink-3)]">
                      No report body attached.
                    </div>
                  )}
                </div>
              ) : detailTab === "diff" ? (
                <div className="space-y-4">
                  <div className="flex flex-wrap items-center justify-between gap-2">
                    <div className="inline-flex items-center rounded-md border border-[var(--spock-hair)] bg-[var(--spock-paper)] p-0.5 text-xs font-mono">
                      {(
                        [
                          { id: "both", label: "All commits" },
                          {
                            id: "repro",
                            label: `01-repro (${active.reproExitCode !== undefined && active.reproExitCode !== 0 ? "FAIL" : "repro"})`,
                          },
                          {
                            id: "fix",
                            label: `02-fix (${active.fixExitCode === 0 ? "PASS" : "fix"})`,
                          },
                        ] as const
                      ).map((opt) => (
                        <button
                          key={opt.id}
                          type="button"
                          onClick={() => setDiffSubTab(opt.id)}
                          className={`px-2.5 py-1 rounded text-[11px] transition-colors ${
                            diffSubTab === opt.id
                              ? "bg-[var(--spock-surface)] text-[var(--spock-ink)] font-semibold shadow-2xs"
                              : "text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)]"
                          }`}
                        >
                          {opt.label}
                        </button>
                      ))}
                    </div>
                    {active.artifactRepo && (
                      <span className="text-[11px] font-mono text-[var(--spock-ink-3)]">
                        spock-findings/{active.artifactRepo}
                      </span>
                    )}
                  </div>

                  {(diffSubTab === "both" || diffSubTab === "repro") && (
                    <div className="space-y-2">
                      <div className="flex items-center gap-2 text-xs font-mono text-[var(--spock-ink-2)]">
                        <span className="px-1.5 py-0.5 rounded border border-rose-500/30 bg-rose-500/10 text-rose-700 dark:text-rose-300 text-[10px] font-semibold">
                          COMMIT 1 · FAIL
                        </span>
                        <span className="font-medium text-[var(--spock-ink)]">01-repro.patch</span>
                        <span className="text-[var(--spock-ink-3)]">
                          +{reproStats.additions} −{reproStats.deletions}
                        </span>
                      </div>
                      <DiffViewer
                        patch={detail?.repro_patch ?? ""}
                        fallbackLang={active.ecosystem}
                        emptyLabel="Empty repro patch"
                      />
                    </div>
                  )}

                  {(diffSubTab === "both" || diffSubTab === "fix") && (
                    <div className="space-y-2">
                      <div className="flex items-center gap-2 text-xs font-mono text-[var(--spock-ink-2)]">
                        <span className="px-1.5 py-0.5 rounded border border-emerald-500/30 bg-emerald-500/10 text-emerald-700 dark:text-emerald-300 text-[10px] font-semibold">
                          COMMIT 2 · PASS
                        </span>
                        <span className="font-medium text-[var(--spock-ink)]">02-fix.patch</span>
                        <span className="text-[var(--spock-ink-3)]">
                          +{fixStats.additions} −{fixStats.deletions}
                        </span>
                      </div>
                      <DiffViewer
                        patch={detail?.fix_patch ?? ""}
                        fallbackLang={active.ecosystem}
                        emptyLabel="Empty fix patch"
                      />
                    </div>
                  )}
                </div>
              ) : (
                <VerifierLogView log={detail?.verifier_log ?? ""} />
              )}
            </div>
          </>
        )}
      </div>
    </div>
  );
}
