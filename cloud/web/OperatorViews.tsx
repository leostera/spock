import { Badge, Banner, Button, ClipboardText, Empty, Input, Loader, Switch } from "@cloudflare/kumo";
import {
  ArrowLeftIcon,
  ArrowsClockwiseIcon,
  CheckCircleIcon,
  FloppyDiskIcon,
  TerminalWindowIcon,
  WarningCircleIcon,
  XCircleIcon,
} from "@phosphor-icons/react";
import { type FormEvent, useCallback, useEffect, useMemo, useState } from "react";
import { CampaignsTab, ModelSelect } from "./CampaignsTab.tsx";
import { DataTable } from "./DataTable.tsx";
import { FindingsTab } from "./FindingsTab.tsx";
import { mergeJobLogsBySeq } from "./helpers.ts";
import { JobDetail } from "./JobDetail.tsx";
import { SpockSelect } from "./SpockSelect.tsx";
import type {
  AiModelOption,
  CampaignDefaults,
  CampaignLogEntry,
  CampaignRecord,
  CloudEvent,
  FindingRecord,
  JobLogEntry,
  JobRecord,
  ReasoningEffort,
  RunnerConfig,
} from "./types.ts";
import { useCloudSocket } from "./useCloudSocket.ts";

const INSTANCE_TYPES: RunnerConfig["defaultInstanceType"][] = [
  "lite",
  "basic",
  "standard-1",
  "standard-2",
  "standard-3",
  "standard-4",
];

function formatAgo(ts: number): string {
  const sec = Math.max(0, Math.floor((Date.now() - ts) / 1000));
  if (sec < 60) return `${sec}s`;
  const min = Math.floor(sec / 60);
  if (min < 60) return `${min}m`;
  const hr = Math.floor(min / 60);
  if (hr < 24) return `${hr}h`;
  return `${Math.floor(hr / 24)}d`;
}

function StatusIcon({ status }: { status: JobRecord["status"] }) {
  if (status === "running") return <Loader size={13} />;
  if (status === "passed")
    return <CheckCircleIcon size={14} weight="fill" className="text-emerald-600 dark:text-emerald-400 shrink-0" />;
  if (status === "failed")
    return <XCircleIcon size={14} weight="fill" className="text-rose-600 dark:text-rose-400 shrink-0" />;
  return <WarningCircleIcon size={14} weight="fill" className="text-amber-600 dark:text-amber-400 shrink-0" />;
}

export function OperatorJobsView({
  selectedJobId,
  onSelectJobId,
}: {
  selectedJobId: string | null;
  onSelectJobId: (id: string | null) => void;
}) {
  const [jobs, setJobs] = useState<JobRecord[]>([]);
  const [fetchedJobById, setFetchedJobById] = useState<Record<string, JobRecord>>({});
  const [logsByJob, setLogsByJob] = useState<Record<string, JobLogEntry[]>>({});
  const [jobFilter, setJobFilter] = useState<string>("all");
  const [jobQuery, setJobQuery] = useState("");
  const [cancellingJob, setCancellingJob] = useState(false);
  const [jobActionError, setJobActionError] = useState<string | null>(null);

  const loadJobs = useCallback(async () => {
    try {
      const res = await fetch("/api/jobs?limit=200", { credentials: "same-origin" });
      if (!res.ok) return;
      const data = (await res.json()) as { jobs?: JobRecord[] };
      if (Array.isArray(data.jobs)) setJobs(data.jobs);
    } catch {
      // ignore transient network errors
    }
  }, []);

  const loadSelectedJob = useCallback(async (jobId: string) => {
    try {
      const res = await fetch(`/api/jobs/${encodeURIComponent(jobId)}`, {
        credentials: "same-origin",
      });
      if (!res.ok) return;
      const data = (await res.json()) as { job?: JobRecord; logs?: JobLogEntry[] };
      if (data.job) {
        const job = data.job;
        setFetchedJobById((prev) => ({ ...prev, [job.id]: job }));
        setJobs((prev) => {
          const idx = prev.findIndex((j) => j.id === job.id);
          if (idx === -1) return prev;
          const next = prev.slice();
          next[idx] = job;
          return next;
        });
      }
      if (Array.isArray(data.logs)) {
        const incoming = data.logs;
        setLogsByJob((prev) => ({
          ...prev,
          [jobId]: mergeJobLogsBySeq(prev[jobId] ?? [], incoming),
        }));
      }
    } catch {
      // ignore transient network errors
    }
  }, []);

  useEffect(() => {
    void loadJobs();
  }, [loadJobs]);

  const handleEvent = useCallback((ev: CloudEvent) => {
    if (ev.type === "job:created" || ev.type === "job:updated" || ev.type === "job:finished") {
      setJobs((prev) => {
        const idx = prev.findIndex((j) => j.id === ev.job.id);
        if (idx === -1) return [ev.job, ...prev].slice(0, 250);
        const next = prev.slice();
        next[idx] = ev.job;
        return next;
      });
      setFetchedJobById((prev) =>
        ev.job.id in prev ? { ...prev, [ev.job.id]: ev.job } : prev,
      );
    } else if (ev.type === "job:log") {
      setLogsByJob((prev) => {
        const list = prev[ev.jobId] ?? [];
        if (list.some((l) => l.seq === ev.entry.seq)) return prev;
        return { ...prev, [ev.jobId]: mergeJobLogsBySeq(list, [ev.entry]) };
      });
    }
  }, []);

  const handleReconnect = useCallback(() => {
    void loadJobs();
    if (selectedJobId) {
      void loadSelectedJob(selectedJobId);
    }
  }, [loadJobs, loadSelectedJob, selectedJobId]);

  useCloudSocket(handleEvent, { onReconnect: handleReconnect });

  const filteredJobs = useMemo(() => {
    const q = jobQuery.trim().toLowerCase();
    return jobs.filter((j) => {
      if (jobFilter !== "all" && j.status !== jobFilter) return false;
      if (!q) return true;
      return (
        j.spec.toLowerCase().includes(q) ||
        j.kind.toLowerCase().includes(q) ||
        (j.testName ?? "").toLowerCase().includes(q) ||
        (j.user ?? "").toLowerCase().includes(q) ||
        (j.summary ?? "").toLowerCase().includes(q)
      );
    });
  }, [jobs, jobFilter, jobQuery]);

  const selectedJob = useMemo(
    () =>
      selectedJobId
        ? (jobs.find((j) => j.id === selectedJobId) ?? fetchedJobById[selectedJobId] ?? null)
        : null,
    [jobs, fetchedJobById, selectedJobId],
  );

  const hasSelectedInList = Boolean(selectedJobId && jobs.some((j) => j.id === selectedJobId));
  const hasFetchedSelected = Boolean(selectedJobId && selectedJobId in fetchedJobById);

  useEffect(() => {
    if (!selectedJobId || hasSelectedInList || hasFetchedSelected) return;
    void loadSelectedJob(selectedJobId);
  }, [selectedJobId, hasSelectedInList, hasFetchedSelected, loadSelectedJob]);

  useEffect(() => {
    setJobActionError(null);
    if (!selectedJobId) return;
    let cancelled = false;
    fetch(`/api/jobs/${encodeURIComponent(selectedJobId)}/logs`, { credentials: "same-origin" })
      .then((r) => (r.ok ? (r.json() as Promise<{ logs?: JobLogEntry[] }>) : null))
      .then((data) => {
        if (!cancelled && Array.isArray(data?.logs)) {
          const incoming = data.logs;
          setLogsByJob((prev) => ({
            ...prev,
            [selectedJobId]: mergeJobLogsBySeq(prev[selectedJobId] ?? [], incoming),
          }));
        }
      })
      .catch(() => undefined);
    return () => {
      cancelled = true;
    };
  }, [selectedJobId]);

  const cancelSelectedJob = async () => {
    if (!selectedJob) return;
    setCancellingJob(true);
    setJobActionError(null);
    try {
      const res = await fetch(`/api/jobs/${encodeURIComponent(selectedJob.id)}/cancel`, {
        method: "POST",
        credentials: "same-origin",
      });
      const data = (await res.json().catch(() => ({}))) as { error?: string };
      if (!res.ok) {
        throw new Error(data.error ?? `HTTP ${res.status}`);
      }
      await Promise.all([loadJobs(), loadSelectedJob(selectedJob.id)]);
    } catch (err) {
      setJobActionError(err instanceof Error ? err.message : String(err));
    } finally {
      setCancellingJob(false);
    }
  };

  const origin = typeof window !== "undefined" ? window.location.origin : "";

  if (selectedJobId) {
    return (
      <div className="flex-1 min-h-0 flex flex-col overflow-hidden">
        <div className="px-5 py-2.5 border-b border-[var(--spock-hair)] bg-[var(--spock-surface)] flex items-center justify-between gap-2 shrink-0">
          <button
            type="button"
            onClick={() => onSelectJobId(null)}
            className="inline-flex items-center gap-1.5 text-xs text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)] cursor-pointer"
          >
            <ArrowLeftIcon size={13} />
            <span>Back to Jobs</span>
          </button>
          <span className="font-mono text-[11px] text-[var(--spock-ink-3)]">{selectedJobId}</span>
        </div>
        {jobActionError && (
          <div className="px-5 py-2 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] shrink-0">
            <Banner variant="error">{jobActionError}</Banner>
          </div>
        )}
        <JobDetail
          job={selectedJob}
          logs={logsByJob[selectedJobId] ?? []}
          cancelling={cancellingJob}
          onCancel={() => void cancelSelectedJob()}
        />
      </div>
    );
  }

  return (
    <main className="flex-1 overflow-y-auto p-6">
      <div className="max-w-5xl mx-auto space-y-5">
        <div className="pb-4 border-b border-[var(--spock-hair)] flex flex-wrap items-center justify-between gap-3">
          <div>
            <h1 className="font-display text-lg font-bold tracking-tight">Jobs</h1>
            <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
              Live and completed model-checking, SMT proof, and sharded DST runner jobs.
            </p>
          </div>
          <Button size="sm" variant="secondary" onClick={() => void loadJobs()}>
            <ArrowsClockwiseIcon size={12} />
            <span>Refresh</span>
          </Button>
        </div>

        {jobs.length === 0 ? (
          <div className="rounded-xl border border-dashed border-[var(--spock-hair-strong)] bg-[var(--spock-surface)] p-8">
            <Empty
              size="sm"
              icon={<TerminalWindowIcon size={22} />}
              title="No jobs yet"
              commandLine={`spock cloud connect ${origin} --default`}
            />
          </div>
        ) : (
          <DataTable
            rows={filteredJobs}
            rowKey={(j) => j.id}
            onRowClick={(j) => onSelectJobId(j.id)}
            searchValue={jobQuery}
            onSearchChange={setJobQuery}
            searchPlaceholder={`Search ${jobs.length.toLocaleString()} jobs by spec, kind, user, or summary…`}
            itemLabel="jobs"
            filters={
              <SpockSelect
                value={jobFilter}
                aria-label="Filter jobs by status"
                className="w-40"
                onChange={setJobFilter}
                options={[
                  { value: "all", label: "All statuses" },
                  { value: "running", label: "Running" },
                  { value: "passed", label: "Passed" },
                  { value: "failed", label: "Failed" },
                  { value: "error", label: "Error" },
                  { value: "cancelled", label: "Cancelled" },
                ]}
              />
            }
            columns={[
              {
                key: "spec",
                header: "Job / Spec",
                render: (job) => (
                  <div className="flex items-center gap-2 min-w-0 font-mono">
                    <StatusIcon status={job.status} />
                    <span className="px-1.5 py-0.5 rounded bg-[var(--spock-paper)] border border-[var(--spock-hair)] text-[10px] font-bold uppercase shrink-0">
                      {job.kind}
                    </span>
                    <span className="font-medium truncate">
                      {job.spec}
                      {job.testName ? `::${job.testName}` : ""}
                    </span>
                  </div>
                ),
              },
              {
                key: "tier",
                header: "Compute",
                render: (job) => (
                  <span className="font-mono text-[11px] text-[var(--spock-ink-2)]">
                    {job.executionTier === "tier1-dynamic"
                      ? "Tier-1 Worker"
                      : job.executionTier === "tier2-promoted"
                        ? "Tier-1 → Container"
                        : "Container"}
                  </span>
                ),
              },
              {
                key: "shards",
                header: "Shards",
                render: (job) => (
                  <span className="font-mono text-[var(--spock-ink-2)]">
                    {job.shardsCompleted}/{job.shardsRequested}
                  </span>
                ),
              },
              {
                key: "wall",
                header: "Duration",
                render: (job) => (
                  <span className="font-mono text-[var(--spock-ink-2)]">
                    {job.wallMs != null ? `${job.wallMs}ms` : "—"}
                  </span>
                ),
              },
              {
                key: "started",
                header: "Started",
                align: "right",
                render: (job) => (
                  <span className="font-mono text-[11px] text-[var(--spock-ink-3)]">
                    {formatAgo(job.startedAt)} ago
                  </span>
                ),
              },
            ]}
          />
        )}
      </div>
    </main>
  );
}

export function OperatorFindingsView({
  selectedId,
  onSelectId,
  onChanged,
}: {
  selectedId: string | null;
  onSelectId: (id: string) => void;
  onChanged?: () => void;
}) {
  const [findings, setFindings] = useState<FindingRecord[]>([]);

  const load = useCallback(async () => {
    try {
      const res = await fetch("/api/findings?limit=250", { credentials: "same-origin" });
      if (!res.ok) return;
      const data = (await res.json()) as { findings?: FindingRecord[] };
      if (Array.isArray(data.findings)) setFindings(data.findings);
    } catch {
      // ignore
    }
  }, []);

  useEffect(() => {
    void load();
  }, [load]);

  const handleEvent = useCallback((ev: CloudEvent) => {
    if (ev.type === "finding:created" || ev.type === "finding:updated") {
      setFindings((prev) => {
        const idx = prev.findIndex((f) => f.id === ev.finding.id);
        if (idx === -1) return [ev.finding, ...prev];
        const next = prev.slice();
        next[idx] = ev.finding;
        return next;
      });
    }
  }, []);

  useCloudSocket(handleEvent);

  return (
    <FindingsTab
      findings={findings}
      selectedId={selectedId}
      onSelectId={onSelectId}
      onFindingUpdated={(updated) => {
        setFindings((prev) => {
          const idx = prev.findIndex((f) => f.id === updated.id);
          if (idx === -1) return [updated, ...prev];
          const next = prev.slice();
          next[idx] = updated;
          return next;
        });
        onChanged?.();
      }}
    />
  );
}

export function OperatorCampaignsView({
  selectedId,
  onSelectId,
  onOpenFinding,
  onChanged,
}: {
  selectedId: string | null;
  onSelectId: (id: string) => void;
  onOpenFinding: (findingId: string) => void;
  onChanged?: () => void;
}) {
  const [campaigns, setCampaigns] = useState<CampaignRecord[]>([]);
  const [findings, setFindings] = useState<FindingRecord[]>([]);
  const [models, setModels] = useState<AiModelOption[]>([]);
  const [campaignDefaults, setCampaignDefaults] = useState<CampaignDefaults | null>(null);
  const [logsByCampaign, setLogsByCampaign] = useState<Record<string, CampaignLogEntry[]>>({});

  useEffect(() => {
    let cancelled = false;
    Promise.all([
      fetch("/api/campaigns?limit=150", { credentials: "same-origin" }).then((r) =>
        r.ok ? (r.json() as Promise<{ campaigns?: CampaignRecord[] }>) : null,
      ),
      fetch("/api/findings?limit=250", { credentials: "same-origin" }).then((r) =>
        r.ok ? (r.json() as Promise<{ findings?: FindingRecord[] }>) : null,
      ),
      fetch("/api/models", { credentials: "same-origin" }).then((r) =>
        r.ok ? (r.json() as Promise<{ models?: AiModelOption[] }>) : null,
      ),
      fetch("/api/campaign-defaults", { credentials: "same-origin" }).then((r) =>
        r.ok ? (r.json() as Promise<{ defaults?: CampaignDefaults }>) : null,
      ),
    ])
      .then(([cData, fData, mData, dData]) => {
        if (cancelled) return;
        if (cData?.campaigns) setCampaigns(cData.campaigns);
        if (fData?.findings) setFindings(fData.findings);
        if (mData?.models) setModels(mData.models);
        if (dData?.defaults) setCampaignDefaults(dData.defaults);
      })
      .catch(() => undefined);
    return () => {
      cancelled = true;
    };
  }, []);

  const handleEvent = useCallback((ev: CloudEvent) => {
    if (ev.type === "campaign:created" || ev.type === "campaign:updated") {
      setCampaigns((prev) => {
        const idx = prev.findIndex((c) => c.id === ev.campaign.id);
        if (idx === -1) return [ev.campaign, ...prev];
        const next = prev.slice();
        next[idx] = ev.campaign;
        return next;
      });
    } else if (ev.type === "campaign:log") {
      setLogsByCampaign((prev) => {
        const list = prev[ev.campaignId] ?? [];
        if (list.some((l) => l.seq === ev.entry.seq)) return prev;
        return { ...prev, [ev.campaignId]: [...list, ev.entry].slice(-400) };
      });
    } else if (ev.type === "finding:created" || ev.type === "finding:updated") {
      setFindings((prev) => {
        const idx = prev.findIndex((f) => f.id === ev.finding.id);
        if (idx === -1) return [ev.finding, ...prev];
        const next = prev.slice();
        next[idx] = ev.finding;
        return next;
      });
    }
  }, []);

  useCloudSocket(handleEvent);

  return (
    <CampaignsTab
      campaigns={campaigns}
      findings={findings}
      models={models}
      campaignDefaults={campaignDefaults}
      logsByCampaign={logsByCampaign}
      selectedId={selectedId}
      onSelectId={onSelectId}
      onOpenFinding={onOpenFinding}
      onCampaignUpdated={(updated) => {
        setCampaigns((prev) => {
          const idx = prev.findIndex((c) => c.id === updated.id);
          if (idx === -1) return [updated, ...prev];
          const next = prev.slice();
          next[idx] = updated;
          return next;
        });
        onChanged?.();
      }}
    />
  );
}

interface AdminUserRow {
  readonly githubUserId: number;
  readonly login: string;
  readonly avatarUrl?: string;
  readonly email?: string;
  readonly tier: "foss" | "pro" | "admin";
  readonly effectiveTier: "foss" | "pro" | "admin";
  readonly bootstrapAdmin: boolean;
  readonly createdAt: number;
  readonly lastSeenAt: number;
  readonly updatedAt: number;
  readonly updatedBy?: string;
}

export function OperatorSettingsSection({
  section,
}: {
  section: "campaigns" | "runners" | "cli" | "users";
}) {
  const [aiModels, setAiModels] = useState<AiModelOption[]>([]);
  const [defModel, setDefModel] = useState("@cf/deepseek-ai/deepseek-v4.1-flash-1017");
  const [defThinking, setDefThinking] = useState<ReasoningEffort>("medium");
  const [defGateway, setDefGateway] = useState("");
  const [defTemp, setDefTemp] = useState("");
  const [defTopP, setDefTopP] = useState("");
  const [defMaxTokens, setDefMaxTokens] = useState("4096");
  const [defDurationMin, setDefDurationMin] = useState("60");
  const [defBudgetUsd, setDefBudgetUsd] = useState("");
  const [defMaxTokensTotal, setDefMaxTokensTotal] = useState("");
  const [defMaxIter, setDefMaxIter] = useState("40");
  const [defMaxConcurrent, setDefMaxConcurrent] = useState("3");
  const [defSaving, setDefSaving] = useState(false);
  const [defNotice, setDefNotice] = useState<string | null>(null);
  const [defError, setDefError] = useState<string | null>(null);

  const [cfgUnlimited, setCfgUnlimited] = useState(false);
  const [cfgMaxInstances, setCfgMaxInstances] = useState("10");
  const [cfgDefaultShards, setCfgDefaultShards] = useState("4");
  const [cfgTimeoutSec, setCfgTimeoutSec] = useState("300");
  const [cfgInstanceType, setCfgInstanceType] =
    useState<RunnerConfig["defaultInstanceType"]>("standard-1");
  const [cfgSaving, setCfgSaving] = useState(false);
  const [cfgNotice, setCfgNotice] = useState<string | null>(null);
  const [cfgError, setCfgError] = useState<string | null>(null);

  const [users, setUsers] = useState<AdminUserRow[]>([]);
  const [usersLoading, setUsersLoading] = useState(false);
  const [usersErr, setUsersErr] = useState<string | null>(null);
  const [savingUserId, setSavingUserId] = useState<number | null>(null);

  const loadUsers = useCallback(async () => {
    setUsersLoading(true);
    setUsersErr(null);
    try {
      const res = await fetch("/api/admin/users", { credentials: "same-origin" });
      const data = (await res.json().catch(() => ({}))) as {
        users?: AdminUserRow[];
        error?: string;
      };
      if (!res.ok) throw new Error(data.error ?? `HTTP ${res.status}`);
      setUsers(data.users ?? []);
    } catch (err) {
      setUsersErr(err instanceof Error ? err.message : String(err));
    } finally {
      setUsersLoading(false);
    }
  }, []);

  useEffect(() => {
    if (section === "users") void loadUsers();
  }, [section, loadUsers]);

  async function updateUserTier(user: AdminUserRow, nextTier: "foss" | "pro" | "admin") {
    setSavingUserId(user.githubUserId);
    setUsersErr(null);
    try {
      const res = await fetch(`/api/admin/users/${encodeURIComponent(String(user.githubUserId))}/tier`, {
        method: "PUT",
        credentials: "same-origin",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ tier: nextTier, login: user.login }),
      });
      const data = (await res.json().catch(() => ({}))) as {
        user?: AdminUserRow;
        error?: string;
      };
      if (!res.ok) throw new Error(data.error ?? `HTTP ${res.status}`);
      if (data.user) {
        setUsers((prev) =>
          prev.map((u) => (u.githubUserId === user.githubUserId ? data.user! : u)),
        );
      }
    } catch (err) {
      setUsersErr(err instanceof Error ? err.message : String(err));
    } finally {
      setSavingUserId(null);
    }
  }

  useEffect(() => {
    let cancelled = false;
    Promise.all([
      fetch("/api/models", { credentials: "same-origin" }).then((r) =>
        r.ok ? (r.json() as Promise<{ models?: AiModelOption[] }>) : null,
      ),
      fetch("/api/campaign-defaults", { credentials: "same-origin" }).then((r) =>
        r.ok ? (r.json() as Promise<{ defaults?: CampaignDefaults }>) : null,
      ),
      fetch("/api/config", { credentials: "same-origin" }).then((r) =>
        r.ok ? (r.json() as Promise<{ config?: RunnerConfig }>) : null,
      ),
    ])
      .then(([mData, dData, cData]) => {
        if (cancelled) return;
        if (mData?.models) setAiModels(mData.models);
        if (dData?.defaults) {
          const d = dData.defaults;
          setDefModel(d.model);
          setDefThinking(d.reasoningEffort ?? "off");
          setDefGateway(d.gatewayId ?? "");
          setDefTemp(d.temperature != null ? String(d.temperature) : "");
          setDefTopP(d.topP != null ? String(d.topP) : "");
          setDefMaxTokens(String(d.maxTokens ?? 4096));
          setDefDurationMin(String(Math.max(1, Math.round((d.durationMs ?? 3600_000) / 60_000))));
          setDefBudgetUsd(d.budgetUsd != null ? String(d.budgetUsd) : "");
          setDefMaxTokensTotal(d.maxTokensTotal != null ? String(d.maxTokensTotal) : "");
          setDefMaxIter(String(d.maxIterations ?? 40));
          setDefMaxConcurrent(String(d.maxConcurrentCampaigns ?? 3));
        }
        if (cData?.config) {
          const cfg = cData.config;
          setCfgUnlimited(cfg.maxInstances == null);
          setCfgMaxInstances(String(cfg.maxInstances ?? 10));
          setCfgDefaultShards(String(cfg.defaultShards));
          setCfgTimeoutSec(String(Math.round(cfg.inactivityTimeoutMs / 1000)));
          setCfgInstanceType(cfg.defaultInstanceType);
        }
      })
      .catch(() => undefined);
    return () => {
      cancelled = true;
    };
  }, []);

  const saveCampaignDefaults = async (e: FormEvent) => {
    e.preventDefault();
    setDefSaving(true);
    setDefNotice(null);
    setDefError(null);
    try {
      const res = await fetch("/api/campaign-defaults", {
        method: "PUT",
        credentials: "same-origin",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          model: defModel,
          reasoningEffort: defThinking,
          gatewayId: defGateway.trim() || undefined,
          temperature: defTemp.trim() ? Number(defTemp) : null,
          topP: defTopP.trim() ? Number(defTopP) : null,
          maxTokens: Number(defMaxTokens) || 4096,
          durationMs: (Number(defDurationMin) || 60) * 60_000,
          budgetUsd: defBudgetUsd.trim() ? Number(defBudgetUsd) : null,
          maxTokensTotal: defMaxTokensTotal.trim() ? Number(defMaxTokensTotal) : null,
          maxIterations: Number(defMaxIter) || 40,
          maxConcurrentCampaigns: Number(defMaxConcurrent) || 3,
        }),
      });
      const data = (await res.json().catch(() => ({}))) as { error?: string };
      if (!res.ok) {
        throw new Error(data.error ?? `HTTP ${res.status}`);
      }
      setDefNotice("Saved");
    } catch (err) {
      setDefError(err instanceof Error ? err.message : String(err));
    } finally {
      setDefSaving(false);
    }
  };

  const saveConfig = async (e: FormEvent) => {
    e.preventDefault();
    setCfgSaving(true);
    setCfgNotice(null);
    setCfgError(null);
    try {
      const res = await fetch("/api/config", {
        method: "PUT",
        credentials: "same-origin",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          maxInstances: cfgUnlimited ? null : Number(cfgMaxInstances) || 10,
          defaultShards: Number(cfgDefaultShards) || 4,
          inactivityTimeoutMs: (Number(cfgTimeoutSec) || 300) * 1000,
          defaultInstanceType: cfgInstanceType,
        }),
      });
      const data = (await res.json().catch(() => ({}))) as { error?: string };
      if (!res.ok) {
        throw new Error(data.error ?? `HTTP ${res.status}`);
      }
      setCfgNotice("Saved");
    } catch (err) {
      setCfgError(err instanceof Error ? err.message : String(err));
    } finally {
      setCfgSaving(false);
    }
  };

  const origin = typeof window !== "undefined" ? window.location.origin : "";

  if (section === "campaigns") {
    return (
      <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
        <div className="px-4 py-3 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)]/60 text-xs font-semibold">
          Campaign Defaults
        </div>
        <form onSubmit={(e) => void saveCampaignDefaults(e)} className="p-4 space-y-3.5">
          {defError && <Banner variant="error">{defError}</Banner>}
          <div>
            <label className="block text-xs font-medium text-[var(--spock-ink-2)] mb-1">
              Default model
            </label>
            <ModelSelect value={defModel} onChange={setDefModel} models={aiModels} className="w-full" />
          </div>

          <div className="grid grid-cols-1 sm:grid-cols-2 gap-3">
            <div>
              <label className="block text-xs font-medium text-[var(--spock-ink-2)] mb-1">
                Thinking / reasoning
              </label>
              <SpockSelect
                value={defThinking}
                onChange={(val) => setDefThinking(val as ReasoningEffort)}
                aria-label="Thinking / reasoning"
                size="base"
                className="w-full text-xs"
                options={[
                  { value: "off", label: "Off" },
                  { value: "low", label: "Low" },
                  { value: "medium", label: "Medium" },
                  { value: "high", label: "High" },
                ]}
              />
            </div>
            <Input
              label="AI Gateway ID"
              type="text"
              value={defGateway}
              onChange={(e) => setDefGateway(e.target.value)}
            />
            <Input
              label="Temperature (blank = auto)"
              type="number"
              step="any"
              min={0}
              max={2}
              value={defTemp}
              onChange={(e) => setDefTemp(e.target.value)}
            />
            <Input
              label="Top-P (blank = auto)"
              type="number"
              step="any"
              min={0}
              max={1}
              value={defTopP}
              onChange={(e) => setDefTopP(e.target.value)}
            />
            <Input
              label="Max output tokens / turn"
              type="number"
              step="any"
              min={1}
              value={defMaxTokens}
              onChange={(e) => setDefMaxTokens(e.target.value)}
            />
            <Input
              label="Time limit (min)"
              type="number"
              step="any"
              min={0}
              value={defDurationMin}
              onChange={(e) => setDefDurationMin(e.target.value)}
            />
            <Input
              label="Spend limit ($ · optional)"
              type="number"
              step="any"
              min={0}
              value={defBudgetUsd}
              onChange={(e) => setDefBudgetUsd(e.target.value)}
            />
            <Input
              label="Total token budget (optional)"
              type="number"
              step="any"
              min={0}
              value={defMaxTokensTotal}
              onChange={(e) => setDefMaxTokensTotal(e.target.value)}
            />
            <Input
              label="Max iterations"
              type="number"
              step="any"
              min={1}
              value={defMaxIter}
              onChange={(e) => setDefMaxIter(e.target.value)}
            />
            <Input
              label="Max concurrent campaigns"
              type="number"
              step="any"
              min={1}
              value={defMaxConcurrent}
              onChange={(e) => setDefMaxConcurrent(e.target.value)}
            />
          </div>

          <div className="flex items-center gap-3 pt-1">
            <Button
              type="submit"
              size="sm"
              variant="primary"
              disabled={defSaving}
              icon={<FloppyDiskIcon size={14} />}
            >
              {defSaving ? "Saving…" : "Save Defaults"}
            </Button>
            {defNotice && (
              <span className="text-xs font-mono text-[var(--spock-teal)]">{defNotice}</span>
            )}
          </div>
        </form>
      </div>
    );
  }

  if (section === "runners") {
    return (
      <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
        <div className="px-4 py-3 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)]/60 text-xs font-semibold">
          Runner Pool
        </div>
        <form onSubmit={(e) => void saveConfig(e)} className="p-4 space-y-3.5">
          {cfgError && <Banner variant="error">{cfgError}</Banner>}
          <Switch
            label="Unlimited instances"
            checked={cfgUnlimited}
            onCheckedChange={setCfgUnlimited}
          />

          <div className="grid grid-cols-1 sm:grid-cols-2 gap-3">
            {!cfgUnlimited && (
              <Input
                label="Max instances"
                type="number"
                step="any"
                min={1}
                value={cfgMaxInstances}
                onChange={(e) => setCfgMaxInstances(e.target.value)}
              />
            )}
            <Input
              label="Default shards"
              type="number"
              step="any"
              min={1}
              value={cfgDefaultShards}
              onChange={(e) => setCfgDefaultShards(e.target.value)}
            />
            <Input
              label="Idle timeout (s)"
              type="number"
              step="any"
              min={1}
              value={cfgTimeoutSec}
              onChange={(e) => setCfgTimeoutSec(e.target.value)}
            />
            <div>
              <label className="block text-xs font-medium text-[var(--spock-ink-2)] mb-1">
                Instance type
              </label>
              <SpockSelect
                value={cfgInstanceType}
                onChange={(val) =>
                  setCfgInstanceType(val as RunnerConfig["defaultInstanceType"])
                }
                aria-label="Instance type"
                size="base"
                className="w-full text-xs"
                options={INSTANCE_TYPES.map((t) => ({ value: t, label: t }))}
              />
            </div>
          </div>

          <div className="flex items-center gap-3 pt-1">
            <Button
              type="submit"
              size="sm"
              variant="primary"
              disabled={cfgSaving}
              icon={<FloppyDiskIcon size={14} />}
            >
              {cfgSaving ? "Saving…" : "Save"}
            </Button>
            {cfgNotice && (
              <span className="text-xs font-mono text-[var(--spock-teal)]">{cfgNotice}</span>
            )}
          </div>
        </form>
      </div>
    );
  }

  if (section === "users") {
    return (
      <div className="space-y-4">
        <div className="grid grid-cols-1 lg:grid-cols-3 gap-3 text-xs">
          <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-3.5 space-y-1">
            <div className="flex items-center justify-between">
              <span className="font-semibold">FOSS</span>
              <Badge variant="outline">Free</Badge>
            </div>
            <p className="text-[11px] text-[var(--spock-ink-2)] leading-relaxed">
              Public repositories on Spock Cloud + unlimited private &amp; public repos on your own
              joined local nodes.
            </p>
          </div>
          <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-3.5 space-y-1">
            <div className="flex items-center justify-between">
              <span className="font-semibold">Pro</span>
              <Badge variant="secondary">Private Cloud</Badge>
            </div>
            <p className="text-[11px] text-[var(--spock-ink-2)] leading-relaxed">
              Private repositories on Spock Cloud containers, 4h campaigns, and higher concurrency.
            </p>
          </div>
          <div className="rounded-lg border border-[var(--spock-teal)]/35 bg-[var(--spock-teal)]/5 p-3.5 space-y-1">
            <div className="flex items-center justify-between">
              <span className="font-semibold">Admin</span>
              <Badge variant="primary">Full Control</Badge>
            </div>
            <p className="text-[11px] text-[var(--spock-ink-2)] leading-relaxed">
              All platform settings, Runner pool, Campaign defaults, Jobs, GitHub publisher, and
              user tier management.
            </p>
          </div>
        </div>

        {usersErr && <Banner variant="error">{usersErr}</Banner>}

        <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
          <div className="px-4 py-3 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)]/60 flex items-center justify-between">
            <span className="text-xs font-semibold">Signed-in Accounts ({users.length})</span>
            <Button
              size="sm"
              variant="secondary"
              disabled={usersLoading}
              onClick={() => void loadUsers()}
            >
              <ArrowsClockwiseIcon size={12} />
              <span>{usersLoading ? "Refreshing…" : "Refresh"}</span>
            </Button>
          </div>
          {users.length === 0 ? (
            <div className="p-6 text-center text-xs text-[var(--spock-ink-3)]">
              {usersLoading ? "Loading accounts…" : "No GitHub accounts have signed in yet."}
            </div>
          ) : (
            <div className="divide-y divide-[var(--spock-hair)]">
              {users.map((u) => (
                <div
                  key={u.githubUserId}
                  className="px-4 py-3 flex items-center justify-between gap-3 text-xs"
                >
                  <div className="min-w-0 flex items-center gap-2.5">
                    {u.avatarUrl ? (
                      <img
                        src={u.avatarUrl}
                        alt={u.login}
                        className="w-7 h-7 rounded-full border border-[var(--spock-hair)] shrink-0"
                      />
                    ) : (
                      <div className="w-7 h-7 rounded-full bg-[var(--spock-paper)] border border-[var(--spock-hair)] shrink-0" />
                    )}
                    <div className="min-w-0">
                      <div className="font-semibold truncate flex items-center gap-1.5">
                        <span>@{u.login}</span>
                        {u.bootstrapAdmin && <Badge variant="primary">Owner</Badge>}
                      </div>
                      <div className="text-[11px] font-mono text-[var(--spock-ink-3)] truncate">
                        id:{u.githubUserId}
                        {u.email ? ` · ${u.email}` : ""} · last seen{" "}
                        {new Date(u.lastSeenAt).toLocaleDateString()}
                      </div>
                    </div>
                  </div>
                  <div className="w-36 shrink-0">
                    <SpockSelect
                      value={u.effectiveTier}
                      disabled={u.bootstrapAdmin || savingUserId === u.githubUserId}
                      aria-label={`Tier for ${u.login}`}
                      onChange={(val) =>
                        void updateUserTier(u, val as "foss" | "pro" | "admin")
                      }
                      options={[
                        { value: "foss", label: "FOSS (Free)" },
                        { value: "pro", label: "Pro" },
                        { value: "admin", label: "Admin" },
                      ]}
                    />
                  </div>
                </div>
              ))}
            </div>
          )}
        </div>
      </div>
    );
  }

  return (
    <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
      <div className="px-4 py-3 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)]/60 text-xs font-semibold">
        CLI &amp; Remote MCP
      </div>
      <div className="p-4 space-y-3 text-xs">
        <div>
          <div className="text-[11px] text-[var(--spock-ink-2)] mb-1">Connect CLI</div>
          <ClipboardText text={`spock cloud connect ${origin} --default`} />
        </div>
        <div>
          <div className="text-[11px] text-[var(--spock-ink-2)] mb-1">Remote MCP Endpoint</div>
          <ClipboardText text={`${origin}/mcp`} />
        </div>
      </div>
    </div>
  );
}
