import { Banner, Button, Input } from "@cloudflare/kumo";
import {
  ArrowLeftIcon,
  HardDrivesIcon,
  LightningIcon,
  MagnifyingGlassIcon,
  PlayIcon,
  ShieldCheckIcon,
} from "@phosphor-icons/react";
import { type FormEvent, useMemo, useState } from "react";
import {
  ADMIN_ONLY_CAMPAIGN_MESSAGE,
  buildComputeTargetOptions,
  buildDurationOptions,
} from "./helpers.ts";
import { LangIcon } from "./LangIcon.tsx";
import type { OnlineNodeInfo } from "./NodesView.tsx";
import { SpockSelect } from "./SpockSelect.tsx";

export interface NewCampaignRepoOption {
  readonly repo: string;
  readonly org: string;
  readonly ecosystem: string;
  readonly defaultBranch: string;
  readonly connected: boolean;
  readonly durationMinutes: number;
  readonly preferredNodeId?: string | null;
}

export function NewCampaignView({
  repos,
  onlineNodes,
  initialRepo,
  initialDurationMinutes,
  initialNotes,
  initialCompute,
  initialAirgapped,
  clonedFromId,
  defaultDurationMinutes,
  canStartCampaigns = true,
  onBack,
  onConnectRepos,
  onLaunched,
}: {
  repos: readonly NewCampaignRepoOption[];
  onlineNodes: readonly OnlineNodeInfo[];
  initialRepo?: string | null;
  initialDurationMinutes?: number | null;
  initialNotes?: string | null;
  initialCompute?: string | null;
  /** Pre-check "Airgapped" (e.g. when cloning an airgapped campaign). Default false. */
  initialAirgapped?: boolean;
  clonedFromId?: string | null;
  defaultDurationMinutes: number;
  canStartCampaigns?: boolean;
  onBack: () => void;
  onConnectRepos: () => void;
  onLaunched: (result: {
    startedIds: string[];
    alreadyRunning: number;
    failed: number;
    repos: string[];
  }) => void;
}) {
  const connectedRepos = useMemo(() => repos.filter((r) => r.connected), [repos]);
  const orgs = useMemo(() => {
    const counts = new Map<string, number>();
    for (const r of connectedRepos) counts.set(r.org, (counts.get(r.org) ?? 0) + 1);
    return Array.from(counts.entries()).sort((a, b) => b[1] - a[1]);
  }, [connectedRepos]);

  const [orgFilter, setOrgFilter] = useState("all");
  const [repoFilter, setRepoFilter] = useState("");
  const filteredRepos = useMemo(() => {
    const q = repoFilter.trim().toLowerCase();
    return connectedRepos.filter((r) => {
      if (orgFilter !== "all" && r.org !== orgFilter) return false;
      if (!q) return true;
      return r.repo.toLowerCase().includes(q) || r.ecosystem.toLowerCase().includes(q);
    });
  }, [connectedRepos, orgFilter, repoFilter]);

  const initialMatch =
    (initialRepo && connectedRepos.find((r) => r.repo.toLowerCase() === initialRepo.toLowerCase())) ||
    connectedRepos[0] ||
    null;

  const [selectedSet, setSelectedSet] = useState<Set<string>>(
    () => new Set(initialMatch ? [initialMatch.repo] : []),
  );
  const [durationMinutes, setDurationMinutes] = useState<number>(
    initialDurationMinutes && Number.isFinite(initialDurationMinutes) && initialDurationMinutes > 0
      ? initialDurationMinutes
      : (initialMatch?.durationMinutes ?? defaultDurationMinutes ?? 60),
  );
  const [computeTarget, setComputeTarget] = useState<string>(
    initialCompute || initialMatch?.preferredNodeId || "repo_default",
  );
  const [notes, setNotes] = useState(initialNotes ?? "");
  // Containers get internet by default so dependencies can be installed; airgapped is opt-in.
  const [airgapped, setAirgapped] = useState<boolean>(initialAirgapped === true);
  const [submitting, setSubmitting] = useState(false);
  const [progress, setProgress] = useState<{ done: number; total: number } | null>(null);
  const [error, setError] = useState<string | null>(null);

  const computeTargetOptions = useMemo(
    () => buildComputeTargetOptions(onlineNodes, computeTarget),
    [onlineNodes, computeTarget],
  );
  const durationOptions = useMemo(
    () => buildDurationOptions(durationMinutes),
    [durationMinutes],
  );

  const selectedRepos = useMemo(
    () => connectedRepos.filter((r) => selectedSet.has(r.repo)),
    [connectedRepos, selectedSet],
  );

  const toggleRepo = (repo: string) => {
    setSelectedSet((prev) => {
      const next = new Set(prev);
      if (next.has(repo)) next.delete(repo);
      else next.add(repo);
      return next;
    });
  };

  const selectAllMatching = () => {
    setSelectedSet((prev) => {
      const next = new Set(prev);
      for (const r of filteredRepos) next.add(r.repo);
      return next;
    });
  };

  const clearSelection = () => setSelectedSet(new Set());

  const handleSubmit = async (e: FormEvent) => {
    e.preventDefault();
    if (!canStartCampaigns || selectedRepos.length === 0) return;
    setSubmitting(true);
    setError(null);
    setProgress({ done: 0, total: selectedRepos.length });
    const startedIds: string[] = [];
    let alreadyRunning = 0;
    let failed = 0;
    let done = 0;
    let lastError = "";

    try {
      const CONCURRENCY = 4;
      for (let i = 0; i < selectedRepos.length; i += CONCURRENCY) {
        const chunk = selectedRepos.slice(i, i + CONCURRENCY);
        await Promise.all(
          chunk.map(async (r) => {
            try {
              const nodeId =
                computeTarget === "repo_default"
                  ? (r.preferredNodeId ?? null)
                  : computeTarget === "cloud"
                    ? null
                    : computeTarget;
              const res = await fetch("/api/repos/scan", {
                method: "POST",
                credentials: "same-origin",
                headers: { "content-type": "application/json" },
                body: JSON.stringify({
                  repo: r.repo,
                  duration_minutes: durationMinutes,
                  node_id: nodeId,
                  ...(notes.trim() ? { notes: notes.trim() } : {}),
                  airgapped,
                }),
              });
              const data = (await res.json().catch(() => ({}))) as {
                campaign?: { id?: string };
                already_running?: boolean;
                error?: string;
              };
              if (!res.ok) {
                failed += 1;
                lastError = data.error ?? `HTTP ${res.status}`;
              } else if (data.already_running) {
                alreadyRunning += 1;
                if (data.campaign?.id) startedIds.push(data.campaign.id);
              } else if (data.campaign?.id) {
                startedIds.push(data.campaign.id);
              }
            } catch (err) {
              failed += 1;
              lastError = err instanceof Error ? err.message : String(err);
            } finally {
              done += 1;
              setProgress({ done, total: selectedRepos.length });
            }
          }),
        );
      }

      if (startedIds.length === 0 && alreadyRunning === 0 && failed > 0) {
        setError(lastError || "Failed to start campaigns.");
        return;
      }

      onLaunched({
        startedIds,
        alreadyRunning,
        failed,
        repos: selectedRepos.map((r) => r.repo),
      });
    } finally {
      setSubmitting(false);
      setProgress(null);
    }
  };

  return (
    <main className="flex-1 overflow-y-auto p-6">
      <div className="max-w-3xl mx-auto space-y-6">
        <div className="space-y-3 pb-4 border-b border-[var(--spock-hair)]">
          <button
            type="button"
            onClick={onBack}
            className="inline-flex items-center gap-1.5 text-xs text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)] cursor-pointer"
          >
            <ArrowLeftIcon size={13} />
            <span>Back to Campaigns</span>
          </button>
          <div className="flex items-center gap-2">
            <LightningIcon size={20} className="text-[var(--spock-teal)]" />
            <h1 className="font-display text-lg font-bold tracking-tight">
              {clonedFromId ? "Clone DST Campaign" : "New DST Campaign"}
            </h1>
          </div>
          <p className="text-xs text-[var(--spock-ink-2)]">
            {clonedFromId
              ? `Pre-filled from campaign ${clonedFromId.slice(0, 8)} — adjust compute target, time budget, focus notes, or add more repositories before launching.`
              : "Select one repository or launch a bulk wave across dozens of repositories with shared compute, time budget, and focus instructions."}
          </p>
        </div>

        {!canStartCampaigns && (
          <Banner variant="default">{ADMIN_ONLY_CAMPAIGN_MESSAGE}</Banner>
        )}
        {error && <Banner variant="error">{error}</Banner>}

        {connectedRepos.length === 0 ? (
          <div className="rounded-xl border border-dashed border-[var(--spock-hair-strong)] bg-[var(--spock-surface)] p-10 text-center space-y-4">
            <div className="font-display text-sm font-bold">Connect repositories first</div>
            <p className="text-xs text-[var(--spock-ink-2)] max-w-sm mx-auto">
              Connect at least one repository before launching a DST campaign.
            </p>
            <div className="flex justify-center">
              <Button variant="primary" size="base" onClick={onConnectRepos}>
                Connect repositories
              </Button>
            </div>
          </div>
        ) : (
          <form onSubmit={handleSubmit} className="space-y-5">
            {/* Step 1: Multi-select Target Repositories */}
            <section className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-5 space-y-3">
              <div className="flex flex-wrap items-center justify-between gap-2">
                <div>
                  <h2 className="text-xs font-semibold">1. Target Repositories</h2>
                  <p className="text-[11px] text-[var(--spock-ink-2)] mt-0.5">
                    Choose one or select many to create campaigns in bulk.
                  </p>
                </div>
                <div className="flex items-center gap-2 text-[11px] font-mono">
                  <span className="px-2 py-0.5 rounded-full border border-[var(--spock-teal)]/30 bg-[var(--spock-teal)]/10 text-[var(--spock-teal)] font-semibold">
                    {selectedRepos.length} selected
                  </span>
                  <button
                    type="button"
                    onClick={selectAllMatching}
                    className="text-[var(--spock-teal)] hover:underline cursor-pointer"
                  >
                    Select all {filteredRepos.length}
                  </button>
                  {selectedRepos.length > 0 && (
                    <button
                      type="button"
                      onClick={clearSelection}
                      className="text-[var(--spock-ink-3)] hover:text-[var(--spock-ink)] cursor-pointer"
                    >
                      Clear
                    </button>
                  )}
                </div>
              </div>

              <div className="flex flex-wrap items-center gap-2">
                {orgs.length > 1 && (
                  <SpockSelect
                    value={orgFilter}
                    aria-label="Filter connected repos by org"
                    className="w-40"
                    onChange={setOrgFilter}
                    options={[
                      { value: "all", label: `All orgs (${orgs.length})` },
                      ...orgs.map(([org, count]) => ({ value: org, label: `${org} (${count})` })),
                    ]}
                  />
                )}
                <div className="relative flex-1 basis-[200px] min-w-0">
                  <MagnifyingGlassIcon
                    size={14}
                    className="absolute left-3 top-1/2 -translate-y-1/2 text-[var(--spock-ink-3)] pointer-events-none z-10"
                  />
                  <Input
                    value={repoFilter}
                    onChange={(e) => setRepoFilter(e.target.value)}
                    placeholder={`Search ${connectedRepos.length} connected repositories…`}
                    className="pl-8 w-full"
                  />
                </div>
              </div>

              <div className="max-h-60 overflow-y-auto rounded-lg border border-[var(--spock-hair)] divide-y divide-[var(--spock-hair)]">
                {filteredRepos.length === 0 ? (
                  <div className="p-6 text-center text-xs text-[var(--spock-ink-3)]">
                    No connected repositories match your filter.
                  </div>
                ) : (
                  filteredRepos.slice(0, 150).map((r) => {
                    const checked = selectedSet.has(r.repo);
                    return (
                      <label
                        key={r.repo}
                        className={`px-3.5 py-2.5 flex items-center justify-between gap-3 text-xs cursor-pointer transition-colors ${
                          checked
                            ? "bg-[var(--spock-teal)]/8"
                            : "hover:bg-[var(--spock-paper)]/70"
                        }`}
                      >
                        <div className="flex items-center gap-2.5 min-w-0">
                          <input
                            type="checkbox"
                            checked={checked}
                            onChange={() => toggleRepo(r.repo)}
                            className="accent-[var(--spock-teal)] cursor-pointer shrink-0"
                          />
                          <LangIcon value={r.ecosystem} size={14} />
                          <span className="font-mono font-semibold truncate">{r.repo}</span>
                        </div>
                        <div className="flex items-center gap-2 text-[11px] font-mono text-[var(--spock-ink-3)] shrink-0">
                          <span>{r.defaultBranch}</span>
                          {r.preferredNodeId && (
                            <span className="px-1.5 py-0.2 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)]">
                              {r.preferredNodeId}
                            </span>
                          )}
                        </div>
                      </label>
                    );
                  })
                )}
              </div>
              {filteredRepos.length > 150 && (
                <div className="text-[11px] font-mono text-[var(--spock-ink-3)]">
                  Showing first 150 of {filteredRepos.length.toLocaleString()} matching repos — use
                  search or “Select all {filteredRepos.length.toLocaleString()}”.
                </div>
              )}
            </section>

            {/* Step 2: Compute Target & Time Budget */}
            <section className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-5 space-y-4">
              <div>
                <h2 className="text-xs font-semibold">2. Compute &amp; Time Budget</h2>
                <p className="text-[11px] text-[var(--spock-ink-2)] mt-0.5">
                  Use each repository’s default target or override all selected campaigns at once.
                </p>
              </div>
              <div className="grid grid-cols-1 sm:grid-cols-2 gap-4">
                <div className="space-y-1.5">
                  <div className="text-[11px] font-medium text-[var(--spock-ink-2)] flex items-center gap-1.5">
                    <HardDrivesIcon size={13} />
                    <span>Compute Target</span>
                  </div>
                  <SpockSelect
                    value={computeTarget}
                    aria-label="Compute target"
                    className="w-full"
                    onChange={setComputeTarget}
                    options={computeTargetOptions}
                  />
                </div>
                <div className="space-y-1.5">
                  <div className="text-[11px] font-medium text-[var(--spock-ink-2)]">
                    Time Budget per Campaign
                  </div>
                  <SpockSelect
                    value={String(durationMinutes)}
                    aria-label="Time budget"
                    className="w-full"
                    onChange={(v) => setDurationMinutes(Number(v))}
                    options={durationOptions}
                  />
                </div>
              </div>
              <label
                htmlFor="new-campaign-airgapped"
                className="flex items-start gap-2.5 rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-paper)] px-3.5 py-2.5 cursor-pointer hover:border-[var(--spock-hair-strong)]"
              >
                <input
                  id="new-campaign-airgapped"
                  type="checkbox"
                  checked={airgapped}
                  onChange={(e) => setAirgapped(e.target.checked)}
                  aria-describedby="new-campaign-airgapped-help"
                  className="mt-0.5 shrink-0 cursor-pointer accent-[var(--spock-teal)] focus-visible:outline-none focus-visible:ring-2 focus-visible:ring-[var(--spock-teal)]/60 focus-visible:ring-offset-1"
                />
                <span className="min-w-0">
                  <span className="flex items-center gap-1.5 text-xs font-medium text-[var(--spock-ink)]">
                    <ShieldCheckIcon size={13} className="text-[var(--spock-teal)] shrink-0" />
                    Airgapped
                  </span>
                  <span
                    id="new-campaign-airgapped-help"
                    className="block text-[11px] text-[var(--spock-ink-2)] mt-0.5"
                  >
                    No outbound network in containers; dependencies cannot be installed. Leave
                    unchecked to let Spock install dependencies and run your project’s tests.
                  </span>
                </span>
              </label>
            </section>

            {/* Step 3: Optional Focus / Notes */}
            <section className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-5 space-y-2.5">
              <div>
                <h2 className="text-xs font-semibold">3. Focus Instructions (optional)</h2>
                <p className="text-[11px] text-[var(--spock-ink-2)] mt-0.5">
                  Shared guidance applied to all selected campaigns (invariants, concurrency,
                  recently changed subsystems).
                </p>
              </div>
              <textarea
                value={notes}
                onChange={(e) => setNotes(e.target.value)}
                rows={3}
                placeholder="e.g. Focus on lease renewal race conditions and crash recovery in storage/wal.rs…"
                className="w-full rounded-md border border-[var(--spock-hair-strong)] bg-[var(--spock-paper)] px-3 py-2 text-xs text-[var(--spock-ink)] placeholder:text-[var(--spock-ink-3)] focus:outline-none focus:ring-2 focus:ring-[var(--spock-teal)]/40"
              />
            </section>

            {/* Safety note + actions */}
            <div className="flex flex-wrap items-center justify-between gap-3 pt-1">
              <div className="flex items-center gap-1.5 text-[11px] text-[var(--spock-ink-2)]">
                <ShieldCheckIcon size={14} className="text-[var(--spock-teal)] shrink-0" />
                <span>
                  {airgapped ? "Airgapped containers" : "Internet-enabled containers"} · Security
                  bugs stay private
                </span>
              </div>
              <div className="flex items-center gap-2">
                <Button variant="secondary" size="base" type="button" onClick={onBack}>
                  Cancel
                </Button>
                <Button
                  variant="primary"
                  size="base"
                  type="submit"
                  disabled={submitting || selectedRepos.length === 0 || !canStartCampaigns}
                  title={
                    !canStartCampaigns
                      ? "Campaigns can only be started by admins"
                      : undefined
                  }
                >
                  <PlayIcon size={13} weight="fill" />
                  <span>
                    {submitting && progress
                      ? `Starting ${progress.done}/${progress.total}…`
                      : selectedRepos.length <= 1
                        ? "Start Campaign"
                        : `Start ${selectedRepos.length} Campaigns`}
                  </span>
                </Button>
              </div>
            </div>
          </form>
        )}
      </div>
    </main>
  );
}
