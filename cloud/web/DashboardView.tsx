import { Button } from "@cloudflare/kumo";
import {
  ArrowRightIcon,
  BugIcon,
  ClockIcon,
  CpuIcon,
  GitBranchIcon,
  HardDrivesIcon,
  LightningIcon,
  PlusIcon,
  ShieldWarningIcon,
} from "@phosphor-icons/react";
import { useMemo, useState } from "react";
import {
  Area,
  AreaChart,
  Bar,
  BarChart,
  CartesianGrid,
  ResponsiveContainer,
  Tooltip,
  XAxis,
  YAxis,
} from "recharts";
import { LangIcon } from "./LangIcon.tsx";
import type { OnlineNodeInfo } from "./NodesView.tsx";

export interface DashboardTelemetry {
  readonly totals: {
    readonly modelsRun: number;
    readonly statesChecked: number;
    readonly proofsRun?: number;
    readonly obligationsProved?: number;
    readonly runtimeMs: number;
    readonly campaignsRun: number;
    readonly verifiedFindings: number;
    readonly activeRuns: number;
  };
  readonly daily: ReadonlyArray<{
    readonly day: string;
    readonly label: string;
    readonly campaigns: number;
    readonly modelsRun: number;
    readonly statesChecked: number;
    readonly proofsRun?: number;
    readonly obligationsProved?: number;
    readonly runtimeMin: number;
    readonly findings: number;
  }>;
  readonly byRepo: ReadonlyArray<{
    readonly repo: string;
    readonly ecosystem: string;
    readonly campaigns: number;
    readonly modelsRun: number;
    readonly statesChecked: number;
    readonly proofsRun?: number;
    readonly obligationsProved?: number;
    readonly runtimeMs: number;
    readonly findings: number;
    readonly advisories: number;
  }>;
}

export interface DashboardActiveRun {
  readonly campaignId: string;
  readonly repo: string;
  readonly status: string;
  readonly startedAt: number;
  readonly durationMs: number;
  readonly ecosystem?: string;
}

export interface DashboardFindingItem {
  readonly id: string;
  readonly repo: string;
  readonly ecosystem?: string;
  readonly severity: string;
  readonly title: string;
  readonly ghsaId?: string;
  readonly githubPrNumber?: number;
  readonly securityTriage?: { readonly disclosurePath?: string };
}

function formatCompactCount(n: number): string {
  if (n >= 1_000_000_000) return `${(n / 1_000_000_000).toFixed(2)}B`;
  if (n >= 1_000_000) return `${(n / 1_000_000).toFixed(2)}M`;
  if (n >= 10_000) return `${(n / 1_000).toFixed(1)}k`;
  return n.toLocaleString();
}

function formatRuntime(ms: number): string {
  if (ms <= 0) return "0m";
  const totalSec = Math.floor(ms / 1000);
  if (totalSec < 60) return `${totalSec}s`;
  const totalMin = Math.floor(totalSec / 60);
  if (totalMin < 60) return `${totalMin}m`;
  const hrs = Math.floor(totalMin / 60);
  const remMin = totalMin % 60;
  return remMin > 0 ? `${hrs}h ${remMin}m` : `${hrs}h`;
}

function formatClock(ms: number): string {
  const s = Math.max(0, Math.floor(ms / 1000));
  const h = Math.floor(s / 3600);
  const m = Math.floor((s % 3600) / 60);
  const sec = s % 60;
  return h > 0
    ? `${String(h).padStart(2, "0")}:${String(m).padStart(2, "0")}:${String(sec).padStart(2, "0")}`
    : `${String(m).padStart(2, "0")}:${String(sec).padStart(2, "0")}`;
}

export function DashboardView({
  telemetry,
  connectedRepoCount,
  advisoryCount,
  prCount,
  activeRuns,
  recentFindings,
  onlineNodes,
  nowMs,
  canStartCampaigns = true,
  onNewCampaign,
  onOpenRepo,
  onOpenCampaign,
  onOpenFinding,
  onOpenNodes,
  onOpenRepos,
}: {
  telemetry?: DashboardTelemetry;
  connectedRepoCount: number;
  advisoryCount: number;
  prCount: number;
  activeRuns: readonly DashboardActiveRun[];
  recentFindings: readonly DashboardFindingItem[];
  onlineNodes: readonly OnlineNodeInfo[];
  nowMs: number;
  canStartCampaigns?: boolean;
  onNewCampaign: () => void;
  onOpenRepo: (repo: string) => void;
  onOpenCampaign: (campaignId: string) => void;
  onOpenFinding: (findingId: string, isAdvisory: boolean) => void;
  onOpenNodes: () => void;
  onOpenRepos: () => void;
}) {
  const [rangeDays, setRangeDays] = useState<7 | 14 | 30>(14);
  const [metricChart, setMetricChart] = useState<"states" | "models" | "proofs">("states");

  const totals = telemetry?.totals ?? {
    modelsRun: 0,
    statesChecked: 0,
    proofsRun: 0,
    obligationsProved: 0,
    runtimeMs: 0,
    campaignsRun: 0,
    verifiedFindings: 0,
    activeRuns: activeRuns.length,
  };

  const dailySeries = useMemo(() => {
    const all = telemetry?.daily ?? [];
    return all.slice(-rangeDays);
  }, [telemetry?.daily, rangeDays]);

  const byRepo = telemetry?.byRepo ?? [];
  const totalSlots = onlineNodes.reduce((s, n) => s + n.slots, 0);
  const freeSlots = onlineNodes.reduce((s, n) => s + Math.max(0, n.slots - n.busyCount), 0);
  const avgRunMs =
    totals.campaignsRun > 0 ? Math.round(totals.runtimeMs / totals.campaignsRun) : 0;

  return (
    <main className="flex-1 overflow-y-auto p-6">
      <div className="max-w-6xl mx-auto space-y-6">
        {/* Header */}
        <div className="pb-4 border-b border-[var(--spock-hair)] flex flex-wrap items-center justify-between gap-3">
          <div>
            <div className="flex items-center gap-2.5 flex-wrap">
              <h1 className="font-display text-lg font-bold tracking-tight">Verification Overview</h1>
              {activeRuns.length > 0 ? (
                <span className="inline-flex items-center gap-1.5 px-2 py-0.5 rounded-full border border-[var(--spock-teal)]/40 bg-[var(--spock-teal)]/10 text-[11px] font-mono text-[var(--spock-teal)]">
                  <span className="w-1.5 h-1.5 rounded-full bg-[var(--spock-teal)] animate-pulse" />
                  <span>{activeRuns.length} running</span>
                </span>
              ) : (
                <span className="px-2 py-0.5 rounded-full border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[11px] font-mono text-[var(--spock-ink-3)]">
                  {connectedRepoCount} connected repo{connectedRepoCount === 1 ? "" : "s"}
                </span>
              )}
            </div>
            <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
              Models verified, application states explored, simulation runtime, and verified bugs
              over time.
            </p>
          </div>
          <div className="flex items-center gap-2">
            <div className="inline-flex rounded-md border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-0.5 text-[11px] font-mono">
              {([7, 14, 30] as const).map((d) => (
                <button
                  key={d}
                  type="button"
                  onClick={() => setRangeDays(d)}
                  className={`px-2 py-1 rounded transition-colors cursor-pointer ${
                    rangeDays === d
                      ? "bg-[var(--spock-teal)] text-white font-semibold"
                      : "text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)]"
                  }`}
                >
                  {d}d
                </button>
              ))}
            </div>
            {canStartCampaigns && (
              <Button variant="primary" size="sm" onClick={onNewCampaign}>
                <PlusIcon size={13} />
                <span>New campaign</span>
              </Button>
            )}
          </div>
        </div>

        {/* Primary Telemetry Strip */}
        <div className="grid grid-cols-2 lg:grid-cols-4 gap-3.5">
          <div className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 space-y-1.5">
            <div className="flex items-center justify-between text-[11px] text-[var(--spock-ink-2)]">
              <span>Models Checked</span>
              <CpuIcon size={14} className="text-[var(--spock-teal)]" />
            </div>
            <div className="font-mono text-2xl font-bold tracking-tight">
              {formatCompactCount(totals.modelsRun)}
            </div>
            <div className="text-[11px] font-mono text-[var(--spock-ink-3)]">
              {totals.campaignsRun.toLocaleString()} campaigns ·{" "}
              {(totals.obligationsProved ?? 0).toLocaleString()} SMT proved
            </div>
          </div>

          <div className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 space-y-1.5">
            <div className="flex items-center justify-between text-[11px] text-[var(--spock-ink-2)]">
              <span>App States Explored</span>
              <LightningIcon size={14} className="text-[var(--spock-teal)]" />
            </div>
            <div
              className="font-mono text-2xl font-bold tracking-tight"
              title={totals.statesChecked.toLocaleString()}
            >
              {formatCompactCount(totals.statesChecked)}
            </div>
            <div className="text-[11px] font-mono text-[var(--spock-ink-3)]">
              distinct reachable states &amp; seeds
            </div>
          </div>

          <div className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 space-y-1.5">
            <div className="flex items-center justify-between text-[11px] text-[var(--spock-ink-2)]">
              <span>Simulation Runtime</span>
              <ClockIcon size={14} className="text-[var(--spock-teal)]" />
            </div>
            <div className="font-mono text-2xl font-bold tracking-tight">
              {formatRuntime(totals.runtimeMs)}
            </div>
            <div className="text-[11px] font-mono text-[var(--spock-ink-3)]">
              {avgRunMs > 0 ? `avg ${formatRuntime(avgRunMs)} / campaign` : "no completed runs yet"}
            </div>
          </div>

          <div className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 space-y-1.5">
            <div className="flex items-center justify-between text-[11px] text-[var(--spock-ink-2)]">
              <span>Verified Bugs</span>
              <BugIcon size={14} className="text-rose-500" />
            </div>
            <div className="font-mono text-2xl font-bold tracking-tight">
              {totals.verifiedFindings.toLocaleString()}
            </div>
            <div className="text-[11px] font-mono text-[var(--spock-ink-3)] flex flex-wrap items-center gap-2">
              <span className="text-[var(--spock-teal)]">{prCount} Fix PRs</span>
              <span>·</span>
              <span className="text-rose-600 dark:text-rose-400">
                {advisoryCount} Advisories
              </span>
            </div>
          </div>
        </div>

        {/* Over-Time Charts */}
        <div className="grid grid-cols-1 lg:grid-cols-2 gap-4">
          <section className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 space-y-3">
            <div className="flex flex-wrap lg:flex-nowrap items-center justify-between gap-2">
              <div>
                <h2 className="text-xs font-semibold">
                  {metricChart === "states"
                    ? "App States Explored Over Time"
                    : metricChart === "models"
                      ? "Models Checked Over Time"
                      : "SMT Obligations Proved Over Time"}
                </h2>
                <p className="text-[11px] text-[var(--spock-ink-3)]">
                  Daily exploration &amp; proof throughput over the last {rangeDays} days
                </p>
              </div>
              <div className="inline-flex shrink-0 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)] p-0.5 text-[10px] font-mono">
                <button
                  type="button"
                  onClick={() => setMetricChart("states")}
                  className={`px-2 py-0.5 rounded cursor-pointer ${
                    metricChart === "states"
                      ? "bg-[var(--spock-surface)] text-[var(--spock-ink)] font-semibold shadow-2xs"
                      : "text-[var(--spock-ink-3)]"
                  }`}
                >
                  States
                </button>
                <button
                  type="button"
                  onClick={() => setMetricChart("models")}
                  className={`px-2 py-0.5 rounded cursor-pointer ${
                    metricChart === "models"
                      ? "bg-[var(--spock-surface)] text-[var(--spock-ink)] font-semibold shadow-2xs"
                      : "text-[var(--spock-ink-3)]"
                  }`}
                >
                  Models
                </button>
                <button
                  type="button"
                  onClick={() => setMetricChart("proofs")}
                  className={`px-2 py-0.5 rounded cursor-pointer ${
                    metricChart === "proofs"
                      ? "bg-[var(--spock-surface)] text-[var(--spock-ink)] font-semibold shadow-2xs"
                      : "text-[var(--spock-ink-3)]"
                  }`}
                >
                  Proofs
                </button>
              </div>
            </div>
            <div className="h-52 w-full">
              <ResponsiveContainer width="100%" height="100%">
                <AreaChart data={dailySeries as unknown as Record<string, unknown>[]}>
                  <defs>
                    <linearGradient id="spockTealFill" x1="0" y1="0" x2="0" y2="1">
                      <stop offset="5%" stopColor="#167282" stopOpacity={0.32} />
                      <stop offset="95%" stopColor="#167282" stopOpacity={0.02} />
                    </linearGradient>
                  </defs>
                  <CartesianGrid strokeDasharray="3 3" stroke="var(--spock-hair)" vertical={false} />
                  <XAxis
                    dataKey="label"
                    tick={{ fontSize: 10, fill: "var(--spock-ink-3)" }}
                    axisLine={false}
                    tickLine={false}
                    minTickGap={24}
                  />
                  <YAxis
                    tick={{ fontSize: 10, fill: "var(--spock-ink-3)" }}
                    axisLine={false}
                    tickLine={false}
                    width={42}
                    tickFormatter={(v) => formatCompactCount(Number(v))}
                  />
                  <Tooltip
                    contentStyle={{
                      background: "var(--spock-surface)",
                      border: "1px solid var(--spock-hair-strong)",
                      borderRadius: "8px",
                      fontSize: "11px",
                      color: "var(--spock-ink)",
                    }}
                  />
                  <Area
                    type="monotone"
                    dataKey={
                      metricChart === "states"
                        ? "statesChecked"
                        : metricChart === "models"
                          ? "modelsRun"
                          : "obligationsProved"
                    }
                    name={
                      metricChart === "states"
                        ? "App states"
                        : metricChart === "models"
                          ? "Models checked"
                          : "SMT obligations proved"
                    }
                    stroke="#167282"
                    strokeWidth={2}
                    fill="url(#spockTealFill)"
                    isAnimationActive={false}
                  />
                </AreaChart>
              </ResponsiveContainer>
            </div>
          </section>

          <section className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 space-y-3">
            <div className="flex items-center justify-between gap-2">
              <div>
                <h2 className="text-xs font-semibold">Simulation Runtime &amp; Campaigns</h2>
                <p className="text-[11px] text-[var(--spock-ink-3)]">
                  Daily compute minutes executed over the last {rangeDays} days
                </p>
              </div>
              <span className="text-[10px] font-mono text-[var(--spock-ink-3)]">minutes / day</span>
            </div>
            <div className="h-52 w-full">
              <ResponsiveContainer width="100%" height="100%">
                <BarChart data={dailySeries as unknown as Record<string, unknown>[]}>
                  <CartesianGrid strokeDasharray="3 3" stroke="var(--spock-hair)" vertical={false} />
                  <XAxis
                    dataKey="label"
                    tick={{ fontSize: 10, fill: "var(--spock-ink-3)" }}
                    axisLine={false}
                    tickLine={false}
                    minTickGap={24}
                  />
                  <YAxis
                    tick={{ fontSize: 10, fill: "var(--spock-ink-3)" }}
                    axisLine={false}
                    tickLine={false}
                    width={42}
                    tickFormatter={(v) => `${v}m`}
                  />
                  <Tooltip
                    contentStyle={{
                      background: "var(--spock-surface)",
                      border: "1px solid var(--spock-hair-strong)",
                      borderRadius: "8px",
                      fontSize: "11px",
                      color: "var(--spock-ink)",
                    }}
                  />
                  <Bar
                    dataKey="runtimeMin"
                    name="Runtime (min)"
                    fill="#167282"
                    radius={[4, 4, 0, 0]}
                    isAnimationActive={false}
                  />
                </BarChart>
              </ResponsiveContainer>
            </div>
          </section>
        </div>

        {/* Bottom 2-Column Operational Breakdown */}
        <div className="grid grid-cols-1 lg:grid-cols-5 gap-4">
          {/* Top Repositories Breakdown (3 cols) */}
          <section className="lg:col-span-3 rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden flex flex-col">
            <div className="px-4 py-3 border-b border-[var(--spock-hair)] flex items-center justify-between">
              <div className="flex items-center gap-2 text-xs font-semibold">
                <GitBranchIcon size={14} className="text-[var(--spock-teal)]" />
                <span>Repositories Coverage</span>
              </div>
              <button
                type="button"
                onClick={onOpenRepos}
                className="text-[11px] font-mono text-[var(--spock-teal)] hover:underline cursor-pointer"
              >
                All repos →
              </button>
            </div>
            {byRepo.length === 0 ? (
              <div className="p-8 text-center space-y-2.5 text-xs text-[var(--spock-ink-2)]">
                <div>No verification runs recorded yet.</div>
                {canStartCampaigns && (
                  <div className="flex justify-center">
                    <Button variant="secondary" size="sm" onClick={onNewCampaign}>
                      Launch first campaign
                    </Button>
                  </div>
                )}
              </div>
            ) : (
              <div className="overflow-x-auto">
                <table className="w-full border-collapse text-left text-xs">
                  <thead>
                    <tr className="border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[10px] font-medium text-[var(--spock-ink-3)]">
                      <th className="px-4 py-2 font-medium">Repository</th>
                      <th className="px-3 py-2 font-medium text-right">Models</th>
                      <th className="px-3 py-2 font-medium text-right">States</th>
                      <th className="px-3 py-2 font-medium text-right">Proved</th>
                      <th className="px-3 py-2 font-medium text-right">Runtime</th>
                      <th className="px-4 py-2 font-medium text-right">Bugs</th>
                    </tr>
                  </thead>
                  <tbody className="divide-y divide-[var(--spock-hair)]">
                    {byRepo.slice(0, 8).map((r) => (
                      <tr
                        key={r.repo}
                        onClick={() => onOpenRepo(r.repo)}
                        className="hover:bg-[var(--spock-paper)]/70 cursor-pointer transition-colors"
                      >
                        <td className="px-4 py-2.5">
                          <span className="inline-flex items-center gap-1.5 font-mono font-semibold">
                            <LangIcon value={r.ecosystem} size={13} />
                            <span className="truncate max-w-[200px]">{r.repo}</span>
                          </span>
                        </td>
                        <td className="px-3 py-2.5 text-right font-mono text-[var(--spock-ink-2)]">
                          {formatCompactCount(r.modelsRun)}
                        </td>
                        <td className="px-3 py-2.5 text-right font-mono text-[var(--spock-ink-2)]">
                          {formatCompactCount(r.statesChecked)}
                        </td>
                        <td className="px-3 py-2.5 text-right font-mono text-[var(--spock-teal)]">
                          {formatCompactCount(r.obligationsProved ?? 0)}
                        </td>
                        <td className="px-3 py-2.5 text-right font-mono text-[var(--spock-ink-2)]">
                          {formatRuntime(r.runtimeMs)}
                        </td>
                        <td className="px-4 py-2.5 text-right font-mono">
                          {r.findings > 0 ? (
                            <span className="px-1.5 py-0.5 rounded bg-rose-50 dark:bg-rose-950/40 text-rose-700 dark:text-rose-300 font-semibold">
                              {r.findings}
                            </span>
                          ) : (
                            <span className="text-[var(--spock-ink-3)]">0</span>
                          )}
                        </td>
                      </tr>
                    ))}
                  </tbody>
                </table>
              </div>
            )}
          </section>

          {/* Right rail: Active Runs + Compute Fleet + Recent Findings (2 cols) */}
          <div className="lg:col-span-2 space-y-4">
            {/* Compute Fleet Status */}
            <section className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 space-y-2.5">
              <div className="flex items-center justify-between">
                <div className="flex items-center gap-1.5 text-xs font-semibold">
                  <HardDrivesIcon size={14} className="text-[var(--spock-teal)]" />
                  <span>Compute Fleet</span>
                </div>
                <button
                  type="button"
                  onClick={onOpenNodes}
                  className="text-[11px] font-mono text-[var(--spock-teal)] hover:underline cursor-pointer"
                >
                  Manage →
                </button>
              </div>
              <div className="flex items-center justify-between text-xs font-mono">
                <span className="text-[var(--spock-ink-2)]">Spock Cloud Containers</span>
                <span className="text-emerald-600 dark:text-emerald-400">ready</span>
              </div>
              <div className="flex items-center justify-between text-xs font-mono">
                <span className="text-[var(--spock-ink-2)]">Joined Local Nodes</span>
                <span>
                  {onlineNodes.length > 0 ? (
                    <span className="text-emerald-600 dark:text-emerald-400">
                      {onlineNodes.length} online ({freeSlots}/{totalSlots} free)
                    </span>
                  ) : (
                    <span className="text-[var(--spock-ink-3)]">none joined</span>
                  )}
                </span>
              </div>
            </section>

            {/* Live Campaigns */}
            {activeRuns.length > 0 && (
              <section className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
                <div className="px-4 py-2.5 border-b border-[var(--spock-hair)] text-xs font-semibold flex items-center gap-1.5">
                  <span className="w-1.5 h-1.5 rounded-full bg-[var(--spock-teal)] animate-pulse" />
                  <span>Live Campaigns ({activeRuns.length})</span>
                </div>
                <div className="divide-y divide-[var(--spock-hair)]">
                  {activeRuns.slice(0, 4).map((run) => (
                    <button
                      key={run.campaignId}
                      type="button"
                      onClick={() => onOpenCampaign(run.campaignId)}
                      className="w-full px-4 py-2.5 flex items-center justify-between gap-2 text-xs hover:bg-[var(--spock-paper)] cursor-pointer text-left"
                    >
                      <span className="font-mono font-semibold truncate">{run.repo}</span>
                      <span className="font-mono text-[11px] text-[var(--spock-teal)] shrink-0">
                        {formatClock(nowMs - run.startedAt)}
                      </span>
                    </button>
                  ))}
                </div>
              </section>
            )}

            {/* Recent Verified Findings */}
            <section className="rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
              <div className="px-4 py-2.5 border-b border-[var(--spock-hair)] text-xs font-semibold flex items-center gap-1.5">
                <ShieldWarningIcon size={14} className="text-rose-500" />
                <span>Latest Verified Findings</span>
              </div>
              {recentFindings.length === 0 ? (
                <div className="p-4 text-xs text-[var(--spock-ink-3)]">
                  No verified findings yet.
                </div>
              ) : (
                <div className="divide-y divide-[var(--spock-hair)]">
                  {recentFindings.slice(0, 4).map((f) => {
                    const isAdv =
                      !f.securityTriage || f.securityTriage.disclosurePath !== "public_pr";
                    return (
                      <button
                        key={f.id}
                        type="button"
                        onClick={() => onOpenFinding(f.id, isAdv)}
                        className="w-full px-4 py-2.5 flex items-center justify-between gap-2 text-xs hover:bg-[var(--spock-paper)] cursor-pointer text-left"
                      >
                        <div className="min-w-0">
                          <div className="font-medium truncate">{f.title}</div>
                          <div className="text-[10px] font-mono text-[var(--spock-ink-3)]">
                            {f.repo} · {isAdv ? f.ghsaId ?? "Private Advisory" : `PR #${f.githubPrNumber ?? ""}`}
                          </div>
                        </div>
                        <ArrowRightIcon size={13} className="text-[var(--spock-ink-3)] shrink-0" />
                      </button>
                    );
                  })}
                </div>
              )}
            </section>
          </div>
        </div>
      </div>
    </main>
  );
}
