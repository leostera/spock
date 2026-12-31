import { Button, Loader } from "@cloudflare/kumo";
import {
  CheckCircleIcon,
  StopCircleIcon,
  WarningCircleIcon,
  XCircleIcon,
} from "@phosphor-icons/react";
import { useEffect, useMemo, useRef } from "react";
import type { JobLogEntry, JobRecord } from "./types.ts";

function shortRunner(id: string): string {
  if (!id) return "—";
  if (/^[0-9a-f]{24,}$/i.test(id)) return `node·${id.slice(0, 8)}`;
  if (id.length > 18) return `${id.slice(0, 15)}…`;
  return id;
}

function tryParseJson(raw: string): Record<string, unknown> | null {
  const s = raw.trim();
  if (!s.startsWith("{") || !s.endsWith("}")) return null;
  try {
    const parsed: unknown = JSON.parse(s);
    return parsed && typeof parsed === "object" && !Array.isArray(parsed)
      ? (parsed as Record<string, unknown>)
      : null;
  } catch {
    return null;
  }
}

function formatStateObj(obj: unknown): string {
  if (!obj || typeof obj !== "object") return String(obj ?? "");
  return Object.entries(obj as Record<string, unknown>)
    .map(([k, v]) => `${k}=${typeof v === "object" ? JSON.stringify(v) : String(v)}`)
    .join(", ");
}

function summarizeJsonLog(obj: Record<string, unknown>): string {
  if (typeof obj.obligations === "number") {
    const proved = typeof obj.proved === "number" ? obj.proved : 0;
    const failures = Array.isArray(obj.failures) ? obj.failures.length : 0;
    const outcome =
      obj.outcome && typeof obj.outcome === "object"
        ? String((obj.outcome as Record<string, unknown>).kind ?? "")
        : "";
    return `prove ${outcome || "done"}: ${proved}/${obj.obligations} proved${failures > 0 ? `, ${failures} failed` : ""}`;
  }
  if (typeof obj.distinct === "number" || typeof obj.states === "number") {
    const st = Number(obj.distinct ?? obj.states ?? 0).toLocaleString();
    const depth = obj.depth ?? "?";
    const verdict =
      typeof obj.verdict === "string"
        ? obj.verdict
        : obj.outcome && typeof obj.outcome === "object"
          ? String((obj.outcome as Record<string, unknown>).kind ?? "done")
          : "done";
    return `check ${verdict}: ${st} states · depth ${depth}`;
  }
  if (typeof obj.passed === "boolean") {
    const seeds = obj.seeds_run ?? obj.seeds ?? "?";
    const failedSeed = obj.failed_seed != null ? ` · failed_seed=${obj.failed_seed}` : "";
    return `test ${obj.passed ? "passed" : "failed"}: ${seeds} seeds${failedSeed}`;
  }
  if (typeof obj.error === "string") return obj.error;
  const keys = Object.keys(obj).slice(0, 4).join(", ");
  return `json {${keys}}`;
}

function extractSpockReport(
  job: JobRecord,
  logs: JobLogEntry[],
): Record<string, unknown> | null {
  if (job.output && typeof job.output === "object" && !Array.isArray(job.output)) {
    const out = job.output as Record<string, unknown>;
    if (out.result && typeof out.result === "object" && !Array.isArray(out.result)) {
      return out.result as Record<string, unknown>;
    }
    if (typeof out.stdout === "string") {
      const parsed = tryParseJson(out.stdout);
      if (parsed) return parsed;
    }
    if ("obligations" in out || "failures" in out || "distinct" in out || "passed" in out) {
      return out;
    }
  }
  for (let i = logs.length - 1; i >= 0; i--) {
    const parsed = tryParseJson(logs[i].message);
    if (
      parsed &&
      ("obligations" in parsed || "failures" in parsed || "distinct" in parsed || "passed" in parsed)
    ) {
      return parsed;
    }
  }
  return null;
}

function StatusDot({ status }: { status: JobRecord["status"] }) {
  switch (status) {
    case "running":
      return <Loader size="sm" />;
    case "passed":
      return <CheckCircleIcon size={15} weight="fill" className="text-emerald-600 shrink-0" />;
    case "failed":
      return <XCircleIcon size={15} weight="fill" className="text-rose-600 shrink-0" />;
    case "cancelled":
      return <StopCircleIcon size={15} weight="fill" className="text-[var(--spock-ink-3)] shrink-0" />;
    case "error":
      return <WarningCircleIcon size={15} weight="fill" className="text-amber-600 shrink-0" />;
  }
}

function statusPillClass(status: JobRecord["status"]): string {
  switch (status) {
    case "running":
      return "bg-sky-50 text-sky-700 border-sky-200 dark:bg-sky-950/50 dark:text-sky-300 dark:border-sky-800";
    case "passed":
      return "bg-emerald-50 text-emerald-700 border-emerald-200 dark:bg-emerald-950/50 dark:text-emerald-300 dark:border-emerald-800";
    case "failed":
      return "bg-rose-50 text-rose-700 border-rose-200 dark:bg-rose-950/50 dark:text-rose-300 dark:border-rose-800";
    case "cancelled":
      return "bg-[var(--spock-paper)] text-[var(--spock-ink-2)] border-[var(--spock-hair)]";
    case "error":
    default:
      return "bg-amber-50 text-amber-700 border-amber-200 dark:bg-amber-950/50 dark:text-amber-300 dark:border-amber-800";
  }
}

function levelColor(level: JobLogEntry["level"]): string {
  if (level === "error") return "text-rose-600 dark:text-rose-400 font-semibold";
  if (level === "warn") return "text-amber-600 dark:text-amber-400 font-semibold";
  return "text-[var(--spock-ink-3)]";
}

function ParsedReportSection({ report }: { report: Record<string, unknown> }) {
  const failures = Array.isArray(report.failures)
    ? (report.failures as Record<string, unknown>[])
    : [];
  const trace = Array.isArray(report.trace)
    ? (report.trace as Record<string, unknown>[])
    : [];
  const obligations = typeof report.obligations === "number" ? report.obligations : null;
  const proved = typeof report.proved === "number" ? report.proved : null;
  const distinct = typeof report.distinct === "number" ? report.distinct : null;
  const depth = typeof report.depth === "number" ? report.depth : null;
  const seedsRun = typeof report.seeds_run === "number" ? report.seeds_run : null;
  const failedSeed = report.failed_seed != null ? String(report.failed_seed) : null;

  return (
    <div className="px-5 py-3.5 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] space-y-3">
      {/* Compact Result Summary Strip */}
      <div className="flex flex-wrap items-center gap-x-5 gap-y-1 text-xs font-mono">
        {typeof report.model === "string" && (
          <span>
            <span className="text-[var(--spock-ink-3)]">Model </span>
            <span className="text-[var(--spock-ink)] font-medium">{report.model}</span>
          </span>
        )}
        {obligations !== null && (
          <span>
            <span className="text-[var(--spock-ink-3)]">Obligations </span>
            <span className="text-[var(--spock-ink)] font-medium">
              {proved ?? 0}/{obligations} proved
            </span>
          </span>
        )}
        {distinct !== null && (
          <span>
            <span className="text-[var(--spock-ink-3)]">States </span>
            <span className="text-[var(--spock-ink)] font-medium">{distinct.toLocaleString()}</span>
          </span>
        )}
        {depth !== null && (
          <span>
            <span className="text-[var(--spock-ink-3)]">Depth </span>
            <span className="text-[var(--spock-ink)] font-medium">{depth}</span>
          </span>
        )}
        {seedsRun !== null && (
          <span>
            <span className="text-[var(--spock-ink-3)]">Seeds </span>
            <span className="text-[var(--spock-ink)] font-medium">{seedsRun}</span>
          </span>
        )}
        {failedSeed && (
          <span>
            <span className="text-[var(--spock-ink-3)]">Failed seed </span>
            <span className="text-rose-600 dark:text-rose-400 font-semibold">{failedSeed}</span>
          </span>
        )}
      </div>

      {/* Proof Obligations / Counterexample Failures */}
      {failures.length > 0 && (
        <div className="space-y-2">
          {failures.map((f, i) => {
            const reach =
              f.reachability && typeof f.reachability === "object"
                ? (f.reachability as Record<string, unknown>)
                : null;
            const reachKind = typeof reach?.kind === "string" ? reach.kind : null;
            const reachTrace = Array.isArray(reach?.trace)
              ? (reach.trace as Record<string, unknown>[])
              : [];
            const post =
              f.post && typeof f.post === "object"
                ? (f.post as Record<string, unknown>)
                : null;
            return (
              <div
                key={i}
                className="rounded-md border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-3 space-y-2"
              >
                <div className="flex flex-wrap items-center justify-between gap-2 text-xs">
                  <div className="flex items-center gap-2 font-mono">
                    <span className="size-1.5 rounded-full bg-rose-500 shrink-0" />
                    <span className="font-semibold text-[var(--spock-ink)]">
                      {String(f.label ?? f.kind ?? `Failure #${i + 1}`)}
                    </span>
                  </div>
                  {reachKind && (
                    <span
                      className={`text-[11px] font-mono px-1.5 py-0.5 rounded border ${
                        reachKind === "reachable"
                          ? "bg-rose-50 text-rose-700 border-rose-200 dark:bg-rose-950/40 dark:text-rose-300 dark:border-rose-800"
                          : "bg-[var(--spock-paper)] text-[var(--spock-ink-3)] border-[var(--spock-hair)]"
                      }`}
                    >
                      {reachKind}
                    </span>
                  )}
                </div>

                {Boolean(f.state || post) && (
                  <div className="text-[11px] font-mono text-[var(--spock-ink-2)] flex flex-wrap items-center gap-1.5">
                    {Boolean(f.state) && (
                      <code className="px-1.5 py-0.5 rounded bg-[var(--spock-paper)] border border-[var(--spock-hair)] text-[var(--spock-ink)]">
                        {formatStateObj(f.state)}
                      </code>
                    )}
                    {Boolean(f.action) && (
                      <span className="text-[var(--spock-ink-3)]">
                        —{String(f.action)}→
                      </span>
                    )}
                    {Boolean(post?.state) && (
                      <code className="px-1.5 py-0.5 rounded bg-rose-50/70 dark:bg-rose-950/30 border border-rose-200 dark:border-rose-800 text-rose-800 dark:text-rose-200">
                        {formatStateObj(post?.state)}
                      </code>
                    )}
                  </div>
                )}

                {reachTrace.length > 0 && (
                  <div className="pt-1.5 border-t border-[var(--spock-hair)] space-y-1">
                    <div className="text-[10px] font-mono uppercase tracking-wider text-[var(--spock-ink-3)]">
                      Counterexample trace ({reachTrace.length} steps)
                    </div>
                    <ol className="space-y-0.5 font-mono text-[11px]">
                      {reachTrace.map((step, sIdx) => (
                        <li key={sIdx} className="flex items-baseline gap-2">
                          <span className="text-[var(--spock-ink-3)] w-5 text-right shrink-0">
                            {sIdx}.
                          </span>
                          <span className="text-[var(--spock-teal)] shrink-0">
                            {String(step.action ?? "step")}
                          </span>
                          <span className="text-[var(--spock-ink)]">
                            {formatStateObj(step.state)}
                          </span>
                        </li>
                      ))}
                    </ol>
                  </div>
                )}
              </div>
            );
          })}
        </div>
      )}

      {/* Check Counterexample Trace */}
      {failures.length === 0 && trace.length > 0 && (
        <div className="rounded-md border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-3 space-y-1">
          <div className="text-[10px] font-mono uppercase tracking-wider text-[var(--spock-ink-3)]">
            Trace ({trace.length} steps)
          </div>
          <ol className="space-y-0.5 font-mono text-[11px]">
            {trace.map((step, sIdx) => (
              <li key={sIdx} className="flex items-baseline gap-2">
                <span className="text-[var(--spock-ink-3)] w-5 text-right shrink-0">{sIdx}.</span>
                <span className="text-[var(--spock-teal)] shrink-0">
                  {String(step.action ?? "step")}
                </span>
                <span className="text-[var(--spock-ink)]">{formatStateObj(step.state)}</span>
              </li>
            ))}
          </ol>
        </div>
      )}
    </div>
  );
}

export function JobDetail({
  job,
  logs,
  cancelling,
  onCancel,
}: {
  job: JobRecord | null;
  logs: JobLogEntry[];
  cancelling: boolean;
  onCancel: () => void;
}) {
  const endRef = useRef<HTMLDivElement | null>(null);

  useEffect(() => {
    endRef.current?.scrollIntoView({ behavior: "smooth", block: "nearest" });
  }, [logs.length]);

  const parsedReport = useMemo(
    () => (job ? extractSpockReport(job, logs) : null),
    [job, logs],
  );

  if (!job) {
    return (
      <div className="flex-1 min-w-0 min-h-0 flex items-center justify-center bg-[var(--spock-surface)] text-xs font-mono text-[var(--spock-ink-3)]">
        Select a job.
      </div>
    );
  }

  return (
    <div className="flex-1 min-w-0 min-h-0 flex flex-col bg-[var(--spock-surface)] overflow-hidden">
      {/* Crisp Light Header */}
      <div className="px-5 py-3 border-b border-[var(--spock-hair)] flex flex-wrap items-center justify-between gap-3 shrink-0">
        <div className="flex items-center gap-2.5 min-w-0">
          <StatusDot status={job.status} />
          <div className="min-w-0">
            <div className="flex items-center gap-2 min-w-0">
              <span className="font-mono text-xs font-semibold uppercase text-[var(--spock-ink-3)]">
                {job.kind}
              </span>
              <span className="font-mono text-sm font-semibold text-[var(--spock-ink)] truncate">
                {job.spec}
                {job.testName ? `::${job.testName}` : ""}
              </span>
              {job.executionTier === "tier1-dynamic" && (
                <span
                  title="Executed in containerless Tier-1 Dynamic Worker (zero containers)"
                  className="px-1.5 py-0.5 rounded border border-teal-200 bg-teal-50 text-teal-800 dark:border-teal-800/60 dark:bg-teal-950/40 dark:text-teal-300 font-mono text-[10px] font-semibold shrink-0"
                >
                  Tier-1
                </span>
              )}
              {job.executionTier === "tier2-promoted" && (
                <span
                  title={job.promotionReason ?? "Promoted from Tier-1 Dynamic Worker to Tier-2 Container"}
                  className="px-1.5 py-0.5 rounded border border-amber-200 bg-amber-50 text-amber-800 dark:border-amber-800/60 dark:bg-amber-950/40 dark:text-amber-300 font-mono text-[10px] font-semibold shrink-0"
                >
                  Promoted → Tier-2
                </span>
              )}
              {job.executionTier === "tier2-container" && (
                <span
                  title="Executed in Tier-2 Cloudflare Container"
                  className="px-1.5 py-0.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[var(--spock-ink-3)] font-mono text-[10px] shrink-0"
                >
                  Tier-2
                </span>
              )}
            </div>
            <div className="text-[11px] font-mono text-[var(--spock-ink-3)] mt-0.5 flex flex-wrap items-center gap-x-2">
              <span>
                {job.shardsCompleted}/{job.shardsRequested} shards
              </span>
              {job.wallMs != null && (
                <>
                  <span>·</span>
                  <span>{job.wallMs}ms</span>
                </>
              )}
              {job.summary && (
                <>
                  <span>·</span>
                  <span>{job.summary}</span>
                </>
              )}
              {job.user && (
                <>
                  <span>·</span>
                  <span>by {job.user}</span>
                </>
              )}
              <span>·</span>
              <span>{job.id.slice(0, 8)}</span>
            </div>
          </div>
        </div>

        <div className="flex items-center gap-2 shrink-0">
          {job.status === "running" && (
            <Button
              size="sm"
              variant="secondary"
              disabled={cancelling}
              icon={<StopCircleIcon size={13} />}
              onClick={onCancel}
            >
              {cancelling ? "Cancelling…" : "Cancel"}
            </Button>
          )}
          <span
            className={`px-2 py-0.5 rounded-md border text-[11px] font-mono font-medium ${statusPillClass(job.status)}`}
          >
            {job.status}
          </span>
        </div>
      </div>

      {/* Scrollable Body: Structured Report + Clean Event Stream + Raw JSON */}
      <div className="flex-1 min-h-0 overflow-y-auto">
        {parsedReport && <ParsedReportSection report={parsedReport} />}

        {/* Event Stream Table */}
        <div className="px-5 py-3">
          <div className="text-[11px] font-mono text-[var(--spock-ink-3)] mb-2">
            Events ({logs.length})
          </div>

          {logs.length === 0 ? (
            <div className="text-xs font-mono text-[var(--spock-ink-3)] py-4">
              Waiting for events…
            </div>
          ) : (
            <div className="rounded-md border border-[var(--spock-hair)] divide-y divide-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
              {logs.map((entry) => {
                const jsonPayload = tryParseJson(entry.message);
                return (
                  <div
                    key={entry.seq}
                    className="cloud-job-log px-3 py-1.5 text-xs font-mono flex items-baseline gap-3 hover:bg-[var(--spock-paper)]"
                  >
                    <span className="text-[var(--spock-ink-3)] w-[84px] shrink-0 tabular-nums">
                      {new Date(entry.ts).toISOString().slice(11, 23)}
                    </span>
                    <span className={`uppercase w-[42px] shrink-0 text-[11px] ${levelColor(entry.level)}`}>
                      {entry.level}
                    </span>
                    <span
                      title={entry.runnerId}
                      className="text-[var(--spock-ink-3)] w-[112px] shrink-0 truncate"
                    >
                      {shortRunner(entry.runnerId)}
                    </span>
                    <div className="flex-1 min-w-0 text-[var(--spock-ink)] break-words">
                      {jsonPayload ? (
                        <details>
                          <summary className="cursor-pointer text-[var(--spock-teal)] hover:underline">
                            {summarizeJsonLog(jsonPayload)}
                          </summary>
                          <pre className="mt-1.5 p-2.5 rounded bg-[var(--spock-paper)] border border-[var(--spock-hair)] overflow-x-auto text-[11px] leading-[1.45] text-[var(--spock-ink)]">
                            {JSON.stringify(jsonPayload, null, 2)}
                          </pre>
                        </details>
                      ) : (
                        <span className="whitespace-pre-wrap">{entry.message}</span>
                      )}
                    </div>
                  </div>
                );
              })}
            </div>
          )}

          {job.output !== undefined && (
            <details className="mt-3">
              <summary className="cursor-pointer text-xs font-mono text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)]">
                Raw JSON Output
              </summary>
              <pre className="mt-1.5 p-3 rounded-md bg-[var(--spock-paper)] border border-[var(--spock-hair)] overflow-x-auto text-[11px] font-mono leading-[1.45] text-[var(--spock-ink)]">
                {JSON.stringify(job.output, null, 2)}
              </pre>
            </details>
          )}
          <div ref={endRef} />
        </div>
      </div>
    </div>
  );
}
