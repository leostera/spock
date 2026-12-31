import { Badge, Banner, Button } from "@cloudflare/kumo";
import {
  ArrowsClockwiseIcon,
  CheckCircleIcon,
  CloudIcon,
  PlayIcon,
  SealCheckIcon,
  SparkleIcon,
  StopCircleIcon,
  WrenchIcon,
} from "@phosphor-icons/react";
import { useEffect, useState } from "react";
import { parseWasmCheckVerdict } from "./helpers.ts";
import { SpockEditor } from "./SpockEditor.tsx";
import { SpockSelect } from "./SpockSelect.tsx";
import {
  type WasmCheckReport,
  type WasmLintReport,
  type WasmValidateReport,
  useSpockWasm,
} from "./useSpockWasm.ts";

const PRESETS: ReadonlyArray<{ label: string; filename: string; source: string }> = [
  {
    label: "Counter",
    filename: "spec/counter.spock",
    source: `struct State {
    n: 0..=4,
}

impl State {
    action init() -> State {
        State { n: 0 }
    }

    action inc(self) -> State {
        require self.n < 4;
        State { n: self.n + 1 }
    }

    action reset(self) -> State {
        require self.n == 4;
        State { n: 0 }
    }

    action next(self) -> State {
        any {
            self.inc(),
            self.reset(),
        }
    }

    fn bounded(self) -> Bool {
        self.n >= 0 && self.n <= 4
    }
}

model bounded_counter {
    init = State::init;
    next = State::next;
    invariants = [State::bounded];
}
`,
  },
  {
    label: "2PC (bug)",
    filename: "spec/tcommit.spock",
    source: `type RM;

type RMState = | Working | Prepared | Committed | Aborted

struct State {
    rm_state: Map<RM, RMState>,
}

impl State {
    action init() -> State {
        State { rm_state: { rm -> Working for rm: RM } }
    }

    fn can_commit(self) -> Bool {
        all rm: RM { self.rm_state[rm] == Prepared || self.rm_state[rm] == Committed }
    }

    action prepare(self, rm: RM) -> State {
        require self.rm_state[rm] == Working;
        Self { ..self, rm_state: self.rm_state.update(rm, Prepared) }
    }

    action decide(self, rm: RM) -> State {
        any {
            {
                require self.rm_state[rm] == Prepared && self.can_commit();
                Self { ..self, rm_state: self.rm_state.update(rm, Committed) }
            },
            {
                require self.rm_state[rm] in {Working, Prepared};
                Self { ..self, rm_state: self.rm_state.update(rm, Aborted) }
            },
        }
    }

    action next(self) -> State {
        any rm: RM { any { self.prepare(rm), self.decide(rm) } }
    }

    fn consistent(self) -> Bool {
        all rm1: RM, rm2: RM { !(self.rm_state[rm1] == Aborted && self.rm_state[rm2] == Committed) }
    }
}

model three_rms {
    type RM = {r1, r2, r3};
    init = State::init;
    next = State::next;
    invariants = [State::consistent];
    deadlock = false;
}
`,
  },
  {
    label: "Die Hard",
    filename: "spec/die_hard.spock",
    source: `struct State {
    big: 0..=5,
    small: 0..=3,
}

fn min(m: Int, n: Int) -> Int {
    if m < n { m } else { n }
}

impl State {
    action init() -> State {
        State { big: 0, small: 0 }
    }

    action next(self) -> State {
        any {
            Self { ..self, small: 3 },
            Self { ..self, big: 5 },
            Self { ..self, small: 0 },
            Self { ..self, big: 0 },
            {
                let big = min(self.big + self.small, 5);
                State { big, small: self.small - (big - self.big) }
            },
            {
                let small = min(self.big + self.small, 3);
                State { big: self.big - (small - self.small), small }
            },
        }
    }

    fn not_solved(self) -> Bool {
        self.big != 4
    }
}

model die_hard {
    init = State::init;
    next = State::next;
    invariants = [State::not_solved];
}
`,
  },
];

export function PlaygroundView({
  operator = false,
  onCloudJobCreated,
}: {
  operator?: boolean;
  onCloudJobCreated?: (jobId: string) => void;
}) {
  const wasm = useSpockWasm();
  const isReady = wasm.status === "ready";
  const [filename, setFilename] = useState(PRESETS[0].filename);
  const [source, setSource] = useState(PRESETS[0].source);
  const [model, setModel] = useState("");
  const [validation, setValidation] = useState<WasmValidateReport | null>(null);
  const [validating, setValidating] = useState(false);
  const [localCheck, setLocalCheck] = useState<{ report: WasmCheckReport; ms: number } | null>(null);
  const [lintReport, setLintReport] = useState<WasmLintReport | null>(null);
  const [busy, setBusy] = useState(false);
  const [proving, setProving] = useState(false);
  const [cloudBusy, setCloudBusy] = useState(false);
  const [proveResult, setProveResult] = useState<{
    ok: boolean;
    exit_code: number;
    stdout: string;
    stderr: string;
    wall_ms: number;
    solver: string;
    target: string;
    obligations_proved: number;
  } | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [notice, setNotice] = useState<string | null>(null);

  useEffect(() => {
    if (!isReady || busy) {
      setValidating(false);
      return;
    }
    let cancelled = false;
    setValidating(true);
    const t = window.setTimeout(() => {
      wasm
        .validate(source, { path: filename })
        .then((res) => {
          if (!cancelled) setValidation(res.result);
        })
        .catch(() => {
          if (!cancelled) setValidation(null);
        })
        .finally(() => {
          if (!cancelled) setValidating(false);
        });
    }, 180);
    return () => {
      cancelled = true;
      window.clearTimeout(t);
    };
  }, [isReady, busy, wasm.validate, source, filename]);

  async function runCheck() {
    if (!isReady) return;
    setBusy(true);
    setError(null);
    setNotice(null);
    try {
      const res = await wasm.check(source, {
        path: filename,
        ...(model ? { model } : {}),
        maxDistinct: 50_000,
      });
      setLocalCheck({ report: res.result, ms: res.ms });
    } catch (err) {
      if (err instanceof Error && err.message === "cancelled") return;
      setError(err instanceof Error ? err.message : String(err));
    } finally {
      setBusy(false);
    }
  }

  async function runFormat() {
    if (!isReady) return;
    setError(null);
    try {
      const res = await wasm.format(source);
      if (typeof res.result === "string") {
        setSource(res.result);
        setNotice("Formatted.");
      }
    } catch (err) {
      setError(err instanceof Error ? err.message : String(err));
    }
  }

  async function runLint() {
    if (!isReady) return;
    setError(null);
    try {
      const res = await wasm.lint(source, {
        path: filename,
        ...(model ? { model } : {}),
      });
      setLintReport(res.result);
    } catch (err) {
      setError(err instanceof Error ? err.message : String(err));
    }
  }

  async function runProve() {
    setProving(true);
    setError(null);
    setNotice(null);
    try {
      const res = await fetch("/api/prove", {
        method: "POST",
        credentials: "same-origin",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          filename,
          source,
          ...(model ? { model } : {}),
        }),
      });
      const data = (await res.json().catch(() => ({}))) as {
        ok?: boolean;
        exit_code?: number;
        stdout?: string;
        stderr?: string;
        wall_ms?: number;
        solver?: string;
        target?: string;
        obligations_proved?: number;
        error?: string;
      };
      if (!res.ok && !data.stdout && !data.stderr) {
        throw new Error(data.error ?? `HTTP ${res.status}`);
      }
      setProveResult({
        ok: Boolean(data.ok),
        exit_code: data.exit_code ?? (res.ok ? 0 : 1),
        stdout: data.stdout ?? "",
        stderr: data.stderr ?? data.error ?? "",
        wall_ms: data.wall_ms ?? 0,
        solver: data.solver ?? "native",
        target: data.target ?? "cloud-runner",
        obligations_proved: data.obligations_proved ?? 0,
      });
    } catch (err) {
      setError(err instanceof Error ? err.message : String(err));
    } finally {
      setProving(false);
    }
  }

  async function runInCloud() {
    setCloudBusy(true);
    setError(null);
    setNotice(null);
    try {
      const res = await fetch("/api/run", {
        method: "POST",
        credentials: "same-origin",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({
          filename,
          source,
          ...(model ? { model } : {}),
        }),
      });
      const data = (await res.json().catch(() => ({}))) as {
        job_id?: string;
        job?: { id?: string };
        error?: string;
      };
      if (!res.ok) throw new Error(data.error ?? `HTTP ${res.status}`);
      const jobId = data.job_id ?? data.job?.id;
      if (jobId && onCloudJobCreated) {
        onCloudJobCreated(jobId);
      } else {
        setNotice("Submitted cloud job.");
      }
    } catch (err) {
      setError(err instanceof Error ? err.message : String(err));
    } finally {
      setCloudBusy(false);
    }
  }

  return (
    <div className="cloud-playground flex-1 flex flex-col min-h-0 overflow-hidden">
      <div className="px-4 py-2 border-b border-[var(--spock-hair)] bg-[var(--spock-surface)] flex flex-wrap items-center justify-between gap-2 shrink-0">
        <div className="flex flex-wrap items-center gap-2">
          <SpockSelect
            value={filename}
            onChange={(nextFilename) => {
              const preset = PRESETS.find((p) => p.filename === nextFilename);
              if (!preset) return;
              setFilename(preset.filename);
              setSource(preset.source);
              setModel("");
              setLocalCheck(null);
              setProveResult(null);
              setLintReport(null);
              setError(null);
              setNotice(null);
            }}
            aria-label="Sample spec"
            size="sm"
            className="w-44"
            options={PRESETS.map((p) => ({ value: p.filename, label: p.label }))}
          />
          {validation && validation.models.length > 0 && (
            <SpockSelect
              value={model || "__all__"}
              onChange={(v) => setModel(v === "__all__" ? "" : v)}
              aria-label="Select Spock model"
              size="sm"
              className="w-40"
              options={[
                { value: "__all__", label: "All models" },
                ...validation.models.map((m) => ({ value: m, label: m })),
              ]}
            />
          )}
        </div>

        <div className="cloud-toolbar flex items-center gap-2">
          {notice && <span className="text-[11px] text-[var(--spock-teal)]">{notice}</span>}
          {validation && (
            <Badge variant={validation.ok ? "success" : "error"}>
              {validating ? "…" : validation.ok ? "ok" : `${validation.diagnostics.length} err`}
            </Badge>
          )}
          <Button size="sm" variant="secondary" disabled={!isReady} onClick={() => void runFormat()}>
            <SparkleIcon size={12} />
            <span>Format</span>
          </Button>
          <Button size="sm" variant="secondary" disabled={!isReady} onClick={() => void runLint()}>
            <WrenchIcon size={12} />
            <span>Lint</span>
          </Button>
          <Button
            size="sm"
            variant="secondary"
            disabled={proving}
            onClick={() => void runProve()}
          >
            <SealCheckIcon size={13} />
            <span>{proving ? "Proving…" : "Prove (SMT)"}</span>
          </Button>
          <Button
            size="sm"
            variant="primary"
            disabled={!isReady || busy}
            onClick={() => void runCheck()}
          >
            <PlayIcon size={12} weight="fill" />
            <span>
              {busy
                ? "Checking…"
                : isReady
                  ? "Check in Browser"
                  : wasm.status === "error"
                    ? "WASM Error"
                    : "Loading WASM…"}
            </span>
          </Button>
          {busy && (
            <Button
              size="sm"
              variant="secondary"
              onClick={() => {
                wasm.cancel();
                setBusy(false);
                setNotice("Cancelled check and restarted WASM worker.");
              }}
            >
              <StopCircleIcon size={13} />
              <span>Cancel</span>
            </Button>
          )}
          {wasm.status === "error" && (
            <Button size="sm" variant="secondary" onClick={() => wasm.cancel()}>
              <ArrowsClockwiseIcon size={13} />
              <span>Retry WASM</span>
            </Button>
          )}
          {operator && (
            <Button
              size="sm"
              variant="secondary"
              disabled={cloudBusy}
              onClick={() => void runInCloud()}
            >
              <CloudIcon size={13} />
              <span>{cloudBusy ? "Running…" : "Run in Cloud"}</span>
            </Button>
          )}
        </div>
      </div>

      {wasm.status === "error" && (
        <div className="px-4 py-2 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] shrink-0 flex items-center justify-between gap-3">
          <div className="flex-1 min-w-0">
            <Banner variant="error">
              spock.wasm failed to initialize: {wasm.initError ?? "unknown error"}
            </Banner>
          </div>
          <Button size="sm" variant="secondary" onClick={() => wasm.cancel()}>
            <ArrowsClockwiseIcon size={12} />
            <span>Retry</span>
          </Button>
        </div>
      )}

      {error && (
        <div className="px-4 py-2 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] shrink-0">
          <Banner variant="error">{error}</Banner>
        </div>
      )}

      <div className="cloud-playground-panes flex-1 min-h-0 flex flex-col lg:flex-row overflow-hidden">
        <SpockEditor
          value={source}
          onChange={setSource}
          diagnostics={validation?.diagnostics ?? []}
        />

        <div className="w-full lg:w-[360px] xl:w-[400px] shrink-0 overflow-y-auto p-3.5 space-y-3 border-t lg:border-t-0 lg:border-l border-[var(--spock-hair)] bg-[var(--spock-paper)]">
          {!localCheck &&
            !proveResult &&
            !lintReport &&
            (!validation || validation.diagnostics.length === 0) && (
              <div className="p-4 rounded-lg border border-dashed border-[var(--spock-hair)] bg-[var(--spock-surface)] text-xs text-[var(--spock-ink-2)] space-y-1.5">
                <div className="font-semibold text-[var(--spock-ink)] flex items-center gap-1.5">
                  <CheckCircleIcon size={14} className="text-[var(--spock-teal)]" />
                  <span>Spock Model Checker &amp; Native SMT Prover</span>
                </div>
                <p className="leading-relaxed">
                  Click <strong>Check in Browser</strong> for instant <code>spock.wasm</code>{" "}
                  bounded exploration, or <strong>Prove (SMT)</strong> to prove invariants by
                  induction via <code>spock_smt</code>.
                </p>
              </div>
            )}

          {proveResult && (
            <div className="rounded-md border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-3 space-y-2">
              <div className="flex items-center justify-between text-[11px] font-mono">
                <span className="font-semibold">
                  Prove · {proveResult.wall_ms.toFixed(0)}ms
                </span>
                <Badge variant={proveResult.ok ? "success" : "error"}>
                  {proveResult.ok ? "proved" : "counterexample / failed"}
                </Badge>
              </div>
              <div className="text-[11px] font-mono text-[var(--spock-ink-3)] flex items-center justify-between">
                <span>
                  {proveResult.obligations_proved} obligation
                  {proveResult.obligations_proved === 1 ? "" : "s"} proved
                </span>
                <span>{proveResult.target}</span>
              </div>
              {(proveResult.stdout || proveResult.stderr) && (
                <pre className="p-2.5 rounded bg-[var(--spock-paper)] border border-[var(--spock-hair)] text-[11px] font-mono overflow-x-auto max-h-72 text-[var(--spock-ink)] whitespace-pre-wrap leading-[1.45]">
                  {[proveResult.stdout, proveResult.stderr].filter(Boolean).join("\n")}
                </pre>
              )}
            </div>
          )}

          {validation && validation.diagnostics.length > 0 && (
            <div className="rounded-lg border border-rose-500/30 bg-rose-500/5 p-3 space-y-1.5">
              <div className="text-[11px] font-mono font-semibold text-rose-600 dark:text-rose-400">
                Diagnostics ({validation.diagnostics.length})
              </div>
              {validation.diagnostics.map((d, idx) => (
                <div key={idx} className="text-[11px] font-mono">
                  <span className="text-[var(--spock-ink-3)]">
                    {d.line}:{d.column}
                  </span>{" "}
                  <span className="text-[var(--spock-ink)]">{d.message}</span>
                </div>
              ))}
            </div>
          )}

          {localCheck && (() => {
            const verdict = parseWasmCheckVerdict(localCheck.report);
            return (
              <div className="rounded-md border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-3 space-y-2">
                <div className="flex items-center justify-between text-[11px] font-mono">
                  <span className="font-semibold">Check · {localCheck.ms.toFixed(0)}ms</span>
                  <Badge variant={verdict.ok ? "success" : "error"}>{verdict.label}</Badge>
                </div>
                <div className="text-[11px] font-mono text-[var(--spock-ink-3)]">
                  {(localCheck.report.distinct ?? localCheck.report.states ?? 0).toLocaleString()}{" "}
                  states · depth {localCheck.report.depth ?? 0}
                </div>
                {localCheck.report.text && (
                  <pre className="p-2.5 rounded bg-[var(--spock-paper)] border border-[var(--spock-hair)] text-[11px] font-mono overflow-x-auto max-h-72 text-[var(--spock-ink)] whitespace-pre-wrap leading-[1.45]">
                    {localCheck.report.text}
                  </pre>
                )}
              </div>
            );
          })()}

          {lintReport && (
            <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-3 space-y-1.5">
              <div className="flex items-center justify-between text-[11px] font-mono font-semibold">
                <span>Lint ({lintReport.lints.length})</span>
                {lintReport.ok === false && <Badge variant="error">error</Badge>}
              </div>
              {lintReport.ok === false ? (
                <div className="space-y-1.5">
                  {Array.isArray(lintReport.diagnostics) && lintReport.diagnostics.length > 0 && (
                    <div className="space-y-1">
                      {lintReport.diagnostics.map((d, idx) => (
                        <div key={idx} className="text-[11px] font-mono">
                          <span className="text-[var(--spock-ink-3)]">
                            {d.line}:{d.column}
                          </span>{" "}
                          <span className="text-rose-600 dark:text-rose-400">{d.message}</span>
                        </div>
                      ))}
                    </div>
                  )}
                  {lintReport.text && (
                    <pre className="p-2.5 rounded bg-[var(--spock-paper)] border border-[var(--spock-hair)] text-[11px] font-mono overflow-x-auto max-h-72 text-rose-700 dark:text-rose-300 whitespace-pre-wrap leading-[1.45]">
                      {lintReport.text}
                    </pre>
                  )}
                  {(!lintReport.diagnostics || lintReport.diagnostics.length === 0) &&
                    !lintReport.text && (
                      <div className="text-[11px] font-mono text-rose-600 dark:text-rose-400">
                        Lint failed due to parse or type errors.
                      </div>
                    )}
                </div>
              ) : lintReport.lints.length === 0 ? (
                <div className="text-[11px] font-mono text-[var(--spock-ink-3)]">Clean.</div>
              ) : (
                lintReport.lints.map((l, idx) => (
                  <div key={idx} className="text-[11px] font-mono text-[var(--spock-ink-2)]">
                    <span className="text-[var(--spock-teal)]">{l.code ?? "lint"}</span>: {l.message}
                  </div>
                ))
              )}
            </div>
          )}
        </div>
      </div>
    </div>
  );
}
