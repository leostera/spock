import { Banner, Button, Input, Loader } from "@cloudflare/kumo";
import { CheckCircleIcon, ShieldCheckIcon, TerminalWindowIcon, XCircleIcon } from "@phosphor-icons/react";
import { type FormEvent, useEffect, useState } from "react";
import { SpockMark } from "./SpockMark.tsx";

interface DeviceInfo {
  readonly user_code: string;
  readonly device_name: string;
  readonly status: "pending" | "approved" | "denied";
  readonly expires_at: number;
}

export function CliLoginView({
  mode,
  userLogin,
  initialCode,
  onDone,
}: {
  mode: "light" | "dark";
  userLogin: string;
  initialCode: string;
  onDone: () => void;
}) {
  const [code, setCode] = useState(initialCode.trim().toUpperCase());
  const [info, setInfo] = useState<DeviceInfo | null>(null);
  const [loading, setLoading] = useState(false);
  const [submittingAction, setSubmittingAction] = useState<"approve" | "deny" | null>(null);
  const [result, setResult] = useState<"approved" | "denied" | null>(null);
  const [error, setError] = useState<string | null>(null);
  const prefilledFromLink = Boolean(initialCode.trim());

  const lookup = async (targetCode: string) => {
    const clean = targetCode.trim().toUpperCase();
    if (!clean) return;
    setLoading(true);
    setError(null);
    try {
      const res = await fetch(`/api/cli/device/info?code=${encodeURIComponent(clean)}`, {
        credentials: "same-origin",
      });
      const data = (await res.json().catch(() => ({}))) as Partial<DeviceInfo> & { error?: string };
      if (!res.ok || !data.user_code) {
        setInfo(null);
        setError(data.error ?? "Device code expired or not found.");
        return;
      }
      setInfo(data as DeviceInfo);
    } catch (err) {
      setError(err instanceof Error ? err.message : String(err));
    } finally {
      setLoading(false);
    }
  };

  useEffect(() => {
    const normalized = initialCode.trim().toUpperCase();
    setCode(normalized);
    setInfo(null);
    setResult(null);
    setError(null);
  }, [initialCode]);

  const handleLookupSubmit = (e: FormEvent) => {
    e.preventDefault();
    void lookup(code);
  };

  const decide = async (approve: boolean) => {
    if (!info || info.status !== "pending") return;
    setSubmittingAction(approve ? "approve" : "deny");
    setError(null);
    try {
      const res = await fetch("/api/cli/device/approve", {
        method: "POST",
        credentials: "same-origin",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ code: info.user_code, approve }),
      });
      const data = (await res.json().catch(() => ({}))) as { status?: string; error?: string };
      if (!res.ok) throw new Error(data.error ?? `HTTP ${res.status}`);
      setResult(approve ? "approved" : "denied");
    } catch (err) {
      setError(err instanceof Error ? err.message : String(err));
    } finally {
      setSubmittingAction(null);
    }
  };

  const isExpired = Boolean(info && typeof info.expires_at === "number" && info.expires_at < Date.now());

  return (
    <div className="cloud-device-login min-h-screen w-screen bg-[var(--spock-paper)] text-[var(--spock-ink)] flex flex-col items-center justify-center p-6">
      <div className="w-full max-w-md rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-6 shadow-sm space-y-5">
        <div className="flex items-center gap-2.5">
          <SpockMark mode={mode} size={28} />
          <div>
            <h1 className="font-display text-base font-bold tracking-tight leading-tight">
              Authorize Spock CLI
            </h1>
            <p className="text-xs text-[var(--spock-ink-2)]">
              Signed in as <span className="font-mono">@{userLogin}</span>
            </p>
          </div>
        </div>

        {error && <Banner variant="error">{error}</Banner>}

        {result === "approved" ? (
          <div className="space-y-4 text-center py-3">
            <div className="flex justify-center text-emerald-600 dark:text-emerald-400">
              <CheckCircleIcon size={36} weight="fill" />
            </div>
            <div className="space-y-1">
              <div className="font-display text-sm font-bold">CLI authorized</div>
              <p className="text-xs text-[var(--spock-ink-2)]">
                Your terminal has received its scoped token. You can close this tab or continue to
                Spock Cloud.
              </p>
            </div>
            <div className="flex justify-center pt-1">
              <Button variant="primary" size="sm" onClick={onDone}>
                Open Spock Cloud
              </Button>
            </div>
          </div>
        ) : result === "denied" ? (
          <div className="space-y-4 text-center py-3">
            <div className="flex justify-center text-rose-600 dark:text-rose-400">
              <XCircleIcon size={36} weight="fill" />
            </div>
            <div className="space-y-1">
              <div className="font-display text-sm font-bold">Authorization denied</div>
              <p className="text-xs text-[var(--spock-ink-2)]">No token was issued.</p>
            </div>
            <div className="flex justify-center pt-1">
              <Button variant="secondary" size="sm" onClick={onDone}>
                Return to Dashboard
              </Button>
            </div>
          </div>
        ) : loading ? (
          <div className="py-8 flex items-center justify-center gap-2 text-xs text-[var(--spock-ink-2)]">
            <Loader size={16} />
            <span>Checking device code…</span>
          </div>
        ) : !info ? (
          <form onSubmit={handleLookupSubmit} className="space-y-3">
            {prefilledFromLink && (
              <div className="rounded-lg border border-amber-300/70 dark:border-amber-700/60 bg-amber-50/70 dark:bg-amber-950/30 p-3 text-[11px] text-amber-900 dark:text-amber-200 leading-relaxed">
                This code was pre-filled from a link. Only continue if you personally ran{" "}
                <code className="font-mono">spock cloud login</code> and this exact code appears in
                your terminal.
              </div>
            )}
            <Input
              label="Verification code"
              placeholder="XXXX-XXXX"
              value={code}
              onChange={(e) => setCode(e.target.value.toUpperCase())}
            />
            <Button
              type="submit"
              variant="primary"
              size="base"
              className="w-full justify-center"
              disabled={!code.trim()}
            >
              Continue
            </Button>
          </form>
        ) : info.status !== "pending" || isExpired ? (
          <div className="space-y-4 text-center py-3">
            <div className="flex justify-center text-[var(--spock-ink-3)]">
              {info.status === "approved" ? (
                <CheckCircleIcon size={36} weight="fill" className="text-emerald-600 dark:text-emerald-400" />
              ) : (
                <XCircleIcon size={36} weight="fill" className="text-rose-600 dark:text-rose-400" />
              )}
            </div>
            <div className="space-y-1">
              <div className="font-display text-sm font-bold">
                {info.status === "approved"
                  ? "Code already approved"
                  : info.status === "denied"
                    ? "Code already denied"
                    : "Device code expired"}
              </div>
              <p className="text-xs text-[var(--spock-ink-2)]">
                {info.status === "approved"
                  ? `Verification code ${info.user_code} has already been used to authorize a CLI session.`
                  : info.status === "denied"
                    ? `Verification code ${info.user_code} was denied and can no longer be approved.`
                    : `Verification code ${info.user_code} has expired. Start a new login from your terminal.`}
              </p>
            </div>
            <div className="flex items-center justify-center gap-2 pt-1">
              <Button
                variant="secondary"
                size="sm"
                onClick={() => {
                  setInfo(null);
                  setCode("");
                  setError(null);
                }}
              >
                Enter another code
              </Button>
              <Button variant="primary" size="sm" onClick={onDone}>
                Return to Dashboard
              </Button>
            </div>
          </div>
        ) : (
          <div className="space-y-4">
            <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-paper)] p-4 text-center space-y-2.5">
              <div className="font-mono text-2xl font-bold tracking-[0.18em] text-[var(--spock-ink)]">
                {info.user_code}
              </div>
              <div className="rounded-md border border-dashed border-[var(--spock-hair-strong)] bg-[var(--spock-surface)] px-2.5 py-1.5 text-left space-y-0.5">
                <div className="text-[10px] font-mono uppercase tracking-wider text-[var(--spock-ink-3)]">
                  Self-reported device name (unverified)
                </div>
                <div className="inline-flex items-center gap-1.5 text-xs font-mono text-[var(--spock-ink-2)] max-w-full break-all">
                  <TerminalWindowIcon size={13} className="shrink-0" />
                  <span>{info.device_name || "Unknown device"}</span>
                </div>
              </div>
              <div className="text-[11px] text-[var(--spock-ink-2)]">
                Confirm this matches the code shown in your terminal.
              </div>
            </div>

            <div className="flex items-start gap-2 text-[11px] text-[var(--spock-ink-2)]">
              <ShieldCheckIcon size={15} className="text-[var(--spock-teal)] shrink-0 mt-0.5" />
              <span>
                Grants a revocable <span className="font-mono">spock_…</span> token scoped to your
                account so the CLI can join compute nodes, sync findings, and connect MCP agents.
              </span>
            </div>

            <div className="flex items-center gap-2 pt-1">
              <Button
                variant="secondary"
                size="base"
                className="flex-1 justify-center"
                disabled={submittingAction !== null}
                onClick={() => void decide(false)}
              >
                {submittingAction === "deny" ? "Denying…" : "Deny"}
              </Button>
              <Button
                variant="primary"
                size="base"
                className="flex-1 justify-center"
                disabled={submittingAction !== null}
                onClick={() => void decide(true)}
              >
                {submittingAction === "approve" ? "Approving…" : "Approve CLI"}
              </Button>
            </div>
          </div>
        )}
      </div>
    </div>
  );
}
