import { Banner, Button, Loader, Switch } from "@cloudflare/kumo";
import {
  ArrowLeftIcon,
  ArrowRightIcon,
  BugIcon,
  CheckCircleIcon,
  CheckIcon,
  ClockIcon,
  CodeIcon,
  CopyIcon,
  DesktopIcon,
  FileTextIcon,
  GearSixIcon,
  GitBranchIcon,
  GitDiffIcon,
  GitPullRequestIcon,
  GithubLogoIcon,
  HardDrivesIcon,
  HouseIcon,
  LightningIcon,
  LinkSimpleIcon,
  LockKeyIcon,
  MagnifyingGlassIcon,
  ListIcon,
  MoonIcon,
  PauseIcon,
  PlayIcon,
  PlusIcon,
  RobotIcon,
  ShieldCheckIcon,
  ShieldWarningIcon,
  SidebarSimpleIcon,
  SignOutIcon,
  StopIcon,
  SunIcon,
  TerminalWindowIcon,
  UsersThreeIcon,
  XIcon,
} from "@phosphor-icons/react";
import {
  Component,
  type ErrorInfo,
  type MouseEvent,
  type ReactNode,
  useCallback,
  useEffect,
  useMemo,
  useRef,
  useState,
} from "react";
import { useLocation, useSearch } from "wouter";
import { CliLoginView } from "./CliLoginView.tsx";
import { CommandPalette } from "./CommandPalette.tsx";
import { type DashboardTelemetry, DashboardView } from "./DashboardView.tsx";
import { DataTable } from "./DataTable.tsx";
import { DiffViewer } from "./DiffViewer.tsx";
import {
  ADMIN_ONLY_CAMPAIGN_MESSAGE,
  buildDurationOptions,
  canStartCampaigns,
  GITHUB_HOSTS,
  matchesCampaignStatusFilter,
  safeDecode,
  safeHttpsUrl,
} from "./helpers.ts";
import { LangIcon } from "./LangIcon.tsx";
import { MarkdownView } from "./MarkdownView.tsx";
import { NewCampaignView } from "./NewCampaignView.tsx";
import { NodesView, type OnlineNodeInfo } from "./NodesView.tsx";
import { OnboardAgentView } from "./OnboardAgentView.tsx";
import {
  OperatorJobsView,
  OperatorSettingsSection,
} from "./OperatorViews.tsx";
import { PlaygroundView } from "./PlaygroundView.tsx";
import { SpockMark } from "./SpockMark.tsx";
import { SpockSelect } from "./SpockSelect.tsx";
import type { FindingDetailResponse, FindingRecord } from "./types.ts";

type PortalNav =
  | "dashboard"
  | "findings"
  | "advisories"
  | "campaigns"
  | "repos"
  | "nodes"
  | "jobs"
  | "playground"
  | "onboard"
  | "cli-login"
  | "settings"
  | "connect";
type ThemePreference = "system" | "light" | "dark";
type DetailTab = "report" | "diff" | "log" | "reproduce";
type FindingsScope = "all" | "advisories" | "pulls";
type TriggerMode = "on_push" | "on_release" | "nightly" | "manual";

interface PortalRepo {
  readonly repo: string;
  readonly org: string;
  readonly name: string;
  readonly ecosystem: string;
  readonly role: "admin" | "maintain";
  readonly installationId?: number;
  readonly connected: boolean;
  readonly pvrEnabled: boolean;
  readonly hasSecurityMd: boolean;
  readonly trigger: TriggerMode;
  readonly durationMinutes: number;
  readonly allowAutoPr: boolean;
  readonly prAsDraft: boolean;
  readonly maxOpenPrs: number;
  readonly preferredNodeId?: string | null;
  readonly defaultBranch: string;
  readonly updatedAt?: string;
  readonly hasAdvisory: boolean;
}

interface PortalUserSettings {
  readonly defaultTrigger: RepoTriggerMode;
  readonly defaultDurationMinutes: number;
  readonly defaultAllowAutoPr: boolean;
  readonly defaultPrAsDraft: boolean;
  readonly defaultMaxOpenPrs: number;
  readonly updatedAt: number;
}
type RepoTriggerMode = TriggerMode;

interface PortalCampaignSummary {
  readonly id: string;
  readonly repo: string;
  readonly baseSha: string;
  readonly ecosystem: string;
  readonly status: string;
  readonly createdAt: number;
  readonly updatedAt: number;
  readonly durationMs: number;
  readonly findingsCount: number;
  readonly startedBy?: string;
  readonly notes?: string;
  /** Containers had no outbound network (opt-in). */
  readonly airgapped?: boolean;
}

interface PortalActiveRun {
  readonly campaignId: string;
  readonly repo: string;
  readonly status: string;
  readonly startedAt: number;
  readonly durationMs: number;
  readonly ecosystem: string;
}

interface PortalCampaignDetail {
  readonly campaign: PortalCampaignSummary;
  readonly findings: FindingRecord[];
  readonly agent: {
    readonly status?: string;
    readonly iteration?: number;
    readonly maxIterations?: number;
    readonly containerMs?: number;
    readonly startedAt?: number;
    readonly updatedAt?: number;
    readonly finishedAt?: number;
    readonly durationMs?: number;
    readonly findingsSubmitted?: number;
    readonly findingsVerified?: number;
    readonly lastError?: string;
    readonly summary?: string;
  } | null;
  readonly logs: Array<{
    readonly seq?: number;
    readonly ts?: number;
    readonly level?: string;
    readonly kind?: string;
    readonly tool?: string;
    readonly message?: string;
    readonly summary?: string;
    readonly text?: string;
  }>;
}

interface PortalMeResponse {
  readonly authenticated: true;
  readonly operator?: boolean;
  readonly tier?: "foss" | "pro" | "admin";
  readonly tier_limits?: {
    readonly label: string;
    readonly cloudPrivateRepos: boolean;
    readonly localNodesUnlimited: boolean;
    readonly maxConcurrentCampaigns: number;
    readonly maxDurationMinutes: number;
  };
  readonly user: {
    readonly id?: number;
    readonly login: string;
    readonly avatarUrl?: string;
    readonly email?: string;
  };
  readonly install_url: string;
  readonly settings?: PortalUserSettings;
  readonly repos: PortalRepo[];
  readonly findings?: FindingRecord[];
  readonly advisories: FindingRecord[];
  readonly pullRequests: FindingRecord[];
  readonly campaigns: PortalCampaignSummary[];
  readonly activeRuns: PortalActiveRun[];
  readonly telemetry?: DashboardTelemetry;
}

interface PortalRoute {
  readonly basePrefix: "";
  readonly nav: PortalNav;
  readonly itemId: string | null;
  readonly tab: DetailTab;
  readonly scope: FindingsScope;
  readonly org: string;
  readonly q: string;
}

function parsePortalLocation(pathname: string, search: string): PortalRoute {
  const basePrefix = "" as const;
  const stripped =
    pathname === "/portal" || pathname.startsWith("/portal/")
      ? pathname.slice("/portal".length) || "/"
      : pathname || "/";
  const segs = stripped.split("/").filter(Boolean);
  const params = new URLSearchParams(search);
  const rawTab = params.get("tab");
  const tab: DetailTab =
    rawTab === "diff" || rawTab === "log" || rawTab === "reproduce" ? rawTab : "report";
  const rawScope = params.get("scope");
  const scope: FindingsScope =
    rawScope === "advisories" || rawScope === "pulls" ? rawScope : "all";
  const org = params.get("org") || "all";
  const q = params.get("q") || "";

  const head = segs[0] ?? "";
  const second = segs[1] ? safeDecode(segs[1]) : null;
  if (head === "connect") return { basePrefix, nav: "connect", itemId: null, tab, scope, org, q };
  if (head === "findings") return { basePrefix, nav: "findings", itemId: second, tab, scope, org, q };
  if (head === "pulls") {
    return { basePrefix, nav: "findings", itemId: second, tab, scope: "pulls", org, q };
  }
  if (head === "advisories") {
    return { basePrefix, nav: "advisories", itemId: second, tab, scope: "advisories", org, q };
  }
  if (head === "campaigns") {
    return { basePrefix, nav: "campaigns", itemId: second, tab, scope, org, q };
  }
  if (head === "repos") {
    let repoItemId: string | null = null;
    if (segs[1] === "-" && segs.length >= 4) {
      repoItemId = segs.slice(2).map((s) => safeDecode(s)).join("/");
    } else if (segs.length >= 3) {
      repoItemId = segs.slice(1).map((s) => safeDecode(s)).join("/");
    }
    return { basePrefix, nav: "repos", itemId: repoItemId, tab, scope, org, q };
  }
  if (head === "nodes") return { basePrefix, nav: "nodes", itemId: second, tab, scope, org, q };
  if (head === "jobs") return { basePrefix, nav: "jobs", itemId: second, tab, scope, org, q };
  if (head === "playground") {
    return { basePrefix, nav: "playground", itemId: null, tab, scope, org, q };
  }
  if (head === "onboard") {
    return { basePrefix, nav: "onboard", itemId: null, tab, scope, org, q };
  }
  if (head === "cli" && second === "login") {
    return {
      basePrefix,
      nav: "cli-login",
      itemId: params.get("code") || null,
      tab,
      scope,
      org,
      q,
    };
  }
  if (head === "settings") return { basePrefix, nav: "settings", itemId: second, tab, scope, org, q };
  return { basePrefix, nav: "dashboard", itemId: null, tab, scope, org, q };
}

function buildPortalUrl(
  _basePrefix: "",
  nav: PortalNav,
  opts?: {
    itemId?: string | null;
    tab?: DetailTab;
    scope?: FindingsScope;
    org?: string;
    q?: string;
  },
): string {
  const fullPath =
    nav === "dashboard"
      ? "/"
      : nav === "repos" && opts?.itemId
        ? `/repos/-/${opts.itemId
            .split("/")
            .map((s) => encodeURIComponent(s))
            .join("/")}`
        : opts?.itemId
          ? `/${nav}/${encodeURIComponent(opts.itemId)}`
          : `/${nav}`;
  const params = new URLSearchParams();
  if ((nav === "findings" || nav === "advisories") && opts?.itemId && opts.tab && opts.tab !== "report") {
    params.set("tab", opts.tab);
  }
  if (nav === "findings") {
    if (opts?.scope && opts.scope !== "all") params.set("scope", opts.scope);
    if (opts?.q?.trim()) params.set("q", opts.q.trim());
  }
  if (nav === "repos" || nav === "connect") {
    if (opts?.org && opts.org !== "all") params.set("org", opts.org);
    if (opts?.q?.trim()) params.set("q", opts.q.trim());
  }
  const qs = params.toString();
  return qs ? `${fullPath}?${qs}` : fullPath;
}

function formatDurationClock(ms: number): string {
  const totalSec = Math.max(0, Math.floor(ms / 1000));
  const h = Math.floor(totalSec / 3600);
  const m = Math.floor((totalSec % 3600) / 60);
  const s = totalSec % 60;
  return `${String(h).padStart(2, "0")}:${String(m).padStart(2, "0")}:${String(s).padStart(2, "0")}`;
}

function formatCompactDuration(ms: number): string {
  const sec = Math.max(0, Math.floor(ms / 1000));
  if (sec < 60) return `${sec}s`;
  const min = Math.floor(sec / 60);
  const rem = sec % 60;
  if (min < 60) return `${min}m ${rem}s`;
  const hr = Math.floor(min / 60);
  return `${hr}h ${min % 60}m`;
}

function severityCode(sev: string): string {
  switch (sev) {
    case "critical":
      return "P0";
    case "high":
      return "P1";
    case "medium":
      return "P2";
    default:
      return "P3";
  }
}

function severityBadgeClass(sev: string): string {
  switch (sev) {
    case "critical":
      return "bg-rose-600 text-white";
    case "high":
      return "bg-amber-600 text-white";
    case "medium":
      return "bg-sky-600 text-white";
    default:
      return "bg-zinc-600 text-white";
  }
}

function campaignStatusPill(status: string): string {
  switch (status) {
    case "active":
    case "running":
      return "border-[var(--spock-teal)]/40 bg-[var(--spock-teal)]/10 text-[var(--spock-teal)]";
    case "paused":
      return "border-amber-300 dark:border-amber-700/60 bg-amber-50 dark:bg-amber-950/40 text-amber-800 dark:text-amber-300";
    case "completed":
      return "border-emerald-300 dark:border-emerald-700/60 bg-emerald-50 dark:bg-emerald-950/40 text-emerald-800 dark:text-emerald-300";
    default:
      return "border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[var(--spock-ink-2)]";
  }
}

function isCampaignActive(status: string): boolean {
  return status === "active" || status === "running";
}

function isCampaignLive(status: string): boolean {
  return status === "active" || status === "running" || status === "paused";
}

function campaignLogLevelClass(level: string): string {
  switch (level.toLowerCase()) {
    case "error":
      return "text-rose-400 font-semibold";
    case "warn":
    case "warning":
      return "text-amber-400 font-semibold";
    case "finding":
      return "text-emerald-400 font-semibold";
    case "tool":
      return "text-[var(--spock-teal)]";
    default:
      return "text-[var(--spock-term-info)]";
  }
}

interface ErrorBoundaryState {
  readonly error: Error | null;
}

export class ErrorBoundary extends Component<{ children: ReactNode }, ErrorBoundaryState> {
  override state: ErrorBoundaryState = { error: null };

  static getDerivedStateFromError(error: Error): ErrorBoundaryState {
    return { error };
  }

  override componentDidCatch(_error: Error, _info: ErrorInfo): void {
    // Error captured in state for recovery UI.
  }

  override render() {
    if (this.state.error) {
      return (
        <div className="min-h-screen w-screen bg-[var(--spock-paper)] text-[var(--spock-ink)] flex flex-col items-center justify-center p-6">
          <div className="w-full max-w-md rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-6 shadow-sm space-y-4 text-center">
            <div className="font-display text-base font-bold">Something went wrong</div>
            <p className="text-xs text-[var(--spock-ink-2)] leading-relaxed">
              Spock Cloud hit an unexpected rendering error. Reload the page or return to the
              dashboard to recover.
            </p>
            {this.state.error.message && (
              <pre className="p-2.5 rounded-md border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[11px] font-mono text-rose-600 dark:text-rose-400 text-left overflow-x-auto whitespace-pre-wrap break-words">
                {this.state.error.message}
              </pre>
            )}
            <div className="flex items-center justify-center gap-2 pt-1">
              <Button
                variant="secondary"
                size="sm"
                onClick={() => {
                  this.setState({ error: null });
                  window.location.assign("/");
                }}
              >
                Dashboard
              </Button>
              <Button variant="primary" size="sm" onClick={() => window.location.reload()}>
                Reload page
              </Button>
            </div>
          </div>
        </div>
      );
    }
    return this.props.children;
  }
}

const DEFAULT_GITHUB_INSTALL_URL = "https://github.com/apps/spock-for-github/installations/new";

const DEFAULT_SETTINGS: PortalUserSettings = {
  defaultTrigger: "on_push",
  defaultDurationMinutes: 60,
  defaultAllowAutoPr: false,
  defaultPrAsDraft: true,
  defaultMaxOpenPrs: 2,
  updatedAt: 0,
};

function AppInner() {
  const [themePref, setThemePref] = useState<ThemePreference>(() => {
    if (typeof window === "undefined") return "system";
    const saved = window.localStorage?.getItem("spock-mode");
    if (saved === "system" || saved === "dark" || saved === "light") return saved;
    return "system";
  });

  const [systemDark, setSystemDark] = useState<boolean>(() => {
    if (typeof window === "undefined") return false;
    return Boolean(window.matchMedia?.("(prefers-color-scheme: dark)").matches);
  });

  useEffect(() => {
    if (typeof window === "undefined" || !window.matchMedia) return;
    const mq = window.matchMedia("(prefers-color-scheme: dark)");
    const onChange = (e: MediaQueryListEvent) => setSystemDark(e.matches);
    setSystemDark(mq.matches);
    mq.addEventListener("change", onChange);
    return () => mq.removeEventListener("change", onChange);
  }, []);

  const mode: "light" | "dark" =
    themePref === "system" ? (systemDark ? "dark" : "light") : themePref;

  const cycleTheme = useCallback(() => {
    setThemePref((cur) => (cur === "system" ? "light" : cur === "light" ? "dark" : "system"));
  }, []);

  const [sidebarCollapsed, setSidebarCollapsed] = useState<boolean>(() => {
    if (typeof window === "undefined") return false;
    return window.localStorage?.getItem("spock-sidebar-collapsed") === "1";
  });

  const mobileNavRef = useRef<HTMLDialogElement>(null);
  const mobileNavButtonRef = useRef<HTMLButtonElement>(null);
  const [locationPath, setLocation] = useLocation();
  useEffect(() => {
    mobileNavRef.current?.close();
  }, [locationPath]);
  useEffect(() => {
    const desktop = window.matchMedia("(min-width: 769px)");
    const closeOnDesktop = () => { if (desktop.matches) mobileNavRef.current?.close(); };
    desktop.addEventListener("change", closeOnDesktop);
    return () => desktop.removeEventListener("change", closeOnDesktop);
  }, []);
  const searchStr = useSearch();
  const route = useMemo(
    () => parsePortalLocation(locationPath, searchStr ? `?${searchStr}` : ""),
    [locationPath, searchStr],
  );

  const [loading, setLoading] = useState(true);
  const [me, setMe] = useState<PortalMeResponse | null>(null);
  const [oauthConfigured, setOauthConfigured] = useState(true);
  const [installUrl, setInstallUrl] = useState(
    "https://github.com/apps/spock-for-github/installations/new",
  );
  const [authError, setAuthError] = useState<string | null>(() => {
    if (typeof window === "undefined") return null;
    return new URLSearchParams(window.location.search).get("auth_error");
  });

  const [detail, setDetail] = useState<FindingDetailResponse | null>(null);
  const [campaignDetail, setCampaignDetail] = useState<PortalCampaignDetail | null>(null);
  const [reproInfo, setReproInfo] = useState<{
    cloneUrl: string | null;
    prompt: string;
    expiresAt: string | null;
  } | null>(null);

  const [repoScopeTab, setRepoScopeTab] = useState<"all" | "selected" | "advisory">("all");
  const [visibleLimit, setVisibleLimit] = useState(40);
  const [savingRepos, setSavingRepos] = useState(false);
  const [savingSettings, setSavingSettings] = useState(false);
  const [scanningRepo, setScanningRepo] = useState<string | null>(null);
  const [campaignActionBusy, setCampaignActionBusy] = useState(false);
  const [adminFindingBusy, setAdminFindingBusy] = useState<string | null>(null);
  const [acknowledgingId, setAcknowledgingId] = useState<string | null>(null);
  const reproReqIdRef = useRef(0);
  const campaignDetailReqIdRef = useRef(0);
  const campaignDetailAbortRef = useRef<AbortController | null>(null);

  const openCloneCampaign = (camp: PortalCampaignSummary) => {
    const sp = new URLSearchParams();
    sp.set("clone", camp.id);
    sp.set("repo", camp.repo);
    if (camp.durationMs > 0) {
      sp.set("duration", String(Math.max(15, Math.round(camp.durationMs / 60_000))));
    }
    if (camp.notes) {
      const clean = camp.notes
        .replace(/^DST scan\s*\([^)]*\):\s*/i, "")
        .replace(/^DST scan triggered by\s+\S+$/i, "")
        .trim();
      if (clean) sp.set("notes", clean);
    }
    if (camp.airgapped) sp.set("airgapped", "1");
    setLocation(`/campaigns/new?${sp.toString()}`);
  };

  const runAdminFindingAction = async (
    findingId: string,
    action: "verify" | "triage" | "publish",
  ) => {
    setAdminFindingBusy(action);
    try {
      const res = await fetch(`/api/findings/${encodeURIComponent(findingId)}/${action}`, {
        method: "POST",
        credentials: "same-origin",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({}),
      });
      const data = (await res.json().catch(() => ({}))) as { error?: string };
      if (!res.ok) throw new Error(data.error ?? `HTTP ${res.status}`);
      showToast(
        action === "verify"
          ? "Finding verification completed."
          : action === "triage"
            ? "Security triage updated."
            : "Finding published to GitHub.",
      );
      await loadMe(false);
    } catch (err) {
      showToast(`Action failed: ${err instanceof Error ? err.message : String(err)}`);
    } finally {
      setAdminFindingBusy(null);
    }
  };
  const [nowMs, setNowMs] = useState(() => Date.now());
  const [onlineNodes, setOnlineNodes] = useState<OnlineNodeInfo[]>([]);
  const [campaignQuery, setCampaignQuery] = useState("");
  const [campaignStatusFilter, setCampaignStatusFilter] = useState("all");
  const [repoStatusFilter, setRepoStatusFilter] = useState<"all" | "connected" | "disconnected">(
    "all",
  );
  const [selectedRepoKeys, setSelectedRepoKeys] = useState<Set<string>>(() => new Set());
  const [paletteOpen, setPaletteOpen] = useState(false);
  const [mobileNavOpen, setMobileNavOpen] = useState(false);
  const paletteTriggerRef = useRef<HTMLElement | null>(null);
  const wasPaletteOpenRef = useRef(false);
  const [toast, setToast] = useState<string | null>(null);

  const openPalette = (trigger?: HTMLElement | null) => {
    paletteTriggerRef.current =
      trigger ?? (document.activeElement instanceof HTMLElement ? document.activeElement : null);
    setPaletteOpen(true);
  };

  useEffect(() => {
    if (wasPaletteOpenRef.current && !paletteOpen) {
      const trigger = paletteTriggerRef.current;
      paletteTriggerRef.current = null;
      if (trigger && trigger.isConnected) {
        window.requestAnimationFrame(() => trigger.focus());
      }
    }
    wasPaletteOpenRef.current = paletteOpen;
  }, [paletteOpen]);

  useEffect(() => {
    const onKeyDown = (e: KeyboardEvent) => {
      if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === "k") {
        e.preventDefault();
        setPaletteOpen((open) => {
          if (open) return false;
          paletteTriggerRef.current =
            document.activeElement instanceof HTMLElement ? document.activeElement : null;
          return true;
        });
      }
    };
    window.addEventListener("keydown", onKeyDown);
    return () => window.removeEventListener("keydown", onKeyDown);
  }, []);
  const [copiedKey, setCopiedKey] = useState<string | null>(null);

  useEffect(() => {
    document.documentElement.dataset.mode = mode;
    document.documentElement.style.colorScheme = mode;
    try {
      window.localStorage?.setItem("spock-mode", themePref);
    } catch {
      // ignore storage errors
    }
  }, [mode, themePref]);

  useEffect(() => {
    try {
      window.localStorage?.setItem("spock-sidebar-collapsed", sidebarCollapsed ? "1" : "0");
    } catch {
      // ignore storage errors
    }
  }, [sidebarCollapsed]);

  const navigate = useCallback(
    (
      nav: PortalNav,
      opts?: {
        itemId?: string | null;
        tab?: DetailTab;
        scope?: FindingsScope;
        org?: string;
        q?: string;
        replace?: boolean;
      },
    ) => {
      const nextUrl = buildPortalUrl(route.basePrefix, nav, opts);
      setLocation(nextUrl, { replace: Boolean(opts?.replace) });
    },
    [route.basePrefix, setLocation],
  );

  const showToast = useCallback((msg: string) => {
    setToast(msg);
    window.setTimeout(() => setToast((cur) => (cur === msg ? null : cur)), 4500);
  }, []);

  const apiBase = "/api";

  const loadMe = useCallback(async (isInitial = false) => {
    try {
      const res = await fetch(`${apiBase}/me`, { credentials: "same-origin" });
      if (res.status === 401) {
        const body = (await res.json().catch(() => ({}))) as {
          oauth_configured?: boolean;
          install_url?: string;
        };
        setMe(null);
        setOauthConfigured(body.oauth_configured !== false);
        if (body.install_url) setInstallUrl(body.install_url);
        return;
      }
      if (!res.ok) return;
      const data = (await res.json()) as PortalMeResponse;
      const combinedFindings = Array.isArray(data.findings)
        ? data.findings
        : [...(data.advisories ?? []), ...(data.pullRequests ?? [])];
      setMe({
        ...data,
        findings: combinedFindings,
        settings: data.settings ?? DEFAULT_SETTINGS,
        campaigns: Array.isArray(data.campaigns) ? data.campaigns : [],
        activeRuns: Array.isArray(data.activeRuns) ? data.activeRuns : [],
      });
      if (data.install_url) setInstallUrl(data.install_url);
      if (isInitial) {
        const cur = parsePortalLocation(window.location.pathname, window.location.search);
        const hasConnected = data.repos.some((r) => r.connected);
        const hasFindings = combinedFindings.length > 0;
        const hasCampaigns = (data.campaigns?.length ?? 0) > 0;
        if (
          cur.nav === "dashboard" &&
          !hasConnected &&
          !hasFindings &&
          !hasCampaigns &&
          data.repos.length > 0
        ) {
          setLocation(buildPortalUrl(cur.basePrefix, "connect"), { replace: true });
        }
      }
    } finally {
      setLoading(false);
    }
  }, [setLocation]);

  useEffect(() => {
    void loadMe(true);
  }, [loadMe]);

  useEffect(() => {
    if (!me) return;
    let cancelled = false;
    fetch("/api/nodes", { credentials: "same-origin" })
      .then((r) => (r.ok ? (r.json() as Promise<{ nodes?: OnlineNodeInfo[] }>) : null))
      .then((d) => {
        if (!cancelled && Array.isArray(d?.nodes)) setOnlineNodes(d.nodes);
      })
      .catch(() => undefined);
    return () => {
      cancelled = true;
    };
  }, [me?.user.login]);

  // Live elapsed clock + 12s poll when any background DST run is active.
  useEffect(() => {
    if (!me || me.activeRuns.length === 0) return;
    const t = window.setInterval(() => setNowMs(Date.now()), 1000);
    const p = window.setInterval(() => void loadMe(false), 12_000);
    return () => {
      window.clearInterval(t);
      window.clearInterval(p);
    };
  }, [me?.activeRuns.length, loadMe]);

  const allFindings = useMemo(() => me?.findings ?? [], [me?.findings]);

  const activeFindingList = useMemo(() => {
    if (!me) return [];
    let base: FindingRecord[];
    if (route.nav === "advisories" || route.scope === "advisories") {
      base = me.advisories;
    } else if (route.scope === "pulls") {
      base = me.pullRequests;
    } else {
      base = allFindings;
    }
    const q = route.nav === "findings" || route.nav === "advisories" ? route.q.trim().toLowerCase() : "";
    if (!q) return base;
    return base.filter(
      (f) =>
        f.repo.toLowerCase().includes(q) ||
        f.title.toLowerCase().includes(q) ||
        (f.ecosystem ?? "").toLowerCase().includes(q) ||
        (f.tags ?? []).some((t) => t.toLowerCase().includes(q)),
    );
  }, [me, allFindings, route.nav, route.scope, route.q]);

  const selectedFinding = useMemo(() => {
    if ((route.nav !== "findings" && route.nav !== "advisories") || !route.itemId) return null;
    return (
      activeFindingList.find((f) => f.id === route.itemId) ??
      allFindings.find((f) => f.id === route.itemId) ??
      null
    );
  }, [route.nav, route.itemId, activeFindingList, allFindings]);

  const selectedCampaign = useMemo(() => {
    if (route.nav !== "campaigns" || !route.itemId || route.itemId === "new" || !me) return null;
    return me.campaigns.find((c) => c.id === route.itemId) ?? null;
  }, [route.nav, route.itemId, me]);

  const selectedRepoRecord = useMemo(() => {
    if (route.nav !== "repos" || !route.itemId || !me) return null;
    const key = route.itemId.toLowerCase();
    return me.repos.find((r) => r.repo.toLowerCase() === key) ?? null;
  }, [route.nav, route.itemId, me]);

  const filteredCampaigns = useMemo(() => {
    if (!me) return [];
    const q = campaignQuery.trim().toLowerCase();
    return me.campaigns.filter((c) => {
      if (!matchesCampaignStatusFilter(c.status, campaignStatusFilter)) return false;
      if (!q) return true;
      return (
        c.repo.toLowerCase().includes(q) ||
        c.status.toLowerCase().includes(q) ||
        c.baseSha.toLowerCase().includes(q) ||
        (c.notes ?? "").toLowerCase().includes(q)
      );
    });
  }, [me, campaignQuery, campaignStatusFilter]);

  const pinnedReposByNode = useMemo(() => {
    const map = new Map<string, string[]>();
    if (!me) return map;
    for (const r of me.repos) {
      if (r.connected && r.preferredNodeId) {
        const list = map.get(r.preferredNodeId) ?? [];
        list.push(r.repo);
        map.set(r.preferredNodeId, list);
      }
    }
    return map;
  }, [me]);

  // Load finding detail when viewing a finding or advisory.
  const prevFindingIdRef = useRef<string | null>(null);
  useEffect(() => {
    const nextId = selectedFinding?.id ?? null;
    if (!selectedFinding) {
      prevFindingIdRef.current = null;
      setDetail(null);
      setReproInfo(null);
      return;
    }
    const idChanged = prevFindingIdRef.current !== nextId;
    prevFindingIdRef.current = nextId;
    const controller = new AbortController();
    if (idChanged) {
      setDetail(null);
      setReproInfo(null);
    }
    fetch(`${apiBase}/findings/${encodeURIComponent(selectedFinding.id)}`, {
      credentials: "same-origin",
      signal: controller.signal,
    })
      .then((r) => (r.ok ? (r.json() as Promise<FindingDetailResponse>) : null))
      .then((d) => {
        if (!controller.signal.aborted) setDetail(d);
      })
      .catch(() => {
        if (!controller.signal.aborted) setDetail(null);
      });
    return () => {
      controller.abort();
    };
  }, [selectedFinding?.id, selectedFinding?.updatedAt]);

  // Auto-load repro info if opened directly on `?tab=reproduce`.
  useEffect(() => {
    if (!selectedFinding || route.tab !== "reproduce" || reproInfo) return;
    const reqId = ++reproReqIdRef.current;
    const controller = new AbortController();
    void fetch(`${apiBase}/findings/${encodeURIComponent(selectedFinding.id)}/repro-prompt`, {
      method: "POST",
      credentials: "same-origin",
      signal: controller.signal,
    })
      .then((r) =>
        r.ok
          ? (r.json() as Promise<{
              clone_url?: string | null;
              prompt?: string;
              expires_at?: string | null;
            }>)
          : null,
      )
      .then((data) => {
        if (controller.signal.aborted || reproReqIdRef.current !== reqId) return;
        if (data) {
          setReproInfo({
            cloneUrl: data.clone_url ?? null,
            prompt: data.prompt ?? "",
            expiresAt: data.expires_at ?? null,
          });
        }
      })
      .catch(() => undefined);
    return () => {
      controller.abort();
    };
  }, [selectedFinding?.id, route.tab, reproInfo]);

  // Load live campaign detail + poll every 6s while live.
  const loadCampaignDetail = useCallback(async (campaignId: string) => {
    campaignDetailAbortRef.current?.abort();
    const controller = new AbortController();
    campaignDetailAbortRef.current = controller;
    const reqId = ++campaignDetailReqIdRef.current;
    try {
      const r = await fetch(`${apiBase}/campaigns/${encodeURIComponent(campaignId)}`, {
        credentials: "same-origin",
        signal: controller.signal,
      });
      if (!r.ok) return;
      const d = (await r.json()) as Partial<PortalCampaignDetail>;
      if (controller.signal.aborted || campaignDetailReqIdRef.current !== reqId) return;
      setCampaignDetail({
        campaign: d.campaign as PortalCampaignSummary,
        findings: Array.isArray(d.findings) ? d.findings : [],
        agent: d.agent && typeof d.agent === "object" ? d.agent : null,
        logs: Array.isArray(d.logs) ? d.logs : [],
      });
    } catch {
      // ignore transient network / abort errors
    }
  }, []);

  useEffect(() => {
    campaignDetailAbortRef.current?.abort();
    campaignDetailReqIdRef.current += 1;
    if (!selectedCampaign) {
      setCampaignDetail(null);
      return;
    }
    setCampaignDetail(null);
    void loadCampaignDetail(selectedCampaign.id);
    if (!isCampaignLive(selectedCampaign.status)) return;
    const iv = window.setInterval(() => {
      void loadCampaignDetail(selectedCampaign.id);
    }, 6_000);
    return () => {
      window.clearInterval(iv);
      campaignDetailAbortRef.current?.abort();
    };
  }, [selectedCampaign?.id, selectedCampaign?.status, loadCampaignDetail]);

  const orgCounts = useMemo(() => {
    const map = new Map<string, number>();
    for (const r of me?.repos ?? []) map.set(r.org, (map.get(r.org) ?? 0) + 1);
    return Array.from(map.entries()).sort((a, b) => b[1] - a[1]);
  }, [me?.repos]);

  const connectedRepos = useMemo(
    () => (me?.repos ?? []).filter((r) => r.connected),
    [me?.repos],
  );

  const filteredRepos = useMemo(() => {
    const q = route.q.trim().toLowerCase();
    return (me?.repos ?? [])
      .filter((r) => {
        if (route.org !== "all" && r.org !== route.org) return false;
        if (route.nav === "connect") {
          if (repoScopeTab === "selected" && !r.connected) return false;
          if (repoScopeTab === "advisory" && !r.hasAdvisory) return false;
        }
        if (!q) return true;
        return r.repo.toLowerCase().includes(q) || r.ecosystem.toLowerCase().includes(q);
      })
      .sort((a, b) => {
        if (a.hasAdvisory !== b.hasAdvisory) return a.hasAdvisory ? -1 : 1;
        if (a.connected !== b.connected) return a.connected ? -1 : 1;
        return 0;
      });
  }, [me?.repos, route.nav, route.org, route.q, repoScopeTab]);

  const displayedRepos = filteredRepos.slice(0, visibleLimit);

  const saveRepoUpdates = async (
    updates: Array<{
      repo: string;
      connected?: boolean;
      trigger?: TriggerMode;
      durationMinutes?: number;
      allowAutoPr?: boolean;
      prAsDraft?: boolean;
      maxOpenPrs?: number;
      preferredNodeId?: string | null;
    }>,
  ) => {
    setSavingRepos(true);
    try {
      const BATCH_SIZE = 25;
      for (let i = 0; i < updates.length; i += BATCH_SIZE) {
        const batch = updates.slice(i, i + BATCH_SIZE);
        const res = await fetch(`${apiBase}/repos`, {
          method: "PUT",
          credentials: "same-origin",
          headers: { "content-type": "application/json" },
          body: JSON.stringify({ updates: batch }),
        });
        if (!res.ok) throw new Error(`HTTP ${res.status}`);
      }
      if (updates.length > 1) {
        showToast(`Updated ${updates.length.toLocaleString()} repositories.`);
      }
      await loadMe(false);
    } catch (err) {
      showToast(
        `Failed saving repository settings: ${err instanceof Error ? err.message : String(err)}`,
      );
    } finally {
      setSavingRepos(false);
    }
  };

  const saveUserSettings = async (patch: Partial<Omit<PortalUserSettings, "updatedAt">>) => {
    setSavingSettings(true);
    try {
      const res = await fetch(`${apiBase}/settings`, {
        method: "PUT",
        credentials: "same-origin",
        headers: { "content-type": "application/json" },
        body: JSON.stringify(patch),
      });
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      showToast("Saved global defaults.");
      await loadMe(false);
    } catch (err) {
      showToast(`Failed saving settings: ${err instanceof Error ? err.message : String(err)}`);
    } finally {
      setSavingSettings(false);
    }
  };

  const triggerManualScan = async (repo: string) => {
    setScanningRepo(repo);
    try {
      const res = await fetch(`${apiBase}/repos/scan`, {
        method: "POST",
        credentials: "same-origin",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ repo }),
      });
      const data = (await res.json().catch(() => ({}))) as {
        campaign?: { id?: string };
        already_running?: boolean;
        error?: string;
      };
      if (!res.ok) throw new Error(data.error ?? `HTTP ${res.status}`);
      showToast(
        data.already_running
          ? `DST campaign is already running for ${repo}.`
          : `Started background DST campaign for ${repo}. Safe to leave this page.`,
      );
      await loadMe(false);
      if (data.campaign?.id) {
        navigate("campaigns", { itemId: data.campaign.id });
      }
    } catch (err) {
      showToast(`Scan failed: ${err instanceof Error ? err.message : String(err)}`);
    } finally {
      setScanningRepo(null);
    }
  };

  const runCampaignAction = async (
    campaignId: string,
    action: "pause" | "resume" | "stop",
    repo: string,
  ) => {
    setCampaignActionBusy(true);
    try {
      const res = await fetch(
        `${apiBase}/campaigns/${encodeURIComponent(campaignId)}/${action}`,
        { method: "POST", credentials: "same-origin" },
      );
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      showToast(
        action === "pause"
          ? `Paused DST campaign for ${repo}.`
          : action === "resume"
            ? `Resumed DST campaign for ${repo}.`
            : `Stopped DST campaign for ${repo}.`,
      );
      await Promise.all([loadMe(false), loadCampaignDetail(campaignId)]);
    } catch (err) {
      showToast(`Action failed: ${err instanceof Error ? err.message : String(err)}`);
    } finally {
      setCampaignActionBusy(false);
    }
  };

  const handleSignOut = async () => {
    await fetch("/auth/logout", { method: "POST", credentials: "same-origin" });
    setMe(null);
    navigate("dashboard", { replace: true });
  };

  const acknowledgeAdvisory = async (findingId: string) => {
    setAcknowledgingId(findingId);
    try {
      const res = await fetch(`${apiBase}/findings/${encodeURIComponent(findingId)}/acknowledge`, {
        method: "POST",
        credentials: "same-origin",
      });
      const data = (await res.json().catch(() => ({}))) as { error?: string };
      if (!res.ok) {
        throw new Error(data.error ?? `HTTP ${res.status}`);
      }
      showToast("Advisory acknowledged.");
      await loadMe(false);
    } catch (err) {
      showToast(
        `Failed to acknowledge advisory: ${err instanceof Error ? err.message : String(err)}`,
      );
    } finally {
      setAcknowledgingId(null);
    }
  };

  const safeInstallUrl = safeHttpsUrl(installUrl, GITHUB_HOSTS) ?? DEFAULT_GITHUB_INSTALL_URL;

  const copyText = (key: string, value: string) => {
    void navigator.clipboard?.writeText(value);
    setCopiedKey(key);
    window.setTimeout(() => setCopiedKey((c) => (c === key ? null : c)), 1500);
  };

  const handleLinkClick = (
    e: MouseEvent<HTMLAnchorElement>,
    nav: PortalNav,
    opts?: {
      itemId?: string | null;
      tab?: DetailTab;
      scope?: FindingsScope;
      org?: string;
      q?: string;
    },
  ) => {
    if (e.metaKey || e.ctrlKey || e.shiftKey || e.altKey || e.button !== 0) return;
    e.preventDefault();
    navigate(nav, opts);
  };

  if (loading) {
    return (
      <div className="h-screen w-screen flex items-center justify-center bg-[var(--spock-paper)]">
        <Loader size="base" />
      </div>
    );
  }

  /* ========================================================================= */
  /* LOGGED-OUT SIGN-IN SCREEN (ZERO DATA BEFORE AUTHENTICATION)               */
  /* ========================================================================= */
  if (!me) {
    const nextReturn = `${window.location.pathname}${window.location.search}`;
    return (
      <div className="cloud-standalone h-screen w-screen flex flex-col bg-[var(--spock-paper)] text-[var(--spock-ink)] overflow-hidden">
        <div className="h-12 px-5 flex items-center justify-between shrink-0">
          <div className="flex items-center gap-2">
            <SpockMark mode={mode} size={22} />
            <span className="font-display text-sm font-bold tracking-tight">Spock</span>
          </div>
          <button
            type="button"
            onClick={cycleTheme}
            className="p-1.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-surface)] text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)]"
            title={`Theme: ${themePref} (click to cycle)`}
          >
            {themePref === "system" ? (
              <DesktopIcon size={13} />
            ) : themePref === "light" ? (
              <SunIcon size={13} />
            ) : (
              <MoonIcon size={13} />
            )}
          </button>
        </div>

        <div className="flex-1 flex items-center justify-center p-6">
          <div className="w-full max-w-sm rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-7 shadow-sm space-y-5">
            <div className="space-y-2 text-center">
              <div className="flex justify-center">
                <SpockMark mode={mode} size={38} />
              </div>
              <h1 className="font-display text-lg font-bold tracking-tight">Sign in to Spock</h1>
              <p className="text-xs text-[var(--spock-ink-2)] leading-relaxed">
                Connect repositories for deterministic simulation testing and review verified
                findings for repos you maintain.
              </p>
            </div>

            {authError && (
              <div className="p-2.5 rounded border border-amber-200 dark:border-amber-800/60 bg-amber-50 dark:bg-amber-950/30 text-[11px] text-amber-800 dark:text-amber-300 text-center">
                {authError === "github_oauth_not_configured"
                  ? "GitHub OAuth client credentials are not yet configured on this host."
                  : `Sign-in failed (${authError}). Please try again.`}
              </div>
            )}

            <Button
              variant="primary"
              size="base"
              className="w-full justify-center"
              disabled={!oauthConfigured}
              onClick={() => {
                setAuthError(null);
                window.location.href = `/auth/github?next=${encodeURIComponent(nextReturn)}`;
              }}
            >
              <GithubLogoIcon size={16} weight="fill" />
              <span>Continue with GitHub</span>
            </Button>
          </div>
        </div>
      </div>
    );
  }

  /* ========================================================================= */
  /* VERTICALLY CENTERED ONBOARDING: /connect                                  */
  /* ========================================================================= */
  if (route.nav === "connect") {
    return (
      <div className="cloud-standalone h-screen w-screen flex flex-col bg-[var(--spock-paper)] text-[var(--spock-ink)] overflow-hidden">
        <div className="flex-1 flex items-center justify-center p-6 overflow-y-auto">
          <div className="w-full max-w-2xl rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] shadow-sm overflow-hidden flex flex-col">
            <div className="px-6 py-4 border-b border-[var(--spock-hair)] flex items-center justify-between gap-3">
              <div className="flex items-center gap-3">
                <SpockMark mode={mode} size={26} />
                <div>
                  <h1 className="font-display text-base font-bold tracking-tight">
                    Connect repositories
                  </h1>
                  <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
                    Signed in as <strong>@{me.user.login}</strong> ·{" "}
                    {me.repos.length.toLocaleString()} repositories across {orgCounts.length}{" "}
                    organization{orgCounts.length === 1 ? "" : "s"}
                  </p>
                </div>
              </div>
              <span className="px-2 py-0.5 rounded-full border border-[var(--spock-teal)]/30 bg-[var(--spock-teal)]/10 text-[var(--spock-teal)] text-[11px] font-mono font-semibold shrink-0">
                {connectedRepos.length} selected
              </span>
            </div>

            <div className="px-6 py-3 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)] space-y-2.5">
              <div className="flex flex-col sm:flex-row gap-2">
                <SpockSelect
                  value={route.org}
                  onChange={(val) => {
                    navigate("connect", { org: val, q: route.q, replace: true });
                    setVisibleLimit(40);
                  }}
                  aria-label="Filter by GitHub organization"
                  size="base"
                  className="shrink-0 sm:w-48 text-xs"
                  options={[
                    { value: "all", label: `All orgs (${orgCounts.length})` },
                    ...orgCounts.map(([org, count]) => ({
                      value: org,
                      label: `${org} (${count})`,
                    })),
                  ]}
                />
                <div className="relative flex-1">
                  <MagnifyingGlassIcon
                    size={14}
                    className="absolute left-2.5 top-1/2 -translate-y-1/2 text-[var(--spock-ink-3)] pointer-events-none"
                  />
                  <input
                    type="text"
                    value={route.q}
                    onChange={(e) => {
                      navigate("connect", { org: route.org, q: e.target.value, replace: true });
                      setVisibleLimit(40);
                    }}
                    placeholder={`Search ${me.repos.length.toLocaleString()} repositories by name, org, or language…`}
                    className="w-full h-9 pl-8 pr-8 rounded-md border border-[var(--spock-hair)] bg-[var(--spock-surface)] text-xs placeholder:text-[var(--spock-ink-3)] focus:outline-none focus:border-[var(--spock-teal)]"
                  />
                  {route.q && (
                    <button
                      type="button"
                      onClick={() => navigate("connect", { org: route.org, q: "", replace: true })}
                      className="absolute right-2 top-1/2 -translate-y-1/2 p-0.5 text-[var(--spock-ink-3)] hover:text-[var(--spock-ink)]"
                      aria-label="Clear search"
                    >
                      <XIcon size={12} />
                    </button>
                  )}
                </div>
              </div>

              <div className="flex flex-wrap items-center justify-between gap-2 text-[11px]">
                <div className="flex items-center gap-1">
                  {(
                    [
                      ["all", `All (${me.repos.length.toLocaleString()})`],
                      ["selected", `Selected (${connectedRepos.length})`],
                      [
                        "advisory",
                        `Has advisory (${me.repos.filter((r) => r.hasAdvisory).length})`,
                      ],
                    ] as const
                  ).map(([id, label]) => (
                    <button
                      key={id}
                      type="button"
                      onClick={() => {
                        setRepoScopeTab(id);
                        setVisibleLimit(40);
                      }}
                      className={`px-2 py-0.5 rounded border font-mono transition-colors ${
                        repoScopeTab === id
                          ? "border-[var(--spock-teal)] bg-[var(--spock-teal)]/10 text-[var(--spock-teal)] font-semibold"
                          : "border-[var(--spock-hair)] bg-[var(--spock-surface)] text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)]"
                      }`}
                    >
                      {label}
                    </button>
                  ))}
                </div>
                <span className="font-mono text-[var(--spock-ink-3)]">
                  Showing {displayedRepos.length} of {filteredRepos.length.toLocaleString()}
                </span>
              </div>
            </div>

            <div className="h-[320px] overflow-y-auto divide-y divide-[var(--spock-hair)]">
              {displayedRepos.length === 0 ? (
                <div className="h-full flex flex-col items-center justify-center p-6 text-center space-y-2 text-xs text-[var(--spock-ink-3)]">
                  <div>No matching repositories found.</div>
                  <a
                    href={safeInstallUrl}
                    target="_blank"
                    rel="noreferrer"
                    className="text-[var(--spock-teal)] hover:underline"
                  >
                    Install spock-for-github on additional organizations →
                  </a>
                </div>
              ) : (
                <>
                  {displayedRepos.map((r) => (
                    <div
                      key={r.repo}
                      className={`cloud-connect-row px-6 py-2.5 flex items-center justify-between gap-3 ${
                        r.connected ? "bg-[var(--spock-paper)]/60" : ""
                      }`}
                    >
                      <label className="flex items-center gap-3 min-w-0 flex-1 cursor-pointer">
                        <input
                          type="checkbox"
                          checked={r.connected}
                          disabled={savingRepos}
                          onChange={(e) =>
                            void saveRepoUpdates([{ repo: r.repo, connected: e.target.checked }])
                          }
                          className="w-4 h-4 accent-[var(--spock-teal)] shrink-0"
                        />
                        <LangIcon value={r.ecosystem} size={15} />
                        <span className="font-mono text-xs truncate">
                          <span className="text-[var(--spock-ink-3)]">{r.org}/</span>
                          <span className="font-semibold text-[var(--spock-ink)]">{r.name}</span>
                        </span>
                        {r.hasAdvisory && (
                          <span className="px-1.5 py-0.2 rounded bg-rose-50 dark:bg-rose-950/40 border border-rose-200 dark:border-rose-800/60 text-[10px] font-mono text-rose-700 dark:text-rose-300 shrink-0">
                            advisory
                          </span>
                        )}
                      </label>
                      {r.connected ? (
                        <div className="flex items-center gap-2 text-[11px] shrink-0">
                          <span className="text-[var(--spock-ink-2)]">Auto-open fix PRs</span>
                          <Switch
                            checked={r.allowAutoPr}
                            disabled={savingRepos}
                            onCheckedChange={(checked) =>
                              void saveRepoUpdates([{ repo: r.repo, allowAutoPr: checked }])
                            }
                            aria-label={`Allow auto-open fix PRs on ${r.repo}`}
                          />
                        </div>
                      ) : (
                        <span className="text-[10px] font-mono text-[var(--spock-ink-3)] shrink-0">
                          {r.role}
                        </span>
                      )}
                    </div>
                  ))}
                  {filteredRepos.length > displayedRepos.length && (
                    <div className="px-6 py-3 flex items-center justify-between text-xs bg-[var(--spock-paper)]/40">
                      <span className="text-[11px] font-mono text-[var(--spock-ink-3)]">
                        Showing {displayedRepos.length} of {filteredRepos.length.toLocaleString()}
                      </span>
                      <Button
                        variant="secondary"
                        size="sm"
                        onClick={() => setVisibleLimit((n) => n + 60)}
                      >
                        <span>Load more</span>
                      </Button>
                    </div>
                  )}
                </>
              )}
            </div>

            <div className="px-6 py-3.5 border-t border-[var(--spock-hair)] bg-[var(--spock-paper)] flex flex-wrap items-center justify-between gap-2">
              <span className="text-[11px] text-[var(--spock-ink-3)] flex items-center gap-1.5">
                <LockKeyIcon size={12} className="text-rose-600 dark:text-rose-400 shrink-0" />
                <span>Security bugs always go to Private Advisories.</span>
              </span>
              <div className="flex items-center gap-2">
                <Button variant="secondary" size="sm" onClick={() => navigate("dashboard")}>
                  <span>Skip for now</span>
                </Button>
                <Button
                  variant="primary"
                  size="sm"
                  onClick={() => navigate(connectedRepos.length > 0 ? "repos" : "dashboard")}
                >
                  <span>Continue</span>
                  <ArrowRightIcon size={13} />
                </Button>
              </div>
            </div>
          </div>
        </div>
      </div>
    );
  }

  /* ========================================================================= */
  /* VERTICALLY CENTERED CLI DEVICE APPROVAL: /cli/login?code=XXXX-XXXX        */
  /* ========================================================================= */
  if (route.nav === "cli-login") {
    return (
      <CliLoginView
        mode={mode}
        userLogin={me.user.login}
        initialCode={route.itemId ?? ""}
        onDone={() => navigate("dashboard", { replace: true })}
      />
    );
  }

  /* ========================================================================= */
  /* SIGNED-IN UNIFIED SPOCK CLOUD SHELL (COLLAPSIBLE SIDEBAR + URL ROUTING)   */
  /* ========================================================================= */
  const isOperator = Boolean(me.operator);
  const canStart = canStartCampaigns(me);
  const userSettings = me.settings ?? DEFAULT_SETTINGS;
  const primaryNav = [
    ["dashboard", "Dashboard", HouseIcon, false],
    ["findings", "Findings", BugIcon, false],
    ["advisories", "Security Advisories", ShieldWarningIcon, true],
    ["campaigns", "Campaigns", LightningIcon, false],
    ["repos", "Repositories", GitBranchIcon, false],
    ["nodes", "Nodes", HardDrivesIcon, false],
    ...(isOperator ? ([["jobs", "Jobs", TerminalWindowIcon, false]] as const) : []),
    ["playground", "Playground", CodeIcon, false],
  ] as const;
  const mobileNav = [
    ...primaryNav,
    ["onboard", "Onboard your agent", RobotIcon, false],
    ["settings", "Settings", GearSixIcon, false],
  ] as const;

  return (
    <div className="cloud-app h-screen w-screen flex bg-[var(--spock-surface)] text-[var(--spock-ink)] overflow-hidden">
      <aside
        className={`cloud-sidebar ${
          sidebarCollapsed ? "w-[56px]" : "w-[220px]"
        } shrink-0 border-r border-[var(--spock-hair)] bg-[var(--spock-sidebar)] flex flex-col transition-[width] duration-150`}
      >
        <div
          className={`h-12 border-b border-[var(--spock-hair)] flex items-center ${
            sidebarCollapsed ? "justify-center px-2" : "justify-between px-3 gap-2"
          }`}
        >
          <a
            href={buildPortalUrl(route.basePrefix, "dashboard")}
            onClick={(e) => handleLinkClick(e, "dashboard")}
            className="flex items-center gap-2.5 min-w-0 text-[var(--spock-ink)] no-underline"
            title="Spock"
          >
            <SpockMark mode={mode} size={24} />
            {!sidebarCollapsed && (
              <div className="font-display text-sm font-bold leading-none truncate">Spock</div>
            )}
          </a>
          {!sidebarCollapsed && (
            <button
              type="button"
              onClick={cycleTheme}
              className="p-1 rounded hover:bg-[var(--spock-sidebar-hover)] text-[var(--spock-ink-2)]"
              title={`Theme: ${themePref} (click to cycle)`}
            >
              {themePref === "system" ? (
                <DesktopIcon size={13} />
              ) : themePref === "light" ? (
                <SunIcon size={13} />
              ) : (
                <MoonIcon size={13} />
              )}
            </button>
          )}
        </div>

        <div className="px-2 pt-2">
          <button
            type="button"
            onClick={(e) => openPalette(e.currentTarget)}
            title="Search & jump (⌘K)"
            className={`w-full flex items-center ${
              sidebarCollapsed ? "justify-center px-0" : "justify-between px-2.5"
            } h-8 rounded-md border border-[var(--spock-hair)] bg-[var(--spock-surface)] text-xs text-[var(--spock-ink-3)] hover:text-[var(--spock-ink)] hover:border-[var(--spock-hair-strong)] transition-colors cursor-pointer`}
          >
            <span className="inline-flex items-center gap-2">
              <MagnifyingGlassIcon size={13} />
              {!sidebarCollapsed && <span>Search…</span>}
            </span>
            {!sidebarCollapsed && (
              <kbd className="px-1 py-0.2 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)] font-mono text-[10px]">
                ⌘K
              </kbd>
            )}
          </button>
        </div>

        <nav className="p-2 space-y-0.5 flex-1">
          {primaryNav.map(([id, label, Icon, isRose]) => {
            const href = buildPortalUrl(route.basePrefix, id);
            const active = route.nav === id;
            return (
              <a
                key={id}
                href={href}
                title={sidebarCollapsed ? label : undefined}
                onClick={(e) => handleLinkClick(e, id)}
                className={`w-full flex items-center ${
                  sidebarCollapsed ? "justify-center px-0" : "gap-2.5 px-2.5"
                } py-2 rounded-md text-xs font-medium transition-colors no-underline ${
                  active
                    ? "bg-[var(--spock-sidebar-active)] text-[var(--spock-ink)] font-semibold"
                    : "text-[var(--spock-ink-2)] hover:bg-[var(--spock-sidebar-hover)]"
                }`}
              >
                <Icon
                  size={15}
                  className={
                    active
                      ? isRose
                        ? "text-rose-600 dark:text-rose-400"
                        : "text-[var(--spock-teal)]"
                      : ""
                  }
                />
                {!sidebarCollapsed && <span className="truncate">{label}</span>}
              </a>
            );
          })}
        </nav>

        <div className="px-2 pb-2 space-y-1">
          <a
            href="/onboard"
            onClick={(e) => handleLinkClick(e, "onboard")}
            title={sidebarCollapsed ? "Onboard your agent" : undefined}
            className={`w-full flex items-center ${
              sidebarCollapsed ? "justify-center px-0" : "justify-center gap-2 px-2.5"
            } h-8 rounded-md border text-xs font-medium transition-colors no-underline ${
              route.nav === "onboard"
                ? "border-[var(--spock-teal)] bg-[var(--spock-teal)]/10 text-[var(--spock-teal)] font-semibold"
                : "border-[var(--spock-hair)] bg-[var(--spock-surface)] text-[var(--spock-ink)] hover:bg-[var(--spock-sidebar-hover)]"
            }`}
          >
            <RobotIcon size={14} className="text-[var(--spock-teal)] shrink-0" />
            {!sidebarCollapsed && <span className="truncate">Onboard your agent</span>}
          </a>
        </div>

        <div className="p-2 border-t border-[var(--spock-hair)] space-y-1 text-xs">
          <a
            href={buildPortalUrl(route.basePrefix, "settings")}
            onClick={(e) => handleLinkClick(e, "settings")}
            title={sidebarCollapsed ? "Settings" : undefined}
            className={`w-full flex items-center ${
              sidebarCollapsed ? "justify-center px-0" : "gap-2.5 px-2.5"
            } py-1.5 rounded-md font-medium transition-colors no-underline ${
              route.nav === "settings"
                ? "bg-[var(--spock-sidebar-active)] text-[var(--spock-ink)] font-semibold"
                : "text-[var(--spock-ink-2)] hover:bg-[var(--spock-sidebar-hover)] hover:text-[var(--spock-ink)]"
            }`}
          >
            <GearSixIcon
              size={15}
              className={route.nav === "settings" ? "text-[var(--spock-teal)] shrink-0" : "shrink-0"}
            />
            {!sidebarCollapsed && <span className="truncate">Settings</span>}
          </a>

          {sidebarCollapsed ? (
            <div className="flex flex-col items-center gap-1 pt-0.5">
              <button
                type="button"
                onClick={() => setSidebarCollapsed(false)}
                className="p-1.5 rounded hover:bg-[var(--spock-sidebar-hover)] text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)] cursor-pointer"
                title="Expand sidebar"
                aria-label="Expand sidebar"
              >
                <SidebarSimpleIcon size={14} />
              </button>
            </div>
          ) : (
            <div className="flex items-center justify-between gap-2 px-2.5 py-1">
              <span className="font-semibold text-[var(--spock-ink)] truncate">
                @{me.user.login}
              </span>
              <button
                type="button"
                onClick={() => setSidebarCollapsed(true)}
                className="p-1 rounded hover:bg-[var(--spock-sidebar-hover)] text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)] cursor-pointer shrink-0"
                title="Collapse sidebar"
                aria-label="Collapse sidebar"
              >
                <SidebarSimpleIcon size={14} />
              </button>
            </div>
          )}
        </div>
      </aside>

      <div className="cloud-content flex-1 flex flex-col min-w-0 overflow-hidden">
        <header className="cloud-mobile-bar">
          <button ref={mobileNavButtonRef} type="button" aria-label="Open navigation" aria-haspopup="dialog" aria-expanded={mobileNavOpen} onClick={() => { setMobileNavOpen(true); mobileNavRef.current?.showModal(); }}>
            <ListIcon size={22} />
          </button>
          <a href="/" onClick={(e) => handleLinkClick(e, "dashboard")} className="flex items-center gap-2 font-display font-bold">
            <SpockMark mode={mode} size={22} /> Spock
          </a>
          <button type="button" aria-label="Search and jump" onClick={(e) => openPalette(e.currentTarget)}>
            <MagnifyingGlassIcon size={20} />
          </button>
        </header>
        {toast && (
          <div className="px-4 py-2 border-b border-emerald-200 dark:border-emerald-800/60 bg-emerald-50 dark:bg-emerald-950/40 text-emerald-800 dark:text-emerald-200 text-xs flex items-center justify-between gap-2 shrink-0">
            <span className="inline-flex items-center gap-2">
              <CheckCircleIcon size={14} weight="fill" />
              <span>{toast}</span>
            </span>
            <button type="button" onClick={() => setToast(null)} className="text-[11px] underline">
              Dismiss
            </button>
          </div>
        )}

        {/* ================================================================= */}
        {/* DASHBOARD: /                                                      */}
        {/* ================================================================= */}
        {route.nav === "dashboard" && (
          <DashboardView
            telemetry={me.telemetry}
            connectedRepoCount={connectedRepos.length}
            advisoryCount={me.advisories.length}
            prCount={me.pullRequests.length}
            activeRuns={me.activeRuns}
            recentFindings={allFindings}
            onlineNodes={onlineNodes}
            nowMs={nowMs}
            canStartCampaigns={canStart}
            onNewCampaign={() => navigate("campaigns", { itemId: "new" })}
            onOpenRepo={(repo) => navigate("repos", { itemId: repo })}
            onOpenCampaign={(campaignId) => navigate("campaigns", { itemId: campaignId })}
            onOpenFinding={(findingId, isAdvisory) =>
              navigate(isAdvisory ? "advisories" : "findings", { itemId: findingId })
            }
            onOpenNodes={() => navigate("nodes")}
            onOpenRepos={() => navigate("repos")}
          />
        )}

        {/* ================================================================= */}
        {/* FINDINGS & SECURITY ADVISORIES: /findings/:id, /advisories/:id    */}
        {/* Unified paginated DataTable -> dedicated detail page (all tiers)  */}
        {/* ================================================================= */}
        {(route.nav === "findings" || route.nav === "advisories") &&
          (activeFindingList.length === 0 &&
          !route.q &&
          !selectedFinding &&
          (route.nav === "advisories" || route.scope === "all") ? (
            <main className="flex-1 flex items-center justify-center p-8">
              <div className="max-w-sm text-center space-y-3">
                <div className="flex justify-center text-[var(--spock-ink-3)]">
                  {route.nav === "advisories" ? (
                    <ShieldCheckIcon size={32} />
                  ) : (
                    <BugIcon size={32} />
                  )}
                </div>
                <h2 className="font-display text-base font-bold tracking-tight">
                  {route.nav === "advisories" ? "No security advisories" : "No findings yet"}
                </h2>
                <p className="text-xs text-[var(--spock-ink-2)] leading-relaxed">
                  {route.nav === "advisories"
                    ? "Verified security findings for repositories you maintain will appear privately here."
                    : "Verified correctness fixes and private security advisories from your DST campaigns will appear here."}
                </p>
                <div className="flex justify-center pt-1">
                  {connectedRepos.length === 0 ? (
                    <Button variant="primary" size="sm" onClick={() => navigate("repos")}>
                      <GitBranchIcon size={13} />
                      <span>Connect repositories</span>
                    </Button>
                  ) : canStart ? (
                    <Button
                      variant="primary"
                      size="sm"
                      onClick={() => navigate("campaigns", { itemId: "new" })}
                    >
                      <LightningIcon size={13} />
                      <span>Run a campaign</span>
                    </Button>
                  ) : null}
                </div>
              </div>
            </main>
          ) : (
            <div className="flex-1 flex flex-col min-h-0 overflow-y-auto">
              {!selectedFinding ? (
                <div className="p-6">
                  <div className="max-w-5xl mx-auto space-y-5">
                    <div className="pb-4 border-b border-[var(--spock-hair)] flex flex-wrap items-center justify-between gap-3">
                      <div>
                        <h1 className="font-display text-lg font-bold tracking-tight">
                          {route.nav === "advisories" ? "Security Advisories" : "Findings"}
                        </h1>
                        <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
                          {route.nav === "advisories"
                            ? "Private security advisories routed fail-closed for repositories you maintain."
                            : "Mechanically verified 2-commit bugs across your connected repositories."}
                        </p>
                      </div>
                      {canStart && (
                        <Button
                          variant="primary"
                          size="sm"
                          onClick={() => navigate("campaigns", { itemId: "new" })}
                        >
                          <PlusIcon size={13} />
                          <span>New campaign</span>
                        </Button>
                      )}
                    </div>

                    <DataTable
                      rows={activeFindingList}
                      rowKey={(f) => f.id}
                      onRowClick={(f) =>
                        navigate(route.nav, {
                          itemId: f.id,
                          scope: route.scope,
                          q: route.q,
                        })
                      }
                      searchValue={route.q}
                      onSearchChange={(val) =>
                        navigate(route.nav, {
                          itemId: null,
                          scope: route.scope,
                          q: val,
                          replace: true,
                        })
                      }
                      searchPlaceholder={`Search ${activeFindingList.length.toLocaleString()} ${route.nav === "advisories" ? "advisories" : "findings"} by repo, title, or tag…`}
                      itemLabel={route.nav === "advisories" ? "advisories" : "findings"}
                      filters={
                        route.nav === "findings" ? (
                          <SpockSelect
                            value={route.scope}
                            aria-label="Filter findings scope"
                            className="w-44"
                            onChange={(sc) =>
                              navigate("findings", {
                                scope: sc as FindingsScope,
                                q: route.q,
                                itemId: null,
                              })
                            }
                            options={[
                              { value: "all", label: `All (${allFindings.length})` },
                              { value: "advisories", label: `Advisories (${me.advisories.length})` },
                              { value: "pulls", label: `Pull Requests (${me.pullRequests.length})` },
                            ]}
                          />
                        ) : undefined
                      }
                      columns={[
                        {
                          key: "severity",
                          header: "Severity",
                          widthClass: "w-24",
                          render: (f) => (
                            <span
                              className={`px-1.5 py-0.5 rounded text-[10px] font-mono font-bold ${severityBadgeClass(f.severity)}`}
                            >
                              {severityCode(f.severity)}
                            </span>
                          ),
                        },
                        {
                          key: "title",
                          header: "Finding",
                          render: (f) => (
                            <div className="space-y-1 min-w-0 max-w-md">
                              <div className="font-medium truncate">{f.title}</div>
                              {f.tags && f.tags.length > 0 && (
                                <div className="flex flex-wrap gap-1">
                                  {f.tags.slice(0, 3).map((t) => (
                                    <span
                                      key={t}
                                      className="px-1.5 py-0.2 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[10px] font-mono text-[var(--spock-ink-2)]"
                                    >
                                      {t}
                                    </span>
                                  ))}
                                </div>
                              )}
                            </div>
                          ),
                        },
                        {
                          key: "repo",
                          header: "Repository",
                          render: (f) => (
                            <span className="inline-flex items-center gap-1.5 font-mono">
                              <LangIcon value={f.ecosystem} size={13} />
                              <span className="truncate max-w-[200px]">{f.repo}</span>
                            </span>
                          ),
                        },
                        {
                          key: "route",
                          header: "Route",
                          render: (f) => {
                            const isAdv =
                              !f.securityTriage ||
                              f.securityTriage.disclosurePath !== "public_pr";
                            return isAdv ? (
                              <span className="px-2 py-0.5 rounded-full border border-rose-200 dark:border-rose-800/60 bg-rose-50 dark:bg-rose-950/30 text-[10px] font-mono text-rose-700 dark:text-rose-300">
                                {f.ghsaId ?? "Private Advisory"}
                              </span>
                            ) : (
                              <span className="px-2 py-0.5 rounded-full border border-[var(--spock-teal)]/30 bg-[var(--spock-teal)]/10 text-[10px] font-mono text-[var(--spock-teal)]">
                                {f.githubPrNumber ? `PR #${f.githubPrNumber}` : "Fix PR"}
                              </span>
                            );
                          },
                        },
                        {
                          key: "open",
                          header: "",
                          align: "right",
                          widthClass: "w-10",
                          render: () => (
                            <ArrowRightIcon size={14} className="text-[var(--spock-ink-3)]" />
                          ),
                        },
                      ]}
                    />
                  </div>
                </div>
              ) : (
                <div className="flex-1 flex flex-col min-w-0">
                  <div className="px-6 py-4 border-b border-[var(--spock-hair)] space-y-2.5">
                    <button
                      type="button"
                      onClick={() =>
                        navigate(route.nav, { itemId: null, scope: route.scope, q: route.q })
                      }
                      className="inline-flex items-center gap-1.5 text-xs text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)] cursor-pointer"
                    >
                      <ArrowLeftIcon size={13} />
                      <span>
                        Back to {route.nav === "advisories" ? "Security Advisories" : "Findings"}
                      </span>
                    </button>
                    <div className="flex flex-wrap items-center justify-between gap-2">
                      <div className="flex flex-wrap items-center gap-2 font-mono text-xs">
                        <span
                          className={`px-1.5 py-0.2 rounded text-[10px] font-bold ${severityBadgeClass(selectedFinding.severity)}`}
                        >
                          {severityCode(selectedFinding.severity)}
                        </span>
                        <LangIcon value={selectedFinding.ecosystem} size={15} />
                        <a
                          href={buildPortalUrl(route.basePrefix, "repos", {
                            itemId: selectedFinding.repo,
                          })}
                          onClick={(e) =>
                            handleLinkClick(e, "repos", { itemId: selectedFinding.repo })
                          }
                          className="font-semibold hover:underline text-[var(--spock-ink)]"
                        >
                          {selectedFinding.repo}
                        </a>
                        {selectedFinding.ghsaId && (() => {
                          const safeGhsaUrl = safeHttpsUrl(selectedFinding.ghsaUrl, GITHUB_HOSTS);
                          return safeGhsaUrl ? (
                            <a
                              href={safeGhsaUrl}
                              target="_blank"
                              rel="noreferrer"
                              className="px-1.5 py-0.5 rounded border border-rose-200 dark:border-rose-800/60 bg-rose-50 dark:bg-rose-950/40 text-rose-700 dark:text-rose-300 text-[11px] hover:underline"
                            >
                              {selectedFinding.ghsaId}
                            </a>
                          ) : (
                            <span className="px-1.5 py-0.5 rounded border border-rose-200 dark:border-rose-800/60 bg-rose-50 dark:bg-rose-950/40 text-rose-700 dark:text-rose-300 text-[11px]">
                              {selectedFinding.ghsaId}
                            </span>
                          );
                        })()}
                        {(() => {
                          const safePrUrl = safeHttpsUrl(selectedFinding.prUrl, GITHUB_HOSTS);
                          return safePrUrl ? (
                            <a
                              href={safePrUrl}
                              target="_blank"
                              rel="noreferrer"
                              className="px-1.5 py-0.5 rounded border border-emerald-200 dark:border-emerald-800/60 bg-emerald-50 dark:bg-emerald-950/40 text-emerald-700 dark:text-emerald-300 text-[11px] hover:underline"
                            >
                              PR #{selectedFinding.githubPrNumber ?? ""}
                            </a>
                          ) : null;
                        })()}
                      </div>
                      <div className="flex flex-wrap items-center gap-2">
                        <Button
                          variant="secondary"
                          size="sm"
                          onClick={() => copyText("finding-url", window.location.href)}
                        >
                          {copiedKey === "finding-url" ? (
                            <CheckIcon size={12} />
                          ) : (
                            <LinkSimpleIcon size={12} />
                          )}
                          <span>{copiedKey === "finding-url" ? "Copied link" : "Share"}</span>
                        </Button>
                        {isOperator && (
                          <>
                            <Button
                              variant="secondary"
                              size="sm"
                              disabled={adminFindingBusy !== null}
                              onClick={() => void runAdminFindingAction(selectedFinding.id, "verify")}
                            >
                              <span>{adminFindingBusy === "verify" ? "Verifying…" : "Verify"}</span>
                            </Button>
                            <Button
                              variant="secondary"
                              size="sm"
                              disabled={adminFindingBusy !== null}
                              onClick={() => void runAdminFindingAction(selectedFinding.id, "triage")}
                            >
                              <span>{adminFindingBusy === "triage" ? "Triaging…" : "Triage"}</span>
                            </Button>
                            <Button
                              variant="primary"
                              size="sm"
                              disabled={adminFindingBusy !== null}
                              onClick={() =>
                                void runAdminFindingAction(selectedFinding.id, "publish")
                              }
                            >
                              <GithubLogoIcon size={13} />
                              <span>
                                {adminFindingBusy === "publish" ? "Publishing…" : "Publish"}
                              </span>
                            </Button>
                          </>
                        )}
                        {(!selectedFinding.securityTriage ||
                          selectedFinding.securityTriage.disclosurePath !== "public_pr") && (
                          <Button
                            variant={isOperator ? "secondary" : "primary"}
                            size="sm"
                            disabled={acknowledgingId === selectedFinding.id}
                            onClick={() => void acknowledgeAdvisory(selectedFinding.id)}
                          >
                            <CheckIcon size={13} />
                            <span>
                              {acknowledgingId === selectedFinding.id
                                ? "Acknowledging…"
                                : "Acknowledge"}
                            </span>
                          </Button>
                        )}
                      </div>
                    </div>
                    <h2 className="font-display text-base font-bold">{selectedFinding.title}</h2>
                  </div>

                  <div className="cloud-finding-tabs min-h-9 px-5 border-b border-[var(--spock-hair)] bg-[var(--spock-paper)]/50 flex flex-wrap items-center gap-x-4 gap-y-0 text-xs">
                    {(
                      [
                        ["report", "Report", FileTextIcon],
                        ["diff", "Patch Diff", GitDiffIcon],
                        ["log", "Verifier Log", TerminalWindowIcon],
                        ["reproduce", "Reproduce & Clone", GitPullRequestIcon],
                      ] as const
                    ).map(([id, label, Icon]) => (
                      <a
                        key={id}
                        href={buildPortalUrl(route.basePrefix, route.nav, {
                          itemId: selectedFinding.id,
                          tab: id,
                          scope: route.scope,
                          q: route.q,
                        })}
                        onClick={(e) =>
                          handleLinkClick(e, route.nav, {
                            itemId: selectedFinding.id,
                            tab: id,
                            scope: route.scope,
                            q: route.q,
                          })
                        }
                        className={`h-9 inline-flex items-center gap-1.5 border-b-2 no-underline ${
                          route.tab === id
                            ? "border-[var(--spock-teal)] text-[var(--spock-ink)] font-semibold"
                            : "border-transparent text-[var(--spock-ink-2)]"
                        }`}
                      >
                        <Icon size={13} />
                        <span>{label}</span>
                      </a>
                    ))}
                  </div>

                  <div className="flex-1 overflow-y-auto p-5">
                    {route.tab === "report" && (
                      <MarkdownView
                        content={detail?.report_md || selectedFinding.summary || ""}
                        defaultCodeLang={selectedFinding.ecosystem}
                      />
                    )}
                    {route.tab === "diff" && (
                      <DiffViewer
                        patch={`${detail?.repro_patch ?? ""}\n${detail?.fix_patch ?? ""}`}
                        fallbackLang={selectedFinding.ecosystem}
                      />
                    )}
                    {route.tab === "log" && (
                      <pre className="p-4 rounded-lg border border-[var(--spock-term-border)] bg-[var(--spock-term-bg)] text-[var(--spock-term-ink)] font-mono text-[11px] overflow-x-auto whitespace-pre-wrap leading-relaxed">
                        {detail?.verifier_log || "No verifier log recorded for this finding."}
                      </pre>
                    )}
                    {route.tab === "reproduce" && (
                      <div className="max-w-3xl space-y-4 text-xs">
                        {reproInfo?.cloneUrl && (
                          <div className="p-3.5 rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-paper)]/50 space-y-2">
                            <div className="flex items-center justify-between">
                              <span className="font-semibold flex items-center gap-1.5">
                                <ClockIcon size={13} />
                                <span>Read-Only Verified Repository (15m token)</span>
                              </span>
                              <Button
                                variant="secondary"
                                size="sm"
                                onClick={() => copyText("clone", `git clone ${reproInfo.cloneUrl}`)}
                              >
                                {copiedKey === "clone" ? (
                                  <CheckIcon size={12} />
                                ) : (
                                  <CopyIcon size={12} />
                                )}
                                <span>{copiedKey === "clone" ? "Copied" : "Copy clone"}</span>
                              </Button>
                            </div>
                            <pre className="p-2.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-surface)] font-mono text-[11px] overflow-x-auto">
                              git clone {reproInfo.cloneUrl}
                            </pre>
                          </div>
                        )}
                        <div className="p-3.5 rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-paper)]/50 space-y-2">
                          <div className="flex items-center justify-between">
                            <span className="font-semibold">Native Reproducer Command</span>
                            <Button
                              variant="secondary"
                              size="sm"
                              onClick={() => copyText("cmd", selectedFinding.reproCmd)}
                            >
                              {copiedKey === "cmd" ? (
                                <CheckIcon size={12} />
                              ) : (
                                <CopyIcon size={12} />
                              )}
                              <span>{copiedKey === "cmd" ? "Copied" : "Copy"}</span>
                            </Button>
                          </div>
                          <pre className="p-2.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-surface)] font-mono text-[11px] overflow-x-auto">
                            {selectedFinding.reproCmd}
                          </pre>
                        </div>
                      </div>
                    )}
                  </div>
                </div>
              )}
            </div>
          ))}

        {/* ================================================================= */}
        {/* CAMPAIGNS: /campaigns, /campaigns/new, & /campaigns/:campaignId   */}
        {/* ================================================================= */}
        {route.nav === "campaigns" && route.itemId === "new" && (() => {
          const sp = new URLSearchParams(searchStr);
          const rawDur = Number(sp.get("duration"));
          return (
            <NewCampaignView
              repos={me.repos}
              onlineNodes={onlineNodes}
              initialRepo={sp.get("repo")}
              initialDurationMinutes={Number.isFinite(rawDur) && rawDur > 0 ? rawDur : null}
              initialNotes={sp.get("notes")}
              initialCompute={sp.get("compute")}
              initialAirgapped={sp.get("airgapped") === "1"}
              clonedFromId={sp.get("clone")}
              defaultDurationMinutes={userSettings.defaultDurationMinutes}
              canStartCampaigns={canStart}
              onBack={() => navigate("campaigns")}
              onConnectRepos={() => navigate("connect")}
              onLaunched={({ startedIds, alreadyRunning, failed, repos }) => {
                const newCount = Math.max(0, startedIds.length - alreadyRunning);
                const parts: string[] = [];
                if (newCount > 0) {
                  parts.push(
                    newCount === 1 && repos.length === 1
                      ? `Started DST campaign for ${repos[0]}.`
                      : `Started ${newCount} DST campaign${newCount === 1 ? "" : "s"}.`,
                  );
                }
                if (alreadyRunning > 0) parts.push(`${alreadyRunning} already running.`);
                if (failed > 0) parts.push(`${failed} failed.`);
                showToast(parts.join(" ") || "Campaign request submitted.");
                void loadMe(false);
                if (repos.length === 1 && startedIds[0]) {
                  navigate("campaigns", { itemId: startedIds[0] });
                } else {
                  navigate("campaigns");
                }
              }}
            />
          );
        })()}

        {route.nav === "campaigns" &&
          route.itemId !== "new" &&
          (me.campaigns.length === 0 ? (
            <main className="flex-1 flex items-center justify-center p-8">
              <div className="max-w-sm text-center space-y-3">
                <div className="flex justify-center text-[var(--spock-ink-3)]">
                  <LightningIcon size={32} />
                </div>
                <h2 className="font-display text-base font-bold tracking-tight">
                  No DST campaigns yet
                </h2>
                <p className="text-xs text-[var(--spock-ink-2)] leading-relaxed">
                  Launch a bounded deterministic simulation campaign on any connected repository,
                  either in Spock Cloud or on a joined local node.
                </p>
                {canStart ? (
                  <div className="flex justify-center pt-1">
                    <Button
                      variant="primary"
                      size="sm"
                      onClick={() => navigate("campaigns", { itemId: "new" })}
                    >
                      <PlusIcon size={13} />
                      <span>New campaign</span>
                    </Button>
                  </div>
                ) : (
                  <Banner variant="default">{ADMIN_ONLY_CAMPAIGN_MESSAGE}</Banner>
                )}
              </div>
            </main>
          ) : !selectedCampaign ? (
            <main className="flex-1 overflow-y-auto p-6">
              <div className="max-w-5xl mx-auto space-y-5">
                <div className="pb-4 border-b border-[var(--spock-hair)] flex flex-wrap items-center justify-between gap-3">
                  <div>
                    <h1 className="font-display text-lg font-bold tracking-tight">Campaigns</h1>
                    <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
                      Bounded deterministic simulation runs across your repositories.
                    </p>
                  </div>
                  {canStart && (
                    <Button
                      variant="primary"
                      size="sm"
                      onClick={() => navigate("campaigns", { itemId: "new" })}
                    >
                      <PlusIcon size={13} />
                      <span>New campaign</span>
                    </Button>
                  )}
                </div>

                {!canStart && <Banner variant="default">{ADMIN_ONLY_CAMPAIGN_MESSAGE}</Banner>}

                <DataTable
                  rows={filteredCampaigns}
                  rowKey={(c) => c.id}
                  onRowClick={(c) => navigate("campaigns", { itemId: c.id })}
                  searchValue={campaignQuery}
                  onSearchChange={setCampaignQuery}
                  searchPlaceholder={`Search ${me.campaigns.length.toLocaleString()} campaigns by repo, SHA, or notes…`}
                  itemLabel="campaigns"
                  filters={
                    <SpockSelect
                      value={campaignStatusFilter}
                      aria-label="Filter campaigns by status"
                      className="w-40"
                      onChange={setCampaignStatusFilter}
                      options={[
                        { value: "all", label: "All statuses" },
                        { value: "running", label: "Running" },
                        { value: "paused", label: "Paused" },
                        { value: "completed", label: "Completed" },
                        { value: "cancelled", label: "Stopped" },
                      ]}
                    />
                  }
                  columns={[
                    {
                      key: "repo",
                      header: "Repository",
                      render: (camp) => (
                        <div className="flex items-center gap-2 font-mono min-w-0">
                          <LangIcon value={camp.ecosystem} size={14} />
                          <span className="font-semibold truncate">{camp.repo}</span>
                          <span className="text-[11px] text-[var(--spock-ink-3)]">
                            @{camp.baseSha.slice(0, 7)}
                          </span>
                        </div>
                      ),
                    },
                    {
                      key: "status",
                      header: "Status",
                      render: (camp) => (
                        <span
                          className={`px-2 py-0.5 rounded-full border text-[10px] font-mono font-semibold ${campaignStatusPill(camp.status)}`}
                        >
                          {camp.status}
                        </span>
                      ),
                    },
                    {
                      key: "findings",
                      header: "Findings",
                      render: (camp) => (
                        <span className="font-mono text-[var(--spock-ink-2)]">
                          {camp.findingsCount}
                        </span>
                      ),
                    },
                    {
                      key: "duration",
                      header: "Elapsed / Budget",
                      render: (camp) => (
                        <span className="font-mono text-[var(--spock-ink-2)]">
                          {isCampaignActive(camp.status)
                            ? `${formatDurationClock(nowMs - camp.createdAt)} / ${Math.round(camp.durationMs / 60_000)}m`
                            : `${Math.round(camp.durationMs / 60_000)}m cap`}
                        </span>
                      ),
                    },
                    {
                      key: "open",
                      header: "",
                      align: "right",
                      widthClass: "w-28",
                      render: (camp) => (
                        <div
                          className="inline-flex items-center justify-end gap-1.5"
                          onClick={(e) => e.stopPropagation()}
                        >
                          {canStart && (
                            <Button
                              size="sm"
                              variant="secondary"
                              onClick={() => openCloneCampaign(camp)}
                            >
                              <CopyIcon size={12} />
                              <span>Clone</span>
                            </Button>
                          )}
                        </div>
                      ),
                    },
                  ]}
                />
              </div>
            </main>
          ) : (
            <div className="flex-1 flex flex-col min-h-0 overflow-hidden">
              <div className="flex-1 flex flex-col min-w-0 overflow-hidden">
                <div className="px-6 py-4 border-b border-[var(--spock-hair)] space-y-3 shrink-0">
                  <button
                    type="button"
                    onClick={() => navigate("campaigns")}
                    className="inline-flex items-center gap-1.5 text-xs text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)] cursor-pointer"
                  >
                    <ArrowLeftIcon size={13} />
                    <span>Back to Campaigns</span>
                  </button>
                  <div className="flex flex-wrap items-center justify-between gap-2">
                    <div className="flex items-center gap-2 font-mono text-xs min-w-0">
                      <LangIcon value={selectedCampaign.ecosystem} size={15} />
                      <a
                        href={buildPortalUrl(route.basePrefix, "repos", {
                          itemId: selectedCampaign.repo,
                        })}
                        onClick={(e) =>
                          handleLinkClick(e, "repos", { itemId: selectedCampaign.repo })
                        }
                        className="font-semibold truncate hover:underline text-[var(--spock-ink)]"
                      >
                        {selectedCampaign.repo}
                      </a>
                      <span className="text-[var(--spock-ink-3)]">
                        @{selectedCampaign.baseSha.slice(0, 10)}
                      </span>
                      <span
                        className={`px-2 py-0.5 rounded-full border text-[10px] font-semibold ${campaignStatusPill(selectedCampaign.status)}`}
                      >
                        {selectedCampaign.status}
                      </span>
                    </div>
                    <div className="flex flex-wrap items-center gap-2">
                      {canStart && (
                        <Button
                          variant="secondary"
                          size="sm"
                          onClick={() => openCloneCampaign(selectedCampaign)}
                        >
                          <CopyIcon size={12} />
                          <span>Clone campaign</span>
                        </Button>
                      )}
                      <Button
                        variant="secondary"
                        size="sm"
                        onClick={() => copyText("camp-url", window.location.href)}
                      >
                        {copiedKey === "camp-url" ? (
                          <CheckIcon size={12} />
                        ) : (
                          <LinkSimpleIcon size={12} />
                        )}
                        <span>{copiedKey === "camp-url" ? "Copied link" : "Share"}</span>
                      </Button>
                      {isCampaignActive(selectedCampaign.status) && (
                        <Button
                          variant="secondary"
                          size="sm"
                          disabled={campaignActionBusy}
                          onClick={() =>
                            void runCampaignAction(
                              selectedCampaign.id,
                              "pause",
                              selectedCampaign.repo,
                            )
                          }
                        >
                          <PauseIcon size={12} />
                          <span>Pause</span>
                        </Button>
                      )}
                      {selectedCampaign.status === "paused" && (
                        <Button
                          variant="primary"
                          size="sm"
                          disabled={campaignActionBusy}
                          onClick={() =>
                            void runCampaignAction(
                              selectedCampaign.id,
                              "resume",
                              selectedCampaign.repo,
                            )
                          }
                        >
                          <PlayIcon size={12} weight="fill" />
                          <span>Resume</span>
                        </Button>
                      )}
                      {isCampaignLive(selectedCampaign.status) && (
                        <Button
                          variant="secondary"
                          size="sm"
                          disabled={campaignActionBusy}
                          onClick={() =>
                            void runCampaignAction(
                              selectedCampaign.id,
                              "stop",
                              selectedCampaign.repo,
                            )
                          }
                        >
                          <StopIcon size={12} />
                          <span>Stop</span>
                        </Button>
                      )}
                    </div>
                  </div>

                    {(() => {
                      const campaignAgent =
                        campaignDetail?.agent && typeof campaignDetail.agent === "object"
                          ? campaignDetail.agent
                          : null;
                      const campaignFindings = Array.isArray(campaignDetail?.findings)
                        ? campaignDetail.findings
                        : [];
                      return (
                        <>
                          <div className="grid grid-cols-2 md:grid-cols-4 gap-2 text-xs font-mono">
                            <div className="p-2.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)]">
                              <div className="text-[10px] text-[var(--spock-ink-3)]">Elapsed / Cap</div>
                              <div className="font-semibold mt-0.5">
                                {formatDurationClock(
                                  (campaignAgent?.finishedAt ??
                                    (isCampaignActive(selectedCampaign.status)
                                      ? nowMs
                                      : selectedCampaign.updatedAt)) - selectedCampaign.createdAt,
                                )}{" "}
                                / {Math.round(selectedCampaign.durationMs / 60_000)}m
                              </div>
                            </div>
                            <div className="p-2.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)]">
                              <div className="text-[10px] text-[var(--spock-ink-3)]">
                                Exploration Steps
                              </div>
                              <div className="font-semibold mt-0.5">
                                {campaignAgent?.iteration ?? 0}
                              </div>
                            </div>
                            <div className="p-2.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)]">
                              <div className="text-[10px] text-[var(--spock-ink-3)]">
                                Verified Findings
                              </div>
                              <div className="font-semibold mt-0.5">
                                {campaignDetail
                                  ? campaignFindings.length
                                  : selectedCampaign.findingsCount}
                              </div>
                            </div>
                            <div className="p-2.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)]">
                              <div className="text-[10px] text-[var(--spock-ink-3)]">Sandbox Compute</div>
                              <div className="font-semibold mt-0.5">
                                {formatCompactDuration(campaignAgent?.containerMs ?? 0)}
                              </div>
                            </div>
                          </div>
                        </>
                      );
                    })()}
                  </div>

                  {(() => {
                    const campaignAgent =
                      campaignDetail?.agent && typeof campaignDetail.agent === "object"
                        ? campaignDetail.agent
                        : null;
                    const campaignFindings = Array.isArray(campaignDetail?.findings)
                      ? campaignDetail.findings
                      : [];
                    const campaignLogs = Array.isArray(campaignDetail?.logs)
                      ? campaignDetail.logs
                      : [];
                    return (
                      <div className="flex-1 overflow-y-auto p-5 space-y-5">
                        {campaignAgent?.lastError && (
                          <div className="p-3 rounded-lg border border-amber-200 dark:border-amber-800/60 bg-amber-50 dark:bg-amber-950/30 text-xs text-amber-900 dark:text-amber-200 font-mono">
                            Status note: {campaignAgent.lastError}
                          </div>
                        )}

                        <div className="space-y-2">
                          <div className="text-xs font-semibold flex items-center justify-between">
                            <span>Findings from this campaign</span>
                            <span className="text-[11px] font-mono text-[var(--spock-ink-3)]">
                              {campaignFindings.length}
                            </span>
                          </div>
                          {campaignFindings.length === 0 ? (
                            <div className="p-4 rounded-lg border border-dashed border-[var(--spock-hair)] bg-[var(--spock-paper)]/50 text-xs text-[var(--spock-ink-2)]">
                              {isCampaignLive(selectedCampaign.status)
                                ? "Exploring state space in the background. Verified findings will appear here automatically."
                                : "No verified findings were recorded by this campaign."}
                            </div>
                          ) : (
                            <div className="rounded-lg border border-[var(--spock-hair)] divide-y divide-[var(--spock-hair)] overflow-hidden">
                              {campaignFindings.map((f) => {
                                const isAdvisory =
                                  !f.securityTriage || f.securityTriage.disclosurePath !== "public_pr";
                                const targetNav: PortalNav = isAdvisory ? "advisories" : "findings";
                                return (
                                  <a
                                    key={f.id}
                                    href={buildPortalUrl(route.basePrefix, targetNav, { itemId: f.id })}
                                    onClick={(e) => handleLinkClick(e, targetNav, { itemId: f.id })}
                                    className="px-4 py-3 flex items-center justify-between gap-3 text-xs hover:bg-[var(--spock-paper)] no-underline text-[var(--spock-ink)]"
                                  >
                                    <div className="min-w-0 space-y-0.5">
                                      <div className="flex items-center gap-2 font-mono">
                                        <span
                                          className={`px-1.5 py-0.2 rounded text-[10px] font-bold ${severityBadgeClass(f.severity)}`}
                                        >
                                          {severityCode(f.severity)}
                                        </span>
                                        <span className="text-[10px] text-[var(--spock-ink-3)]">
                                          {isAdvisory ? "Private Advisory" : "Fix Pull Request"}
                                        </span>
                                        {f.ghsaId && (
                                          <span className="text-rose-600 dark:text-rose-400">
                                            {f.ghsaId}
                                          </span>
                                        )}
                                      </div>
                                      <div className="font-medium truncate">{f.title}</div>
                                    </div>
                                    <ArrowRightIcon
                                      size={14}
                                      className="text-[var(--spock-ink-3)] shrink-0"
                                    />
                                  </a>
                                );
                              })}
                            </div>
                          )}
                        </div>

                        <div className="space-y-2">
                          <div className="text-xs font-semibold">Activity Log</div>
                          <div className="rounded-lg border border-[var(--spock-term-border)] bg-[var(--spock-term-bg)] text-[var(--spock-term-ink)] font-mono text-[11px] max-h-[380px] overflow-y-auto divide-y divide-[var(--spock-term-border)]/60">
                            {campaignLogs.length === 0 ? (
                              <div className="p-4 text-[var(--spock-term-dim)]">
                                Waiting for simulation events…
                              </div>
                            ) : (
                              campaignLogs.map((entry, idx) => {
                                const levelTag = entry.level ?? entry.tool ?? entry.kind ?? "step";
                                return (
                                  <div key={entry.seq ?? idx} className="px-3.5 py-2 flex gap-3">
                                    <span className="text-[var(--spock-term-dim)] shrink-0">
                                      {entry.ts ? new Date(entry.ts).toLocaleTimeString() : `#${idx + 1}`}
                                    </span>
                                    <span
                                      className={`shrink-0 ${campaignLogLevelClass(levelTag)}`}
                                    >
                                      {levelTag}
                                    </span>
                                    <span className="break-words min-w-0">
                                      {entry.message ?? entry.summary ?? entry.text ?? ""}
                                    </span>
                                  </div>
                                );
                              })
                            )}
                          </div>
                        </div>
                      </div>
                    );
                  })()}
                </div>
            </div>
          ))}

        {/* ================================================================= */}
        {/* REPOSITORIES: /repos (table) & /repos/-/:owner/:name (detail)     */}
        {/* ================================================================= */}
        {route.nav === "repos" &&
          (route.itemId ? (
            <main className="flex-1 overflow-y-auto p-6">
              <div className="max-w-4xl mx-auto space-y-6">
                <button
                  type="button"
                  onClick={() => navigate("repos", { org: route.org, q: route.q })}
                  className="inline-flex items-center gap-1.5 text-xs text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)] cursor-pointer"
                >
                  <ArrowLeftIcon size={13} />
                  <span>Back to Repositories</span>
                </button>

                {!selectedRepoRecord ? (
                  <div className="rounded-xl border border-dashed border-[var(--spock-hair-strong)] bg-[var(--spock-surface)] p-10 text-center space-y-2">
                    <div className="font-display text-sm font-bold">
                      Repository <span className="font-mono">{route.itemId}</span> not found
                    </div>
                    <p className="text-xs text-[var(--spock-ink-2)]">
                      Make sure you have maintainer permissions and the GitHub App is installed on
                      this repository.
                    </p>
                  </div>
                ) : (
                  (() => {
                    const r = selectedRepoRecord;
                    const activeRun = me.activeRuns.find(
                      (run) => run.repo.toLowerCase() === r.repo.toLowerCase(),
                    );
                    const repoCampaigns = me.campaigns.filter(
                      (c) => c.repo.toLowerCase() === r.repo.toLowerCase(),
                    );
                    const repoFindings = allFindings.filter(
                      (f) => f.repo.toLowerCase() === r.repo.toLowerCase(),
                    );
                    return (
                      <div className="space-y-6">
                        <div className="pb-4 border-b border-[var(--spock-hair)] flex flex-wrap items-start justify-between gap-3">
                          <div className="space-y-1">
                            <div className="flex items-center gap-2.5 flex-wrap">
                              <LangIcon value={r.ecosystem} size={20} />
                              <h1 className="font-mono text-lg font-bold tracking-tight">
                                {r.repo}
                              </h1>
                              <span className="px-2 py-0.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-surface)] text-[11px] font-mono text-[var(--spock-ink-3)]">
                                {r.role}
                              </span>
                              <span className="px-2 py-0.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[11px] font-mono text-[var(--spock-ink-2)]">
                                {r.defaultBranch}
                              </span>
                              {activeRun && (
                                <a
                                  href={buildPortalUrl(route.basePrefix, "campaigns", {
                                    itemId: activeRun.campaignId,
                                  })}
                                  onClick={(e) =>
                                    handleLinkClick(e, "campaigns", {
                                      itemId: activeRun.campaignId,
                                    })
                                  }
                                  className="inline-flex items-center gap-1.5 px-2 py-0.5 rounded-full border border-[var(--spock-teal)]/40 bg-[var(--spock-teal)]/10 text-[11px] font-mono text-[var(--spock-teal)] no-underline hover:underline"
                                >
                                  <span className="w-1.5 h-1.5 rounded-full bg-[var(--spock-teal)] animate-pulse" />
                                  <span>
                                    Running · {formatDurationClock(nowMs - activeRun.startedAt)}
                                  </span>
                                </a>
                              )}
                            </div>
                            <p className="text-xs text-[var(--spock-ink-2)]">
                              {r.connected
                                ? "Connected for deterministic simulation testing."
                                : "Not connected yet — connect to enable schedules and campaigns."}
                            </p>
                          </div>

                          <div className="flex items-center gap-2">
                            {r.connected &&
                              (activeRun ? (
                                <Button
                                  variant="secondary"
                                  size="sm"
                                  onClick={() =>
                                    navigate("campaigns", { itemId: activeRun.campaignId })
                                  }
                                >
                                  <LightningIcon size={12} />
                                  <span>View campaign</span>
                                </Button>
                              ) : canStart ? (
                                <Button
                                  variant="primary"
                                  size="sm"
                                  onClick={() =>
                                    setLocation(`/campaigns/new?repo=${encodeURIComponent(r.repo)}`)
                                  }
                                >
                                  <PlayIcon size={12} weight="fill" />
                                  <span>New campaign</span>
                                </Button>
                              ) : (
                                <Button
                                  variant="secondary"
                                  size="sm"
                                  disabled
                                  title="Campaigns can only be started by admins"
                                >
                                  <PlayIcon size={12} weight="fill" />
                                  <span>New campaign (admin only)</span>
                                </Button>
                              ))}
                            <Button
                              variant={r.connected ? "secondary" : "primary"}
                              size="sm"
                              disabled={savingRepos}
                              onClick={() =>
                                void saveRepoUpdates([{ repo: r.repo, connected: !r.connected }])
                              }
                            >
                              <span>{r.connected ? "Disconnect" : "Connect"}</span>
                            </Button>
                          </div>
                        </div>

                        {r.connected && (
                          <div className="grid grid-cols-1 md:grid-cols-3 gap-4 text-xs">
                            <div className="p-4 rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] space-y-3">
                              <div className="space-y-1">
                                <div className="text-[11px] font-medium text-[var(--spock-ink-2)]">
                                  DST Schedule
                                </div>
                                <SpockSelect
                                  value={r.trigger}
                                  disabled={savingRepos}
                                  aria-label={`DST schedule for ${r.repo}`}
                                  size="sm"
                                  className="w-full"
                                  onChange={(val) =>
                                    void saveRepoUpdates([
                                      { repo: r.repo, trigger: val as TriggerMode },
                                    ])
                                  }
                                  options={[
                                    { value: "on_push", label: `On push to ${r.defaultBranch}` },
                                    { value: "on_release", label: "On release tag" },
                                    { value: "nightly", label: "Nightly (02:00 UTC)" },
                                    { value: "manual", label: "Manual only" },
                                  ]}
                                />
                              </div>
                              <div className="space-y-1">
                                <div className="text-[11px] font-medium text-[var(--spock-ink-2)]">
                                  Time Budget per Run
                                </div>
                                <SpockSelect
                                  value={String(r.durationMinutes ?? 60)}
                                  disabled={savingRepos}
                                  aria-label={`Time budget for ${r.repo}`}
                                  size="sm"
                                  className="w-full"
                                  onChange={(val) =>
                                    void saveRepoUpdates([
                                      { repo: r.repo, durationMinutes: Number(val) },
                                    ])
                                  }
                                  options={buildDurationOptions(r.durationMinutes ?? 60)}
                                />
                              </div>
                              <div className="space-y-1">
                                <div className="text-[11px] font-medium text-[var(--spock-ink-2)]">
                                  Compute Target
                                </div>
                                <SpockSelect
                                  value={r.preferredNodeId || "cloud"}
                                  disabled={savingRepos}
                                  aria-label={`Compute target for ${r.repo}`}
                                  size="sm"
                                  className="w-full"
                                  onChange={(val) =>
                                    void saveRepoUpdates([
                                      {
                                        repo: r.repo,
                                        preferredNodeId: val === "cloud" ? null : val,
                                      },
                                    ])
                                  }
                                  options={[
                                    { value: "cloud", label: "Spock Cloud (Containers)" },
                                    { value: "auto", label: "Any online local node" },
                                    ...onlineNodes.map((n) => ({
                                      value: n.nodeId,
                                      label: `${n.name} (${n.slots} slots)`,
                                    })),
                                    ...(r.preferredNodeId &&
                                    r.preferredNodeId !== "cloud" &&
                                    r.preferredNodeId !== "auto" &&
                                    !onlineNodes.some((n) => n.nodeId === r.preferredNodeId)
                                      ? [
                                          {
                                            value: r.preferredNodeId,
                                            label: `${r.preferredNodeId} (offline)`,
                                          },
                                        ]
                                      : []),
                                  ]}
                                />
                              </div>
                            </div>

                            <div className="p-4 rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] space-y-3">
                              <div className="flex items-center justify-between gap-2">
                                <span className="text-[11px] font-mono text-[var(--spock-ink-3)]">
                                  Correctness Bugs
                                </span>
                                <Switch
                                  checked={r.allowAutoPr}
                                  disabled={savingRepos}
                                  onCheckedChange={(checked) =>
                                    void saveRepoUpdates([{ repo: r.repo, allowAutoPr: checked }])
                                  }
                                  aria-label={`Allow automatic fix PRs on ${r.repo}`}
                                />
                              </div>
                              <div className="text-xs font-medium">
                                {r.allowAutoPr ? "Auto-open Fix PRs" : "Report in Portal only"}
                              </div>
                              {r.allowAutoPr && (
                                <div className="pt-2 border-t border-[var(--spock-hair)] flex items-center justify-between gap-2 text-[11px]">
                                  <label className="flex items-center gap-1.5 cursor-pointer">
                                    <input
                                      type="checkbox"
                                      checked={r.prAsDraft}
                                      disabled={savingRepos}
                                      onChange={(e) =>
                                        void saveRepoUpdates([
                                          { repo: r.repo, prAsDraft: e.target.checked },
                                        ])
                                      }
                                      className="accent-[var(--spock-teal)]"
                                    />
                                    <span className="text-[var(--spock-ink-2)]">Open as Draft</span>
                                  </label>
                                  <SpockSelect
                                    value={String(r.maxOpenPrs)}
                                    disabled={savingRepos}
                                    aria-label="Max concurrent open PRs"
                                    size="sm"
                                    className="w-28"
                                    onChange={(val) =>
                                      void saveRepoUpdates([
                                        { repo: r.repo, maxOpenPrs: Number(val) },
                                      ])
                                    }
                                    options={[1, 2, 3, 5].map((n) => ({
                                      value: String(n),
                                      label: `max ${n} PR${n === 1 ? "" : "s"}`,
                                    }))}
                                  />
                                </div>
                              )}
                            </div>

                            <div className="p-4 rounded-lg border border-rose-200 dark:border-rose-800/60 bg-rose-50/40 dark:bg-rose-950/20 space-y-2">
                              <div className="flex items-center justify-between gap-2">
                                <span className="text-[11px] font-mono text-rose-700 dark:text-rose-300">
                                  Security Bugs
                                </span>
                                <LockKeyIcon
                                  size={13}
                                  className="text-rose-600 dark:text-rose-400"
                                />
                              </div>
                              <div className="text-xs font-semibold">
                                Private GHSA Draft + Portal
                              </div>
                              <p className="text-[11px] text-[var(--spock-ink-2)] leading-relaxed">
                                Always fail-closed. Never opened as a public issue or PR.
                              </p>
                            </div>
                          </div>
                        )}

                        <div className="grid grid-cols-1 lg:grid-cols-2 gap-4">
                          <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
                            <div className="px-4 py-3 border-b border-[var(--spock-hair)] flex items-center justify-between text-xs font-semibold">
                              <span>Recent Campaigns ({repoCampaigns.length})</span>
                            </div>
                            {repoCampaigns.length === 0 ? (
                              <div className="p-5 text-xs text-[var(--spock-ink-3)]">
                                No campaigns run on this repository yet.
                              </div>
                            ) : (
                              <div className="divide-y divide-[var(--spock-hair)]">
                                {repoCampaigns.slice(0, 8).map((c) => (
                                  <a
                                    key={c.id}
                                    href={buildPortalUrl(route.basePrefix, "campaigns", {
                                      itemId: c.id,
                                    })}
                                    onClick={(e) =>
                                      handleLinkClick(e, "campaigns", { itemId: c.id })
                                    }
                                    className="px-4 py-2.5 flex items-center justify-between gap-2 text-xs hover:bg-[var(--spock-paper)] no-underline text-[var(--spock-ink)]"
                                  >
                                    <span className="font-mono">@{c.baseSha.slice(0, 8)}</span>
                                    <span className="flex items-center gap-2 font-mono text-[11px]">
                                      <span>{c.findingsCount} findings</span>
                                      <span
                                        className={`px-1.5 py-0.2 rounded border text-[10px] ${campaignStatusPill(c.status)}`}
                                      >
                                        {c.status}
                                      </span>
                                    </span>
                                  </a>
                                ))}
                              </div>
                            )}
                          </div>

                          <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
                            <div className="px-4 py-3 border-b border-[var(--spock-hair)] flex items-center justify-between text-xs font-semibold">
                              <span>Verified Findings ({repoFindings.length})</span>
                            </div>
                            {repoFindings.length === 0 ? (
                              <div className="p-5 text-xs text-[var(--spock-ink-3)]">
                                No verified findings on this repository yet.
                              </div>
                            ) : (
                              <div className="divide-y divide-[var(--spock-hair)]">
                                {repoFindings.slice(0, 8).map((f) => {
                                  const isAdv =
                                    !f.securityTriage ||
                                    f.securityTriage.disclosurePath !== "public_pr";
                                  const targetNav: PortalNav = isAdv ? "advisories" : "findings";
                                  return (
                                    <a
                                      key={f.id}
                                      href={buildPortalUrl(route.basePrefix, targetNav, {
                                        itemId: f.id,
                                      })}
                                      onClick={(e) =>
                                        handleLinkClick(e, targetNav, { itemId: f.id })
                                      }
                                      className="px-4 py-2.5 flex items-center justify-between gap-2 text-xs hover:bg-[var(--spock-paper)] no-underline text-[var(--spock-ink)]"
                                    >
                                      <span className="truncate font-medium">{f.title}</span>
                                      <span
                                        className={`px-1.5 py-0.2 rounded text-[10px] font-mono font-bold shrink-0 ${severityBadgeClass(f.severity)}`}
                                      >
                                        {severityCode(f.severity)}
                                      </span>
                                    </a>
                                  );
                                })}
                              </div>
                            )}
                          </div>
                        </div>
                      </div>
                    );
                  })()
                )}
              </div>
            </main>
          ) : (
            <main className="flex-1 overflow-y-auto p-6">
              <div className="max-w-5xl mx-auto space-y-5">
                <div className="flex flex-wrap items-center justify-between gap-3 pb-4 border-b border-[var(--spock-hair)]">
                  <div>
                    <h1 className="font-display text-lg font-bold tracking-tight">Repositories</h1>
                    <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
                      Select any repository to configure DST schedules, compute targets, and fix PR
                      rules.
                    </p>
                  </div>
                  <div className="flex items-center gap-2">
                    <a
                      href={safeInstallUrl}
                      target="_blank"
                      rel="noreferrer"
                      className="inline-flex items-center gap-1.5 h-8 px-3 rounded-md border border-[var(--spock-hair)] bg-[var(--spock-surface)] text-xs font-medium text-[var(--spock-ink)] hover:bg-[var(--spock-paper)] no-underline"
                    >
                      <GithubLogoIcon size={14} weight="fill" />
                      <span>Manage GitHub App</span>
                    </a>
                  </div>
                </div>

                <DataTable
                  rows={filteredRepos.filter((r) =>
                    repoStatusFilter === "connected"
                      ? r.connected
                      : repoStatusFilter === "disconnected"
                        ? !r.connected
                        : true,
                  )}
                  rowKey={(r) => r.repo}
                  onRowClick={(r) =>
                    navigate("repos", { itemId: r.repo, org: route.org, q: route.q })
                  }
                  searchValue={route.q}
                  onSearchChange={(val) =>
                    navigate("repos", { org: route.org, q: val, replace: true })
                  }
                  searchPlaceholder={`Search ${me.repos.length.toLocaleString()} repositories…`}
                  itemLabel="repositories"
                  selectedKeys={selectedRepoKeys}
                  onSelectionChange={setSelectedRepoKeys}
                  bulkActions={(selectedRows, clearSel) => (
                    <>
                      <Button
                        variant="primary"
                        size="sm"
                        disabled={savingRepos}
                        onClick={async () => {
                          await saveRepoUpdates(
                            selectedRows.map((r) => ({ repo: r.repo, connected: true })),
                          );
                          clearSel();
                        }}
                      >
                        <span>Connect ({selectedRows.length})</span>
                      </Button>
                      <Button
                        variant="secondary"
                        size="sm"
                        disabled={savingRepos}
                        onClick={async () => {
                          await saveRepoUpdates(
                            selectedRows.map((r) => ({ repo: r.repo, connected: false })),
                          );
                          clearSel();
                        }}
                      >
                        <span>Disconnect</span>
                      </Button>
                      <SpockSelect
                        value="__pick__"
                        disabled={savingRepos}
                        aria-label="Bulk set compute target"
                        size="sm"
                        className="w-40"
                        onChange={async (val) => {
                          if (val === "__pick__") return;
                          await saveRepoUpdates(
                            selectedRows.map((r) => ({
                              repo: r.repo,
                              connected: true,
                              preferredNodeId: val === "cloud" ? null : val,
                            })),
                          );
                          clearSel();
                        }}
                        options={[
                          { value: "__pick__", label: "Set compute…" },
                          { value: "cloud", label: "Spock Cloud" },
                          { value: "auto", label: "Any local node" },
                          ...onlineNodes.map((n) => ({
                            value: n.nodeId,
                            label: `${n.name} (${n.slots}s)`,
                          })),
                        ]}
                      />
                      <SpockSelect
                        value="__pick__"
                        disabled={savingRepos}
                        aria-label="Bulk set DST schedule"
                        size="sm"
                        className="w-36"
                        onChange={async (val) => {
                          if (val === "__pick__") return;
                          await saveRepoUpdates(
                            selectedRows.map((r) => ({
                              repo: r.repo,
                              connected: true,
                              trigger: val as TriggerMode,
                            })),
                          );
                          clearSel();
                        }}
                        options={[
                          { value: "__pick__", label: "Set schedule…" },
                          { value: "on_push", label: "On push" },
                          { value: "nightly", label: "Nightly" },
                          { value: "on_release", label: "On release" },
                          { value: "manual", label: "Manual" },
                        ]}
                      />
                    </>
                  )}
                  filters={
                    <>
                      <SpockSelect
                        value={route.org}
                        onChange={(val) => navigate("repos", { org: val, q: route.q })}
                        aria-label="Filter by GitHub organization"
                        className="w-44"
                        options={[
                          { value: "all", label: `All orgs (${orgCounts.length})` },
                          ...orgCounts.map(([org, count]) => ({
                            value: org,
                            label: `${org} (${count})`,
                          })),
                        ]}
                      />
                      <SpockSelect
                        value={repoStatusFilter}
                        onChange={(val) =>
                          setRepoStatusFilter(val as "all" | "connected" | "disconnected")
                        }
                        aria-label="Filter by connection status"
                        className="w-36"
                        options={[
                          { value: "all", label: "All repos" },
                          { value: "connected", label: "Connected" },
                          { value: "disconnected", label: "Not connected" },
                        ]}
                      />
                    </>
                  }
                  columns={[
                    {
                      key: "repo",
                      header: "Repository",
                      render: (r) => {
                        const activeRun = me.activeRuns.find(
                          (run) => run.repo.toLowerCase() === r.repo.toLowerCase(),
                        );
                        return (
                          <div className="flex items-center gap-2 min-w-0">
                            <LangIcon value={r.ecosystem} size={15} />
                            <span className="font-mono font-semibold truncate">{r.repo}</span>
                            {activeRun && (
                              <span className="inline-flex items-center gap-1 px-1.5 py-0.2 rounded-full border border-[var(--spock-teal)]/40 bg-[var(--spock-teal)]/10 text-[10px] font-mono text-[var(--spock-teal)] shrink-0">
                                <span className="w-1.5 h-1.5 rounded-full bg-[var(--spock-teal)] animate-pulse" />
                                <span>running</span>
                              </span>
                            )}
                          </div>
                        );
                      },
                    },
                    {
                      key: "status",
                      header: "Status",
                      render: (r) =>
                        r.connected ? (
                          <span className="px-2 py-0.5 rounded-full border border-emerald-200 dark:border-emerald-800/60 bg-emerald-50 dark:bg-emerald-950/30 text-[10px] font-mono text-emerald-700 dark:text-emerald-300">
                            connected
                          </span>
                        ) : (
                          <span className="px-2 py-0.5 rounded-full border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[10px] font-mono text-[var(--spock-ink-3)]">
                            not connected
                          </span>
                        ),
                    },
                    {
                      key: "schedule",
                      header: "Schedule",
                      render: (r) => (
                        <span className="font-mono text-[var(--spock-ink-2)]">
                          {r.connected ? r.trigger.replace("_", " ") : "—"}
                        </span>
                      ),
                    },
                    {
                      key: "compute",
                      header: "Compute",
                      render: (r) => (
                        <span className="font-mono text-[var(--spock-ink-2)]">
                          {!r.connected
                            ? "—"
                            : !r.preferredNodeId
                              ? "Spock Cloud"
                              : r.preferredNodeId === "auto"
                                ? "Any local node"
                                : r.preferredNodeId}
                        </span>
                      ),
                    },
                    {
                      key: "action",
                      header: "",
                      align: "right",
                      render: (r) => (
                        <div
                          className="inline-flex items-center gap-1.5"
                          onClick={(e) => e.stopPropagation()}
                        >
                          {r.connected ? (
                            canStart ? (
                              <Button
                                variant="secondary"
                                size="sm"
                                onClick={() =>
                                  setLocation(`/campaigns/new?repo=${encodeURIComponent(r.repo)}`)
                                }
                              >
                                <PlayIcon size={11} weight="fill" />
                                <span>Run</span>
                              </Button>
                            ) : (
                              <Button
                                variant="secondary"
                                size="sm"
                                disabled
                                title="Campaigns can only be started by admins"
                              >
                                <PlayIcon size={11} weight="fill" />
                                <span>Admin only</span>
                              </Button>
                            )
                          ) : (
                            <Button
                              variant="primary"
                              size="sm"
                              disabled={savingRepos}
                              onClick={() =>
                                void saveRepoUpdates([{ repo: r.repo, connected: true }])
                              }
                            >
                              <span>Connect</span>
                            </Button>
                          )}
                        </div>
                      ),
                    },
                  ]}
                />
              </div>
            </main>
          ))}

        {/* ================================================================= */}
        {/* COMPUTE NODES: /nodes (table) & /nodes/:id (detail)               */}
        {/* ================================================================= */}
        {route.nav === "nodes" && (
          <NodesView
            selectedNodeId={route.itemId}
            pinnedReposByNode={pinnedReposByNode}
            onSelectNode={(id) => navigate("nodes", { itemId: id })}
            onBack={() => navigate("nodes")}
            onNodesLoaded={setOnlineNodes}
          />
        )}

        {/* ================================================================= */}
        {/* JOBS (Operator mode): /jobs & /jobs/:jobId                        */}
        {/* ================================================================= */}
        {route.nav === "jobs" &&
          (isOperator ? (
            <OperatorJobsView
              selectedJobId={route.itemId}
              onSelectJobId={(id) => navigate("jobs", { itemId: id })}
            />
          ) : (
            <main className="flex-1 overflow-y-auto p-6">
              <div className="max-w-xl mx-auto rounded-xl border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-8 text-center space-y-3">
                <div className="font-display text-sm font-bold">Operator access required</div>
                <p className="text-xs text-[var(--spock-ink-2)]">
                  The Jobs console is restricted to operator and admin accounts.
                </p>
                <div className="flex justify-center pt-1">
                  <Button variant="primary" size="sm" onClick={() => navigate("dashboard")}>
                    Return to Dashboard
                  </Button>
                </div>
              </div>
            </main>
          ))}

        {/* ================================================================= */}
        {/* PLAYGROUND: /playground (in-browser spock.wasm + cloud in op)     */}
        {/* ================================================================= */}
        {route.nav === "playground" && (
          <PlaygroundView
            operator={isOperator}
            onCloudJobCreated={(jobId) => navigate("jobs", { itemId: jobId })}
          />
        )}

        {/* ================================================================= */}
        {/* ONBOARD YOUR AGENT: /onboard (MCP tokens + setup snippets)        */}
        {/* ================================================================= */}
        {route.nav === "onboard" && (
          <OnboardAgentView
            operator={isOperator && me.user.id === undefined}
            userLogin={me.user.login}
          />
        )}

        {/* ================================================================= */}
        {/* SETTINGS: double-sidebar layout (sidebar | settings menu | view)  */}
        {/* ================================================================= */}
        {route.nav === "settings" && (() => {
          type SettingsSectionId =
            | "defaults"
            | "github"
            | "appearance"
            | "campaigns"
            | "runners"
            | "users"
            | "cli";
          const validSections = new Set<SettingsSectionId>([
            "defaults",
            "github",
            "appearance",
            ...(isOperator ? (["campaigns", "runners", "users", "cli"] as const) : []),
          ]);
          const activeSection: SettingsSectionId =
            route.itemId && validSections.has(route.itemId as SettingsSectionId)
              ? (route.itemId as SettingsSectionId)
              : isOperator
                ? "campaigns"
                : "defaults";

          const generalMenu: ReadonlyArray<{
            id: SettingsSectionId;
            label: string;
            Icon: typeof GitBranchIcon;
          }> = [
            { id: "defaults", label: "Repository Defaults", Icon: GitBranchIcon },
            { id: "github", label: "GitHub App", Icon: GithubLogoIcon },
            { id: "appearance", label: "Appearance", Icon: mode === "dark" ? MoonIcon : SunIcon },
          ];
          const operatorMenu: ReadonlyArray<{
            id: SettingsSectionId;
            label: string;
            Icon: typeof LightningIcon;
          }> = [
            { id: "campaigns", label: "Campaign Defaults", Icon: LightningIcon },
            { id: "runners", label: "Runners", Icon: GearSixIcon },
            { id: "users", label: "Users & Tiers", Icon: UsersThreeIcon },
            { id: "cli", label: "CLI & MCP", Icon: TerminalWindowIcon },
          ];

          const renderMenuGroup = (
            title: string,
            items: ReadonlyArray<{ id: SettingsSectionId; label: string; Icon: typeof GitBranchIcon }>,
          ) => (
            <div className="space-y-0.5">
              <div className="px-2.5 pt-2 pb-1 text-[10px] font-mono uppercase tracking-wider text-[var(--spock-ink-3)]">
                {title}
              </div>
              {items.map(({ id, label, Icon }) => {
                const active = activeSection === id;
                const href = buildPortalUrl(route.basePrefix, "settings", { itemId: id });
                return (
                  <a
                    key={id}
                    href={href}
                    onClick={(e) => handleLinkClick(e, "settings", { itemId: id })}
                    className={`w-full flex items-center gap-2 px-2.5 py-1.5 rounded-md text-xs transition-colors no-underline ${
                      active
                        ? "bg-[var(--spock-sidebar-active)] font-semibold text-[var(--spock-ink)]"
                        : "text-[var(--spock-ink-2)] hover:bg-[var(--spock-sidebar-hover)] hover:text-[var(--spock-ink)]"
                    }`}
                  >
                    <Icon
                      size={14}
                      className={active ? "text-[var(--spock-teal)] shrink-0" : "shrink-0"}
                    />
                    <span className="truncate">{label}</span>
                  </a>
                );
              })}
            </div>
          );

          return (
            <div className={`cloud-settings ${route.itemId ? "cloud-settings-detail" : ""} flex-1 flex min-h-0 overflow-hidden`}>
              <aside className="cloud-settings-menu w-[220px] shrink-0 border-r border-[var(--spock-hair)] bg-[var(--spock-paper)]/50 flex flex-col">
                <div className="h-12 px-4 border-b border-[var(--spock-hair)] flex items-center">
                  <span className="font-display text-sm font-bold tracking-tight">Settings</span>
                </div>
                <nav className="p-2.5 space-y-3 overflow-y-auto flex-1">
                  {isOperator && renderMenuGroup("Admin", operatorMenu)}
                  {renderMenuGroup("General", generalMenu)}
                </nav>
                <div className="p-2.5 border-t border-[var(--spock-hair)]">
                  <button
                    type="button"
                    onClick={() => void handleSignOut()}
                    className="w-full flex items-center gap-2 px-2.5 py-1.5 rounded-md text-xs text-[var(--spock-ink-2)] hover:bg-[var(--spock-sidebar-hover)] hover:text-[var(--spock-ink)] transition-colors cursor-pointer"
                  >
                    <SignOutIcon size={14} className="shrink-0" />
                    <span>Sign out</span>
                  </button>
                </div>
              </aside>

              <main className="cloud-settings-pane min-w-0 flex-1 overflow-y-auto p-6">
                <a href="/settings" onClick={(e) => handleLinkClick(e, "settings")} className="cloud-settings-back">
                  <ArrowLeftIcon size={16} /> All settings
                </a>
                <div className="max-w-2xl space-y-5">
                  {activeSection === "defaults" && (
                    <>
                      <div className="pb-3 border-b border-[var(--spock-hair)]">
                        <h1 className="font-display text-base font-bold tracking-tight">
                          Repository Defaults
                        </h1>
                        <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
                          Applied automatically to newly connected repositories for @{me.user.login}.
                        </p>
                      </div>

                      <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] overflow-hidden">
                        <div className="p-4 space-y-4 text-xs">
                          <div className="grid grid-cols-1 sm:grid-cols-2 gap-4">
                            <div className="space-y-1.5">
                              <label className="text-xs font-medium text-[var(--spock-ink-2)] block">
                                Default DST Schedule
                              </label>
                              <SpockSelect
                                value={userSettings.defaultTrigger}
                                disabled={savingSettings}
                                aria-label="Default DST Schedule"
                                size="base"
                                className="w-full text-xs"
                                onChange={(val) =>
                                  void saveUserSettings({
                                    defaultTrigger: val as TriggerMode,
                                  })
                                }
                                options={[
                                  { value: "on_push", label: "On push to default branch" },
                                  { value: "on_release", label: "On release tag" },
                                  { value: "nightly", label: "Nightly (02:00 UTC)" },
                                  { value: "manual", label: "Manual only" },
                                ]}
                              />
                            </div>

                            <div className="space-y-1.5">
                              <label className="text-xs font-medium text-[var(--spock-ink-2)] block">
                                Default Time Budget per Run
                              </label>
                              <SpockSelect
                                value={String(userSettings.defaultDurationMinutes)}
                                disabled={savingSettings}
                                aria-label="Default Time Budget per Run"
                                size="base"
                                className="w-full text-xs"
                                onChange={(val) =>
                                  void saveUserSettings({
                                    defaultDurationMinutes: Number(val),
                                  })
                                }
                                options={buildDurationOptions(userSettings.defaultDurationMinutes)}
                              />
                            </div>
                          </div>

                          <div className="pt-3 border-t border-[var(--spock-hair)] flex items-center justify-between gap-4">
                            <div>
                              <div className="font-medium">Auto-open Fix PRs by default</div>
                              <div className="text-[11px] text-[var(--spock-ink-2)]">
                                Applies to newly connected repositories for verified correctness bugs.
                                Security bugs always stay private.
                              </div>
                            </div>
                            <Switch
                              checked={userSettings.defaultAllowAutoPr}
                              disabled={savingSettings}
                              onCheckedChange={(checked) =>
                                void saveUserSettings({ defaultAllowAutoPr: checked })
                              }
                              aria-label="Auto-open Fix PRs by default"
                            />
                          </div>

                          <div className="pt-3 border-t border-[var(--spock-hair)] flex flex-wrap items-center justify-between gap-4">
                            <div>
                              <div className="font-medium">Open Fix PRs as Draft</div>
                              <div className="text-[11px] text-[var(--spock-ink-2)]">
                                Keep automated PRs in draft mode until CI and maintainer review complete.
                              </div>
                            </div>
                            <Switch
                              checked={userSettings.defaultPrAsDraft}
                              disabled={savingSettings}
                              onCheckedChange={(checked) =>
                                void saveUserSettings({ defaultPrAsDraft: checked })
                              }
                              aria-label="Open Fix PRs as Draft"
                            />
                          </div>

                          <div className="pt-3 border-t border-[var(--spock-hair)] flex items-center justify-between gap-4">
                            <div>
                              <div className="font-medium">Max concurrent open PRs per repository</div>
                              <div className="text-[11px] text-[var(--spock-ink-2)]">
                                Limits how many automated fix PRs Spock keeps open at once on a repo.
                              </div>
                            </div>
                            <SpockSelect
                              value={String(userSettings.defaultMaxOpenPrs)}
                              disabled={savingSettings}
                              aria-label="Max concurrent open PRs per repository"
                              size="sm"
                              className="w-28"
                              onChange={(val) =>
                                void saveUserSettings({ defaultMaxOpenPrs: Number(val) })
                              }
                              options={[1, 2, 3, 5].map((n) => ({
                                value: String(n),
                                label: `${n} PR${n === 1 ? "" : "s"}`,
                              }))}
                            />
                          </div>
                        </div>
                      </div>
                    </>
                  )}

                  {activeSection === "github" && (
                    <>
                      <div className="pb-3 border-b border-[var(--spock-hair)]">
                        <h1 className="font-display text-base font-bold tracking-tight">
                          GitHub App
                        </h1>
                        <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
                          Manage repository installation access and private disclosure routing.
                        </p>
                      </div>

                      <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 space-y-4 text-xs">
                        <div className="flex flex-wrap items-center justify-between gap-3">
                          <div>
                            <div className="font-medium">GitHub App Installation</div>
                            <div className="text-[11px] text-[var(--spock-ink-2)]">
                              Grant repository access for private repo scans, Private GHSA drafts, and
                              draft Fix PRs.
                            </div>
                          </div>
                          <a
                            href={safeInstallUrl}
                            target="_blank"
                            rel="noreferrer"
                            className="inline-flex items-center gap-1.5 h-8 px-3 rounded-md border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-xs font-medium text-[var(--spock-ink)] hover:bg-[var(--spock-sidebar-hover)] no-underline"
                          >
                            <GithubLogoIcon size={14} weight="fill" />
                            <span>Configure on GitHub</span>
                          </a>
                        </div>

                        <div className="pt-3 border-t border-[var(--spock-hair)] flex items-center justify-between gap-3">
                          <div>
                            <div className="font-medium">Signed-in identity</div>
                            <div className="text-[11px] text-[var(--spock-ink-2)] font-mono">
                              @{me.user.login}
                              {me.user.email ? ` · ${me.user.email}` : ""}
                            </div>
                          </div>
                          <Button variant="secondary" size="sm" onClick={() => void handleSignOut()}>
                            <SignOutIcon size={13} />
                            <span>Sign out</span>
                          </Button>
                        </div>
                      </div>
                    </>
                  )}

                  {activeSection === "appearance" && (
                    <>
                      <div className="pb-3 border-b border-[var(--spock-hair)]">
                        <h1 className="font-display text-base font-bold tracking-tight">
                          Appearance
                        </h1>
                        <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
                          Choose how Spock looks on this device.
                        </p>
                      </div>

                      <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 flex items-center justify-between gap-3 text-xs">
                        <div>
                          <div className="font-medium">Theme</div>
                          <div className="text-[11px] text-[var(--spock-ink-2)]">
                            Switch between light and dark mode.
                          </div>
                        </div>
                        <div className="flex items-center gap-1.5">
                          <Button
                            variant={themePref === "system" ? "primary" : "secondary"}
                            size="sm"
                            onClick={() => setThemePref("system")}
                          >
                            <DesktopIcon size={12} />
                            <span>System</span>
                          </Button>
                          <Button
                            variant={themePref === "light" ? "primary" : "secondary"}
                            size="sm"
                            onClick={() => setThemePref("light")}
                          >
                            <SunIcon size={12} />
                            <span>Light</span>
                          </Button>
                          <Button
                            variant={themePref === "dark" ? "primary" : "secondary"}
                            size="sm"
                            onClick={() => setThemePref("dark")}
                          >
                            <MoonIcon size={12} />
                            <span>Dark</span>
                          </Button>
                        </div>
                      </div>
                    </>
                  )}

                  {isOperator &&
                    (activeSection === "campaigns" ||
                      activeSection === "runners" ||
                      activeSection === "users" ||
                      activeSection === "cli") && (
                      <>
                        <div className="pb-3 border-b border-[var(--spock-hair)]">
                          <h1 className="font-display text-base font-bold tracking-tight">
                            {activeSection === "campaigns"
                              ? "Campaign Defaults"
                              : activeSection === "runners"
                                ? "Runners"
                                : activeSection === "users"
                                  ? "Users & Tiers"
                                  : "CLI & MCP"}
                          </h1>
                          <p className="text-xs text-[var(--spock-ink-2)] mt-0.5">
                            {activeSection === "campaigns"
                              ? "Default model, reasoning effort, and safety caps for autonomous campaigns."
                              : activeSection === "runners"
                                ? "Container pool scaling, default sharding, and instance sizing."
                                : activeSection === "users"
                                  ? "Manage account tiers (FOSS free tier, Pro private cloud, and Admin access)."
                                  : "Connect the local spock CLI or MCP clients to this deployment."}
                          </p>
                        </div>
                        <OperatorSettingsSection section={activeSection} />
                      </>
                    )}
                </div>
              </main>
            </div>
          );
        })()}
      </div>
      <dialog ref={mobileNavRef} className="cloud-mobile-nav" aria-label="Navigation" onClose={() => {
        setMobileNavOpen(false);
        if (window.matchMedia("(max-width: 768px)").matches) mobileNavButtonRef.current?.focus();
      }} onClick={(e) => {
        if (e.target === e.currentTarget) e.currentTarget.close();
      }}>
        <div className="cloud-mobile-nav-sheet">
          <div className="flex items-center justify-between border-b border-[var(--spock-hair)] pb-2">
            <span className="font-display font-bold">Spock</span>
            <button type="button" aria-label="Close navigation" onClick={() => mobileNavRef.current?.close()}><XIcon size={22} /></button>
          </div>
          <nav aria-label="Main navigation">
            {mobileNav.map(([id, label, Icon]) => (
              <a key={id} href={buildPortalUrl(route.basePrefix, id)} aria-current={route.nav === id ? "page" : undefined}
                onClick={(e) => { handleLinkClick(e, id); mobileNavRef.current?.close(); }}>
                <Icon size={18} /><span>{label}</span>
              </a>
            ))}
          </nav>
          <div className="mt-auto border-t border-[var(--spock-hair)] pt-2">
            <div className="px-3 py-2 break-words text-xs">@{me.user.login}</div>
            <button type="button" onClick={cycleTheme}><DesktopIcon size={18} />Theme: {themePref}</button>
            <button type="button" onClick={() => { mobileNavRef.current?.close(); void handleSignOut(); }}><SignOutIcon size={18} />Sign out</button>
          </div>
        </div>
      </dialog>
      <CommandPalette
        open={paletteOpen}
        onClose={() => setPaletteOpen(false)}
        isOperator={isOperator}
        canStartCampaigns={canStart}
        repos={me.repos}
        findings={allFindings}
        campaigns={me.campaigns}
        nodes={onlineNodes}
        onNavigate={(path) => setLocation(path)}
        onCycleTheme={cycleTheme}
      />
    </div>
  );
}

export function App() {
  return (
    <ErrorBoundary>
      <AppInner />
    </ErrorBoundary>
  );
}
