import {
  BugIcon,
  CodeIcon,
  GearSixIcon,
  GitBranchIcon,
  HardDrivesIcon,
  HouseIcon,
  LightningIcon,
  MagnifyingGlassIcon,
  PlusIcon,
  RobotIcon,
  ShieldWarningIcon,
  TerminalWindowIcon,
} from "@phosphor-icons/react";
import Fuse from "fuse.js";
import { type ReactNode, useEffect, useMemo, useRef, useState } from "react";
import { LangIcon } from "./LangIcon.tsx";
import type { OnlineNodeInfo } from "./NodesView.tsx";

export interface PaletteItem {
  readonly id: string;
  readonly group: "Navigation" | "Actions" | "Repositories" | "Findings" | "Campaigns" | "Nodes";
  readonly title: string;
  readonly subtitle?: string;
  readonly keywords?: string;
  readonly badge?: string;
  readonly icon: ReactNode;
  readonly onSelect: () => void;
}

export function CommandPalette({
  open,
  onClose,
  isOperator,
  canStartCampaigns = true,
  repos,
  findings,
  campaigns,
  nodes,
  onNavigate,
  onCycleTheme,
}: {
  open: boolean;
  onClose: () => void;
  isOperator: boolean;
  canStartCampaigns?: boolean;
  repos: ReadonlyArray<{
    readonly repo: string;
    readonly ecosystem: string;
    readonly connected: boolean;
  }>;
  findings: ReadonlyArray<{
    readonly id: string;
    readonly repo: string;
    readonly title: string;
    readonly severity: string;
    readonly ecosystem?: string;
    readonly ghsaId?: string;
    readonly tags?: readonly string[];
    readonly securityTriage?: { readonly disclosurePath?: string };
  }>;
  campaigns: ReadonlyArray<{
    readonly id: string;
    readonly repo: string;
    readonly baseSha: string;
    readonly status: string;
    readonly ecosystem?: string;
  }>;
  nodes: readonly OnlineNodeInfo[];
  onNavigate: (path: string) => void;
  onCycleTheme: () => void;
}) {
  const [query, setQuery] = useState("");
  const [activeIdx, setActiveIdx] = useState(0);
  const inputRef = useRef<HTMLInputElement | null>(null);

  const items = useMemo<PaletteItem[]>(() => {
    const go = (path: string) => () => {
      onClose();
      onNavigate(path);
    };

    const list: PaletteItem[] = [
      ...(canStartCampaigns
        ? [
            {
              id: "act:new-campaign",
              group: "Actions",
              title: "New DST Campaign",
              subtitle: "Launch single or bulk verification campaigns",
              keywords: "run scan start create bulk",
              icon: <PlusIcon size={15} className="text-[var(--spock-teal)]" />,
              onSelect: go("/campaigns/new"),
            } satisfies PaletteItem,
          ]
        : []),
      {
        id: "act:onboard-agent",
        group: "Actions",
        title: "Onboard your agent (MCP)",
        subtitle: "Connect Claude Code, Codex, Cursor, or Pi",
        keywords: "mcp token api cli",
        icon: <RobotIcon size={15} className="text-[var(--spock-teal)]" />,
        onSelect: go("/onboard"),
      },
      {
        id: "act:theme",
        group: "Actions",
        title: "Cycle Theme (System / Light / Dark)",
        keywords: "dark light appearance mode",
        icon: <GearSixIcon size={15} className="text-[var(--spock-ink-2)]" />,
        onSelect: () => {
          onCycleTheme();
          onClose();
        },
      },
      {
        id: "nav:dashboard",
        group: "Navigation",
        title: "Dashboard",
        subtitle: "Verification overview, models & states over time",
        icon: <HouseIcon size={15} className="text-[var(--spock-ink-2)]" />,
        onSelect: go("/"),
      },
      {
        id: "nav:findings",
        group: "Navigation",
        title: "Findings",
        subtitle: "Verified bugs & fix pull requests",
        icon: <BugIcon size={15} className="text-[var(--spock-ink-2)]" />,
        onSelect: go("/findings"),
      },
      {
        id: "nav:advisories",
        group: "Navigation",
        title: "Security Advisories",
        subtitle: "Private GHSA drafts",
        icon: <ShieldWarningIcon size={15} className="text-rose-500" />,
        onSelect: go("/advisories"),
      },
      {
        id: "nav:campaigns",
        group: "Navigation",
        title: "Campaigns",
        subtitle: "Running & completed DST campaigns",
        icon: <LightningIcon size={15} className="text-[var(--spock-ink-2)]" />,
        onSelect: go("/campaigns"),
      },
      {
        id: "nav:repos",
        group: "Navigation",
        title: "Repositories",
        subtitle: "Connected repos, schedules, and compute targets",
        icon: <GitBranchIcon size={15} className="text-[var(--spock-ink-2)]" />,
        onSelect: go("/repos"),
      },
      {
        id: "nav:nodes",
        group: "Navigation",
        title: "Compute Nodes",
        subtitle: "Joined local Macs, Linux boxes & LAN mesh",
        icon: <HardDrivesIcon size={15} className="text-[var(--spock-ink-2)]" />,
        onSelect: go("/nodes"),
      },
      ...(isOperator
        ? [
            {
              id: "nav:jobs",
              group: "Navigation" as const,
              title: "Jobs",
              subtitle: "Direct runner & container jobs",
              icon: <TerminalWindowIcon size={15} className="text-[var(--spock-ink-2)]" />,
              onSelect: go("/jobs"),
            },
          ]
        : []),
      {
        id: "nav:playground",
        group: "Navigation",
        title: "Playground",
        subtitle: "In-browser spock.wasm model checker",
        icon: <CodeIcon size={15} className="text-[var(--spock-ink-2)]" />,
        onSelect: go("/playground"),
      },
      {
        id: "nav:settings",
        group: "Navigation",
        title: "Settings",
        subtitle: "Defaults, GitHub App, Personal Tokens & Appearance",
        icon: <GearSixIcon size={15} className="text-[var(--spock-ink-2)]" />,
        onSelect: go("/settings"),
      },
    ];

    for (const r of repos) {
      const slug = r.repo
        .split("/")
        .map((s) => encodeURIComponent(s))
        .join("/");
      list.push({
        id: `repo:${r.repo}`,
        group: "Repositories",
        title: r.repo,
        subtitle: r.connected ? "Connected repository" : "Available repository",
        keywords: r.ecosystem,
        badge: r.connected ? "connected" : undefined,
        icon: <LangIcon value={r.ecosystem} size={14} />,
        onSelect: go(`/repos/-/${slug}`),
      });
    }

    for (const f of findings) {
      const isAdv = !f.securityTriage || f.securityTriage.disclosurePath !== "public_pr";
      list.push({
        id: `finding:${f.id}`,
        group: "Findings",
        title: f.title,
        subtitle: f.repo,
        keywords: `${f.severity} ${f.ghsaId ?? ""} ${(f.tags ?? []).join(" ")}`,
        badge: isAdv ? f.ghsaId ?? "Advisory" : f.severity,
        icon: isAdv ? (
          <ShieldWarningIcon size={14} className="text-rose-500" />
        ) : (
          <BugIcon size={14} className="text-[var(--spock-teal)]" />
        ),
        onSelect: go(`/${isAdv ? "advisories" : "findings"}/${encodeURIComponent(f.id)}`),
      });
    }

    for (const c of campaigns) {
      list.push({
        id: `camp:${c.id}`,
        group: "Campaigns",
        title: `${c.repo} @${c.baseSha.slice(0, 7)}`,
        subtitle: `Campaign · ${c.status}`,
        keywords: `${c.status} ${c.baseSha}`,
        badge: c.status,
        icon: <LightningIcon size={14} className="text-[var(--spock-teal)]" />,
        onSelect: go(`/campaigns/${encodeURIComponent(c.id)}`),
      });
    }

    for (const n of nodes) {
      list.push({
        id: `node:${n.nodeId}`,
        group: "Nodes",
        title: n.name,
        subtitle: `${n.os}/${n.arch} · ${n.slots - n.busyCount}/${n.slots} free slots`,
        keywords: `${n.os} ${n.arch} ${n.tags.join(" ")}`,
        badge: "online",
        icon: <HardDrivesIcon size={14} className="text-emerald-500" />,
        onSelect: go(`/nodes/${encodeURIComponent(n.nodeId)}`),
      });
    }

    return list;
  }, [isOperator, canStartCampaigns, repos, findings, campaigns, nodes, onNavigate, onClose, onCycleTheme]);

  const fuse = useMemo(
    () =>
      new Fuse(items, {
        keys: [
          { name: "title", weight: 0.6 },
          { name: "subtitle", weight: 0.25 },
          { name: "keywords", weight: 0.15 },
        ],
        threshold: 0.35,
        ignoreLocation: true,
      }),
    [items],
  );

  const results = useMemo(() => {
    const q = query.trim();
    if (!q) return items.slice(0, 18);
    const hits = fuse.search(q, { limit: 25 }).map((r) => r.item);
    const groupOrder: readonly PaletteItem["group"][] = [
      "Repositories",
      "Findings",
      "Campaigns",
      "Nodes",
      "Actions",
      "Navigation",
    ];
    return groupOrder.flatMap((g) => hits.filter((h) => h.group === g));
  }, [query, items, fuse]);

  useEffect(() => {
    if (open) {
      setQuery("");
      setActiveIdx(0);
      window.setTimeout(() => inputRef.current?.focus(), 10);
    }
  }, [open]);

  useEffect(() => {
    setActiveIdx(0);
  }, [query]);

  useEffect(() => {
    setActiveIdx((i) => (results.length === 0 ? 0 : Math.min(i, results.length - 1)));
  }, [results.length]);

  const clampedActiveIdx = results.length === 0 ? 0 : Math.min(activeIdx, results.length - 1);

  useEffect(() => {
    if (!open) return;
    const onKeyDown = (e: KeyboardEvent) => {
      if (e.key === "Escape") {
        e.preventDefault();
        onClose();
      } else if (e.key === "ArrowDown") {
        e.preventDefault();
        setActiveIdx((i) => (results.length === 0 ? 0 : (i + 1) % results.length));
      } else if (e.key === "ArrowUp") {
        e.preventDefault();
        setActiveIdx((i) =>
          results.length === 0 ? 0 : (i - 1 + results.length) % results.length,
        );
      } else if (e.key === "Enter" && results[clampedActiveIdx]) {
        e.preventDefault();
        results[clampedActiveIdx].onSelect();
      }
    };
    window.addEventListener("keydown", onKeyDown);
    return () => window.removeEventListener("keydown", onKeyDown);
  }, [open, results, clampedActiveIdx, onClose]);

  if (!open) return null;

  return (
    <div
      className="cloud-command-overlay fixed inset-0 z-50 bg-black/40 backdrop-blur-[1px] flex items-start justify-center pt-[12vh] px-4"
      onClick={onClose}
    >
      <div
        role="dialog"
        aria-modal="true"
        aria-label="Command palette"
        className="cloud-command-sheet w-full max-w-xl rounded-xl border border-[var(--spock-hair-strong)] bg-[var(--spock-surface)] shadow-2xl overflow-hidden"
        onClick={(e) => e.stopPropagation()}
      >
        <div className="px-4 py-3 border-b border-[var(--spock-hair)] flex items-center gap-2.5">
          <MagnifyingGlassIcon size={16} className="text-[var(--spock-ink-3)] shrink-0" />
          <input
            ref={inputRef}
            value={query}
            onChange={(e) => setQuery(e.target.value)}
            placeholder="Jump to repositories, findings, campaigns, nodes, or actions…"
            className="flex-1 bg-transparent text-sm text-[var(--spock-ink)] placeholder:text-[var(--spock-ink-3)] focus:outline-none"
          />
          <button
            type="button"
            aria-label="Close search"
            onClick={onClose}
            className="cloud-command-close border border-[var(--spock-hair)] bg-[var(--spock-paper)] font-mono text-[10px] text-[var(--spock-ink-3)]"
          >
            ESC
          </button>
        </div>

        <div className="max-h-[52vh] overflow-y-auto py-1.5">
          {results.length === 0 ? (
            <div className="py-10 text-center text-xs text-[var(--spock-ink-3)]">
              No matches for “{query}”.
            </div>
          ) : (
            results.map((item, idx) => {
              const prevGroup = idx > 0 ? results[idx - 1].group : null;
              const showGroup = item.group !== prevGroup;
              const active = idx === clampedActiveIdx;
              return (
                <div key={item.id}>
                  {showGroup && (
                    <div className="px-4 pt-2 pb-1 text-[10px] font-mono uppercase tracking-wider text-[var(--spock-ink-3)]">
                      {item.group}
                    </div>
                  )}
                  <button
                    type="button"
                    onMouseEnter={() => setActiveIdx(idx)}
                    onClick={item.onSelect}
                    className={`w-full px-4 py-2 flex items-center justify-between gap-3 text-left text-xs cursor-pointer transition-colors ${
                      active
                        ? "bg-[var(--spock-teal)]/12 text-[var(--spock-ink)]"
                        : "text-[var(--spock-ink)] hover:bg-[var(--spock-paper)]"
                    }`}
                  >
                    <div className="flex items-center gap-2.5 min-w-0">
                      <span className="shrink-0">{item.icon}</span>
                      <div className="min-w-0">
                        <div className="font-medium truncate">{item.title}</div>
                        {item.subtitle && (
                          <div className="text-[11px] text-[var(--spock-ink-3)] truncate">
                            {item.subtitle}
                          </div>
                        )}
                      </div>
                    </div>
                    {item.badge && (
                      <span className="px-1.5 py-0.5 rounded border border-[var(--spock-hair)] bg-[var(--spock-paper)] font-mono text-[10px] text-[var(--spock-ink-2)] shrink-0">
                        {item.badge}
                      </span>
                    )}
                  </button>
                </div>
              );
            })
          )}
        </div>

        <div className="px-4 py-2 border-t border-[var(--spock-hair)] bg-[var(--spock-paper)]/60 flex items-center justify-between text-[10px] font-mono text-[var(--spock-ink-3)]">
          <span>↑↓ navigate · ↵ open · esc close</span>
          <span>{items.length.toLocaleString()} indexed</span>
        </div>
      </div>
    </div>
  );
}
