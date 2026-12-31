import { Banner, Button, Loader } from "@cloudflare/kumo";
import {
  ArrowLeftIcon,
  CheckIcon,
  CopyIcon,
  CpuIcon,
  HardDrivesIcon,
  LightningIcon,
  ShieldCheckIcon,
} from "@phosphor-icons/react";
import { useCallback, useEffect, useMemo, useState } from "react";
import { DataTable, type DataTableColumn } from "./DataTable.tsx";

export interface OnlineNodeInfo {
  readonly nodeId: string;
  readonly name: string;
  readonly os: string;
  readonly arch: string;
  readonly slots: number;
  readonly sandbox: "docker" | "local";
  readonly version: string;
  readonly lanPeers: number;
  readonly connectedAt: number;
  readonly lastSeenAt: number;
  readonly busyCount: number;
  readonly tags: string[];
}

function formatAgo(ts: number): string {
  const sec = Math.max(0, Math.floor((Date.now() - ts) / 1000));
  if (sec < 60) return `${sec}s ago`;
  const min = Math.floor(sec / 60);
  if (min < 60) return `${min}m ago`;
  return `${Math.floor(min / 60)}h ago`;
}

export function NodesView({
  selectedNodeId,
  pinnedReposByNode,
  onSelectNode,
  onBack,
  onNodesLoaded,
}: {
  selectedNodeId?: string | null;
  pinnedReposByNode?: ReadonlyMap<string, readonly string[]>;
  onSelectNode: (nodeId: string) => void;
  onBack: () => void;
  onNodesLoaded?: (nodes: OnlineNodeInfo[]) => void;
}) {
  const [nodes, setNodes] = useState<OnlineNodeInfo[]>([]);
  const [loading, setLoading] = useState(true);
  const [search, setSearch] = useState("");
  const [pingingId, setPingingId] = useState<string | null>(null);
  const [pingResults, setPingResults] = useState<Record<string, string>>({});
  const [copiedKey, setCopiedKey] = useState<string | null>(null);
  const [error, setError] = useState<string | null>(null);

  const origin =
    typeof window !== "undefined" ? window.location.origin : "https://cloud.spocklang.dev";

  const loadNodes = useCallback(async () => {
    try {
      const res = await fetch("/api/nodes", { credentials: "same-origin" });
      if (!res.ok) return;
      const data = (await res.json()) as { nodes?: OnlineNodeInfo[] };
      const list = Array.isArray(data.nodes) ? data.nodes : [];
      setNodes(list);
      onNodesLoaded?.(list);
    } catch (err) {
      setError(err instanceof Error ? err.message : String(err));
    } finally {
      setLoading(false);
    }
  }, [onNodesLoaded]);

  useEffect(() => {
    void loadNodes();
    const t = window.setInterval(() => void loadNodes(), 8_000);
    return () => window.clearInterval(t);
  }, [loadNodes]);

  const pingNode = async (nodeId: string) => {
    setPingingId(nodeId);
    setError(null);
    try {
      const res = await fetch(`/api/nodes/${encodeURIComponent(nodeId)}/ping`, {
        method: "POST",
        credentials: "same-origin",
      });
      const data = (await res.json().catch(() => ({}))) as {
        ok?: boolean;
        wall_ms?: number;
        error?: string;
      };
      if (!res.ok || !data.ok) {
        const msg = data.error ?? `HTTP ${res.status}`;
        setPingResults((prev) => ({ ...prev, [nodeId]: msg }));
        setError(`Ping failed: ${msg}`);
      } else {
        setPingResults((prev) => ({ ...prev, [nodeId]: `pong · ${data.wall_ms ?? 0}ms` }));
      }
    } catch (err) {
      const msg = err instanceof Error ? err.message : String(err);
      setPingResults((prev) => ({ ...prev, [nodeId]: msg }));
      setError(`Ping failed: ${msg}`);
    } finally {
      setPingingId(null);
    }
  };

  const copy = (key: string, text: string) => {
    void navigator.clipboard?.writeText(text);
    setCopiedKey(key);
    window.setTimeout(() => setCopiedKey((cur) => (cur === key ? null : cur)), 1800);
  };

  const joinSnippet = `spock cloud login ${origin}\nspock cloud join`;
  const totalSlots = nodes.reduce((sum, n) => sum + n.slots, 0);

  const filteredNodes = useMemo(() => {
    const q = search.trim().toLowerCase();
    if (!q) return nodes;
    return nodes.filter(
      (n) =>
        n.name.toLowerCase().includes(q) ||
        n.nodeId.toLowerCase().includes(q) ||
        n.os.toLowerCase().includes(q) ||
        n.arch.toLowerCase().includes(q) ||
        n.tags.some((t) => t.toLowerCase().includes(q)),
    );
  }, [nodes, search]);

  /* ===================================================================== */
  /* DETAIL VIEW: /nodes/:id                                               */
  /* ===================================================================== */
  if (selectedNodeId) {
    const node = nodes.find((n) => n.nodeId === selectedNodeId);
    const pinnedRepos = pinnedReposByNode?.get(selectedNodeId) ?? [];
    return (
      <main className="flex-1 overflow-y-auto p-6">
        <div className="max-w-4xl mx-auto space-y-5">
          <button
            type="button"
            onClick={onBack}
            className="inline-flex items-center gap-1.5 text-xs text-[var(--spock-ink-2)] hover:text-[var(--spock-ink)] cursor-pointer"
          >
            <ArrowLeftIcon size={13} />
            <span>Back to Compute Nodes</span>
          </button>

          {error && <Banner variant="error">{error}</Banner>}

          {loading ? (
            <div className="py-12 flex items-center justify-center gap-2 text-xs text-[var(--spock-ink-3)]">
              <Loader size={16} />
              <span>Loading node…</span>
            </div>
          ) : !node ? (
            <div className="rounded-xl border border-dashed border-[var(--spock-hair-strong)] bg-[var(--spock-surface)] p-10 text-center space-y-3">
              <div className="font-display text-sm font-bold">
                Node <span className="font-mono">{selectedNodeId}</span> is offline
              </div>
              <p className="text-xs text-[var(--spock-ink-2)]">
                Start it on that machine with <code className="font-mono">spock cloud join</code>.
              </p>
            </div>
          ) : (
            <div className="space-y-5">
              <div className="pb-4 border-b border-[var(--spock-hair)] flex flex-wrap items-start justify-between gap-3">
                <div className="space-y-1">
                  <div className="flex items-center gap-2 flex-wrap">
                    <span className="w-2.5 h-2.5 rounded-full bg-emerald-500" />
                    <h1 className="font-mono text-lg font-bold tracking-tight">{node.name}</h1>
                    <span className="px-2 py-0.5 rounded-full border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[11px] font-mono text-[var(--spock-ink-2)]">
                      {node.os}/{node.arch}
                    </span>
                    <span className="inline-flex items-center gap-1 px-2 py-0.5 rounded-full border border-[var(--spock-teal)]/30 bg-[var(--spock-teal)]/10 text-[var(--spock-teal)] text-[11px] font-mono">
                      <ShieldCheckIcon size={12} />
                      <span>
                        {node.sandbox === "docker" ? "docker --network=none" : "local sandbox"}
                      </span>
                    </span>
                  </div>
                  <p className="text-xs font-mono text-[var(--spock-ink-3)]">
                    id: {node.nodeId} · spock v{node.version} · connected {formatAgo(node.connectedAt)}
                  </p>
                </div>

                <div className="flex items-center gap-2">
                  {pingResults[node.nodeId] && (
                    <span className="text-xs font-mono text-[var(--spock-teal)]">
                      {pingResults[node.nodeId]}
                    </span>
                  )}
                  <Button
                    variant="primary"
                    size="sm"
                    disabled={pingingId === node.nodeId}
                    onClick={() => void pingNode(node.nodeId)}
                  >
                    <LightningIcon size={13} />
                    <span>{pingingId === node.nodeId ? "Pinging…" : "Ping node"}</span>
                  </Button>
                </div>
              </div>

              <div className="grid grid-cols-2 md:grid-cols-4 gap-3 text-xs font-mono">
                <div className="p-3.5 rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)]">
                  <div className="text-[10px] text-[var(--spock-ink-3)]">Available Slots</div>
                  <div className="text-base font-bold mt-1">
                    {node.slots - node.busyCount}/{node.slots}
                  </div>
                </div>
                <div className="p-3.5 rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)]">
                  <div className="text-[10px] text-[var(--spock-ink-3)]">LAN Mesh Peers</div>
                  <div className="text-base font-bold mt-1">{node.lanPeers}</div>
                </div>
                <div className="p-3.5 rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)]">
                  <div className="text-[10px] text-[var(--spock-ink-3)]">Last Heartbeat</div>
                  <div className="text-base font-bold mt-1">{formatAgo(node.lastSeenAt)}</div>
                </div>
                <div className="p-3.5 rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)]">
                  <div className="text-[10px] text-[var(--spock-ink-3)]">Pinned Repos</div>
                  <div className="text-base font-bold mt-1">{pinnedRepos.length}</div>
                </div>
              </div>

              {pinnedRepos.length > 0 && (
                <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-surface)] p-4 space-y-2">
                  <div className="text-xs font-semibold">Repositories targeting this node</div>
                  <div className="flex flex-wrap gap-2">
                    {pinnedRepos.map((repo) => (
                      <span
                        key={repo}
                        className="px-2.5 py-1 rounded-md border border-[var(--spock-hair)] bg-[var(--spock-paper)] font-mono text-xs"
                      >
                        {repo}
                      </span>
                    ))}
                  </div>
                </div>
              )}

              <div className="rounded-lg border border-[var(--spock-hair)] bg-[var(--spock-paper)]/50 p-4 flex flex-wrap items-center justify-between gap-3 text-xs">
                <div className="text-[var(--spock-ink-2)]">
                  Disconnect this machine anytime by running{" "}
                  <code className="font-mono">spock cloud leave</code> locally.
                </div>
              </div>
            </div>
          )}
        </div>
      </main>
    );
  }

  /* ===================================================================== */
  /* LIST TABLE VIEW: /nodes (scales cleanly 3 -> 3,000 nodes)             */
  /* ===================================================================== */
  const columns: DataTableColumn<OnlineNodeInfo>[] = [
    {
      key: "name",
      header: "Node",
      render: (node) => (
        <div className="flex items-center gap-2 min-w-0">
          <span className="w-2 h-2 rounded-full bg-emerald-500 shrink-0" />
          <span className="font-mono font-semibold truncate">{node.name}</span>
        </div>
      ),
    },
    {
      key: "platform",
      header: "Platform",
      render: (node) => (
        <span className="px-2 py-0.5 rounded-full border border-[var(--spock-hair)] bg-[var(--spock-paper)] text-[11px] font-mono text-[var(--spock-ink-2)]">
          {node.os}/{node.arch}
        </span>
      ),
    },
    {
      key: "sandbox",
      header: "Sandbox",
      render: (node) => (
        <span className="inline-flex items-center gap-1 px-2 py-0.5 rounded-full border border-[var(--spock-teal)]/30 bg-[var(--spock-teal)]/10 text-[var(--spock-teal)] text-[11px] font-mono">
          <ShieldCheckIcon size={11} />
          <span>{node.sandbox === "docker" ? "docker --network=none" : "local"}</span>
        </span>
      ),
    },
    {
      key: "slots",
      header: "Slots",
      render: (node) => (
        <span className="font-mono text-[var(--spock-ink-2)]">
          {node.slots - node.busyCount}/{node.slots} free
        </span>
      ),
    },
    {
      key: "heartbeat",
      header: "Heartbeat",
      render: (node) => (
        <span className="font-mono text-[var(--spock-ink-3)]">{formatAgo(node.lastSeenAt)}</span>
      ),
    },
    {
      key: "action",
      header: "",
      align: "right",
      render: (node) => (
        <div
          className="inline-flex items-center gap-2"
          onClick={(e) => e.stopPropagation()}
        >
          {pingResults[node.nodeId] && (
            <span className="text-[11px] font-mono text-[var(--spock-teal)]">
              {pingResults[node.nodeId]}
            </span>
          )}
          <Button
            variant="secondary"
            size="sm"
            disabled={pingingId === node.nodeId}
            onClick={() => void pingNode(node.nodeId)}
          >
            <LightningIcon size={12} />
            <span>{pingingId === node.nodeId ? "…" : "Ping"}</span>
          </Button>
        </div>
      ),
    },
  ];

  return (
    <main className="flex-1 overflow-y-auto p-6">
      <div className="max-w-5xl mx-auto space-y-5">
        <div className="pb-4 border-b border-[var(--spock-hair)] flex flex-wrap items-start justify-between gap-3">
          <div>
            <div className="flex items-center gap-2">
              <HardDrivesIcon size={20} className="text-[var(--spock-teal)]" />
              <h1 className="font-display text-lg font-bold tracking-tight">Compute Nodes</h1>
            </div>
            <p className="text-xs text-[var(--spock-ink-2)] mt-1">
              Join your own Mac, Linux box, or LAN mesh via{" "}
              <code className="font-mono">spock daemon</code> over outbound WSS with zero open
              ports.
            </p>
          </div>
          <div className="flex items-center gap-2">
            {nodes.length > 0 && (
              <span className="inline-flex items-center gap-1.5 px-2.5 py-1 rounded-full border border-emerald-300 dark:border-emerald-800 bg-emerald-50 dark:bg-emerald-950/40 text-emerald-700 dark:text-emerald-300 text-xs font-mono">
                <span className="w-1.5 h-1.5 rounded-full bg-emerald-500 animate-pulse" />
                <span>
                  {nodes.length} online · {totalSlots} slots
                </span>
              </span>
            )}
            <Button variant="secondary" size="sm" onClick={() => copy("join-hdr", joinSnippet)}>
              {copiedKey === "join-hdr" ? <CheckIcon size={12} /> : <CopyIcon size={12} />}
              <span>{copiedKey === "join-hdr" ? "Copied" : "Copy join command"}</span>
            </Button>
          </div>
        </div>

        {error && <Banner variant="error">{error}</Banner>}

        {loading ? (
          <div className="py-12 flex items-center justify-center gap-2 text-xs text-[var(--spock-ink-3)]">
            <Loader size={16} />
            <span>Checking connected nodes…</span>
          </div>
        ) : nodes.length === 0 ? (
          <div className="rounded-xl border border-dashed border-[var(--spock-hair-strong)] bg-[var(--spock-surface)] p-8 space-y-5">
            <div className="max-w-md mx-auto text-center space-y-2">
              <div className="flex justify-center text-[var(--spock-ink-3)]">
                <CpuIcon size={32} />
              </div>
              <h2 className="font-display text-base font-bold tracking-tight">
                No local compute nodes joined yet
              </h2>
              <p className="text-xs text-[var(--spock-ink-2)] leading-relaxed">
                Run these two commands on any machine you own to join it via background{" "}
                <code className="font-mono">spock daemon</code>. Your node only accepts campaigns
                owned by your account.
              </p>
            </div>

            <div className="max-w-lg mx-auto space-y-2">
              <div className="flex items-center justify-between text-[11px] text-[var(--spock-ink-2)]">
                <span className="font-mono">Connect a local machine</span>
                <Button variant="secondary" size="sm" onClick={() => copy("join", joinSnippet)}>
                  {copiedKey === "join" ? <CheckIcon size={12} /> : <CopyIcon size={12} />}
                  <span>{copiedKey === "join" ? "Copied" : "Copy"}</span>
                </Button>
              </div>
              <pre className="p-3 rounded-md border border-[var(--spock-term-border)] bg-[var(--spock-term-bg)] text-[var(--spock-term-ink)] font-mono text-xs leading-relaxed overflow-x-auto">
                {joinSnippet}
              </pre>
            </div>
          </div>
        ) : (
          <DataTable
            rows={filteredNodes}
            rowKey={(n) => n.nodeId}
            columns={columns}
            onRowClick={(n) => onSelectNode(n.nodeId)}
            searchValue={search}
            onSearchChange={setSearch}
            searchPlaceholder={`Search ${nodes.length} nodes…`}
            itemLabel="nodes"
          />
        )}
      </div>
    </main>
  );
}
