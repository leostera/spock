export const GITHUB_HOSTS = ["github.com"] as const;

export function safeHttpsUrl(
  raw?: string | null,
  allowedHosts?: readonly string[],
): string | null {
  if (typeof raw !== "string") return null;
  const trimmed = raw.trim();
  if (!trimmed) return null;
  let parsed: URL;
  try {
    parsed = new URL(trimmed);
  } catch {
    return null;
  }
  if (parsed.protocol !== "https:") return null;
  if (parsed.username || parsed.password) return null;
  if (allowedHosts && allowedHosts.length > 0) {
    const host = parsed.hostname.toLowerCase();
    const ok = allowedHosts.some((allowed) => allowed.toLowerCase() === host);
    if (!ok) return null;
  }
  return parsed.toString();
}

export function safeDecode(segment: string): string {
  try {
    return decodeURIComponent(segment);
  } catch {
    return segment;
  }
}

export type MarkdownBlock =
  | { readonly type: "code"; readonly lang: string; readonly code: string }
  | { readonly type: "hr" }
  | { readonly type: "heading"; readonly level: 1 | 2 | 3 | 4; readonly text: string }
  | { readonly type: "blockquote"; readonly lines: string[] }
  | { readonly type: "table"; readonly header: string[]; readonly rows: string[][] }
  | { readonly type: "ul"; readonly items: string[] }
  | { readonly type: "ol"; readonly items: string[] }
  | { readonly type: "paragraph"; readonly text: string };

function isTableSeparator(line: string): boolean {
  return /^\s*\|?\s*:?-{3,}:?\s*(\|\s*:?-{3,}:?\s*)+\|?\s*$/.test(line);
}

function splitTableRow(line: string): string[] {
  const trimmed = line.trim().replace(/^\|/, "").replace(/\|$/, "");
  return trimmed.split("|").map((c) => c.trim());
}

export function parseMarkdownBlocks(content: string, defaultCodeLang = ""): MarkdownBlock[] {
  const lines = content.replace(/\r\n/g, "\n").split("\n");
  const blocks: MarkdownBlock[] = [];
  let i = 0;

  while (i < lines.length) {
    const line = lines[i];

    // Blank line
    if (!line.trim()) {
      i++;
      continue;
    }

    // Fenced code block (3+ backticks, arbitrary info string)
    const fence = line.match(/^\s*(`{3,})([^\s`]*).*$/);
    if (fence) {
      const fenceLen = fence[1].length;
      const lang = fence[2] || defaultCodeLang;
      const buf: string[] = [];
      i++;
      while (i < lines.length) {
        const closeMatch = lines[i].match(/^\s*(`{3,})\s*$/);
        if (closeMatch && closeMatch[1].length >= fenceLen) {
          i++;
          break;
        }
        buf.push(lines[i]);
        i++;
      }
      blocks.push({ type: "code", lang, code: buf.join("\n") });
      continue;
    }

    // Horizontal rule
    if (/^\s*([-*_])\1{2,}\s*$/.test(line)) {
      blocks.push({ type: "hr" });
      i++;
      continue;
    }

    // Heading
    const heading = line.match(/^(#{1,4})\s+(.*)$/);
    if (heading) {
      const level = heading[1].length as 1 | 2 | 3 | 4;
      const text = heading[2].trim();
      blocks.push({ type: "heading", level, text });
      i++;
      continue;
    }

    // Blockquote
    if (/^\s*>\s?/.test(line)) {
      const quoteLines: string[] = [];
      while (i < lines.length && /^\s*>\s?/.test(lines[i])) {
        quoteLines.push(lines[i].replace(/^\s*>\s?/, ""));
        i++;
      }
      blocks.push({ type: "blockquote", lines: quoteLines });
      continue;
    }

    // GitHub-flavored table
    if (line.includes("|") && i + 1 < lines.length && isTableSeparator(lines[i + 1])) {
      const header = splitTableRow(line);
      i += 2;
      const rows: string[][] = [];
      while (i < lines.length && lines[i].includes("|") && lines[i].trim()) {
        rows.push(splitTableRow(lines[i]));
        i++;
      }
      blocks.push({ type: "table", header, rows });
      continue;
    }

    // Unordered list
    if (/^\s*[-*+]\s+/.test(line)) {
      const items: string[] = [];
      while (i < lines.length && /^\s*[-*+]\s+/.test(lines[i])) {
        items.push(lines[i].replace(/^\s*[-*+]\s+/, ""));
        i++;
      }
      blocks.push({ type: "ul", items });
      continue;
    }

    // Ordered list
    if (/^\s*\d+\.\s+/.test(line)) {
      const items: string[] = [];
      while (i < lines.length && /^\s*\d+\.\s+/.test(lines[i])) {
        items.push(lines[i].replace(/^\s*\d+\.\s+/, ""));
        i++;
      }
      blocks.push({ type: "ol", items });
      continue;
    }

    // Paragraph (join consecutive non-special lines)
    const para: string[] = [];
    while (
      i < lines.length &&
      lines[i].trim() &&
      !/^\s*`{3,}/.test(lines[i]) &&
      !/^#{1,4}\s+/.test(lines[i]) &&
      !/^\s*>\s?/.test(lines[i]) &&
      !/^\s*[-*+]\s+/.test(lines[i]) &&
      !/^\s*\d+\.\s+/.test(lines[i]) &&
      !/^\s*([-*_])\1{2,}\s*$/.test(lines[i])
    ) {
      para.push(lines[i]);
      i++;
    }
    // Hard forward-progress invariant: never spin on an unmatched line.
    if (para.length === 0) {
      para.push(lines[i]);
      i++;
    }
    blocks.push({ type: "paragraph", text: para.join(" ") });
  }

  return blocks;
}

export interface DiffRow {
  readonly kind: "hunk" | "add" | "del" | "ctx" | "meta";
  readonly oldLine: number | null;
  readonly newLine: number | null;
  readonly content: string;
}

export interface DiffFile {
  readonly path: string;
  readonly oldPath: string;
  readonly status: "modified" | "added" | "deleted" | "renamed";
  readonly additions: number;
  readonly deletions: number;
  readonly rows: DiffRow[];
}

function cleanGitPath(raw: string): string {
  const s = raw.split("\t")[0].trim().replace(/^"|"$/g, "");
  if (s === "/dev/null") return "/dev/null";
  if (s.startsWith("a/") || s.startsWith("b/")) return s.slice(2);
  return s;
}

export function parseUnifiedDiff(patch: string): DiffFile[] {
  if (!patch || !patch.trim()) return [];
  const lines = patch.replace(/\r\n/g, "\n").split("\n");
  const files: DiffFile[] = [];
  let cur: DiffFile | null = null;
  let oldLn = 0;
  let newLn = 0;
  let oldRemaining = 0;
  let newRemaining = 0;

  const ensureFile = (fallbackPath = "patch") => {
    if (!cur) {
      cur = {
        path: fallbackPath,
        oldPath: fallbackPath,
        status: "modified",
        additions: 0,
        deletions: 0,
        rows: [],
      };
      files.push(cur);
    }
    return cur;
  };

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];

    // Inside a hunk: strictly consume declared hunk lines as diff content so
    // `--- `, `+++ `, and `diff --git ` lines in content never split or hijack file headers.
    if (cur && (oldRemaining > 0 || newRemaining > 0)) {
      if (line.startsWith("+")) {
        cur.rows.push({
          kind: "add",
          oldLine: null,
          newLine: newLn++,
          content: line.slice(1),
        });
        Object.assign(cur, { additions: cur.additions + 1 });
        newRemaining = Math.max(0, newRemaining - 1);
        continue;
      }
      if (line.startsWith("-")) {
        cur.rows.push({
          kind: "del",
          oldLine: oldLn++,
          newLine: null,
          content: line.slice(1),
        });
        Object.assign(cur, { deletions: cur.deletions + 1 });
        oldRemaining = Math.max(0, oldRemaining - 1);
        continue;
      }
      if (line.startsWith(" ")) {
        cur.rows.push({
          kind: "ctx",
          oldLine: oldLn++,
          newLine: newLn++,
          content: line.slice(1),
        });
        oldRemaining = Math.max(0, oldRemaining - 1);
        newRemaining = Math.max(0, newRemaining - 1);
        continue;
      }
      if (line.startsWith("\\ No newline")) {
        cur.rows.push({
          kind: "meta",
          oldLine: null,
          newLine: null,
          content: line,
        });
        continue;
      }
      if (line === "" && i === lines.length - 1) {
        continue;
      }
      // Unprefixed content line inside an active hunk (e.g. blank context or raw content).
      cur.rows.push({
        kind: "ctx",
        oldLine: oldLn++,
        newLine: newLn++,
        content: line,
      });
      oldRemaining = Math.max(0, oldRemaining - 1);
      newRemaining = Math.max(0, newRemaining - 1);
      continue;
    }

    if (line.startsWith("diff --git ")) {
      const m = line.match(/^diff --git\s+(\S+)\s+(\S+)/);
      const oldP = m ? cleanGitPath(m[1]) : "file";
      const newP = m ? cleanGitPath(m[2]) : oldP;
      cur = {
        path: newP,
        oldPath: oldP,
        status: oldP !== newP ? "renamed" : "modified",
        additions: 0,
        deletions: 0,
        rows: [],
      };
      files.push(cur);
      oldRemaining = 0;
      newRemaining = 0;
      continue;
    }

    if (line.startsWith("new file mode")) {
      if (cur) cur = Object.assign(cur, { status: "added" as const });
      continue;
    }
    if (line.startsWith("deleted file mode")) {
      if (cur) cur = Object.assign(cur, { status: "deleted" as const });
      continue;
    }
    if (
      line.startsWith("index ") ||
      line.startsWith("old mode ") ||
      line.startsWith("new mode ") ||
      line.startsWith("similarity index ") ||
      line.startsWith("rename from ") ||
      line.startsWith("rename to ")
    ) {
      continue;
    }

    if (line.startsWith("--- ")) {
      const p = cleanGitPath(line.slice(4));
      if (!cur || cur.rows.length > 0) {
        cur = {
          path: p,
          oldPath: p,
          status: p === "/dev/null" ? "added" : "modified",
          additions: 0,
          deletions: 0,
          rows: [],
        };
        files.push(cur);
        oldRemaining = 0;
        newRemaining = 0;
      } else {
        Object.assign(cur, {
          oldPath: p,
          ...(p === "/dev/null" ? { status: "added" } : {}),
        });
      }
      continue;
    }

    if (line.startsWith("+++ ")) {
      const p = cleanGitPath(line.slice(4));
      const f = ensureFile(p);
      if (p === "/dev/null") {
        Object.assign(f, { status: "deleted", path: f.oldPath });
      } else {
        Object.assign(f, { path: p });
      }
      continue;
    }

    const hunk = line.match(/^@@\s+-(\d+)(?:,(\d+))?\s+\+(\d+)(?:,(\d+))?\s+@@(.*)$/);
    if (hunk) {
      const f = ensureFile();
      oldLn = Number(hunk[1]);
      oldRemaining = hunk[2] !== undefined ? Number(hunk[2]) : 1;
      newLn = Number(hunk[3]);
      newRemaining = hunk[4] !== undefined ? Number(hunk[4]) : 1;
      f.rows.push({
        kind: "hunk",
        oldLine: null,
        newLine: null,
        content: line,
      });
      continue;
    }

    if (!cur) {
      // Skip git format-patch preamble before first diff
      continue;
    }

    if (line.startsWith("+")) {
      cur.rows.push({
        kind: "add",
        oldLine: null,
        newLine: newLn++,
        content: line.slice(1),
      });
      Object.assign(cur, { additions: cur.additions + 1 });
    } else if (line.startsWith("-")) {
      cur.rows.push({
        kind: "del",
        oldLine: oldLn++,
        newLine: null,
        content: line.slice(1),
      });
      Object.assign(cur, { deletions: cur.deletions + 1 });
    } else if (line.startsWith("\\ No newline")) {
      cur.rows.push({
        kind: "meta",
        oldLine: null,
        newLine: null,
        content: line,
      });
    } else if (line.startsWith(" ")) {
      cur.rows.push({
        kind: "ctx",
        oldLine: oldLn++,
        newLine: newLn++,
        content: line.slice(1),
      });
    } else if (line === "" && i === lines.length - 1) {
      // Trailing newline
    } else if (cur.rows.length > 0) {
      cur.rows.push({
        kind: "ctx",
        oldLine: oldLn++,
        newLine: newLn++,
        content: line,
      });
    }
  }

  return files;
}

export function diffStats(patch: string): { files: number; additions: number; deletions: number } {
  const parsed = parseUnifiedDiff(patch);
  let additions = 0;
  let deletions = 0;
  for (const f of parsed) {
    additions += f.additions;
    deletions += f.deletions;
  }
  return { files: parsed.length, additions, deletions };
}

export interface WasmCheckOutcome {
  kind: string;
  name?: string;
  message?: string;
  [key: string]: unknown;
}

export interface WasmCheckReportLike {
  ok?: boolean;
  verdict?: string;
  outcome?: WasmCheckOutcome | null;
  [key: string]: unknown;
}

export function parseWasmCheckVerdict(report: WasmCheckReportLike): { ok: boolean; label: string } {
  const outcomeKind =
    report.outcome && typeof report.outcome === "object" && typeof report.outcome.kind === "string"
      ? report.outcome.kind.trim()
      : "";
  if (outcomeKind) {
    const ok = outcomeKind === "ok";
    return { ok, label: ok ? "ok" : outcomeKind };
  }
  if (typeof report.verdict === "string" && report.verdict.trim()) {
    const v = report.verdict.trim();
    return { ok: v === "ok" || report.ok === true, label: v };
  }
  if (typeof report.ok === "boolean") {
    return { ok: report.ok, label: report.ok ? "ok" : "failed" };
  }
  return { ok: false, label: "failed" };
}

export function mergeJobLogsBySeq<T extends { seq: number }>(
  existing: readonly T[],
  incoming: readonly T[],
  limit = 500,
): T[] {
  const bySeq = new Map<number, T>();
  for (const entry of existing) {
    bySeq.set(entry.seq, entry);
  }
  for (const entry of incoming) {
    if (!bySeq.has(entry.seq)) {
      bySeq.set(entry.seq, entry);
    }
  }
  const merged = Array.from(bySeq.values()).sort((a, b) => a.seq - b.seq);
  return merged.length > limit ? merged.slice(-limit) : merged;
}

export function matchesCampaignStatusFilter(status: string, filter: string): boolean {
  if (filter === "all") return true;
  if (filter === "running") return status === "running" || status === "active";
  return status === filter;
}

export function buildDurationOptions(
  currentMinutes: number,
): ReadonlyArray<{ value: string; label: string }> {
  const baseMinutes = [30, 60, 120, 240];
  const all =
    Number.isFinite(currentMinutes) && currentMinutes > 0 && !baseMinutes.includes(currentMinutes)
      ? [...baseMinutes, currentMinutes].sort((a, b) => a - b)
      : baseMinutes;
  return all.map((m) => ({
    value: String(m),
    label:
      m % 60 === 0
        ? m === 60
          ? "1 hour"
          : `${m / 60} hours`
        : `${m} minutes`,
  }));
}

export function buildComputeTargetOptions(
  onlineNodes: ReadonlyArray<{ nodeId: string; name: string; slots: number; busyCount: number }>,
  selectedTarget: string,
): ReadonlyArray<{ value: string; label: string }> {
  const opts: Array<{ value: string; label: string }> = [
    { value: "repo_default", label: "Each repository’s configured target" },
    { value: "cloud", label: "Spock Cloud (Containers)" },
    { value: "auto", label: "Any online local node" },
    ...onlineNodes.map((n) => ({
      value: n.nodeId,
      label: `${n.name} (${n.slots - n.busyCount}/${n.slots} free slots)`,
    })),
  ];
  if (
    selectedTarget &&
    selectedTarget !== "repo_default" &&
    selectedTarget !== "cloud" &&
    selectedTarget !== "auto" &&
    !onlineNodes.some((n) => n.nodeId === selectedTarget)
  ) {
    opts.push({
      value: selectedTarget,
      label: `${selectedTarget} (offline)`,
    });
  }
  return opts;
}

export const ADMIN_ONLY_CAMPAIGN_MESSAGE =
  "Campaigns can only be started by admins yet. You can still connect repositories, configure schedules, and view campaign results.";

export function canStartCampaigns(
  me: { readonly operator?: boolean; readonly tier?: string } | null | undefined,
): boolean {
  if (!me) return false;
  return me.operator === true || me.tier === "admin";
}
