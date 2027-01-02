import type {
  ArenaRow,
  BarEntry,
  BenchmarkMatrix,
  CheckerMatrixGroup,
  CheckerMatrixRow,
  DrawerTelemetry,
  MatrixCell,
  NumericBenchRow,
  SeriesPlot,
} from '../../../bench/matrix-schema.ts';
import coldCacheJson from '../../../bench/results/2027-01-01-spock-cold-cache.json' with { type: 'json' };
import exclusivesJson from '../../../bench/results/exclusives.json' with { type: 'json' };
import matrixJson from '../../../bench/results/matrix.json' with { type: 'json' };
import { pageBand, pageHead, pillBar } from './components.ts';
import { axisPercent, decades, fmtDecade, logAxis } from './results.ts';
import { esc } from './html.ts';
import { pageShell } from './ui.ts';

export type ExclusiveSupportStatus = 'supported' | 'rejected' | 'unsupported' | 'no_syntax';

export interface ExclusiveSupportEntry {
  supported: boolean;
  status: ExclusiveSupportStatus;
  note: string;
}

export interface ExclusiveCheckResult {
  verdict: string;
  passed: boolean;
  distinct: number;
  generated: number;
  depth: number;
  unchecked: string[];
  medianMs: number;
  minMs: number;
  maxMs: number;
  samplesMs: number[];
}

export interface ExclusiveProveResult {
  verdict: string;
  obligations: number;
  proved: number;
  failed: number;
  unknown: number;
  unchecked: string[];
  medianMs: number;
  minMs: number;
  maxMs: number;
  samplesMs: number[];
}

export interface ExclusiveSymbolicResult {
  verdict: string;
  depthChecked: number;
  unchecked: string[];
  medianMs: number;
  minMs: number;
  maxMs: number;
  samplesMs: number[];
}

export interface ExclusiveTlcEmpirical {
  tested: boolean;
  status: string;
  tlaPath: string;
  cfgPath: string;
  tlcVersion: string;
  exitCode: number;
  error: string;
  wallMs: number;
}

export interface ExclusiveBenchmark {
  id: string;
  title: string;
  category: string;
  operator: string;
  rfd: string;
  description: string;
  specPath: string;
  model: string;
  check: ExclusiveCheckResult;
  prove?: ExclusiveProveResult;
  symbolic?: ExclusiveSymbolicResult;
  tlcEmpirical?: ExclusiveTlcEmpirical;
  support: {
    spock: ExclusiveSupportEntry;
    tlc: ExclusiveSupportEntry;
    apalache: ExclusiveSupportEntry;
    quint: ExclusiveSupportEntry;
    warpspec: ExclusiveSupportEntry;
    everystate: ExclusiveSupportEntry;
  };
}

export interface ExclusivesDataset {
  schemaVersion: number;
  generatedAt: string;
  spockVersion: string;
  spockBin: string;
  tlcVersion: string;
  repeats: number;
  machine: {
    os: string;
    release: string;
    arch: string;
    cpu: string;
    cpus: number;
    ramBytes: number;
  };
  benchmarks: ExclusiveBenchmark[];
}

const MATRIX = matrixJson as unknown as BenchmarkMatrix;
const EXCLUSIVES = exclusivesJson as unknown as ExclusivesDataset;

export type { ArenaRow, CheckerMatrixGroup, CheckerMatrixRow, MatrixCell, NumericBenchRow };

export const ARENA_ROWS: readonly ArenaRow[] = MATRIX.arenaRows;
export const MATRIX_GROUPS: readonly CheckerMatrixGroup[] = MATRIX.matrixGroups;
export const EXCLUSIVE_BENCHMARKS: readonly ExclusiveBenchmark[] = EXCLUSIVES.benchmarks;
export const PROOF_ROWS: readonly CheckerMatrixRow[] = MATRIX.proofRows;
export const NUMERIC_ROWS: readonly NumericBenchRow[] = MATRIX.numericRows;

const REPO_BLOB = 'https://github.com/leostera/spock/blob/main/';
const EXCLUSIVES_REPRO_CMD = 'bun bench/exclusives/run.ts --spock ./target/release/spock';

// Display names for the four featured cases, keyed as in bench/featured/cases.json
// and bench/results/2027-01-01-spock-cold-cache.json.
const COLD_CASE_LABELS: Readonly<Record<string, string>> = {
  two_phase_9: 'TwoPhase 9 RMs',
  tcommit_14: 'TCommit 14 RMs',
  readers_writers_4: 'ReadersWriters 4 actors',
  ewd426_7: 'EWD426 TokenRing 7 nodes',
};

/**
 * A comparison table in a horizontally scrollable, labelled region. The region takes keyboard
 * focus so arrow keys scroll it; site.js drops the tab stop and the cue when nothing overflows.
 */
function scrollTable(label: string, table: string): string {
  return `<div class="umatrix-scroll" data-umatrix-scroll>
      <p class="umatrix-cue" aria-hidden="true">Scroll for more columns →</p>
      <div class="umatrix-wrap" role="region" aria-label="${esc(label)}" tabindex="0">
        ${table}
      </div>
    </div>`;
}

/** The model cell's disclosure: the one keyboard control that opens the row's details. */
function rowDisclosure(slug: string, open: boolean, content: string): string {
  return `<button type="button" class="umatrix-disclosure" aria-expanded="${open}" aria-controls="detail-${esc(slug)}">
        ${content}
        <span class="umatrix-caret" aria-hidden="true"></span>
      </button>`;
}

/** The cold-start Spock times the v0.22 changelog promises on this page. */
function renderColdCacheNote(): string {
  type Case = keyof typeof coldCacheJson.platforms.linux.cold_s;
  type ColdPlatform = {
    label: string;
    cold_s: Record<Case, number>;
    warm_s: Record<Case, number>;
    no_daemon_s?: Record<Case, number>;
    first_launch_s?: number;
    first_launch_samples_s?: number[];
    cold_resident_worker?: boolean;
    fastest_other?: Record<string, { tool: string; secs: number }>;
    spock_version?: string;
  };
  const platforms: [string, ColdPlatform][] = Object.entries(coldCacheJson.platforms);
  const cases = Object.keys(coldCacheJson.platforms.linux.cold_s) as Case[];
  const header = platforms
    .map(([, p]) =>
      `<th class="is-num">${esc(p.label)} cold</th>` +
      `<th class="is-num">${esc(p.label)} warm</th>` +
      (p.no_daemon_s ? `<th class="is-num">${esc(p.label)} cold, no worker</th>` : ''),
    )
    .join('');
  const rows = cases
    .map((key) => {
      const cells = platforms
        .map(([, p]) => {
          const cold = p.cold_s[key];
          const warm = p.warm_s[key];
          const nod = p.no_daemon_s?.[key];
          return `<td class="umatrix-col-num"><span class="umatrix-plain">${esc(fmtTime(cold))}</span></td>` +
            `<td class="umatrix-col-num"><span class="umatrix-plain">${esc(fmtTime(warm))}</span></td>` +
            (nod === undefined ? '' : `<td class="umatrix-col-num"><span class="umatrix-plain">${esc(fmtTime(nod))}</span></td>`);
        })
        .join('');
      return `<tr><td class="umatrix-col-name"><span class="umatrix-name">${esc(COLD_CASE_LABELS[key] ?? key)}</span></td>${cells}</tr>`;
    })
    .join('');

  // A cold start pays for a kernel compile that a warm launch already has. Where that puts
  // Spock behind the fastest competing tool, say so with the numbers rather than leave the
  // reader to compare two tables.
  const behind = platforms.flatMap(([, p]) => {
    const fastest = p.fastest_other ?? {};
    return cases.flatMap((key) => {
      const cold = p.cold_s[key];
      const other = fastest[key];
      if (!other || cold < other.secs) return [];
      const warm = p.warm_s[key];
      const closes = warm < other.secs ? 'a warm cache closes it' : 'even a warm cache does not close it';
      return [`${p.label} ${COLD_CASE_LABELS[key] ?? key} (${fmtTime(cold)} vs ${esc(other.tool)} ${fmtTime(other.secs)}; ${closes} at ${fmtTime(warm)})`];
    });
  });
  const behindNote = behind.length
    ? `<br>A cold start is not the fastest time in every cell: ${behind.join(', ')}. The comparison includes ttla from the same-host raw timings. On Linux, ttla used CPU fallback because Metal was unavailable.`
    : '';
  // A cold kernel cache on an already-running GPU worker is not the same as a first launch on
  // a fresh machine: the worker itself is started once and reused. Say which host did which,
  // what a launch without the worker costs, and what the very first launch paid to start it.
  const resident = platforms
    .filter(([, p]) => p.cold_resident_worker)
    .map(([, p]) => p.label);
  const residentNote = resident.length
    ? `On ${resident.join(' and ')} the timed cold launches reuse an already-running GPU worker, so the one-time worker start is not in these numbers.`
    : '';
  // Each host names the build it actually measured: the two hosts can run different builds,
  // and a development build must never be labelled as the release.
  const versions = platforms
    .filter(([, p]) => p.spock_version)
    .map(([, p]) => `${p.label} ${esc(p.spock_version!)}`);
  const versionNote = versions.length ? `<br>Builds measured: ${versions.join(', ')}.` : '';
  const noDaemon = platforms.filter(([, p]) => p.no_daemon_s).map(([, p]) => p.label);
  const noDaemonNote = noDaemon.length
    ? ` The "no worker" column is the same cold launch with no GPU worker at all (<code>SPOCK_GPU_DAEMON=0</code>), so each process sets up the device itself.`
    : '';
  const firstLaunches = platforms
    .filter(([, p]) => p.first_launch_s !== undefined)
    .map(([, p]) => `${p.label} ${fmtTime(p.first_launch_s!)}`);
  const firstLaunchNote = firstLaunches.length
    ? `<br>Starting the worker on TwoPhase (9 RMs): ${firstLaunches.join(', ')} including the check. This is the fastest of three launches with the worker stopped and a fresh Spock cache. The NVIDIA driver cache (<code>~/.nv/ComputeCache</code>) was not cleared. This is not a cold-driver measurement.`
    : '';

  return `<div class="umatrix-section-head" id="cold-cache">
      <h3>Spock cold cache vs warm cache</h3>
      <p>The model checker table above uses a warm compiled-kernel cache with the report store cleared per run.
        Cold means a fresh Spock cache directory per launch, without warmup. The one-minute load average had to be at most 4.0;
        the fastest of three cold samples is shown.${versionNote}</p>
      <p>${residentNote}${noDaemonNote}${firstLaunchNote}${behindNote}
        <a class="inline-link" href="${REPO_BLOB}bench/results/2027-01-01-spock-cold-cache.json">Raw cold timings</a></p>
    </div>
    ${scrollTable('Spock cold and warm cache times', `<table class="umatrix-table">
        <thead><tr><th>Model</th>${header}</tr></thead>
        <tbody>${rows}</tbody>
      </table>`)}`;
}

function exclusiveSlug(id: string): string {
  return `exclusive-${id.replaceAll('_', '-')}`;
}

const ALL_SLUGS = new Set<string>([
  ...ARENA_ROWS.map((r) => r.slug),
  ...MATRIX_GROUPS.flatMap((g) => g.rows.map((r) => r.slug)),
  ...EXCLUSIVE_BENCHMARKS.map((b) => exclusiveSlug(b.id)),
  ...PROOF_ROWS.map((r) => r.slug),
  ...NUMERIC_ROWS.map((r) => r.slug),
]);

export function isKnownBenchmarkSlug(slug: string): boolean {
  return ALL_SLUGS.has(slug);
}

/** Every benchmark drawer slug, for the sitemap. */
export function benchmarkSlugs(): string[] {
  return [...ALL_SLUGS];
}

function fmtTime(secs: number): string {
  if (secs < 0.01) return `${(secs * 1000).toFixed(1)} ms`;
  if (secs < 1) return `${Math.round(secs * 1000)} ms`;
  if (secs < 10) return `${secs.toFixed(2)} s`;
  if (secs < 100) return `${secs.toFixed(1)} s`;
  return `${Math.round(secs).toLocaleString('en-US')} s`;
}

function fmtMs(ms: number): string {
  if (ms < 1000) return `${ms.toFixed(1)} ms`;
  return `${(ms / 1000).toFixed(2)} s`;
}

function fmtRatio(ratio: number): string {
  if (ratio >= 100) return `${Math.round(ratio)}×`;
  if (ratio >= 10) return `${ratio.toFixed(1).replace(/\.0$/, '')}×`;
  return `${ratio.toFixed(2)}×`;
}

/** Exported for the unit test that pins the zero-duration guard. */
export function renderBarPanel(title: string, bars: readonly BarEntry[], caption?: string): string {
  // One log scale for the whole panel: a linear bar against the slowest tool renders the
  // fastest one as a sliver a pixel wide (Spock's 129 ms was 1.7 px of 732 px).
  const axis = logAxis(bars.map((b) => b.secs).filter((secs) => Number.isFinite(secs) && secs > 0));
  const gridlines = decades(axis)
    .map((power) => {
      const x = axisPercent(10 ** power, axis);
      return `<line class="umatrix-bar-grid" x1="${x}%" x2="${x}%" y1="0" y2="100%"/>`;
    })
    .join('');
  const rows = bars
    .map((b) => {
      const fillClass = b.ours ? 'umatrix-bar-ours' : 'umatrix-bar-base';
      // A zero or missing duration has no log position; keep the row, drop the mark.
      const timed = Number.isFinite(b.secs) && b.secs > 0;
      const x = timed ? axisPercent(b.secs, axis) : '0';
      const mark = timed
        ? `<line class="umatrix-bar-run ${fillClass}" x1="0" x2="${x}%" y1="11" y2="11"/>
          <circle class="umatrix-bar-dot ${fillClass}" cx="${x}%" cy="11" r="5"/>`
        : '';
      return `<div class="umatrix-bar-row"${timed ? ` data-bar-secs="${b.secs}"` : ''}>
        <span class="umatrix-bar-label">${esc(b.label)}</span>
        <svg class="umatrix-bar-svg" width="100%" height="22" aria-hidden="true">
          ${gridlines}
          ${mark}
        </svg>
        <span class="umatrix-bar-val">${esc(fmtTime(b.secs))}</span>
        <span class="umatrix-bar-ratio${b.ours ? ' is-ours' : ''}">${esc(b.ratioLabel ?? '')}</span>
      </div>`;
    })
    .join('');
  // Anchor the end labels inward so the first and last tick never hang off the track.
  const tickPowers = decades(axis);
  const axisLabels = tickPowers
    .map((power, i) => {
      const anchor = i === 0 ? 'start' : i === tickPowers.length - 1 ? 'end' : 'middle';
      return `<text x="${axisPercent(10 ** power, axis)}%" y="11" text-anchor="${anchor}">${fmtDecade(power)}</text>`;
    })
    .join('');

  return `<div class="umatrix-viz-box">
    <div class="umatrix-viz-head">
      <span class="umatrix-viz-title">${esc(title)}</span>
      <span class="umatrix-viz-legend"><i class="umatrix-dot is-ours"></i>Spock <i class="umatrix-dot is-base"></i>Baseline</span>
    </div>
    <div class="umatrix-bars">${rows}</div>
    <div class="umatrix-bar-axis-row" aria-hidden="true">
      <span></span>
      <svg class="umatrix-bar-axis" width="100%" height="16">${axisLabels}</svg>
      <span></span><span></span>
      ${axisLabels ? '<p class="umatrix-bar-scale">Log scale · each gridline marks a 10× step</p>' : ''}
    </div>
    ${caption ? `<div class="umatrix-viz-caption">${esc(caption)}</div>` : ''}
  </div>`;
}

function renderSeriesPlot(plot: SeriesPlot): string {
  const pts = plot.points.length >= 2 ? plot.points : [0, plot.peak];
  const rawBaselines =
    plot.baselines && plot.baselines.length > 0
      ? plot.baselines
      : plot.baseline
        ? [{ label: plot.baseline.label, tone: 'other' as const, points: plot.baseline.points }]
        : [];
  const baselines = rawBaselines.filter((b) => b.points.length >= 2);

  const rawMax = Math.max(
    ...pts,
    ...baselines.flatMap((b) => b.points),
    plot.peak,
    1,
  );
  const maxVal = plot.unit === '%' ? 100 : rawMax * 1.12;
  const x0 = 48;
  const x1 = 302;
  const yTop = 18;
  const yBot = 112;
  const yMid = (yTop + yBot) / 2;

  const toCoords = (series: readonly number[]) =>
    series.map((v, i) => {
      const x = x0 + (i / (series.length - 1)) * (x1 - x0);
      const y = yBot - (Math.min(v, maxVal) / maxVal) * (yBot - yTop);
      return { x: Number(x.toFixed(1)), y: Number(y.toFixed(1)), v };
    });

  const coords = toCoords(pts);
  const polyPoints = coords.map((c) => `${c.x},${c.y}`).join(' ');
  const areaPoints = `${x0},${yBot} ${polyPoints} ${x1},${yBot}`;
  const last = coords[coords.length - 1]!;

  const baseRendered = baselines.map((b) => {
    const bCoords = toCoords(b.points);
    const bLast = bCoords[bCoords.length - 1]!;
    return {
      label: b.label,
      tone: b.tone,
      coords: bCoords,
      last: bLast,
    };
  });

  // Resolve right-hand endpoint text label Y positions without vertical overlap.
  const endpoints = [
    ...baseRendered.map((b, idx) => ({ key: `b-${idx}`, rawY: b.last.y + 3.5, y: b.last.y + 3.5 })),
    { key: 'ours', rawY: last.y + 3.5, y: last.y + 3.5 },
  ].sort((a, b) => a.rawY - b.rawY);

  const minGap = 11;
  for (let i = 1; i < endpoints.length; i++) {
    if (endpoints[i]!.y - endpoints[i - 1]!.y < minGap) {
      endpoints[i]!.y = endpoints[i - 1]!.y + minGap;
    }
  }
  const overflow = endpoints.length > 0 ? endpoints[endpoints.length - 1]!.y - (yBot + 5) : 0;
  if (overflow > 0) {
    for (const e of endpoints) e.y -= overflow;
    for (let i = endpoints.length - 2; i >= 0; i--) {
      if (endpoints[i + 1]!.y - endpoints[i]!.y < minGap) {
        endpoints[i]!.y = endpoints[i + 1]!.y - minGap;
      }
    }
  }
  const yByKey = new Map(endpoints.map((e) => [e.key, Math.max(yTop - 2, Math.min(yBot + 5, e.y))]));

  const fmtY = (val: number): string => {
    if (plot.unit === '×') return `${val.toFixed(2)}×`;
    if (plot.unit === '%') return `${Math.round(val)}%`;
    if (val >= 1000) return `${(val / 1000).toFixed(1)} GB`;
    if (val >= 100) return `${Math.round(val)} ${plot.unit}`;
    return `${val.toFixed(1)} ${plot.unit}`;
  };

  const primaryLabel = plot.primaryLabel ?? 'Spock 0.18';
  const legendItems = [
    `<span class="umatrix-leg-item"><i class="umatrix-dot is-ours"></i>${esc(primaryLabel)}</span>`,
    ...baseRendered.map(
      (b) => `<span class="umatrix-leg-item"><i class="umatrix-dot is-tone-${esc(b.tone)}"></i>${esc(b.label)}</span>`,
    ),
  ].join('');
  const legendHtml = `<span class="umatrix-viz-legend">${legendItems}</span>`;

  const baseSvg = baseRendered
    .map((b, idx) => {
      const ly = yByKey.get(`b-${idx}`) ?? b.last.y + 3.5;
      return `<polyline points="${b.coords.map((c) => `${c.x},${c.y}`).join(' ')}" class="umatrix-plot-line-base is-tone-${esc(b.tone)}" />
      <circle cx="${b.last.x}" cy="${b.last.y}" r="2.8" class="umatrix-plot-dot-base is-tone-${esc(b.tone)}" />
      <text x="${b.last.x + 6}" y="${ly.toFixed(1)}" class="umatrix-plot-end-base is-tone-${esc(b.tone)}">${esc(fmtY(b.last.v))}</text>`;
    })
    .join('');

  const oursLabelY = yByKey.get('ours') ?? last.y + 3.5;

  return `<div class="umatrix-viz-box">
    <div class="umatrix-viz-head">
      <span class="umatrix-viz-title">${esc(plot.title)}</span>
      ${legendHtml}
    </div>
    <svg class="umatrix-plot-svg" viewBox="0 0 368 136" role="img" aria-label="${esc(plot.title)}">
      <line x1="${x0}" y1="${yTop}" x2="${x1}" y2="${yTop}" class="umatrix-gridline" />
      <line x1="${x0}" y1="${yMid}" x2="${x1}" y2="${yMid}" class="umatrix-gridline" />
      <line x1="${x0}" y1="${yBot}" x2="${x1}" y2="${yBot}" class="umatrix-axis" />

      <text x="${x0 - 6}" y="${yTop + 3}" text-anchor="end" class="umatrix-tick">${esc(fmtY(maxVal))}</text>
      <text x="${x0 - 6}" y="${yMid + 3}" text-anchor="end" class="umatrix-tick">${esc(fmtY(maxVal / 2))}</text>
      <text x="${x0 - 6}" y="${yBot + 3}" text-anchor="end" class="umatrix-tick">${esc(plot.unit === '×' ? '1.0×' : plot.unit === '%' ? '0%' : `0 ${plot.unit}`)}</text>

      ${baseSvg}
      <polygon points="${areaPoints}" class="umatrix-plot-area" />
      <polyline points="${polyPoints}" class="umatrix-plot-line" />
      <circle cx="${last.x}" cy="${last.y}" r="3.4" class="umatrix-plot-dot" />
      <text x="${last.x + 6}" y="${oursLabelY.toFixed(1)}" class="umatrix-plot-end">${esc(fmtY(last.v))}</text>

      <text x="${x0}" y="130" text-anchor="start" class="umatrix-tick">${esc(plot.xStart)}</text>
      <text x="${((x0 + x1) / 2).toFixed(1)}" y="130" text-anchor="middle" class="umatrix-tick">${esc(plot.xMid)}</text>
      <text x="${x1}" y="130" text-anchor="end" class="umatrix-tick">${esc(plot.xEnd)}</text>
    </svg>
    ${plot.caption ? `<div class="umatrix-viz-caption">${esc(plot.caption)}</div>` : ''}
  </div>`;
}

function renderDrawer(opts: {
  slug: string;
  colSpan: number;
  open: boolean;
  summary: string;
  sourcePath: string;
  sourceLabel: string;
  reproduceCmd: string;
  telemetry: DrawerTelemetry;
  machine?: string;
}): string {
  const { telemetry } = opts;
  const factsHtml = telemetry.facts
    .map(
      (f) => `<div class="umatrix-fact">
        <span class="umatrix-fact-k">${esc(f.label)}</span>
        <span class="umatrix-fact-v${f.good ? ' is-good' : ''}">${esc(f.value)}</span>
      </div>`,
    )
    .join('');

  const seriesPlots = [telemetry.memoryPlot, telemetry.utilPlot, telemetry.gpuPlot].filter(
    (p): p is SeriesPlot => Boolean(p),
  );
  const vizHtml =
    seriesPlots.length >= 2
      ? `<div class="umatrix-viz-grid is-single">
          ${renderBarPanel(telemetry.barsTitle, telemetry.bars, telemetry.barsCaption)}
        </div>
        <div class="umatrix-viz-grid${seriesPlots.length === 3 ? ' is-three' : ''}">
          ${seriesPlots.map((p) => renderSeriesPlot(p)).join('')}
        </div>`
      : `<div class="${seriesPlots.length === 1 ? 'umatrix-viz-grid' : 'umatrix-viz-grid is-single'}">
          ${renderBarPanel(telemetry.barsTitle, telemetry.bars, telemetry.barsCaption)}
          ${seriesPlots[0] ? renderSeriesPlot(seriesPlots[0]) : ''}
        </div>`;

  return `<tr class="umatrix-detail-row" id="detail-${esc(opts.slug)}" data-detail-for="${esc(opts.slug)}"${opts.open ? '' : ' hidden'}>
    <td colspan="${opts.colSpan}">
      <div class="umatrix-card">
        <div class="umatrix-card-top">
          <p class="umatrix-summary">${esc(opts.summary)}</p>
          <div class="umatrix-actions">
            <a class="umatrix-btn umatrix-btn-primary" href="${esc(REPO_BLOB + opts.sourcePath)}" target="_blank" rel="noopener">${esc(opts.sourceLabel)} ↗</a>
            <button type="button" class="umatrix-btn" data-copy-cmd="${esc(opts.reproduceCmd)}">Reproduce</button>
            <button type="button" class="umatrix-btn" data-copy-link="/benchmarks/${esc(opts.slug)}">Copy link</button>
          </div>
        </div>
        <div class="umatrix-facts">${factsHtml}</div>
        ${vizHtml}
        <div class="umatrix-card-foot">
          <span class="umatrix-env">${esc(opts.machine ?? MATRIX.archiveMachine)}</span>
          <code class="umatrix-cmd">${esc(opts.reproduceCmd)}</code>
        </div>
      </div>
    </td>
  </tr>`;
}

function renderArenaTable(openSlug?: string): string {
  const rows = ARENA_ROWS.map((r) => {
    const open = openSlug === r.slug;
    const badge = r.kind === 'arena' ? '158' : 'CPU';
    const badgeCls = r.kind === 'arena' ? 'umatrix-badge is-arena' : 'umatrix-badge';
    return `<tr class="umatrix-row${open ? ' is-open' : ''}" id="bench-${esc(r.slug)}" data-bench-slug="${esc(r.slug)}">
      <td class="umatrix-col-name">${rowDisclosure(r.slug, open, `<span class="${badgeCls}">${badge}</span>
        <span class="umatrix-name-stack">
          <span class="umatrix-name">${esc(r.name)}</span>
          <span class="umatrix-sub">${esc(r.detail)}</span>
        </span>`)}</td>
      <td class="umatrix-col-ok"><span class="umatrix-ok">✓ ${esc(r.parity)}</span></td>
      <td class="umatrix-col-num"><span class="umatrix-plain">${esc(r.states)}</span></td>
      <td class="umatrix-col-metric">
        <span class="umatrix-delta is-good">${esc(r.metric1.headline)}</span>
        <span class="umatrix-pair">${esc(r.metric1.before)} → <b>${esc(r.metric1.after)}</b></span>
      </td>
      <td class="umatrix-col-metric">
        <span class="umatrix-delta is-good">${esc(r.metric2.headline)}</span>
        <span class="umatrix-pair">${esc(r.metric2.before)} → <b>${esc(r.metric2.after)}</b></span>
      </td>
    </tr>${renderDrawer({
      slug: r.slug,
      colSpan: 5,
      open,
      summary: r.summary,
      sourcePath: r.specPath,
      sourceLabel: r.specLabel,
      reproduceCmd: r.reproduceCmd,
      telemetry: r.telemetry,
    })}`;
  }).join('');

  return `<section class="umatrix-section" id="arena" data-bench-panel="arena">
    <div class="umatrix-section-head"><h2>158 Real-Specs Arena · Spock v0.18</h2></div>
    ${scrollTable('158-spec arena results', `<table class="umatrix-table">
        <thead>
          <tr>
            <th>Benchmark</th>
            <th>Correctness</th>
            <th class="is-num">Scope</th>
            <th>Auto (12w) vs ttla</th>
            <th>1-Worker vs ttla</th>
          </tr>
        </thead>
        <tbody>${rows}</tbody>
      </table>`)}
  </section>`;
}

function renderMatrixCell(cell: MatrixCell, bestSecs: number, isSpock: boolean): string {
  if (cell.kind === 'err') {
    return `<td class="umatrix-col-cell is-err"><span class="umatrix-cell-err">${esc(cell.label)}</span></td>`;
  }
  if (cell.kind === 'na') {
    return `<td class="umatrix-col-cell is-na"><span class="umatrix-cell-na">${esc(cell.label ?? '—')}</span></td>`;
  }
  const isBest = !cell.excludedFromBest && cell.secs === bestSecs;
  const ratio = cell.secs / bestSecs;
  const sub =
    cell.sub ??
    (isBest
      ? isSpock
        ? 'fastest'
        : 'best'
      : `${fmtRatio(ratio)} slower`);
  return `<td class="umatrix-col-cell${isBest ? ' is-best' : ''}${isSpock ? ' is-spock' : ''}">
    <span class="umatrix-cell-val">${esc(fmtTime(cell.secs))}</span>
    <span class="umatrix-cell-sub">${esc(sub)}</span>
  </td>`;
}

function renderMatrixRow(row: CheckerMatrixRow, openSlug?: string, showStla = false, groupMachine?: string): string {
  const open = openSlug === row.slug;
  const stla = row.stla ?? { kind: 'na', label: '—' };
  const ttla = row.ttla ?? { kind: 'na', label: '—' };
  const allCells = [row.spock, stla, row.warpspec, row.manyan, row.everystate, row.tlc, row.quint, ...(showStla ? [ttla] : [])];
  const validSecs = allCells
    .filter((c): c is Extract<MatrixCell, { kind: 'ok' }> => c.kind === 'ok' && !c.excludedFromBest)
    .map((c) => c.secs);
  const bestSecs = validSecs.length > 0 ? Math.min(...validSecs) : 1;

  return `<tr class="umatrix-row${open ? ' is-open' : ''}" id="bench-${esc(row.slug)}" data-bench-slug="${esc(row.slug)}">
    <td class="umatrix-col-name">${rowDisclosure(row.slug, open, `<span class="umatrix-name-stack">
        <span class="umatrix-name">${esc(row.rubric)}</span>
        <span class="umatrix-sub">${esc(row.detail)} · ${esc(row.scale)}</span>
      </span>`)}</td>
    ${renderMatrixCell(row.spock, bestSecs, true)}
    ${showStla ? renderMatrixCell(stla, bestSecs, false) : ''}
    ${renderMatrixCell(row.warpspec, bestSecs, false)}
    ${renderMatrixCell(row.manyan, bestSecs, false)}
    ${renderMatrixCell(row.everystate, bestSecs, false)}
    ${renderMatrixCell(row.tlc, bestSecs, false)}
    ${renderMatrixCell(row.quint, bestSecs, false)}
    ${showStla ? renderMatrixCell(ttla, bestSecs, false) : ''}
  </tr>${renderDrawer({
    slug: row.slug,
    machine: groupMachine ?? (row.stla ? MATRIX.machine : MATRIX.archiveMachine),
    colSpan: showStla ? 9 : 7,
    open,
    summary: row.summary,
    sourcePath: row.specPath,
    sourceLabel: row.specPath.split('/').pop() ?? row.specPath,
    reproduceCmd: row.reproduceCmd,
    telemetry: row.telemetry,
  })}`;
}

function renderCheckerMatrix(openSlug?: string): string {
  const body = MATRIX_GROUPS.map(
    (g) => `<tr class="umatrix-group-row"><th colspan="9"><span>${esc(g.title)}</span></th></tr>${g.rows.map((r) => renderMatrixRow(r, openSlug, true, g.machine)).join('')}`,
  ).join('');

  const hostList = MATRIX.heroPlatforms.map((p) => `${p.machine}`).join(' and ');
  const timeoutLabel = `120-second limit`;

  return `<section class="umatrix-section" id="checkers" data-bench-panel="checkers">
    <div class="umatrix-section-head">
      <h2>Model checkers</h2>
      <p>For the first four models, we show each tool’s fastest verified time from launch to exit.
        Both generated and distinct state counts must match. We ran all eight tools on ${esc(hostList)},
        with the same tool versions on both hosts, and each run used all cores and a ${timeoutLabel}.
        Times are only comparable within one host. Spock ran with a warm compiled-kernel cache; the report store was cleared per run.
        warpspec keeps a persistent compile cache too, so its times are warm in the same way; sTLA+, manyan,
        everystate, TLC and Quint were run with no cache flag and compile or JIT on each launch (ttla has an
        opt-in <code>--cache</code> that was not used).
        The next table isolates the effect of clearing the Spock cache.
        <a class="inline-link" href="${REPO_BLOB}bench/featured/README.md">Method and versions</a> ·
        <a class="inline-link" href="${REPO_BLOB}bench/results/2026-12-31-checkers.json">Raw timings</a></p>
    </div>
    ${scrollTable('Model checker times', `<table class="umatrix-table umatrix-table-checkers">
        <thead>
          <tr>
            <th>Protocol / Scope</th>
            <th class="is-spock">Spock</th>
            <th>sTLA+</th>
            <th>warpspec</th>
            <th>manyan</th>
            <th>everystate</th>
            <th>TLC</th>
            <th>Quint</th>
            <th>ttla</th>
          </tr>
        </thead>
        <tbody>${body}</tbody>
      </table>`)}
    ${renderColdCacheNote()}
  </section>`;
}

function exclusiveOperatorBadge(b: ExclusiveBenchmark): string {
  switch (b.id) {
    case 'guarantees_safety':
    case 'guarantees_ltl':
      return 'guarantees (-+->)';
    case 'exists_var_prophecy':
      return 'exists_var (\\EE)';
    case 'exists_var_hiding_liveness':
      return 'refines ... hiding';
    case 'forall_var_liveness':
      return 'forall_var (\\AA)';
    case 'actors_request_reply':
      return 'actor';
    case 'past_time_monitor':
      return 'once/since';
    case 'ctl_branching_within':
      return 'possibly/within';
    case 'probabilistic_almost_surely':
      return 'almost_surely';
    default:
      return b.operator;
  }
}

function renderExclusiveCompetitorCell(
  entry: ExclusiveSupportEntry,
  tlcEmpirical?: ExclusiveTlcEmpirical,
): string {
  if (entry.status === 'rejected') {
    const tip = tlcEmpirical ? `${tlcEmpirical.error} (exit ${tlcEmpirical.exitCode})` : entry.note;
    const sub = tlcEmpirical ? `exit ${tlcEmpirical.exitCode}` : 'empirical';
    return `<td class="umatrix-col-cell is-err" title="${esc(tip)}">
      <span class="umatrix-cell-err">Rejected</span>
      <span class="umatrix-cell-sub">${esc(sub)}</span>
    </td>`;
  }
  return `<td class="umatrix-col-cell is-na" title="${esc(entry.note)}">
    <span class="umatrix-cell-na">Unsupported</span>
  </td>`;
}

function renderExclusiveDrawer(b: ExclusiveBenchmark, slug: string, open: boolean, machineLine: string): string {
  const specFile = b.specPath.split('/').pop() ?? b.specPath;
  const tlaFile = b.tlcEmpirical?.tlaPath.split('/').pop();

  const facts: Array<{ label: string; value: string; good?: boolean }> = [
    {
      label: `Spock check (median / ${EXCLUSIVES.repeats} runs)`,
      value: `${fmtMs(b.check.medianMs)} (${fmtMs(b.check.minMs)}–${fmtMs(b.check.maxMs)})`,
      good: true,
    },
    {
      label: 'State space',
      value: `${b.check.distinct.toLocaleString('en-US')} distinct · ${b.check.generated.toLocaleString('en-US')} generated · depth ${b.check.depth}`,
    },
    b.prove
      ? {
          label: 'Inductive SMT prove',
          value: `${b.prove.proved}/${b.prove.obligations} proved in ${fmtMs(b.prove.medianMs)}`,
          good: true,
        }
      : b.symbolic
        ? {
            label: 'Bounded SMT (--symbolic)',
            value: `depth ${b.symbolic.depthChecked} ok in ${fmtMs(b.symbolic.medianMs)}`,
            good: true,
          }
        : {
            label: `Operator (${b.rfd})`,
            value: b.operator,
          },
    b.tlcEmpirical
      ? {
          label: 'TLC empirical result',
          value: `Rejected (exit ${b.tlcEmpirical.exitCode} in ${fmtMs(b.tlcEmpirical.wallMs)})`,
        }
      : {
          label: 'Other checkers',
          value: 'Unsupported across TLC, Apalache, Quint, WarpSpec, Everystate',
        },
  ];

  const factsHtml = facts
    .map(
      (f) => `<div class="umatrix-fact">
        <span class="umatrix-fact-k">${esc(f.label)}</span>
        <span class="umatrix-fact-v${f.good ? ' is-good' : ''}">${esc(f.value)}</span>
      </div>`,
    )
    .join('');

  const tlcBox = b.tlcEmpirical
    ? `<div class="umatrix-viz-box">
        <div class="umatrix-viz-head">
          <span class="umatrix-viz-title">Empirical TLC rejection (${esc(b.tlcEmpirical.tlaPath)})</span>
          <span class="umatrix-viz-legend">exit ${esc(String(b.tlcEmpirical.exitCode))} · ${esc(fmtMs(b.tlcEmpirical.wallMs))}</span>
        </div>
        <code class="umatrix-cmd">${esc(b.tlcEmpirical.error)}</code>
        <div class="umatrix-viz-caption">Valid TLA+ syntax checked directly against TLC ${esc(b.tlcEmpirical.tlcVersion)}.</div>
      </div>`
    : '';

  const supportItems: Array<[string, ExclusiveSupportEntry]> = [
    ['Spock', b.support.spock],
    ['TLC', b.support.tlc],
    ['Apalache', b.support.apalache],
    ['Quint', b.support.quint],
    ['WarpSpec', b.support.warpspec],
    ['Everystate', b.support.everystate],
  ];

  const supportBox = `<div class="umatrix-viz-box">
    <div class="umatrix-viz-head">
      <span class="umatrix-viz-title">Checker support breakdown</span>
      <span class="umatrix-viz-legend">${esc(b.rfd)} · ${esc(b.model)}</span>
    </div>
    <div class="umatrix-facts">
      ${supportItems
        .map(
          ([name, entry]) => `<div class="umatrix-fact">
            <span class="umatrix-fact-k">${esc(name)}</span>
            <span class="umatrix-fact-v${entry.supported ? ' is-good' : ''}">${esc(entry.note)}</span>
          </div>`,
        )
        .join('')}
    </div>
  </div>`;

  const vizHtml = tlcBox
    ? `<div class="umatrix-viz-grid is-single">${tlcBox}${supportBox}</div>`
    : `<div class="umatrix-viz-grid is-single">${supportBox}</div>`;

  return `<tr class="umatrix-detail-row" id="detail-${esc(slug)}" data-detail-for="${esc(slug)}"${open ? '' : ' hidden'}>
    <td colspan="7">
      <div class="umatrix-card">
        <div class="umatrix-card-top">
          <p class="umatrix-summary">${esc(b.description)}</p>
          <div class="umatrix-actions">
            <a class="umatrix-btn umatrix-btn-primary" href="${esc(REPO_BLOB + b.specPath)}" target="_blank" rel="noopener">${esc(specFile)} ↗</a>
            ${b.tlcEmpirical && tlaFile ? `<a class="umatrix-btn" href="${esc(REPO_BLOB + b.tlcEmpirical.tlaPath)}" target="_blank" rel="noopener">${esc(tlaFile)} ↗</a>` : ''}
            <button type="button" class="umatrix-btn" data-copy-cmd="${esc(EXCLUSIVES_REPRO_CMD)}">Reproduce</button>
            <button type="button" class="umatrix-btn" data-copy-link="/benchmarks/${esc(slug)}">Copy link</button>
          </div>
        </div>
        <div class="umatrix-facts">${factsHtml}</div>
        ${vizHtml}
        <div class="umatrix-card-foot">
          <span class="umatrix-env">${esc(machineLine)}</span>
          <code class="umatrix-cmd">${esc(EXCLUSIVES_REPRO_CMD)}</code>
        </div>
      </div>
    </td>
  </tr>`;
}

function renderExclusiveRow(b: ExclusiveBenchmark, openSlug: string | undefined, machineLine: string): string {
  const slug = exclusiveSlug(b.id);
  const open = openSlug === slug;
  const opBadge = exclusiveOperatorBadge(b);

  const smtBadges: string[] = [];
  if (b.prove) {
    smtBadges.push(`prove: ${b.prove.proved}/${b.prove.obligations} in ${fmtMs(b.prove.medianMs)}`);
  }
  if (b.symbolic) {
    smtBadges.push(`--symbolic: ${fmtMs(b.symbolic.medianMs)}`);
  }
  const smtHtml = smtBadges
    .map((badge) => `<span class="umatrix-cell-sub">${esc(badge)}</span>`)
    .join('');

  return `<tr class="umatrix-row${open ? ' is-open' : ''}" id="bench-${esc(slug)}" data-bench-slug="${esc(slug)}">
    <td class="umatrix-col-name">${rowDisclosure(slug, open, `<span class="umatrix-badge">${esc(b.rfd)}</span>
      <span class="umatrix-name-stack">
        <span class="umatrix-name">${esc(b.title)}</span>
        <span class="umatrix-sub"><code>${esc(opBadge)}</code> · ${esc(b.model)}</span>
      </span>`)}</td>
    <td class="umatrix-col-cell is-best is-spock" title="${esc(b.support.spock.note)}">
      <span class="umatrix-cell-val">✓ ${esc(fmtMs(b.check.medianMs))}</span>
      <span class="umatrix-cell-sub">${esc(b.check.distinct.toLocaleString('en-US'))} distinct states</span>
      ${smtHtml}
    </td>
    ${renderExclusiveCompetitorCell(b.support.tlc, b.tlcEmpirical)}
    ${renderExclusiveCompetitorCell(b.support.apalache)}
    ${renderExclusiveCompetitorCell(b.support.quint)}
    ${renderExclusiveCompetitorCell(b.support.warpspec)}
    ${renderExclusiveCompetitorCell(b.support.everystate)}
  </tr>${renderExclusiveDrawer(b, slug, open, machineLine)}`;
}

function renderExclusivesSection(openSlug?: string): string {
  const ramGb = Math.round(EXCLUSIVES.machine.ramBytes / 1024 ** 3);
  const machineLine = `${EXCLUSIVES.spockVersion} · ${EXCLUSIVES.machine.cpu} (${EXCLUSIVES.machine.cpus} cores, ${ramGb} GB RAM)`;

  const tlcRejected = EXCLUSIVE_BENCHMARKS.filter((b) => b.tlcEmpirical?.tested);
  const beyondTla = EXCLUSIVE_BENCHMARKS.filter((b) => !b.tlcEmpirical?.tested);

  const groups: Array<{ title: string; rows: readonly ExclusiveBenchmark[] }> = [
    {
      title: 'Valid TLA+ operators empirically rejected by TLC (-+->, \\EE, \\AA)',
      rows: tlcRejected,
    },
    {
      title: 'Native operators beyond TLA+ (actors, past-time LTL, CTL/within, MDP probability)',
      rows: beyondTla,
    },
  ].filter((g) => g.rows.length > 0);

  const body = groups
    .map(
      (g) =>
        `<tr class="umatrix-group-row"><th colspan="7"><span>${esc(g.title)}</span></th></tr>` +
        g.rows.map((b) => renderExclusiveRow(b, openSlug, machineLine)).join(''),
    )
    .join('');

  return `<section class="umatrix-section" id="exclusives" data-bench-panel="exclusives">
    <div class="umatrix-section-head">
      <h2>Beyond TLC: Operators Other Checkers Refuse</h2>
      <p>9 Spock-exclusive benchmarks: valid TLA+ operators TLC empirically rejects (<code>-+-&gt;</code>, <code>\\EE</code>, <code>\\AA</code>) plus typed actors, past-time LTL, CTL branching/<code>within(k)</code>, and qualitative MDP probability. Click any row for empirical TLC errors, SMT timings, and repro commands.</p>
    </div>
    ${scrollTable('Operators other checkers refuse', `<table class="umatrix-table umatrix-table-checkers">
        <thead>
          <tr>
            <th>Benchmark / Operator</th>
            <th class="is-spock">Spock</th>
            <th>TLC</th>
            <th>Apalache</th>
            <th>Quint</th>
            <th>WarpSpec</th>
            <th>Everystate</th>
          </tr>
        </thead>
        <tbody>${body}</tbody>
      </table>`)}
    <div class="umatrix-card-foot">
      <span class="umatrix-env">${esc(machineLine)} · TLC ${esc(EXCLUSIVES.tlcVersion)} · median of ${EXCLUSIVES.repeats} runs</span>
      <code class="umatrix-cmd">${esc(EXCLUSIVES_REPRO_CMD)}</code>
    </div>
  </section>`;
}

function renderProofsSection(openSlug?: string): string {
  const body = PROOF_ROWS.map((r) => renderMatrixRow(r, openSlug)).join('');
  return `<section class="umatrix-section" id="proofs" data-bench-panel="proofs">
    <div class="umatrix-section-head">
      <h2>Unbounded inductive proofs</h2>
      <p>All-N safety proofs discharged automatically by <code>spock prove</code> with content-addressed VC caching.</p>
    </div>
    ${scrollTable('Unbounded proof times', `<table class="umatrix-table umatrix-table-checkers">
        <thead>
          <tr>
            <th>Protocol / VCs</th>
            <th class="is-spock">Spock</th>
            <th>warpspec</th>
            <th>manyan</th>
            <th>everystate</th>
            <th>TLC</th>
            <th>Quint</th>
          </tr>
        </thead>
        <tbody>${body}</tbody>
      </table>`)}
  </section>`;
}

function renderNumericSection(openSlug?: string): string {
  const groups = new Map<string, NumericBenchRow[]>();
  for (const row of NUMERIC_ROWS) {
    const list = groups.get(row.group) ?? [];
    list.push(row);
    groups.set(row.group, list);
  }

  const body = [...groups.entries()]
    .map(
      ([title, rows]) =>
        `<tr class="umatrix-group-row"><th colspan="5"><span>${esc(title)}</span></th></tr>` +
        rows
          .map((r) => {
            const open = openSlug === r.slug;
            return `<tr class="umatrix-row${open ? ' is-open' : ''}" id="bench-${esc(r.slug)}" data-bench-slug="${esc(r.slug)}">
              <td class="umatrix-col-name">${rowDisclosure(r.slug, open, `<span class="umatrix-name-stack">
                  <span class="umatrix-name">${esc(r.name)}</span>
                  <span class="umatrix-sub">${esc(r.detail)}</span>
                </span>`)}</td>
              <td class="umatrix-col-num"><span class="umatrix-plain">${esc(r.scale)}</span></td>
              <td class="umatrix-col-cell is-best is-spock">
                <span class="umatrix-cell-val">${esc(r.spockVal)}</span>
                ${r.spockSub ? `<span class="umatrix-cell-sub">${esc(r.spockSub)}</span>` : ''}
              </td>
              <td class="umatrix-col-cell">
                <span class="umatrix-cell-val">${esc(r.baselineVal)}</span>
                <span class="umatrix-cell-sub">${esc(r.baselineName)}</span>
              </td>
              <td class="umatrix-col-metric">
                <span class="umatrix-delta is-good">${esc(r.speedup)}</span>
                <span class="umatrix-pair">vs ${esc(r.baselineName)}</span>
              </td>
            </tr>${renderDrawer({
              slug: r.slug,
              colSpan: 5,
              open,
              summary: r.summary,
              sourcePath: r.sourcePath,
              sourceLabel: r.sourcePath.split('/').pop() ?? r.sourcePath,
              reproduceCmd: r.reproduceCmd,
              telemetry: r.telemetry,
            })}`;
          })
          .join(''),
    )
    .join('');

  return `<section class="umatrix-section" id="numeric" data-bench-panel="numeric">
    <div class="umatrix-section-head">
      <h2>Numeric, SMT &amp; Metal GPU verification</h2>
      <p>Exact Rational BFS, unbounded LIRA proofs vs. Dafny, IEEE-754 f32 vs. CBMC, and bit-packed Metal GPU search.</p>
    </div>
    ${scrollTable('Numeric and GPU verification times', `<table class="umatrix-table">
        <thead>
          <tr>
            <th>Workload</th>
            <th class="is-num">States / Scope</th>
            <th class="is-spock">Spock</th>
            <th>Baseline</th>
            <th>Speedup</th>
          </tr>
        </thead>
        <tbody>${body}</tbody>
      </table>`)}
  </section>`;
}

export function benchmarksPage(openSlug?: string): string {
  const effectiveOpen = openSlug && isKnownBenchmarkSlug(openSlug) ? openSlug : undefined;

  const head = pageHead({
    id: 'bench-title',
    title: 'Benchmarks',
    lede: `Compare Spock v${esc(MATRIX.version)} with sTLA+, warpspec, manyan, everystate, TLC, Quint and ttla on four protocols. Open a row to see what each tool checked and how to reproduce the run.`,
  });

  const tabs = pillBar({
    ariaLabel: 'Benchmark category',
    items: [
      { label: 'All', active: true, dataAttr: 'data-bench-tab="all"' },
      { label: 'Model Checkers', dataAttr: 'data-bench-tab="checkers"' },
      { label: '158-Spec Arena', dataAttr: 'data-bench-tab="arena"' },
      { label: 'Beyond TLC', dataAttr: 'data-bench-tab="exclusives"' },
      { label: 'Unbounded Proofs', dataAttr: 'data-bench-tab="proofs"' },
      { label: 'Numeric & GPU', dataAttr: 'data-bench-tab="numeric"' },
    ],
  });

  const body = pageBand(
    `${head}
    ${tabs}
    ${renderCheckerMatrix(effectiveOpen)}
    ${renderArenaTable(effectiveOpen)}
    ${renderExclusivesSection(effectiveOpen)}
    ${renderProofsSection(effectiveOpen)}
    ${renderNumericSection(effectiveOpen)}`,
    { className: 'umatrix-page', attrs: 'data-benchmarks-root="1"' },
  );

  return pageShell({
    active: 'benchmarks',
    title: effectiveOpen ? `Benchmarks · ${effectiveOpen} — spock` : 'Benchmarks — spock',
    ogUrl: effectiveOpen
      ? `https://spocklang.dev/benchmarks/${effectiveOpen}`
      : 'https://spocklang.dev/benchmarks',
    description:
      `Model checking benchmarks for Spock v${MATRIX.version}, sTLA+, warpspec, manyan, everystate, TLC, Quint and ttla, plus earlier Metal GPU and 158-spec arena results.`,
    body,
  });
}
