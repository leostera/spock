/**
 * Shared AlloyKit-inspired page layout & UI components for spocklang.dev.
 *
 * Every page imports these primitives (plus `pageShell`, `topbar`, `siteFooter` from `./ui.ts`)
 * so container widths, vertical rhythm, page headers, pill toolbars, stat strips, and tables
 * stay 100% consistent across all routes.
 */

import { esc } from './html.ts';

/** Canonical top-level AlloyKit-style page band wrapping `.container` with consistent vertical rhythm. */
export function pageBand(
  content: string,
  opts?: { readonly className?: string; readonly attrs?: string; readonly id?: string },
): string {
  const cls = ['page-band', opts?.className].filter(Boolean).join(' ');
  const idAttr = opts?.id ? ` id="${esc(opts.id)}"` : '';
  const extra = opts?.attrs ? ` ${opts.attrs}` : '';
  return `<section class="${cls}"${idAttr}${extra}>
  <div class="container">
    ${content}
  </div>
</section>`;
}

/** Canonical centered AlloyKit-style page head (kicker + display h1 + concise lede). */
export function pageHead(opts: {
  readonly id: string;
  readonly title: string;
  readonly lede: string;
  readonly kicker?: string;
}): string {
  const kickerHtml = opts.kicker ? `<div class="bh-kicker">${esc(opts.kicker)}</div>\n  ` : '';
  return `<header class="benchmarks-page-head">
  ${kickerHtml}<h1 id="${esc(opts.id)}">${esc(opts.title)}</h1>
  <p>${opts.lede}</p>
</header>`;
}

export interface PillItem {
  readonly label: string;
  readonly active?: boolean;
  readonly href?: string;
  readonly dataAttr?: string;
}

/** Canonical centered segmented pill bar (used by /benchmarks, /bughunt, /compare). */
export function pillBar(opts: {
  readonly ariaLabel: string;
  readonly items: readonly PillItem[];
  readonly kind?: 'tabs' | 'nav';
}): string {
  const isNav = opts.kind === 'nav';
  const roleAttr = isNav ? '' : ' role="tablist"';
  const inner = opts.items
    .map((item) => {
      const selected = item.active ? 'true' : 'false';
      if (item.href) {
        const cur = item.active ? ' aria-current="page"' : '';
        return `<a class="umatrix-seg-btn${item.active ? ' is-active' : ''}" href="${esc(item.href)}"${cur}>${esc(item.label)}</a>`;
      }
      const attr = item.dataAttr ? ` ${item.dataAttr}` : '';
      return `<button type="button" class="umatrix-seg-btn" role="tab" aria-selected="${selected}"${attr}>${esc(item.label)}</button>`;
    })
    .join('\n    ');

  return `<div class="umatrix-toolbar">
  <div class="umatrix-seg"${roleAttr} aria-label="${esc(opts.ariaLabel)}">
    ${inner}
  </div>
</div>`;
}

export interface StatItem {
  readonly value: string;
  readonly label: string;
  readonly tone?: 'default' | 'teal' | 'crit';
}

/** Canonical 4-column KPI / stat summary strip. */
export function statStrip(items: readonly StatItem[]): string {
  const cells = items
    .map((s) => {
      const cls = s.tone === 'teal' ? ' is-teal' : s.tone === 'crit' ? ' is-crit' : '';
      return `<div class="bh-stat">
    <span class="bh-stat-v${cls}">${esc(s.value)}</span>
    <span class="bh-stat-k">${esc(s.label)}</span>
  </div>`;
    })
    .join('\n  ');
  return `<div class="bh-stats-grid">\n  ${cells}\n</div>`;
}
