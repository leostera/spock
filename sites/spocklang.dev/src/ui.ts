/**
 * Shared layout shell and reusable UI components for spocklang.dev.
 *
 * Single source of truth for:
 *  - page chrome (<head>, sticky topbar, primary nav, footer, toast)
 *  - column widths ('wide' = 1160px, 'prose' = 800px, plus .col-breakout)
 *  - editorial primitives (pageHero, sectionBand, byline, date, version, card, codeBlock, dataTable, callout)
 *
 * Strict-CSP safe: zero inline scripts or style attributes.
 */
import { esc } from './html.ts';
import { type CodeLang, highlight } from './highlight.ts';
import { EXAMPLES_VERSION } from './preview.ts';
import { paintTerminal } from './sessions.ts';

export const REPO = 'https://github.com/leostera/spock';
export const LATEST_CHANGELOG_PATH = `/changelog/v${EXAMPLES_VERSION.replace(/\.0$/, '')}`;
/** Default social card: the latest release's Open Graph image. */
export const DEFAULT_OG_IMAGE = `https://spocklang.dev/og/${LATEST_CHANGELOG_PATH.split('/').pop()}.png`;
/** Cache-busting revision for /site.css, /site.js, and /changelog-viz.js. */
export const ASSET_REV = '20270102c';

export type NavSection =
  | 'home'
  | 'learn'
  | 'features'
  | 'research'
  | 'benchmarks'
  | 'changelog';

export type ColumnWidth = 'wide' | 'prose';

const PRIMARY_NAV: readonly { readonly id: NavSection | 'try'; readonly href: string; readonly label: string }[] = [
  { id: 'try', href: '/try', label: 'Playground' },
  { id: 'learn', href: '/learn', label: 'Learn' },
  { id: 'features', href: '/features', label: 'Features' },
  { id: 'research', href: '/research', label: 'Research' },
  { id: 'benchmarks', href: '/benchmarks', label: 'Benchmarks' },
  { id: 'changelog', href: '/changelog', label: 'Changelog' },
];

export function paintSpock(text: string): string {
  return highlight(text, 'spock');
}

/** Render safe inline prose (`code`, [label](href), **bold**, *italic*), escaping raw HTML. */
export function inline(text: string): string {
  const slots: string[] = [];
  const stash = (html: string): string => {
    const idx = slots.length;
    slots.push(html);
    return `\u0000SLOT${idx}\u0000`;
  };
  const withCode = text.replace(/`([^`]+)`/g, (_m, inner: string) => stash(`<code>${esc(inner)}</code>`));
  const withLinks = withCode.replace(
    /\[([^\]]+)\]\(((?:https:\/\/|\/)[^)\s]+)\)/g,
    (_m, label: string, href: string) => stash(`<a class="inline-link" href="${esc(href)}">${esc(label)}</a>`),
  );
  const formatted = esc(withLinks)
    .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>')
    .replace(/\*([^*]+)\*/g, '<em>$1</em>');
  return formatted.replace(/\u0000SLOT(\d+)\u0000/g, (_m, idx: string) => slots[Number(idx)] ?? '');
}

/** Single column wrapper: 'wide' (1160px) or 'prose' (800px). */
export function column(content: string, width: ColumnWidth = 'wide'): string {
  const cls = width === 'prose' ? 'container col-prose' : 'container';
  return `<div class="${cls}">\n${content}\n</div>`;
}

/** Canonical date element. */
export function dateEl(iso: string, label?: string): string {
  return `<time class="ui-date" datetime="${esc(iso)}">${esc(label ?? iso)}</time>`;
}

/** Canonical version tag (plain or linked). */
export function versionEl(version: string, href?: string): string {
  const text = version.startsWith('v') ? version : `v${version}`;
  if (href) return `<a class="ui-version" href="${esc(href)}">${esc(text)}</a>`;
  return `<span class="ui-version">${esc(text)}</span>`;
}

/** Canonical editorial metadata line (e.g. `Dec. 11, 2026 · Spock 0.16.0`). */
export function byline(parts: readonly string[]): string {
  return `<p class="ui-byline">${parts.join(' <span aria-hidden="true">·</span> ')}</p>`;
}

/** Canonical subpage hero header. */
export function pageHero(opts: {
  id: string;
  title: string;
  ledeHtml?: string;
  col?: ColumnWidth;
  bylineHtml?: string;
  subnavHtml?: string;
  extraHtml?: string;
  borderless?: boolean;
}): string {
  const inner = [
    opts.subnavHtml ?? '',
    `<h1 id="${esc(opts.id)}">${esc(opts.title)}</h1>`,
    opts.bylineHtml ?? '',
    opts.ledeHtml ? `<p class="subpage-lede">${opts.ledeHtml}</p>` : '',
    opts.extraHtml ?? '',
  ]
    .filter(Boolean)
    .join('\n    ');
  const cls = opts.borderless ? 'subpage-hero subpage-hero-plain' : 'subpage-hero';
  return `<section class="${cls}" aria-labelledby="${esc(opts.id)}">
  ${column(inner, opts.col ?? 'wide')}
</section>`;
}

/** Canonical section band. */
export function sectionBand(opts: {
  id?: string;
  labelledBy?: string;
  label?: string;
  tinted?: boolean;
  col?: ColumnWidth;
  content: string;
}): string {
  const attrs = [
    `class="subpage-band${opts.tinted ? ' subpage-band-tinted' : ''}"`,
    opts.id ? `id="${esc(opts.id)}"` : '',
    opts.labelledBy ? `aria-labelledby="${esc(opts.labelledBy)}"` : '',
    opts.label ? `aria-label="${esc(opts.label)}"` : '',
  ]
    .filter(Boolean)
    .join(' ');
  return `<section ${attrs}>
  ${column(opts.content, opts.col ?? 'wide')}
</section>`;
}

/** Canonical surface card (static or linked). */
export function card(opts: { content: string; href?: string; className?: string }): string {
  const cls = ['ui-card', opts.className].filter(Boolean).join(' ');
  if (opts.href) {
    return `<a class="${cls} ui-card-link" href="${esc(opts.href)}">${opts.content}</a>`;
  }
  return `<div class="${cls}">${opts.content}</div>`;
}

/** Canonical syntax-highlighted code frame. */
export function codeBlock(opts: {
  code: string;
  lang: CodeLang;
  captionHtml?: string;
}): string {
  const painted = opts.lang === 'terminal' ? paintTerminal(opts.code) : highlight(opts.code, opts.lang);
  const cls = opts.lang === 'terminal' ? 'cl-code cl-code-term' : 'cl-code';
  const head = opts.captionHtml
    ? `<figcaption class="cl-code-bar"><span>${opts.captionHtml}</span><span class="cl-code-lang">${esc(opts.lang)}</span></figcaption>`
    : '';
  return `<figure class="${cls}">
  ${head}
  <pre tabindex="0"><code>${painted}</code></pre>
</figure>`;
}

/** Canonical data table wrapped in a rounded card (optionally breaking out of a prose column). */
export function dataTable(opts: {
  headers: readonly string[];
  rows: readonly (readonly string[])[];
  caption?: string;
  numericCols?: readonly number[];
  breakout?: boolean;
}): string {
  const numSet = new Set(opts.numericCols ?? []);
  const head = opts.headers
    .map((h, i) => `<th scope="col"${numSet.has(i) ? ' class="cl-num"' : ''}>${esc(h)}</th>`)
    .join('');
  const body = opts.rows
    .map(
      (row) =>
        `<tr>${row
          .map((cell, i) =>
            i === 0
              ? `<th scope="row">${esc(cell)}</th>`
              : `<td${numSet.has(i) ? ' class="cl-num"' : ''}>${esc(cell)}</td>`,
          )
          .join('')}</tr>`,
    )
    .join('\n          ');
  const cap = opts.caption ? `<figcaption class="cl-table-cap">${esc(opts.caption)}</figcaption>` : '';
  return `<figure class="cl-table-fig${opts.breakout ? ' col-breakout' : ''}">
  <div class="table-card cl-table-wrap">
    <table class="cl-table">
      <thead><tr>${head}</tr></thead>
      <tbody>
        ${body}
      </tbody>
    </table>
  </div>
  ${cap}
</figure>`;
}

/** Canonical teal-accented editorial callout. */
export function callout(title: string, bodyHtml: string): string {
  return `<aside class="cl-callout">
  <p class="cl-callout-title">${esc(title)}</p>
  <p class="cl-callout-body">${bodyHtml}</p>
</aside>`;
}

/** Canonical sticky topbar shared by every site page (including /try and /book). */
export function topbar(active: NavSection | 'try'): string {
  const links = PRIMARY_NAV.map((item) => {
    const current = item.id === active ? ' aria-current="page"' : '';
    return `<a href="${item.href}"${current}>${esc(item.label)}</a>`;
  }).join('\n      ');
  return `<header class="topbar">
  <div class="container topbar-inner">
    <a class="wordmark" href="/">
      <img class="mark-sm" src="/spock.svg" width="28" height="28" alt="">
      <span>spock</span>
    </a>
    <button class="nav-toggle" type="button" aria-expanded="false" aria-controls="primary-nav" hidden>Menu</button>
    <nav class="topnav" id="primary-nav" aria-label="Primary">
      ${links}
      <a class="topnav-github" href="${REPO}" aria-label="spock on GitHub" title="spock on GitHub"><img src="/github.svg" width="20" height="20" alt=""></a>
    </nav>
  </div>
</header>`;
}

/** Canonical site footer shared by every site page. */
export function siteFooter(): string {
  return `<footer class="site-footer">
  <div class="container footer-inner">
    <p>made with &lt;3 by <a href="https://github.com/leostera">@leostera</a> at <a href="https://cloudflare.com">@cloudflare</a> · ${versionEl(EXAMPLES_VERSION, LATEST_CHANGELOG_PATH)}</p>
    <p class="footer-links">
      <a href="${REPO}">GitHub</a>
      <a href="https://www.npmjs.com/package/spock-cli">npm</a>
      <a href="https://crates.io/crates/spock-cli">crates.io</a>
      <a href="/learn">Learn</a>
      <a href="/features">Features</a>
      <a href="/compare">Compare</a>
      <a href="/research">Research</a>
      <a href="/benchmarks">Benchmarks</a>
      <a href="/changelog">Changelog</a>
      <a href="/book">The Little Checker</a>
      <a href="/paper.pdf">Paper</a>
      <a href="/typed-tla.pdf">Typed TLA</a>
      <a href="/try">Playground</a>
      <a href="/install">Install</a>
    </p>
  </div>
</footer>`;
}

/** Full HTML document shell shared by every non-playground, non-book page. */
export function pageShell(opts: {
  active: NavSection;
  title: string;
  description: string;
  ogTitle?: string;
  ogDescription?: string;
  ogType?: 'website' | 'article';
  ogUrl: string;
  ogImage?: string;
  extraScripts?: readonly string[];
  body: string;
  wrapMain?: boolean;
}): string {
  const scripts = (opts.extraScripts ?? [])
    .map((src) => `\n<script src="${esc(src)}?v=${ASSET_REV}" defer></script>`)
    .join('');
  const ogTitle = esc(opts.ogTitle ?? opts.title);
  const ogDesc = esc(opts.ogDescription ?? opts.description);
  const ogImage = opts.ogImage ?? DEFAULT_OG_IMAGE;
  const ogImageTags = ogImage
    ? `\n<meta property="og:image" content="${esc(ogImage)}">\n<meta property="og:image:width" content="1200">\n<meta property="og:image:height" content="630">\n<meta name="twitter:card" content="summary_large_image">\n<meta name="twitter:title" content="${ogTitle}">\n<meta name="twitter:description" content="${ogDesc}">\n<meta name="twitter:image" content="${esc(ogImage)}">`
    : `\n<meta name="twitter:card" content="summary">\n<meta name="twitter:title" content="${ogTitle}">\n<meta name="twitter:description" content="${ogDesc}">`;
  const main = opts.wrapMain === false ? opts.body : `<main class="subpage">\n${opts.body}\n</main>`;
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#f6f9fa" media="(prefers-color-scheme: light)">
<meta name="theme-color" content="#0a171b" media="(prefers-color-scheme: dark)">
<meta name="description" content="${esc(opts.description)}">
<meta property="og:title" content="${ogTitle}">
<meta property="og:description" content="${ogDesc}">
<meta property="og:type" content="${opts.ogType ?? 'website'}">
<meta property="og:url" content="${esc(opts.ogUrl)}">${ogImageTags}
<link rel="canonical" href="${esc(opts.ogUrl)}">
<link rel="icon" type="image/svg+xml" href="/favicon.svg">
<link rel="preload" href="/fonts/bricolage.woff2" as="font" type="font/woff2" crossorigin>
<link rel="stylesheet" href="/site.css?v=${ASSET_REV}">
<script src="/site.js?v=${ASSET_REV}" defer></script>${scripts}
<title>${esc(opts.title)}</title>
</head>
<body>
${topbar(opts.active)}

${main}

${siteFooter()}

<div class="live-toast" role="status" aria-live="polite" hidden></div>
</body>
</html>
`;
}
