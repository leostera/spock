/**
 * HTML renderer for `/changelog` (index) and `/changelog/:slug` (clean editorial release posts).
 * Uses shared layout/components from `../ui.ts` so column width, typography, header, and footer
 * match the rest of spocklang.dev identically.
 */
import { esc } from '../html.ts';
import {
  byline,
  callout,
  codeBlock,
  column,
  dataTable,
  dateEl,
  inline,
  pageHero,
  pageShell,
  REPO,
  sectionBand,
  versionEl,
} from '../ui.ts';
import type { PostBlock, PostSection, ReleasePost } from './types.ts';

function renderBlock(block: PostBlock): string {
  switch (block.kind) {
    case 'p':
      return `<p class="cl-p">${inline(block.text)}</p>`;
    case 'bullets':
      return `<ul class="cl-items">
        ${block.items.map((item) => `<li>${inline(item)}</li>`).join('\n        ')}
      </ul>`;
    case 'code':
      return codeBlock({
        code: block.code,
        lang: block.lang,
        captionHtml: block.caption ? inline(block.caption) : undefined,
      });
    case 'table':
      return dataTable({
        headers: block.headers,
        rows: block.rows,
        caption: block.caption,
        numericCols: block.numericCols,
        breakout: true,
      });
    case 'viz':
      return `<figure class="cl-viz-fig col-breakout" data-viz="${esc(block.viz)}">
        <div class="cl-viz-card">
          <div class="cl-viz-stage">
            <canvas role="img" aria-label="Animated state graph showing 12 states across val and retries collapsing into 3 states when retries is outside the invariant's cone of influence"></canvas>
          </div>
        </div>
        ${block.caption ? `<figcaption class="cl-table-cap">${esc(block.caption)}</figcaption>` : ''}
      </figure>`;
    case 'callout':
      return callout(block.title, inline(block.text));
    case 'links':
      return `<p class="cl-group-links">${block.items
        .map((l) => `<a class="inline-link" href="${esc(l.href)}">${esc(l.label)}</a>`)
        .join(' · ')}</p>`;
  }
}

function renderSection(sec: PostSection): string {
  return `<section class="cl-post-sec" id="${esc(sec.id)}" aria-labelledby="sec-${esc(sec.id)}">
    <h2 id="sec-${esc(sec.id)}">${esc(sec.heading)}</h2>
    ${sec.blocks.map(renderBlock).join('\n    ')}
  </section>`;
}

export function changelogIndex(posts: readonly ReleasePost[]): string {
  const rows = posts
    .map(
      (p) => `<article class="cl-index-row" id="${esc(p.slug)}" aria-labelledby="idx-${esc(p.slug)}">
        ${byline([dateEl(p.date, p.dateLabel), versionEl(p.tag)])}
        <h2 id="idx-${esc(p.slug)}"><a href="/changelog/${esc(p.slug)}">${esc(p.title)}</a></h2>
        <p class="cl-summary">${esc(p.summary)}</p>
      </article>`,
    )
    .join('\n\n');

  return pageShell({
    active: 'changelog',
    title: 'Changelog — spock',
    ogUrl: 'https://spocklang.dev/changelog',
    description: 'Release announcements for Spock.',
    body: [
      pageHero({
        id: 'changelog-title',
        title: 'Changelog',
        col: 'prose',
        ledeHtml: `Release announcements for Spock. Full commit history and binary archives live on <a class="inline-link" href="${REPO}/releases">GitHub Releases</a>.`,
      }),
      sectionBand({
        label: 'Release posts',
        col: 'prose',
        content: `<div class="cl-index-list">\n${rows}\n</div>`,
      }),
    ].join('\n\n'),
  });
}

export function changelogPost(
  post: ReleasePost,
  _older: ReleasePost | undefined,
  _newer: ReleasePost | undefined,
): string {
  const introHtml = post.intro.map((p) => `<p class="cl-p">${inline(p)}</p>`).join('\n        ');

  const installHtml = post.installCmd
    ? `<div class="cl-upgrade">
          <code>$ ${esc(post.installCmd)}</code>
          <button type="button" class="paper-btn" data-copy="${esc(post.installCmd)}" data-toast="Copied install command">copy</button>
        </div>`
    : '';

  const releaseNotesLine = post.prevTag
    ? `<p class="cl-p">You can also read the full commit list in the <a class="inline-link" href="${REPO}/compare/${esc(post.prevTag)}...${esc(post.tag)}">${esc(post.tag)} diff</a> or download prebuilt binaries from the <a class="inline-link" href="${REPO}/releases/tag/${esc(post.tag)}">GitHub release</a>.</p>`
    : '';

  const toc =
    post.sections.length > 1
      ? `<section class="cl-toc" aria-labelledby="toc-heading">
        <h2 id="toc-heading">What’s in ${esc(post.version)}</h2>
        <ul>
          ${post.sections.map((s) => `<li><a class="inline-link" href="#${esc(s.id)}">${esc(s.heading)}</a></li>`).join('\n          ')}
        </ul>
      </section>`
      : '';

  const hasViz = post.sections.some((s) => s.blocks.some((b) => b.kind === 'viz'));

  return pageShell({
    active: 'changelog',
    title: `${post.title} — spock`,
    ogTitle: post.title,
    ogType: 'article',
    ogUrl: `https://spocklang.dev/changelog/${post.slug}`,
    ogImage: post.ogImage,
    description: post.summary,
    extraScripts: hasViz ? ['/changelog-viz.js'] : undefined,
    body: `<article class="cl-post" aria-labelledby="post-title">
  ${pageHero({
    id: 'post-title',
    title: post.title,
    col: 'prose',
    borderless: true,
    bylineHtml: byline([dateEl(post.date, post.dateLabel), `Spock ${esc(post.version)}`]),
  })}

  <div class="cl-post-content">
    ${column(
      `${introHtml}\n${installHtml}\n${releaseNotesLine}\n${toc}\n<div class="cl-post-body">\n${post.sections.map(renderSection).join('\n\n')}\n</div>`,
      'prose',
    )}
  </div>
</article>`,
  });
}

export function changelogNotFound(pathname: string): string {
  return pageShell({
    active: 'changelog',
    title: 'Release not found — spock',
    ogUrl: `https://spocklang.dev${pathname}`,
    description: 'That Spock release post does not exist.',
    body: pageHero({
      id: 'not-found-title',
      title: 'Release not found',
      col: 'prose',
      ledeHtml: `There is no release post at <code>${esc(pathname)}</code>. Browse published releases on the <a class="inline-link" href="/changelog">changelog</a>.`,
    }),
  });
}
