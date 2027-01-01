/**
 * Bare e-reader HTML renderer for *The Little Checker* (`/book` and `/book/:slug`).
 *
 * Pure rhetorical Socratic Q&A in the spirit of *The Little Schemer* and *The Little Erlanger*:
 * open a chapter and read straight through on warm paper, with zero quiz gates or UI chrome.
 * Strict-CSP safe (no inline scripts or styles).
 */
import { esc } from '../html.ts';
import { paint } from '../sessions.ts';
import { ASSET_REV, topbar } from '../ui.ts';
import { CHAPTERS } from './chapters/index.ts';
import type { Block, Chapter, CodeBlock, QaFrame } from './types.ts';

/**
 * Render safe inline prose formatting: `` `code` ``, `**bold**`, and `*italic*`.
 * Stashes backtick spans as placeholders first so `*` inside code stays literal while
 * `**bold around `code`**` still renders cleanly.
 */
export function inline(text: string): string {
  const codes: string[] = [];
  const stashed = text.replace(/`([^`]+)`/g, (_m, inner: string) => {
    const idx = codes.length;
    codes.push(`<code>${esc(inner)}</code>`);
    return `\u0000CODE${idx}\u0000`;
  });
  const formatted = esc(stashed)
    .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>')
    .replace(/\*([^*]+)\*/g, '<em>$1</em>');
  return formatted.replace(/\u0000CODE(\d+)\u0000/g, (_m, idx: string) => codes[Number(idx)] ?? '');
}

function paragraphs(lines: readonly string[]): string {
  return lines.map((line) => `<p>${inline(line)}</p>`).join('\n');
}

function codeBlock(block: CodeBlock): string {
  return `<figure class="code-box ${block.look}">
  <pre><code>${paint(block.text, block.look)}</code></pre>
</figure>`;
}

function shell(opts: {
  title: string;
  description: string;
  bodyClass: string;
  body: string;
  canonicalPath: string;
  prevHref?: string;
  nextHref?: string;
}): string {
  const attrs = [
    `class="${opts.bodyClass}"`,
    opts.prevHref ? `data-prev-href="${esc(opts.prevHref)}"` : '',
    opts.nextHref ? `data-next-href="${esc(opts.nextHref)}"` : '',
  ]
    .filter(Boolean)
    .join(' ');

  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#fbf8f4" media="(prefers-color-scheme: light)">
<meta name="theme-color" content="#141719" media="(prefers-color-scheme: dark)">
<meta name="description" content="${esc(opts.description)}">
<meta property="og:title" content="${esc(opts.title)}">
<meta property="og:description" content="${esc(opts.description)}">
<meta property="og:url" content="https://spocklang.dev${esc(opts.canonicalPath)}">
<meta property="og:image" content="https://spocklang.dev/og/v0.22.png">
<meta name="twitter:card" content="summary_large_image">
<link rel="canonical" href="https://spocklang.dev${esc(opts.canonicalPath)}">
<link rel="icon" type="image/svg+xml" href="/favicon.svg">
<link rel="preload" href="/fonts/bricolage.woff2" as="font" type="font/woff2" crossorigin>
<link rel="stylesheet" href="/site.css?v=${ASSET_REV}">
<script src="/site.js?v=${ASSET_REV}" defer></script>
<link rel="stylesheet" href="/book.css?v=${ASSET_REV}">
<script src="/book.js" defer></script>
<title>${esc(opts.title)}</title>
</head>
<body ${attrs}>
${topbar('learn')}
<div class="draft-ribbon"><span>DRAFT</span></div>
<main class="book">
${opts.body}
</main>
</body>
</html>`;
}

function renderQa(frame: QaFrame): string {
  return `<section class="qa" id="${esc(frame.id)}">
  <div class="q">
    ${paragraphs(frame.q)}
    ${frame.qCode ? codeBlock(frame.qCode) : ''}
  </div>
  <div class="a">
    ${paragraphs(frame.a)}
    ${frame.aCode ? codeBlock(frame.aCode) : ''}
  </div>
</section>`;
}

function renderBlock(block: Block): string {
  if (block.kind === 'qa') return renderQa(block);
  if (block.kind === 'law') {
    return `<section class="law" aria-label="${esc(block.title)}">
  <h2>${esc(block.title)}</h2>
  ${paragraphs(block.body)}
</section>`;
  }
  if (block.kind === 'rule') {
    return `<section class="rule" aria-label="${esc(block.title)}">
  <h3>${esc(block.title)}</h3>
  ${paragraphs(block.body)}
</section>`;
  }
  if (block.kind === 'example') {
    const path = esc(block.filename);
    const commands = block.checks.map(({ model }) => `spock check ${block.filename} --model ${model} --ignore-expect`);
    return `<section class="interlude">
  <p>With Spock 0.22.0, use raw actual-outcome reports for these teaching checks, rather than grading the model's regression expectation. Run from the repository root against <a href="https://github.com/leostera/spock/blob/v0.22.0/${path}"><code>${path}</code></a>:</p>
  ${codeBlock({ look: 'terminal', text: commands.join('\n') })}
</section>`;
  }
  return `<section class="interlude">
  <h2>${esc(block.heading)}</h2>
  ${block.note ? `<p>${inline(block.note)}</p>` : ''}
  ${block.reserve ? `<div class="reserve"><p>${esc(block.reserve)}</p></div>` : ''}
</section>`;
}

export function bookChapter(chapter: Chapter): string {
  const idx = CHAPTERS.findIndex((c) => c.slug === chapter.slug);
  const prev = idx > 0 ? CHAPTERS[idx - 1] : undefined;
  const next = idx >= 0 && idx + 1 < CHAPTERS.length ? CHAPTERS[idx + 1] : undefined;

  const prevLink = prev
    ? `<a href="/book/${prev.slug}">← ${prev.number}. ${esc(prev.title)}</a>`
    : `<a href="/book">← Back to the Index</a>`;
  const nextLink = next
    ? `<a href="/book/${next.slug}">${next.number}. ${esc(next.title)} →</a>`
    : `<a href="/book">Back to the Index →</a>`;

  const body = `<header class="running-head">
  <a href="/book">The Little Checker</a>
  <span class="running-ch">${chapter.number}. ${esc(chapter.title)}</span>
</header>

<article class="chapter">
  <h1 class="chapter-title">${chapter.number}. ${esc(chapter.title)}</h1>
  <div class="frames">
    ${chapter.blocks.map(renderBlock).join('\n')}
  </div>
</article>

<footer class="colophon">
  <nav class="pager" aria-label="Chapter navigation">
    ${prevLink}
    <span class="sep">&mdash;</span>
    ${nextLink}
  </nav>
</footer>`;

  return shell({
    title: `${chapter.number}. ${chapter.title} — The Little Checker`,
    description: chapter.summary,
    bodyClass: 'page-chapter',
    body,
    canonicalPath: `/book/${chapter.slug}`,
    prevHref: prev ? `/book/${prev.slug}` : '/book',
    nextHref: next ? `/book/${next.slug}` : undefined,
  });
}

export function bookCover(): string {
  const rows = CHAPTERS.map(
    (ch) => `<li>
      <a href="/book/${ch.slug}"><b>${ch.number}. ${esc(ch.title)}</b></a>
      <span class="toc-comment">// ${esc(ch.subtitle)}</span>
    </li>`,
  ).join('\n');

  const body = `<article class="cover">
  <header class="title-page">
    <h1>The Little Checker</h1>
    <p class="byline">a little book about Typed TLA, best enjoyed with tea and biscuits</p>
  </header>

  <section class="preface">
    <blockquote>
      <p>Systems have states, and systems take steps. Designing a system requires knowing every state it can reach; a good specification says which steps are allowed and what must never go wrong.</p>
    </blockquote>
    <p>The goal of this book is to teach you to think in <em>states, actions, invariants, and proofs</em> — starting from zero.</p>
    <p>This is a book for <strong>humans</strong> to read, so we can help our agents write better specifications. Coding agents can already read a syntax reference and produce a specification in seconds; what takes a human mind is knowing what a state ought to hold, which interleavings matter, why a promise is too weak, and whether a counterexample means a broken protocol or a missing idea.</p>
    <p>To think clearly about concurrent and distributed systems, we need a language. We could use a natural language, like Swedish; we could sketch boxes and arrows on a whiteboard; or we could think in <em>Typed TLA</em> — where every value has a shape, nonsensical questions are forbidden, and a checker like <a href="/">Spock</a> can check our work for us.</p>
    <p>Read slowly. If you don’t fully understand one chapter, you will understand the next one even less. Read the question on the left, pause for a breath to form your own answer, and then look to the right.</p>
    <p class="ack">With gratitude to Daniel P. Friedman, Matthias Felleisen, David Thrane Christiansen (<em>The Little Schemer</em> &amp; <em>The Little Typer</em>), and Leslie Lamport.</p>
  </section>

  <section class="contents" aria-labelledby="contents-heading">
    <p>This draft targets <a href="https://github.com/leostera/spock/tree/v0.22.0">Spock 0.22.0</a>: <code>exists</code> for Boolean questions, the <code>Nat</code> type, rooted imports, <code>fn(...)</code> closures, and <code>spock check</code> and <code>spock prove</code> grading each model against its <code>expect</code>. Run the chapters with the 0.22.0 CLI and matching examples; the <a href="https://github.com/leostera/spock/blob/v0.22.0/docs/migration.md">migration guide</a> lists what changed since 0.13.0.</p>
    <p>Start a project with <code>spock init</code>, then put models in <code>./spec</code> and run <code>spock</code>. The <a href="/install">install guide</a> covers formatting, project defaults, editor support, linting and testing; the <a href="https://github.com/leostera/spock/tree/v0.22.0/plugins">ten test-runner demos</a> show how to check independently observed implementation traces.</p>
    <h2 id="contents-heading">Contents</h2>
    <ol class="toc">
      ${rows}
    </ol>
  </section>

  <footer class="colophon">
    <p><a href="/book/${CHAPTERS[0]!.slug}">Go to Chapter 1 →</a></p>
    <p class="quiet-controls"><a href="/">spocklang.dev</a></p>
  </footer>
</article>`;

  return shell({
    title: 'The Little Checker',
    description:
      'A little book for humans about thinking in Typed TLA — states, actions, invariants, fairness, induction, and Spock — in the spirit of The Little Schemer.',
    bodyClass: 'page-cover',
    body,
    canonicalPath: '/book',
    nextHref: `/book/${CHAPTERS[0]!.slug}`,
  });
}

export function bookNotFound(pathname: string): string {
  const body = `<article class="cover">
  <header class="title-page">
    <h1>Unreachable state</h1>
    <p class="byline">No chapter exists at <code>${esc(pathname)}</code>.</p>
  </header>
  <footer class="colophon">
    <p><a href="/book">← Back to the Index</a></p>
  </footer>
</article>`;

  return shell({
    title: 'Not found — The Little Checker',
    description: 'That chapter of The Little Checker does not exist.',
    bodyClass: 'page-cover',
    body,
    canonicalPath: '/book',
  });
}
