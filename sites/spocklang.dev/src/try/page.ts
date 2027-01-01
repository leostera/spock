/**
 * The playground at /try: a spec in an editor and the report `spock check` gives it, from spock
 * compiled to WebAssembly and run in a Web Worker on the page (public/try/play.js and
 * worker.js), so nothing leaves the browser. The page works out the rest from the examples it
 * carries as JSON; the first one is already in the editor before any script runs.
 */
import { esc } from '../html.ts';
import { ASSET_REV, DEFAULT_OG_IMAGE, topbar } from '../ui.ts';
import { EXAMPLES } from './examples.ts';

/** The state limits offered, as `--max-distinct`; the default is the one marked. */
const LIMITS: [number, string, boolean][] = [
  [100_000, '100k states', false],
  [1_000_000, '1M states', true],
  [10_000_000, '10M states', false],
];

/** JSON for a `<script type="application/json">`: no `<` can end the element early. */
const scriptJson = (value: unknown): string => JSON.stringify(value).replace(/</g, '\\u003c');

export function playground(): string {
  const first = EXAMPLES[0]!;
  // The last option is what the picker shows for a spec that is no example: a draft, a link's.
  const options =
    EXAMPLES.map(
      (e) => `<option value="${esc(e.id)}"${e === first ? ' selected' : ''}>${esc(e.title)}</option>`,
    ).join('') + '<option value="">Your spec</option>';
  const limits = LIMITS.map(
    ([n, label, on]) => `<option value="${n}"${on ? ' selected' : ''}>${label}</option>`,
  ).join('');
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#f6f9fa" media="(prefers-color-scheme: light)">
<meta name="theme-color" content="#0a171b" media="(prefers-color-scheme: dark)">
<meta name="description" content="Write a spock spec and model check it in your browser: spock runs as WebAssembly on the page, and nothing is sent anywhere.">
<meta property="og:title" content="spock playground">
<meta property="og:description" content="Model check a spock spec in your browser.">
<meta property="og:type" content="website">
<meta property="og:url" content="https://spocklang.dev/try">
<meta property="og:image" content="${DEFAULT_OG_IMAGE}">
<meta name="twitter:card" content="summary_large_image">
<link rel="canonical" href="https://spocklang.dev/try">
<link rel="icon" type="image/svg+xml" href="/favicon.svg">
<link rel="preload" href="/fonts/bricolage.woff2" as="font" type="font/woff2" crossorigin>
<link rel="stylesheet" href="/site.css?v=${ASSET_REV}">
<script src="/site.js?v=${ASSET_REV}" defer></script>
<link rel="stylesheet" href="/try/play.css?v=${ASSET_REV}">
<script type="module" src="/try/play.js"></script>
<title>spock playground</title>
</head>
<body class="play">
${topbar('try')}
<div class="bar" role="toolbar" aria-label="Playground controls">
  <label class="field"><span>Example</span><select id="example">${options}</select></label>
  <label class="field"><span>Model</span><select id="model"><option>${esc(first.model)}</option></select></label>
  <label class="field"><span>Stop at</span><select id="limit">${limits}</select></label>
  <span class="grow"></span>
  <button id="share" class="quiet" type="button">Share</button>
  <button id="run" class="primary" type="button" disabled>Check <kbd id="run-key">Ctrl ↵</kbd></button>
</div>
<main class="panes">
  <section class="pane spec" aria-labelledby="file">
    <div class="pane-head"><h1 id="file">${esc(first.file)}</h1><p id="blurb">${esc(first.blurb)}</p><span id="format-status" role="status" aria-live="polite"></span><button id="format" class="quiet" type="button" aria-keyshortcuts="Alt+Shift+F" title="Format (Shift+Alt+F). Also formats edits when you leave the editor.">Format</button><button id="kept" class="quiet" type="button" hidden>Back to my draft</button></div>
    <div class="code">
      <div class="gutter" aria-hidden="true"></div>
      <pre class="paint" aria-hidden="true"><code></code></pre>
      <textarea id="source" spellcheck="false" autocapitalize="off" autocomplete="off" autocorrect="off" wrap="off" aria-label="The spec">${esc(first.source)}</textarea>
    </div>
  </section>
  <section class="pane report" aria-label="Report">
    <div class="pane-head"><p id="status"><span id="say" role="status" aria-live="polite">Loading spock…</span> <span id="clock" aria-hidden="true"></span></p><button id="cancel" class="quiet" type="button" hidden>Cancel <kbd>Esc</kbd></button></div>
    <pre id="output" tabindex="0"><span class="d"><span id="version">spock</span> runs here as WebAssembly, in your browser: the spec is not sent anywhere.
Check runs the model you pick, as \`spock check --model\` does, and stops at the number of
distinct states you pick. It reports what the check finds and doesn't grade the model's
\`expect\`. Esc cancels a check. Edits autoformat when you leave the editor;\nFormat (Shift+Alt+F) uses the same formatter as \`spock fmt\`.</span><noscript>
The playground needs JavaScript, to run spock's WebAssembly build.</noscript></pre>
  </section>
</main>
<script type="application/json" id="examples">${scriptJson(EXAMPLES)}</script>
</body>
</html>
`;
}
