import { mkdirSync, writeFileSync, rmSync } from 'node:fs';
import { resolve } from 'node:path';
import { RELEASES } from '../src/changelog/index.ts';

const SITE_ROOT = resolve(import.meta.dir, '..');
const FONT_URL = `file://${resolve(SITE_ROOT, 'public/fonts/bricolage.woff2')}`;
const LOGO_URL = `file://${resolve(SITE_ROOT, 'public/spock.svg')}`;
const OUT_DIR = resolve(SITE_ROOT, 'public/og');
const CHROME = '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome';

function esc(s: string): string {
  return s
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;');
}

function renderHtml(p: {
  slug: string;
  version: string;
  dateLabel: string;
  title: string;
  summary: string;
}): string {
  const titleSize = p.title.length <= 66 ? 58 : p.title.length <= 78 ? 51 : 45;
  return `<!doctype html>
<html>
<head>
<meta charset="utf-8">
<style>
  @font-face {
    font-family: 'Bricolage';
    src: url('${FONT_URL}') format('woff2');
    font-weight: 200 800;
  }
  * { box-sizing: border-box; margin: 0; padding: 0; }
  html, body {
    width: 1200px;
    height: 630px;
    overflow: hidden;
    background: #f6f9fa;
    color: #0f1a1d;
    font-family: ui-sans-serif, -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif;
    -webkit-font-smoothing: antialiased;
  }
  .canvas {
    width: 1200px;
    height: 630px;
    padding: 72px 84px 64px;
    display: flex;
    flex-direction: column;
    justify-content: space-between;
    background: #f6f9fa;
  }
  .top {
    display: flex;
    align-items: center;
    justify-content: space-between;
  }
  .brand {
    display: flex;
    align-items: center;
    gap: 14px;
  }
  .brand img {
    width: 38px;
    height: 38px;
  }
  .brand-name {
    font-family: 'Bricolage', sans-serif;
    font-size: 30px;
    font-weight: 700;
    letter-spacing: -0.03em;
    color: #0f1a1d;
  }
  .meta {
    font-family: 'SFMono-Regular', ui-monospace, Menlo, monospace;
    font-size: 19px;
    color: #64777d;
    display: flex;
    align-items: center;
    gap: 14px;
  }
  .meta .ver {
    color: #167282;
    font-weight: 600;
  }
  .middle {
    max-width: 1032px;
  }
  h1 {
    font-family: 'Bricolage', sans-serif;
    font-size: ${titleSize}px;
    font-weight: 700;
    line-height: 1.1;
    letter-spacing: -0.032em;
    color: #0f1a1d;
    text-wrap: balance;
  }
  .summary {
    margin-top: 24px;
    font-size: 22px;
    line-height: 1.5;
    color: #44575d;
    max-width: 1010px;
  }
  .bottom {
    border-top: 1px solid #d8e3e6;
    padding-top: 24px;
    display: flex;
    align-items: center;
    justify-content: space-between;
    font-family: 'SFMono-Regular', ui-monospace, Menlo, monospace;
    font-size: 18px;
    color: #64777d;
  }
  .bottom .kicker {
    color: #167282;
    font-weight: 600;
  }
</style>
</head>
<body>
<div class="canvas">
  <div class="top">
    <div class="brand">
      <img src="${LOGO_URL}" alt="spock">
      <span class="brand-name">spock</span>
    </div>
    <div class="meta">
      <span>${esc(p.dateLabel)}</span>
      <span>·</span>
      <span class="ver">v${esc(p.version)}</span>
    </div>
  </div>

  <div class="middle">
    <h1>${esc(p.title)}</h1>
    <p class="summary">${esc(p.summary)}</p>
  </div>

  <div class="bottom">
    <span>spocklang.dev/changelog/${esc(p.slug)}</span>
    <span class="kicker">Changelog</span>
  </div>
</div>
</body>
</html>`;
}

mkdirSync(OUT_DIR, { recursive: true });

for (const post of RELEASES) {
  const htmlPath = `/tmp/spock-og-${post.slug}.html`;
  const profileDir = `/tmp/spock-og-profile-${post.slug}`;
  const outPath = resolve(OUT_DIR, `${post.slug}.png`);
  writeFileSync(htmlPath, renderHtml(post), 'utf8');
  const proc = Bun.spawnSync(
    [
      CHROME,
      '--headless=new',
      '--disable-gpu',
      '--hide-scrollbars',
      '--no-first-run',
      '--no-default-browser-check',
      `--user-data-dir=${profileDir}`,
      '--window-size=1200,630',
      `--screenshot=${outPath}`,
      `file://${htmlPath}`,
    ],
    { stdout: 'pipe', stderr: 'pipe' },
  );
  rmSync(htmlPath, { force: true });
  rmSync(profileDir, { recursive: true, force: true });
  if (proc.exitCode !== 0) {
    console.error(`Failed to render ${post.slug}:`, proc.stderr.toString());
    process.exit(1);
  }
  console.log(`rendered public/og/${post.slug}.png`);
}
