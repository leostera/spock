/**
 * The spock website at spocklang.dev: the page, the playground at /try, the Markdown guides
 * at /install.md and sibling /*.md routes, and the mark, logos, install script, styles and
 * spock's wasm build from static assets.
 */
import { benchmarksPage, isKnownBenchmarkSlug } from './benchmarks.ts';
import { resolveBook } from './book/index.ts';
import { resolveChangelog } from './changelog/index.ts';
import {
  compareIndexPage,
  compareLemmaScriptPage,
  compareQuintPage,
  compareTlaPage,
} from './compare.ts';
import { featuresPage } from './features.ts';
import { GUIDES } from './guides.ts';
import { landing } from './landing.ts';
import { learnPage } from './learn.ts';
import { installPage } from './install.ts';
import { INSTALL_GUIDE_PATH } from './onboarding.ts';
import { researchPage } from './research.ts';
import { playground } from './try/page.ts';

const HTML = {
  'content-type': 'text/html; charset=utf-8',
  'cache-control': 'public, max-age=300',
  'content-security-policy':
    "default-src 'none'; style-src 'self'; script-src 'self'; img-src 'self'; font-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'",
  'x-content-type-options': 'nosniff',
  'referrer-policy': 'strict-origin-when-cross-origin',
};

/**
 * The playground's headers: as the other pages', and it may compile WebAssembly (spock) and
 * start a Worker from this origin, which fetches the module from here too.
 */
const TRY = {
  ...HTML,
  'content-security-policy':
    "default-src 'none'; style-src 'self'; script-src 'self' 'wasm-unsafe-eval'; worker-src 'self'; connect-src 'self'; img-src 'self'; font-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'",
};

const MARKDOWN = {
  'content-type': 'text/markdown; charset=utf-8',
  'cache-control': 'public, max-age=300',
  'x-content-type-options': 'nosniff',
};

const GUIDE_PAGES: Record<string, { body: () => string; headers: Record<string, string> }> =
  Object.fromEntries(GUIDES.map((guide) => [guide.path, { body: () => guide.body, headers: MARKDOWN }]));

/** The pages; null for what the static assets serve. */
export function handle(request: Request): Response | null {
  const { pathname } = new URL(request.url);
  const pages: Record<string, { body: () => string; headers: Record<string, string> }> = {
    '/': { body: landing, headers: HTML },
    '/benchmarks': { body: () => benchmarksPage(), headers: HTML },
    '/compare': { body: compareIndexPage, headers: HTML },
    '/compare/tla': { body: compareTlaPage, headers: HTML },
    '/compare/quint': { body: compareQuintPage, headers: HTML },
    '/compare/lemmascript': { body: compareLemmaScriptPage, headers: HTML },
    '/install': { body: installPage, headers: HTML },
    '/learn': { body: learnPage, headers: HTML },
    '/features': { body: featuresPage, headers: HTML },
    '/research': { body: researchPage, headers: HTML },
    ...GUIDE_PAGES,
    '/try': { body: playground, headers: TRY },
  };
  if (pathname === '/compare/tlaplus' || pathname === '/compare/tlc') {
    return Response.redirect(new URL('/compare/tla', request.url).toString(), 301);
  }
  if (
    pathname === '/try/' ||
    pathname === '/install/' ||
    pathname === '/learn/' ||
    pathname === '/features/' ||
    pathname === '/research/' ||
    pathname === '/benchmarks/' ||
    pathname === '/compare/' ||
    pathname === '/compare/tla/' ||
    pathname === '/compare/quint/' ||
    pathname === '/compare/lemmascript/'
  ) {
    return Response.redirect(new URL(pathname.slice(0, -1), request.url).toString(), 301);
  }
  const page = pages[pathname];
  if (page || pathname === '/llms.txt') {
    if (request.method !== 'GET' && request.method !== 'HEAD')
      return new Response('Method not allowed', { status: 405, headers: { allow: 'GET, HEAD' } });
    // Prompts copied before the rename should still reach the guide.
    if (!page) return new Response(null, { status: 308, headers: { location: INSTALL_GUIDE_PATH } });
    return new Response(request.method === 'HEAD' ? null : page.body(), { headers: page.headers });
  }
  if (pathname.startsWith('/benchmarks/')) {
    const rawSlug = pathname.slice('/benchmarks/'.length);
    if (rawSlug.endsWith('/') && rawSlug.length > 1) {
      return Response.redirect(new URL('/benchmarks/' + rawSlug.slice(0, -1), request.url).toString(), 301);
    }
    const slug = decodeURIComponent(rawSlug);
    if (isKnownBenchmarkSlug(slug)) {
      if (request.method !== 'GET' && request.method !== 'HEAD')
        return new Response('Method not allowed', { status: 405, headers: { allow: 'GET, HEAD' } });
      return new Response(request.method === 'HEAD' ? null : benchmarksPage(slug), { headers: HTML });
    }
  }
  const changelog = resolveChangelog(pathname);
  if (changelog) {
    if (request.method !== 'GET' && request.method !== 'HEAD')
      return new Response('Method not allowed', { status: 405, headers: { allow: 'GET, HEAD' } });
    if (changelog.redirect) {
      return new Response(null, { status: changelog.status, headers: { location: changelog.redirect } });
    }
    return new Response(request.method === 'HEAD' ? null : changelog.html ?? '', {
      status: changelog.status,
      headers: HTML,
    });
  }
  const book = resolveBook(pathname);
  if (!book) return null;
  if (request.method !== 'GET' && request.method !== 'HEAD')
    return new Response('Method not allowed', { status: 405, headers: { allow: 'GET, HEAD' } });
  if (book.redirect) {
    return new Response(null, { status: book.status, headers: { location: book.redirect } });
  }
  return new Response(request.method === 'HEAD' ? null : book.html ?? '', {
    status: book.status,
    headers: HTML,
  });
}

export default {
  async fetch(request, env): Promise<Response> {
    return handle(request) ?? env.ASSETS.fetch(request);
  },
} satisfies ExportedHandler<Env>;
