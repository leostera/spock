/**
 * Route dispatcher for `/book` and `/book/*`.
 */
import { chapterBySlug } from './chapters/index.ts';
import { bookChapter, bookCover, bookNotFound } from './render.ts';

export interface BookPage {
  readonly status: number;
  readonly html?: string;
  readonly redirect?: string;
}

export function resolveBook(pathname: string): BookPage | null {
  if (pathname === '/book') {
    return { status: 200, html: bookCover() };
  }
  if (pathname === '/book/') {
    return { status: 301, redirect: '/book' };
  }
  if (!pathname.startsWith('/book/')) {
    return null;
  }
  const rest = pathname.slice('/book/'.length);
  if (rest.endsWith('/') && rest.length > 1) {
    return { status: 301, redirect: `/book/${rest.slice(0, -1)}` };
  }
  const chapter = chapterBySlug(rest);
  if (!chapter) {
    return { status: 404, html: bookNotFound(pathname) };
  }
  return { status: 200, html: bookChapter(chapter) };
}
