import type { Chapter } from '../types.ts';
import { ch1 } from './ch1.ts';
import { ch2 } from './ch2.ts';
import { ch3 } from './ch3.ts';
import { ch4 } from './ch4.ts';
import { ch5 } from './ch5.ts';
import { ch6 } from './ch6.ts';
import { ch7 } from './ch7.ts';
import { ch8 } from './ch8.ts';
import { ch9 } from './ch9.ts';
import { ch10 } from './ch10.ts';
import { ch11 } from './ch11.ts';
import { ch12 } from './ch12.ts';

export const CHAPTERS: readonly Chapter[] = [ch1, ch2, ch3, ch4, ch5, ch6, ch7, ch8, ch9, ch10, ch11, ch12];

export function chapterBySlug(slug: string): Chapter | undefined {
  return CHAPTERS.find((c) => c.slug === slug);
}

export function qaCount(chapter: Chapter): number {
  let n = 0;
  for (const b of chapter.blocks) {
    if (b.kind === 'qa') n += 1;
  }
  return n;
}
