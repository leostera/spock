/**
 * The shape of one perf run: what we measured, where, and on which build.
 * Every number here comes from a real Chrome trace through Lighthouse.
 */

/** One Lighthouse audit sample, in absolute units. */
export interface Sample {
  /** Which scenario produced it: a page load, or an interaction window. */
  readonly scenario: string;
  readonly mode: 'navigation' | 'timespan';
  readonly formFactor: 'mobile' | 'desktop';
  /** Lighthouse's own 0..1 category score, when the mode produces one. */
  readonly score: number | null;
  /** First Contentful Paint, ms. */
  readonly fcpMs: number | null;
  /** Largest Contentful Paint, ms. */
  readonly lcpMs: number | null;
  /** Total Blocking Time, ms. */
  readonly tbtMs: number | null;
  /** Cumulative Layout Shift, unitless. */
  readonly cls: number | null;
  /** Interaction to Next Paint, ms — the number that answers "how slow was the click". */
  readonly inpMs: number | null;
  /** Speed Index, ms. */
  readonly speedIndexMs: number | null;
  /** Long tasks (over 50 ms) that overlapped the window. */
  readonly longTasks: number;
}

/** Frame pacing while the hero benchmark replays its 6 s animation. */
export interface ReplaySample {
  readonly scenario: 'hero replay (6 s)';
  readonly formFactor: 'mobile' | 'desktop';
  /** Frames drawn during the replay. */
  readonly frames: number;
  /** Frames that took longer than 50 ms, the ones a person sees as a stutter. */
  readonly over50: number;
  /** Median frame delta, ms. */
  readonly p50Ms: number;
  /** Worst frame delta, ms. */
  readonly maxMs: number;
}

/** Provenance for the whole run, so a number can be reproduced. */
export interface PerfRun {
  readonly schemaVersion: 1;
  readonly generatedAt: string;
  readonly commit: string;
  readonly dirty: boolean;
  readonly lighthouse: string;
  readonly chrome: string;
  readonly host: string;
  readonly targets: readonly { readonly label: string; readonly origin: string }[];
  readonly config: {
    readonly runs: number;
    readonly formFactors: readonly ('mobile' | 'desktop')[];
    readonly pages: readonly string[];
  };
  readonly notes: string;
  readonly samples: readonly Sample[];
  readonly replays: readonly ReplaySample[];
}
