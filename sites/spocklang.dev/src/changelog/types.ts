/**
 * Structured types for Spock release posts (/changelog and /changelog/v0.16).
 */
export interface ReleaseLink {
  readonly label: string;
  readonly href: string;
}

export type PostBlock =
  | { readonly kind: 'p'; readonly text: string }
  | { readonly kind: 'bullets'; readonly items: readonly string[] }
  | {
      readonly kind: 'code';
      readonly lang: 'spock' | 'rust' | 'ts' | 'terminal';
      readonly caption?: string;
      readonly code: string;
    }
  | {
      readonly kind: 'table';
      readonly caption?: string;
      readonly headers: readonly string[];
      readonly rows: readonly (readonly string[])[];
      readonly numericCols?: readonly number[];
    }
  | { readonly kind: 'callout'; readonly title: string; readonly text: string }
  | { readonly kind: 'viz'; readonly viz: 'coi'; readonly caption?: string }
  | { readonly kind: 'links'; readonly items: readonly ReleaseLink[] };

export interface PostSection {
  readonly id: string;
  readonly heading: string;
  readonly blocks: readonly PostBlock[];
}

export interface ReleasePost {
  /** URL slug, e.g. 'v0.16' -> /changelog/v0.16 */
  readonly slug: string;
  /** Full semver without leading 'v', e.g. '0.16.0' */
  readonly version: string;
  /** Git tag, e.g. 'v0.16.0' */
  readonly tag: string;
  /** Previous git tag for diff links, if any */
  readonly prevTag?: string;
  /** ISO date YYYY-MM-DD */
  readonly date: string;
  /** Human-readable date, e.g. 'Dec. 11, 2026' */
  readonly dateLabel: string;
  /** Clean editorial title (without a version prefix) */
  readonly title: string;
  /** Short 1-2 sentence summary used in meta descriptions and the /changelog index */
  readonly summary: string;
  /** Optional 1200×630 Open Graph / Twitter card image URL */
  readonly ogImage?: string;
  /** Opening paragraphs shown before the table of contents */
  readonly intro: readonly string[];
  /** Primary install/upgrade command shown right in the intro, Rust-blog style */
  readonly installCmd?: string;
  readonly sections: readonly PostSection[];
}
