/** A spec the playground offers, from specs/ (scripts/examples.ts). */
export interface Example {
  id: string;
  title: string;
  /** What the example shows, in one line above the editor. */
  blurb: string;
  /** The file name the report gives the spec. */
  file: string;
  model: string;
  source: string;
}
