/**
 * Domain types for *The Little Checker* — a Socratic web book on Typed TLA and Spock,
 * modeled closely on *The Little Schemer*, *The Little Typer*, and *The Little Erlanger*.
 *
 * Book tests run the inline fixtures and the linked repository examples through Spock.
 * Repository examples are read at test time, not copied into the chapter or read by the Worker.
 */

export interface CodeBlock {
  readonly look: 'editor' | 'terminal';
  readonly title?: string;
  readonly text: string;
}

export interface QaFrame {
  readonly kind: 'qa';
  readonly id: string;
  /** Left-column question paragraphs (supports inline `code`, *em*, **strong**). */
  readonly q: readonly string[];
  readonly qCode?: CodeBlock;
  /** Right-column Socratic answer paragraphs. */
  readonly a: readonly string[];
  readonly aCode?: CodeBlock;
}

export interface LawBlock {
  readonly kind: 'law';
  readonly title: string;
  readonly body: readonly string[];
}

export interface RuleBlock {
  readonly kind: 'rule';
  readonly title: string;
  readonly body: readonly string[];
}

export interface InterludeBlock {
  readonly kind: 'interlude';
  readonly heading: string;
  readonly note?: string;
  readonly reserve?: string;
}

export interface ExampleBlock {
  readonly kind: 'example';
  readonly filename: `examples/${string}.spock`;
  readonly checks: readonly ExampleCheck[];
}

export interface ExampleCheck {
  readonly model: string;
  readonly expectExit: 0 | 13;
  readonly expectContains: string;
}

export type Block = QaFrame | LawBlock | RuleBlock | InterludeBlock | ExampleBlock;

export interface VerifiedCheck {
  readonly command: 'check' | 'prove' | 'trace';
  readonly specFile: string;
  readonly model?: string;
  readonly traceFile?: string;
  readonly extraArgs?: readonly string[];
  /**
   * Grade `check`/`prove` against the model's `expect`, as Spock main does by default. Without
   * it, the test passes `--ignore-expect` and asserts the raw actual-outcome exit.
   */
  readonly graded?: true;
  readonly expectExit: number;
  readonly expectContains: readonly string[];
}

export interface VerifiedFile {
  readonly filename: string;
  readonly content: string;
}

export interface Chapter {
  readonly number: number;
  readonly slug: string;
  readonly title: string;
  readonly subtitle: string;
  readonly summary: string;
  readonly blocks: readonly Block[];
  readonly files: readonly VerifiedFile[];
  readonly checks: readonly VerifiedCheck[];
}
