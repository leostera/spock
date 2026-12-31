/**
 * Progressive-disclosure Markdown guides served directly from the site's content/ directory.
 */
import bugHunting from '../content/bug_hunting.md?raw';
import daemon from '../content/daemon.md?raw';
import diff from '../content/diff.md?raw';
import migrateFromQuint from '../content/migrate_from_quint.md?raw';
import migrateFromTla from '../content/migrate_from_tla.md?raw';
import migration from '../content/migration.md?raw';
import syntax from '../content/syntax.md?raw';
import { INSTALL_GUIDE_PATH, onboarding } from './onboarding.ts';

export interface GuideEntry {
  readonly path: `/${string}.md`;
  readonly filename: `${string}.md`;
  readonly body: string;
}

export const SIBLING_GUIDES = [
  { path: '/syntax.md', filename: 'syntax.md', body: syntax },
  { path: '/migrate_from_tla.md', filename: 'migrate_from_tla.md', body: migrateFromTla },
  { path: '/migrate_from_quint.md', filename: 'migrate_from_quint.md', body: migrateFromQuint },
  { path: '/daemon.md', filename: 'daemon.md', body: daemon },
  { path: '/bug_hunting.md', filename: 'bug_hunting.md', body: bugHunting },
  { path: '/migration.md', filename: 'migration.md', body: migration },
  { path: '/diff.md', filename: 'diff.md', body: diff },
] as const satisfies readonly GuideEntry[];

export const GUIDES: readonly GuideEntry[] = [
  { path: INSTALL_GUIDE_PATH, filename: 'install.md', body: onboarding },
  ...SIBLING_GUIDES,
];

export const GUIDE_PATHS = GUIDES.map((guide) => guide.path);
