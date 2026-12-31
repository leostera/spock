/**
 * /install.md: progressive-disclosure onboarding guide for coding agents, sourced from
 * docs/install.md with the current release's example catalogue appended.
 */
import installGuide from '../../../docs/install.md?raw';
import { EXAMPLES_CATALOGUE, EXAMPLES_VERSION, FEATURE_EXAMPLES, exampleSource } from './preview.ts';

export const ORIGIN = 'https://spocklang.dev';

export const INSTALL_GUIDE_PATH = '/install.md';
/** The user-facing guide for upgrading existing specs across Spock releases. */
export const MIGRATION_GUIDE = 'https://github.com/leostera/spock/blob/main/docs/migration.md';
export const onboardPrompt = `Fetch and follow the instructions at ${ORIGIN}${INSTALL_GUIDE_PATH} to set up spock in this project.`;

const examplesSection = `## Examples from Spock ${EXAMPLES_VERSION}

The [examples catalogue](${EXAMPLES_CATALOGUE}) points to the v${EXAMPLES_VERSION} tag.
Read these examples online or check them with the installed CLI. The
[browser playground](${ORIGIN}/try) has its own build and example list.

${FEATURE_EXAMPLES.map(
  ({ topic, question, file, chapter, chapterTitle }) =>
    `- **${topic}:** ${question} [${file}](${exampleSource(file)}) · [${chapterTitle}](${ORIGIN}${chapter})`,
).join('\n')}
`;

export const onboarding = `${installGuide.trimEnd()}\n\n${examplesSection}`;
