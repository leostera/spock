/**
 * The playground's examples, made from specs/ in the repository: `bun scripts/examples.ts`
 * writes src/try/examples.ts, and test/site.test.ts fails when that file is out of date.
 * Every example checks the same in wasm as natively (redteam/wasm/parity.py) and reads no
 * other file.
 */
import { readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';

import type { Example } from '../src/try/example.ts';

interface Recipe extends Omit<Example, 'source'> {
  /** Changes made to the spec, each a text that must appear once and what replaces it. */
  edits?: [string, string][];
}

const RECIPES: Recipe[] = [
  {
    id: 'two-phase-commit',
    title: 'Two-phase commit, one guard missing',
    blurb: 'Check finds the bug. Add the guard back and check again.',
    file: 'tcommit.spock',
    model: 'three_rms',
    edits: [
      [
        'specifications/transaction_commit/TCommit.tla.\n',
        'specifications/transaction_commit/TCommit.tla.\n//\n' +
          '// The abort guard is missing `&& self.not_committed()`, so one resource manager can\n' +
          '// abort after another committed. Check shows how; add it back and check again.\n',
      ],
      [' && self.not_committed();', ';'],
    ],
  },
  {
    id: 'lost-update',
    title: 'Lost update',
    blurb: 'Two processes increment a shared counter, and their steps interleave.',
    file: 'lost_update.spock',
    model: 'two_procs',
  },
  {
    id: 'paxos',
    title: 'Paxos',
    blurb: 'Single-decree consensus: once a value is chosen, no other value is.',
    file: 'simplified_paxos.spock',
    model: 'four_replicas',
  },
  {
    id: 'leader-election',
    title: 'Leader election on a ring',
    blurb: 'Chang and Roberts: only the smallest id comes back around.',
    file: 'chang_roberts.spock',
    model: 'three',
  },
  {
    id: 'replicated-log',
    title: 'Replicated log, not fair enough',
    blurb: 'A liveness property fails under weak fairness: the behavior loops forever.',
    file: 'replicated_log.spock',
    model: 'insufficiently_fair_a',
  },
  {
    id: 'dining-philosophers',
    title: 'Dining philosophers',
    blurb: 'Free of deadlock, because odd and even philosophers take forks in a different order.',
    file: 'dining_philosophers.spock',
    model: 'five',
  },
  {
    id: 'die-hard',
    title: 'Die Hard water jugs',
    blurb: 'Measure 4 gallons with a 3 and a 5 gallon jug: the counterexample is the solution.',
    file: 'die_hard.spock',
    model: 'die_hard',
  },
  {
    id: 'hanoi',
    title: 'Towers of Hanoi',
    blurb: 'The shortest solution, as a counterexample to "the last tower is never full".',
    file: 'hanoi.spock',
    model: 'three_disks',
  },
  {
    id: 'coffee-can',
    title: 'Coffee can, 1,000 beans',
    blurb: 'Half a million states, in your browser.',
    file: 'coffee_can.spock',
    model: 'thousand_beans',
  },
];

const SPECS = resolve(import.meta.dir, '../../../specs');

/** The examples, from the specs as they are now. */
export function examples(): Example[] {
  return RECIPES.map(({ edits = [], ...example }) => {
    let source = readFileSync(resolve(SPECS, example.file), 'utf8');
    for (const [from, to] of edits) {
      const at = source.indexOf(from);
      if (at < 0 || source.indexOf(from, at + 1) >= 0)
        throw new Error(`${example.file}: the edit of ${JSON.stringify(from)} must match once`);
      source = source.slice(0, at) + to + source.slice(at + from.length);
    }
    if (!new RegExp(`^model\\s+${example.model}\\b`, 'm').test(source))
      throw new Error(`${example.file} has no model ${example.model}`);
    return { ...example, source };
  });
}

/** The text of src/try/examples.ts. */
export function render(): string {
  return `// Made by scripts/examples.ts from specs/: run \`bun scripts/examples.ts\` after changing either.
import type { Example } from './example.ts';

export const EXAMPLES: Example[] = ${JSON.stringify(examples(), null, 2)};
`;
}

export const OUT = resolve(import.meta.dir, '../src/try/examples.ts');

if (import.meta.main) {
  writeFileSync(OUT, render());
  console.log(`wrote ${OUT}`);
}
