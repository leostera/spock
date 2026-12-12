// These examples link to release-tagged sources, not playground inputs.
const REPO = 'https://github.com/leostera/spock';
export const EXAMPLES_VERSION = '0.17.0';
export const EXAMPLES_CATALOGUE = `${REPO}/tree/v${EXAMPLES_VERSION}/examples`;

export const FEATURE_EXAMPLES = [
  {
    chapterTitle: 'Paths and Deadlines',
    topic: 'Branching time',
    question: 'After an outage, is there still a route to recovery from every reachable state?',
    file: 'recovery_routes.spock',
    chapter: '/book/paths-and-deadlines',
  },
  {
    chapterTitle: 'Paths and Deadlines',
    topic: 'Bounded time',
    question: 'Once a client asks to release its lease, is it released within two state changes?',
    file: 'lease_deadline.spock',
    chapter: '/book/paths-and-deadlines',
  },
  {
    chapterTitle: 'History at Joins',
    topic: 'Past time',
    question: 'Was every published release reviewed earlier on that same run?',
    file: 'signed_release.spock',
    chapter: '/book/history-at-joins',
  },
  {
    chapterTitle: 'Chance and Schedulers',
    topic: 'Probability',
    question: 'Does delivery happen with probability one if the scheduler can refuse to retry?',
    file: 'retry_delivery.spock',
    chapter: '/book/chance-and-schedulers',
  },
  {
    chapterTitle: 'Machine Arithmetic',
    topic: 'Fixed-width integers',
    question: 'Does the sequence window still advance when the counter wraps?',
    file: 'sequence_window.spock',
    chapter: '/book/machine-arithmetic',
  },
] as const;

export function exampleSource(file: (typeof FEATURE_EXAMPLES)[number]['file']): string {
  return `${REPO}/blob/v${EXAMPLES_VERSION}/examples/${file}`;
}
