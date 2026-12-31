import type { Chapter } from '../types.ts';

export const ch10: Chapter = {
  number: 10,
  slug: 'history-at-joins',
  title: 'History at Joins',
  subtitle: 'sign-off on the current history, not a neighboring one',
  summary: 'Follow two routes into the same state and ask whether each has earned the right to publish.',
  blocks: [
    {
      kind: 'qa',
      id: 'join',
      q: [
        'One release goes `Draft → Reviewed → Queued`; another takes a shortcut `Draft → Queued`. What is different when we inspect the two `Queued` states?',
      ],
      a: [
        'Nothing in the model’s user state. Both say `Queued`. But only one of their histories visited `Reviewed`. A state predicate on `Queued` cannot tell them apart.',
      ],
    },
    {
      kind: 'qa',
      id: 'property',
      q: [
        'How do we ask whether a publication earned its own review without adding a flag to `State`?',
      ],
      a: [
        'Ask `always(State::published ==> once(State::reviewed))`. `once` includes the current state, and remembers whether the predicate held earlier on **this** history. A review on another branch does not count.',
      ],
    },
    {
      kind: 'qa',
      id: 'predict',
      q: ['Which version will fail if both routes continue to `Published`?'],
      a: [
        '`reviewed_release` passes. `unsigned_release` enables the shortcut and fails on the history `Draft → Queued → Published`. The successful branch is still present in the failing model; the property asks about every history.',
      ],
    },
    {
      kind: 'example',
      filename: 'examples/signed_release.spock',
      checks: [
        {
          model: 'reviewed_release',
          expectExit: 0,
          expectContains: 'reviewed_release:',
        },
        {
          model: 'unsigned_release',
          expectExit: 13,
          expectContains: 'temporal property State::review_precedes_release is violated',
        },
      ],
    },
    {
      kind: 'qa',
      id: 'bits',
      q: ['If Spock has already seen `Queued`, why does it still follow the second route?'],
      a: [
        'For history checks the engine pairs the user state with bits that track the relevant past predicates. The two histories reach the same state with different review bits. Deduplicating by the user state alone would lose one of them.',
      ],
    },
    {
      kind: 'qa',
      id: 'previous',
      q: ['Would `previously(State::reviewed)` express the same rule? What if the model pauses?'],
      a: [
        'No. `previously` is the previous index, including an unchanged state if the system paused. It is false at the initial index. `prev_distinct` instead looks back across the current run of equal states; it still is not `once`, which remembers a review arbitrarily far back.',
      ],
    },
    {
      kind: 'qa',
      id: 'scope',
      q: ['Can this rule go in `invariants`, or be used inside `within`?'],
      a: [
        'Use a whole `always(...)` history property. This fragment does not mix past operators with arbitrary future, branching, or bounded formulas, and does not support model fairness, constraints, symmetry, views, or trace checking. A product-search limit gives an error, not a verdict.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of the Join',
      body: [
        'Same state does not mean same history. Listen for words such as *already* and *ever*: they tell you when the route matters.',
      ],
    },
  ],
  files: [],
  checks: [],
};
