import type { Chapter } from '../types.ts';

export const ch11: Chapter = {
  number: 11,
  slug: 'chance-and-schedulers',
  title: 'Chance and Schedulers',
  subtitle: 'one random support versus two scheduler choices',
  summary:
    'See why a retry with a positive chance of delivery succeeds almost surely, until the scheduler can refuse to try.',
  blocks: [
    {
      kind: 'qa',
      id: 'coin',
      q: [
        'The sender keeps trying. A draw of `true` delivers, and `false` leaves it waiting. Is failure still possible after a million attempts?',
      ],
      a: [
        'Yes. Every finite string of misses has positive probability. Almost sure delivery says something different: the probability of never delivering is zero when retry is the only enabled choice.',
      ],
    },
    {
      kind: 'qa',
      id: 'park',
      q: [
        'The operator adds a refusal that leaves the state unchanged. The graph of possible successors already had a self-loop. Why does the answer change?',
      ],
      a: [
        'In `fair_coin` the self outcome belongs to the same `random` arm as delivery; the scheduler cannot pick the outcome. In `scheduler_can_refuse` an additional `any` arm offers a deliberate self-step. The scheduler can choose it every time and never draw.',
      ],
    },
    {
      kind: 'qa',
      id: 'run',
      q: [
        'Before running both models, which one should satisfy `almost_surely(eventually(State::arrived))`?',
      ],
      a: [
        '`fair_coin` passes. `scheduler_can_refuse` fails. The report names an initial state from which the guarantee fails; it does not show an extracted scheduler or a counterexample run.',
      ],
    },
    {
      kind: 'example',
      filename: 'examples/retry_delivery.spock',
      checks: [
        {
          model: 'fair_coin',
          expectExit: 0,
          expectContains: 'fair_coin:',
        },
        {
          model: 'scheduler_can_refuse',
          expectExit: 13,
          expectContains: 'qualitative probability property State::delivery_guaranteed is violated',
        },
      ],
    },
    {
      kind: 'qa',
      id: 'positive',
      q: ['Is a positive chance of delivery the same question for both models?'],
      a: [
        'Ask who controls the choices. `positively_exists(eventually(P))` needs one scheduler with a positive chance; the refusal model still has that. `positively_all(eventually(P))` requires a positive chance under every scheduler and fails when the scheduler can always refuse. Neither query asks for a number.',
      ],
    },
    {
      kind: 'qa',
      id: 'disable',
      q: [
        'What if an arm is guarded off or has an empty draw domain? Does it count as another refusal?',
      ],
      a: [
        'No. A false guard or empty domain disables the arm. Spock adds no virtual scheduler choice to stutter; when no arm is enabled, the state cannot leave. The ordinary deadlock safety check still runs first when enabled.',
      ],
    },
    {
      kind: 'qa',
      id: 'fragment',
      q: [
        'Can the result be reproduced with a simulation, or by placing `random` anywhere we might put `any`?',
      ],
      a: [
        'No. Spock checks the whole finite support graph without sampling. Put `random` directly in a `next` arm, with optional lets and guards before the draw and one pure state expression after it. No post-draw filtering, nested choices, draws in `init`, or mixing probability with fairness or other temporal properties in the same model.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of the Coin',
      body: [
        'The scheduler picks an enabled arm. Chance picks an outcome within it. Never ask one to answer for the other.',
      ],
    },
  ],
  files: [],
  checks: [],
};
