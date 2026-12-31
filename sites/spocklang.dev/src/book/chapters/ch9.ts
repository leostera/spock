import type { Chapter } from '../types.ts';

export const ch9: Chapter = {
  number: 9,
  slug: 'paths-and-deadlines',
  title: 'Paths and Deadlines',
  subtitle: 'recovery routes, progress, and a deadline counted in changes',
  summary:
    'Ask whether recovery remains possible, whether it is inevitable, and how many changes a response can take.',
  blocks: [
    {
      kind: 'qa',
      id: 'routes',
      q: [
        'The primary region is down. An operator can switch to the standby plan or get back to service. What would you ask to make sure no choice cuts off recovery?',
      ],
      a: [
        'For every reachable state, ask whether **some** continuation reaches `Serving`. In the file, `always_branch(possibly(State::serving))` makes that order explicit: first every reachable state, then a path from each.',
      ],
    },
    {
      kind: 'qa',
      id: 'cycle',
      q: [
        'The operator can switch plans from `PrimaryDown` to `StandbySync` and back. Can we still say that service must return?',
      ],
      a: [
        'No. `potentially_always(State::offline)` passes: alternating between the two plans is a real cycle that never serves traffic. `inevitably(State::serving)` fails on the same graph. An exit that is always available is not an exit the operator must take.',
      ],
    },
    {
      kind: 'example',
      filename: 'examples/recovery_routes.spock',
      checks: [
        {
          model: 'every_site_recoverable',
          expectExit: 0,
          expectContains: 'every_site_recoverable:',
        },
        {
          model: 'can_wait_forever',
          expectExit: 0,
          expectContains: 'can_wait_forever:',
        },
        {
          model: 'recovery_not_inevitable',
          expectExit: 13,
          expectContains: 'property State::must_recover is violated',
        },
      ],
    },
    {
      kind: 'qa',
      id: 'progress',
      q: ['Does doing nothing in `Requested` forever count the same as that cycle?'],
      a: [
        'No. Branching `inevitably` considers **progressing** paths: they can pause, but cannot stutter forever while a state-changing step is enabled. An unchanged successor is not a change; a genuine cycle of different states is still progress. Ordinary `eventually` is a different, linear-time question.',
      ],
    },
    {
      kind: 'qa',
      id: 'clock',
      q: [
        'A lease goes `Held → Requested → Draining → Released`. Where does `within(2) { leads_to(State::requested, State::released) }` start its clock?',
      ],
      a: [
        'At every reachable `Requested`, not at startup. From there every progressing path must reach `Released` within two state changes. The change from `Held` is before the trigger. Pauses in `Requested` spend no budget, and zero would require the target in the current state.',
      ],
    },
    {
      kind: 'qa',
      id: 'one',
      q: [
        'Predict the result of `one_change` before running it. Where is the lease after spending the one allowed change?',
      ],
      a: [
        'It is still `Draining`. `two_changes` passes and `one_change` fails. The model selects a different property with a literal bound; `within` does not take a model constant.',
      ],
    },
    {
      kind: 'example',
      filename: 'examples/lease_deadline.spock',
      checks: [
        {
          model: 'two_changes',
          expectExit: 0,
          expectContains: 'two_changes:',
        },
        {
          model: 'one_change',
          expectExit: 13,
          expectContains: 'property State::respond_in_one is violated',
        },
      ],
    },
    {
      kind: 'qa',
      id: 'evidence',
      q: [
        'What does a diagnostic prefix tell us, and can we add fairness to try to rule out the cycle?',
      ],
      a: [
        'A finite branching diagnostic points to or shows a failure; one path alone does not prove that no path to a target exists. Spock may show a cycle or a deadlock when that explains failure. This slice does not combine branching checks with model fairness, state or step constraints, symmetry, or views.',
      ],
    },
    {
      kind: 'law',
      title: 'The Law of Paths',
      body: [
        'An available route, a forced destination, and a deadline are three different promises. Name the one you mean.',
      ],
    },
  ],
  files: [],
  checks: [],
};
