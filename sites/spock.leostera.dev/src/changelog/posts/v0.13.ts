import type { ReleasePost } from '../types.ts';

export const V0_13: ReleasePost = {
  slug: 'v0.13',
  version: '0.13.0',
  tag: 'v0.13.0',
  prevTag: 'v0.12.0',
  date: '2026-12-05',
  dateLabel: 'Dec. 5, 2026',
  title: 'Past, bounded, branching & probabilistic properties, machine integers, and Lean 4 proofs',
  summary:
    'Ask recovery, deadline, history, and probabilistic delivery questions in the same spec, model exact u8..u64/i8..i64 overflow behavior, and rely on a 12,087-line Lean 4 formalization of Typed TLA.',
  ogImage: 'https://spocklang.dev/og/v0.13.png',
  intro: [
    'Spock 0.13.0 expands the kinds of questions you can ask about a system without reaching for extra tools or hand-coded ghost variables — while mechanizing Typed TLA’s core semantics in Lean 4.',
  ],
  installCmd: 'cargo install --locked spock-cli --version 0.13.0',
  sections: [
    {
      id: 'logics',
      heading: 'Ask richer temporal and probabilistic questions on the same model',
      blocks: [
        {
          kind: 'p',
          text: 'Standard invariants and LTL liveness do not easily express deadlines, recovery paths, or randomized retries. In 0.13.0, you can write all four directly in `.spock`:',
        },
        {
          kind: 'bullets',
          items: [
            '**History without ghost variables (`once`, `since`):** Assert that every published release was reviewed earlier on that same run.',
            '**Hard step deadlines (`within(k)`):** Require a response or release within a fixed number of non-stuttering state changes.',
            '**Recovery routes (`possibly`, `always_possibly`, `inevitably`):** Verify that even after failures, a path back to a healthy state always exists.',
            '**Randomized protocols (`almost_surely` + `random`):** Check probability-one delivery over random choices even against an adversarial scheduler.',
          ],
        },
        {
          kind: 'links',
          items: [{ label: 'See worked examples for every logic →', href: '/features' }],
        },
      ],
    },
    {
      id: 'ints-and-lean',
      heading: 'Exact machine integers, TypeScript trace types, and Lean 4 mechanization',
      blocks: [
        {
          kind: 'bullets',
          items: [
            '**Fixed-width integers (`u8`–`u64`, `i8`–`i64`):** Specify exact checked, wrapping (`wrapping_add`), and saturating (`saturating_add`) arithmetic across checking, tracing, and proofs.',
            '**TypeScript trace declarations:** Generate `.d.ts` definitions straight from a spec for Node, Bun, and Vitest trace tests.',
            '**Mechanized in Lean 4:** Formalized the expression algebra, fixed-width arithmetic, action semantics, symmetry quotients, refinement mappings, EPR decidability, and Büchi tableau in 12,087 lines of zero-`sorry` Lean 4.',
          ],
        },
        {
          kind: 'links',
          items: [{ label: 'Read the research papers →', href: '/research' }],
        },
      ],
    },
  ],
};
