import type { Chapter } from '../types.ts';

export const ch12: Chapter = {
  number: 12,
  slug: 'machine-arithmetic',
  title: 'Machine Arithmetic',
  subtitle: 'checked arithmetic, wrapping sequences, and exact trace values',
  summary:
    'Run the same packet counter with wrapping and saturating arithmetic, and see the error at the byte boundary.',
  blocks: [
    {
      kind: 'qa',
      id: 'boundary',
      q: [
        'A packet carries a byte-sized sequence number. It starts at `254u8`. What number must follow `255u8` if the protocol specifies modulo 256?',
      ],
      a: [
        '`0u8`. Use `wrapping_add(1u8)` to name that rule. `saturating_add(1u8)` stays at `255u8`; plain `+` raises an evaluation error at the boundary rather than silently choosing either policy.',
      ],
    },
    {
      kind: 'qa',
      id: 'two',
      q: ['Will a test that sends just one packet distinguish saturation from wrapping?'],
      a: [
        'No. Both advance from `254u8` to `255u8`. The second send is the first distinguishing step. `wrap_safe` passes; `clamped_sequence` fails `State::sequence_advances` on that step.',
      ],
    },
    {
      kind: 'example',
      filename: 'examples/sequence_window.spock',
      checks: [
        {
          model: 'wrap_safe',
          expectExit: 0,
          expectContains: 'wrap_safe:',
        },
        {
          model: 'clamped_sequence',
          expectExit: 13,
          expectContains: 'step property State::sequence_advances is violated',
        },
      ],
    },
    {
      kind: 'qa',
      id: 'step',
      q: ['Why is `sequence_advances` a step property rather than an invariant of each state?'],
      a: [
        'Both `0u8` and `255u8` are valid standalone values. The rule compares `self` with `next`: the sequence must advance modulo 256 and the separate stream identifier must stay the same. The violation names a concrete step, unlike a diagnostic for a probability property.',
      ],
    },
    {
      kind: 'qa',
      id: 'type',
      q: [
        'Could we add `1u64` to the sequence, or cast a stream identifier to a byte to get its low bits?',
      ],
      a: [
        'The two widths are different types. Casts check the destination bounds; they do not truncate. Use an explicit conversion only when it fits. A fixed-width field does not oblige Spock to enumerate every value of that type; for a choice in this fragment, give it an explicit finite set.',
      ],
    },
    {
      kind: 'qa',
      id: 'json',
      q: [
        'The stream ID is `18446744073709551615u64`. Can we record it as a JavaScript number and replay the trace?',
      ],
      a: [
        'No. A JavaScript number cannot preserve that integer. Use the suffixed literal in a text trace. In JSON the decimal is a string and the tag is part of the value; a different width or a bare JSON number is not accepted.',
      ],
      aCode: {
        look: 'editor',
        text: '{"type":"u64","value":"18446744073709551615"}',
      },
    },
    {
      kind: 'law',
      title: 'The Law of the Boundary',
      body: [
        'Model the width and overflow policy your protocol depends on. Check the step that crosses the boundary.',
      ],
    },
  ],
  files: [],
  checks: [],
};
