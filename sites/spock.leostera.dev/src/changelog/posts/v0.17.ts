import type { ReleasePost } from '../types.ts';

export const V0_17: ReleasePost = {
  slug: 'v0.17',
  version: '0.17.0',
  tag: 'v0.17.0',
  prevTag: 'v0.16.0',
  date: '2026-12-12',
  dateLabel: 'Dec. 12, 2026',
  title: 'Higher-order functions, ghost fields, exact rationals, sized floats, and UTF-8 text',
  summary:
    'Spock 0.17.0 expands the core specification language with defunctionalized higher-order functions, fn(...) closures (with automatic spock fmt migration from |...|), generic functions, collection and relational combinators, non-interfering #field ghost state, Result<T, E> and ?, match guards, struct destructuring, UTF-8 Char/String, sized IEEE/OCP floats (f8..f64), and exact Rational numbers.',
  intro: [
    'Spock 0.17.0 is a major language release. You can now write higher-order specifications, generic helpers, graph reachability invariants, non-interfering proof state, fallible pipelines with `Result<T, E>` and `?`, exact fractions with `Rational`, IEEE/OCP floating-point models (`f8`..`f64`), and UTF-8 protocol specs — all checked across BFS, Cranelift JIT, and Z3/cvc5 SMT.',
    'If you are upgrading existing `.spock` specs from 0.16.0, note the single breaking syntax change: **`|...|` pipe closures were replaced by `fn(...) { ... }`** and **`spock fmt` migrates every file automatically** (see the migration guide below).',
  ],
  installCmd: 'curl -fsSL https://spock.leostera.dev/install.sh | sh',
  sections: [
    {
      id: 'migration',
      heading: 'Breaking change & automatic migration: |...| → fn(...) { ... }',
      blocks: [
        {
          kind: 'callout',
          title: 'Upgrading from 0.16.0 (for humans and coding agents)',
          text: 'Spock 0.17.0 removes `|x| expr` and `|| expr` pipe-closure syntax in favor of a single uniform `fn(...) { ... }` syntax everywhere (higher-order calls, `eventually(...)`, `always(...)`, `leads_to(...)`, `weakly_fair(...)`, `strongly_fair(...)`, and `changes(...)`). Run `spock fmt` on your spec directory to rewrite every legacy closure automatically before running `spock check`.',
        },
        {
          kind: 'code',
          lang: 'terminal',
          caption: 'Automatic one-command migration across a repository',
          code: '$ spock fmt spec/ examples/\n$ spock fmt --check spec/ examples/\n$ spock check spec/',
        },
        {
          kind: 'table',
          caption: 'Before / after migration cheatsheet',
          headers: ['0.16 syntax (rejected by spock check)', '0.17 syntax (auto-written by spock fmt)'],
          rows: [
            ['`eventually(\\|s: State\\| s.done)`', '`eventually(fn(s: State) { s.done })`'],
            ['`weakly_fair(\\|s: State\\| s.step(p))`', '`weakly_fair(fn(s: State) { s.step(p) })`'],
            ['`always(\\|s: State, t: State\\| t.x >= s.x)`', '`always(fn(s: State, t: State) { t.x >= s.x })`'],
            ['`\\|\\| default_value()`', '`fn() { default_value() }`'],
            ['`xs.map(\\|x\\| x * 2)`', '`xs.map(fn(x) { x * 2 })`'],
          ],
        },
        {
          kind: 'p',
          text: '`spock fmt` preserves comments, avoids double braces when a pipe closure already wraps a block (`|x| { ... }` → `fn(x) { ... }`), handles nested closures (`|x| |y| x + y` → `fn(x) { fn(y) { x + y } }`), and keeps single-expression closures compact on one line. If `spock check` sees an unmigrated pipe closure, it emits a direct error pointing to `spock fmt`.',
        },
      ],
    },
    {
      id: 'hofs-generics',
      heading: 'Higher-order functions, generic fn, and collection combinators',
      blocks: [
        {
          kind: 'p',
          text: 'Functions and closures are now first-class values (`fn(A, B) -> R`) backed by whole-program defunctionalization, so every function value has decidable structural equality and hashing across BFS, Cranelift JIT, and SMT. Generic free functions (`fn map_seq<A, B>(...)`) support both turbofish (`id::<Int>`) and two-pass bidirectional type inference.',
        },
        {
          kind: 'bullets',
          items: [
            '**Collection HOFs:** `.map`, `.filter`, `.fold`, `.flat_map`, `.find`, `.any`, `.all`, `.count` on `Set<T>` and `Seq<T>`; `.map_values`, `.filter`, `.any`, `.all` on `Map<K, V>`.',
            '**`Option<T>` & `Result<T, E>` combinators:** `.is_some`, `.is_none`, `.is_ok`, `.is_err`, `.unwrap_or`, `.map`, `.map_err`, `.and_then`, `.filter`.',
            '**Zero-overhead beta-reduction:** Literal `fn(...) { ... }` callbacks in `Set`, `Map`, `Seq::{any,all}`, `Option`, and `Result` HOFs inline directly into native IR comprehensions/quantifiers (zero `__Fn_N` allocation, zero `__apply_N` dispatch, and clean SMT quantifiers), and single-arm zero-capture function types skip `Match` tag dispatch — all verified by Z3 and cvc5 equivalence proofs.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/generic_pipeline.spock',
          code: 'fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> {\n    xs.map(f)\n}\n\nfn within_limits(self) -> Bool {\n    self.readings.all(fn(v) { v >= 0 && v <= 10 })\n        && self.readings.fold(0, fn(acc, v) { acc + v }) <= 30\n}',
        },
      ],
    },
    {
      id: 'relational',
      heading: 'Relational & transitive-closure operators on Set<(A, B)>',
      blocks: [
        {
          kind: 'p',
          text: 'Binary relations stored as `Set<(A, B)>` and `Set<(A, A)>` now support `.domain()`, `.range()`, `.transpose()`, `.join(other)`, `.closure()` (non-reflexive transitive closure), `.rclosure()` (reflexive-transitive closure), and `.reachable(start)` directly — making deadlock-cycle and dependency invariants one-liners.',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/wait_for_deadlock.spock',
          code: 'fn acyclic_wait_for(self) -> Bool {\n    let edges = self.wait_for_graph();\n    let tr = edges.closure();\n    all tx: Tx { !((tx, tx) in tr) }\n        && all (tx, holder) in edges { !(tx in edges.reachable(holder)) }\n}',
        },
      ],
    },
    {
      id: 'ghost-fields',
      heading: 'Non-interfering #field ghost state',
      blocks: [
        {
          kind: 'p',
          text: 'Prefix any `State` field with `#` (such as `#total_deposited` or `#history`) to declare **ghost / auxiliary proof state**. Spock statically proves non-interference at typecheck time: ghost fields can be read in invariants, constraints, and updates to other ghost fields, but can never influence action guards (`require`, `if`, `match`), choice domains, or observable fields.',
        },
        {
          kind: 'bullets',
          items: [
            '**Explicit everywhere:** Accessed as `self.#field`, updated in `State { ..self, #field: v }`, and bound via `let State { #field, .. } = self;` (binding `field`).',
            '**Automatic trace evolution:** `spock trace` evolves omitted `#field` values automatically while checking real implementation traces that never log proof-only state.',
            '**COI erasure with mechanized bisimulation proof:** When a checked safety model does not read a dead `#log` / `#seen` ghost field (even under `let State { x, .. } = self;` destructuring), Cone-of-Influence reduction projects the ghost field away across BFS, Cranelift JIT, Metal GPU, and SMT.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/escrow_ghost.spock',
          code: 'struct State {\n    held: Int,\n    #total_deposited: Int,\n    #total_released: Int,\n}\n\nfn conserved(self) -> Bool {\n    let State { held, #total_deposited, #total_released } = self;\n    held >= 0 && held + total_released == total_deposited\n}',
        },
      ],
    },
    {
      id: 'ergonomics',
      heading: 'Result<T, E>, ?, match guards, and struct destructuring',
      blocks: [
        {
          kind: 'p',
          text: 'Writing multi-step validation and protocol handlers is now much cleaner without boilerplate nested matches:',
        },
        {
          kind: 'bullets',
          items: [
            '**Built-in `Result<T, E>` (`Ok`/`Err`) & `?`:** Propagate errors across `Result<T, E>` and `Option<T>` functions (and user-defined `type Result` cleanly shadows the built-in).',
            '**`match` guards (`Pat if cond => expr`):** Arbitrary boolean guards on match arms, with exhaustiveness checking counting only unguarded arms.',
            '**Struct destructuring:** `let Order { subtotal, discount } = order;`, partial `..` patterns, and nested struct patterns in `let`, `match`, `require let`, and `fn(...)` parameters.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/order_pipeline.spock',
          code: 'fn check_discount(o: Order) -> Result<Int, Reject> {\n    match o {\n        Order { subtotal, discount } if discount < 0 || discount > subtotal => {\n            Err(DiscountTooLarge)\n        }\n        Order { discount, .. } => Ok(discount),\n    }\n}\n\nfn net_total(o: Order) -> Result<Int, Reject> {\n    let sub = check_subtotal(o)?;\n    let disc = check_discount(o)?;\n    Ok(sub - disc)\n}',
        },
      ],
    },
    {
      id: 'numbers-text',
      heading: 'Exact Rational, sized IEEE/OCP floats (f8..f64), and UTF-8 Char/String',
      blocks: [
        {
          kind: 'bullets',
          items: [
            '**Exact `Rational`:** Canonical `gcd`-normalized exact fractions (`Rational::new(1, 3)`, `Rational::from_int(n)`, `n.to_rational()`, exact decimal inference `let half: Rational = 0.5;`, `.num()`, `.den()`, `.abs()`, `.floor()`, `.ceil()`, `.trunc()`, `.round()`, `.is_int()`). Ideal for BFT quorums (`votes > Rational::new(2, 3) * n`), fee splits, and conservation invariants (`1/3 + 1/3 + 1/3 == 1`). Encodes directly to linear SMT `Real` (`LIRA`) in Z3/cvc5 (with a soundness guard refusing nonlinear `x * x` where `Q != R`).',
            '**Sized floats (`f8`, `f16`, `f32`, `f64`):** IEEE 754 binary16/32/64 plus OCP FP8 E4M3FN (`f8`) with canonical `NaN`, signed zero, infinities, checked conversions, and SMT `FloatingPoint` support for `f16`/`f32`/`f64` (catching real rounding, overflow, and `NaN` bugs).',
            '**Unicode `Char` and UTF-8 `String`:** Full scalar values (`\'a\'`, `\'🖖\'`), `.chars()`, `String::from_chars(...)`, `.len()`, `.starts_with`, `.ends_with`, `.concat`, `.slice`, lexicographic ordering, and SMT `String` theory support.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/quorum_rational.spock',
          code: 'let all_nodes: Set<Node> = {n for n: Node};\nlet n = all_nodes.len().to_rational();\nlet threshold = Rational::new(2, 3) * n;\nrequire qa.len().to_rational() > threshold;',
        },
      ],
    },
    {
      id: 'examples',
      heading: 'Six new runnable examples',
      blocks: [
        {
          kind: 'p',
          text: 'Every new 0.17.0 feature has a self-contained pair of passing and intentionally failing models in `examples/`:',
        },
        {
          kind: 'bullets',
          items: [
            '`examples/wait_for_deadlock.spock` — relational `.closure()` and `.reachable()` lock-ordering check.',
            '`examples/escrow_ghost.spock` — `#field` ghost state conservation and struct destructuring.',
            '`examples/order_pipeline.spock` — `Result<T, E>`, `?`, `match` guards, and struct destructuring.',
            '`examples/generic_pipeline.spock` — generic `fn<A, B>`, `fn(...)` closures, and collection HOFs.',
            '`examples/protocol_frames.spock` — UTF-8 `String`/`Char` headers and `f32` thresholds.',
            '`examples/quorum_rational.spock` — BFT supermajority quorum intersection using exact `Rational` arithmetic.',
          ],
        },
      ],
    },
  ],
};
