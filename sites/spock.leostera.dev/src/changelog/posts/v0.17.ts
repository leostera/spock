import type { ReleasePost } from '../types.ts';

export const V0_17: ReleasePost = {
  slug: 'v0.17',
  version: '0.17.0',
  tag: 'v0.17.0',
  prevTag: 'v0.16.0',
  date: '2026-12-12',
  dateLabel: 'Dec. 12, 2026',
  title: 'Higher-order functions, ghost state, exact rationals, sized floats, and GPU numeric search',
  summary:
    'Spock 0.17.0 expands the language with defunctionalized higher-order functions, generic fn, relational .closure()/.reachable(), non-interfering #field ghost state, Result<T, E> and ?, match guards, struct destructuring, UTF-8 Char/String, sized IEEE/OCP floats (f8..f64), exact Rational numbers, and native Metal GPU acceleration for Rational, f32, f16, and Char — with zero runtime overhead and mechanized Z3/cvc5 soundness proofs.',
  intro: [
    'Spock 0.17.0 is out. This release makes `.spock` specs dramatically more expressive — adding higher-order functions, generic helpers, graph reachability invariants, non-interfering `#field` proof state, `Result<T, E>` + `?`, `match` guards, struct destructuring, UTF-8 text, sized IEEE/OCP floats (`f8`..`f64`), and exact `Rational` arithmetic — while running **33× to 60× faster** than TLC on rational models, **43× to 45× faster** than Dafny on unbounded rational proofs, and **up to 23.5× faster** on relational reachability, with **0.98× geomean** (no regression) across existing 0.16 specs.',
    'If you already have Spock installed, you can upgrade to 0.17.0 with:',
  ],
  installCmd: 'curl -fsSL https://spock.leostera.dev/install.sh | sh',
  sections: [
    {
      id: 'numbers-text',
      heading: 'Exact Rational, sized IEEE/OCP floats, UTF-8 text, and Metal GPU support',
      blocks: [
        {
          kind: 'p',
          text: 'Distributed protocols, financial ledgers, rate limiters, and control loops constantly hit the limits of plain integers: BFT supermajorities (`> 2/3 * n`), basis-point fee splits (`3/1000`), fractional token buckets (`5/3` refill), and floating-point drift or `NaN` bugs. Encoding fractions by hand as `[num, den]` tuples with manual GCD in every action bloats specs and crushes model-checking speed.',
        },
        {
          kind: 'bullets',
          items: [
            '**Exact `Rational`:** Canonical `gcd`-normalized fractions (`Rational::new(1, 3)`, `Rational::from_int(n)`, `n.to_rational()`, exact decimal inference `let half: Rational = 0.5;`, `.num()`, `.den()`, `.abs()`, `.floor()`, `.ceil()`, `.trunc()`, `.round()`, `.is_int()`). Small rationals (`|num| < 2^27`, `den < 2^28`) pack unboxed into a single 64-bit immediate `Word` (`Tag::SmallRat`) with zero heap allocation, spilling seamlessly to arbitrary precision when larger. Encodes directly to linear SMT `Real` (`LIRA`) in Z3/cvc5, with a soundness guard refusing nonlinear `x * x` where `Q != R`.',
            '**Sized floats (`f8`, `f16`, `f32`, `f64`):** IEEE 754 binary16/32/64 plus OCP FP8 E4M3FN (`f8`) with canonical `NaN`, signed zero (`-0.0 == +0.0`), infinities, IEEE `round_ties_even()`, and SMT `FloatingPoint` support for `f16`/`f32`/`f64` so you can catch real `0.1 × 10` drift and overflow-to-`NaN` bugs.',
            '**Unicode `Char` and UTF-8 `String`:** Full Unicode scalar values (`\'A\'`, `\'λ\'`, `\'🖖\'`), `.code()`, `.is_ascii()`, `.len_utf8()`, `.chars()`, `String::from_chars(...)`, `.len()`, `.starts_with`, `.ends_with`, `.concat`, `.slice`, and SMT `String` theory support.',
            '**Native Metal GPU acceleration (`--gpu`):** `Rational`, `f32`, `f16`, and `Char` now run directly on Apple Silicon Metal GPUs with strict IEEE-754 compliance (`fast_math_enabled = false`, bit-level NaN checks, exact `rint()` ties-to-even rounding) and checked 64-bit `(i32, u32)` rational overflow detection that falls back cleanly to CPU rather than wrapping silently.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/quorum_rational.spock — exact BFT supermajority without integer cross-multiplication hacks',
          code: `let all_nodes: Set<Node> = {n for n: Node};
let n = all_nodes.len().to_rational();
let threshold = Rational::new(2, 3) * n;
require qa.len().to_rational() > threshold;`,
        },
        {
          kind: 'table',
          caption: 'Track 1 — Explicit-state Rational BFS vs. TLC hand-encoded [num, den] + GCD (Apple M4 Pro, --no-cache, exact parity)',
          headers: ['Model', 'Exact states', 'Spock 0.17 (1w)', 'Spock 0.17 (12w)', 'TLC (1w)', 'TLC (12w)', 'Speedup (1w)'],
          numericCols: [1, 2, 3, 4, 5, 6],
          rows: [
            ['Dual Token Bucket (5/3 & 7/4)', '13,094', '15.9 ms', '15.6 ms', '951.2 ms', '772.2 ms', '59.8×'],
            ['Fee-Split Ledger (3/1000)', '9,433', '25.9 ms', '15.0 ms', '1.53 s', '894.9 ms', '59.2×'],
            ['BFT Quorum Intersection (N = 8)', '50,690', '43.7 ms', '50.3 ms', '1.45 s', '1.22 s', '33.2×'],
          ],
        },
        {
          kind: 'table',
          caption: 'Track 2 — Unbounded inductive Rational (LIRA) proofs vs. Dafny real (Apple M4 Pro)',
          headers: ['Model', 'Spock prove (Z3)', 'Spock prove (cvc5)', 'Dafny (real)', 'Raw Z3', 'Spock vs. Dafny'],
          numericCols: [1, 2, 3, 4, 5],
          rows: [
            ['Fee-Split Conservation (3/1000)', '22.4 ms', '23.2 ms', '982.4 ms', '8.1 ms', '43.9×'],
            ['Token Bucket Capacity (5/3 refill)', '21.8 ms', '22.5 ms', '937.8 ms', '7.7 ms', '43.0×'],
            ['3-Way Revenue Split (1/6 + 1/3 + 1/2 = 1)', '21.3 ms', '22.3 ms', '949.8 ms', '7.9 ms', '44.5×'],
          ],
        },
        {
          kind: 'table',
          caption: 'Track 3 — IEEE-754 f32 verification vs. CBMC float (Apple M4 Pro)',
          headers: ['Model', 'Verdict', 'Spock check (1w)', 'Spock prove (Z3)', 'CBMC (float)', 'Spock vs. CBMC'],
          numericCols: [2, 3, 4, 5],
          rows: [
            ['Guarded f32 Thermostat (safe)', 'safe', '7.5 ms', '21.6 ms', '224.7 ms', '29.9×'],
            ['IEEE f32 0.1×10 Drift', 'bug found', '6.8 ms', '—', '42.6 ms', '6.3×'],
            ['IEEE f32 Overflow → NaN', 'bug found', '7.2 ms', '—', '259.2 ms', '36.1×'],
          ],
        },
        {
          kind: 'table',
          caption: 'Metal GPU numeric search on Apple M4 Pro (--no-cache, exact canonical states)',
          headers: ['Model', 'Exact states', 'Generated', 'CPU (1w)', 'CPU (12w)', 'Metal GPU (BFS)'],
          numericCols: [1, 2, 3, 4, 5],
          rows: [
            ['3-Bucket Rational (5/3, 7/4, 3/5)', '499,041', '2,949,520', '361.8 ms', '142.2 ms', '151.9 ms (76.8 ms)'],
            ['3-Sensor IEEE f32 Grid (0.5° steps)', '531,441', '3,149,281', '372.5 ms', '225.9 ms', '136.6 ms (63.4 ms)'],
          ],
        },
        {
          kind: 'links',
          items: [{ label: 'See the full benchmark matrix →', href: '/benchmarks' }],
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
            '**Zero-overhead beta-reduction & fusion:** Literal `fn(...) { ... }` callbacks in `Set`, `Map`, `Seq::{any,all}`, `Option`, and `Result` HOFs inline directly into native comprehensions/quantifiers, and chained `Set::{filter, map, any, all}` on `SetOf` receivers fuse into a single pass with zero intermediate `Set` allocations.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/generic_pipeline.spock',
          code: `fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> {
    xs.map(f)
}

fn within_limits(self) -> Bool {
    self.readings.all(fn(v) { v >= 0 && v <= 10 })
        && self.readings.fold(0, fn(acc, v) { acc + v }) <= 30
}`,
        },
      ],
    },
    {
      id: 'relational',
      heading: 'Relational & transitive-closure operators on Set<(A, B)>',
      blocks: [
        {
          kind: 'p',
          text: 'Binary relations stored as `Set<(A, B)>` and `Set<(A, A)>` now support `.domain()`, `.range()`, `.transpose()`, `.join(other)`, `.closure()` (non-reflexive transitive closure), `.rclosure()` (reflexive-transitive closure), and `.reachable(start)` directly — turning hand-written recursive fixpoints into readable one-liners.',
        },
        {
          kind: 'p',
          text: 'Under the hood, `.closure()`, `.reachable()`, and `.join()` compile to dedicated native VM/JIT ops (`Op1::RelClosure`, `Op2::RelReachable`, and `Op2::RelJoin`) — executing 64-bit bit-parallel Floyd-Warshall and frontier BFS for graphs up to 64 vertices (with exact BFS fallback for larger graphs) and linear hash-join for relational composition. Rewriting `specs/reachability_test.spock` to use `.reachable()` cuts runtime from **1,072.6 ms down to 45.6 ms (23.5× faster)**.',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/wait_for_deadlock.spock',
          code: `fn acyclic_wait_for(self) -> Bool {
    let edges = self.wait_for_graph();
    let tr = edges.closure();
    all tx: Tx { !((tx, tx) in tr) }
        && all (tx, holder) in edges { !(tx in edges.reachable(holder)) }
}`,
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
            '**Ghost-aware COI, POR, and SMT:** Cone-of-Influence projection now eliminates unused `#field`s even on liveness, fairness, and symmetry models (pinning non-ghost fields live and guarding ghost-only transitions against introducing stuttering loops), Partial-Order Reduction masks `#field` reads out of Peled C1 enablement closure, and `spock prove` attempts COI-projected SMT proofs first so Z3/cvc5 never encode dead ghost histories.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/escrow_ghost.spock',
          code: `struct State {
    held: Int,
    #total_deposited: Int,
    #total_released: Int,
}

fn conserved(self) -> Bool {
    let State { held, #total_deposited, #total_released } = self;
    held >= 0 && held + total_released == total_deposited
}`,
        },
      ],
    },
    {
      id: 'ergonomics',
      heading: 'Result<T, E>, ?, match guards, and struct destructuring',
      blocks: [
        {
          kind: 'p',
          text: 'Multi-step validation and protocol handlers are now much cleaner without nested `match` pyramids — and compile down to the same tight code as hand-inlined specs:',
        },
        {
          kind: 'bullets',
          items: [
            '**Built-in `Result<T, E>` (`Ok`/`Err`) & `?`:** Propagate errors across `Result<T, E>` and `Option<T>` functions (user-defined `type Result` cleanly shadows the built-in). Constructor-destructor `match` deforestation eliminates intermediate `Option`/`Result` heap allocations when matching on constructors returned directly or through `let`/`if`/non-recursive calls.',
            '**`match` guards (`Pat if cond => expr`):** Arbitrary boolean guards on match arms, with adjacent guard coalescing collapsing `(P if g => a, P => b)` into a single pattern match plus `if g { a } else { b }`.',
            '**Zero-copy struct destructuring:** `let State { x, y, .. } = self;` and nested struct patterns in `let`, `match`, `require let`, and `fn(...)` parameters keep destructured `State` fields lazy (`Bind::StateField`) so in-place slot updates (`CopyField` + `PutSlot`) still fire directly.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/order_pipeline.spock',
          code: `fn check_discount(o: Order) -> Result<Int, Reject> {
    match o {
        Order { subtotal, discount } if discount < 0 || discount > subtotal => {
            Err(DiscountTooLarge)
        }
        Order { discount, .. } => Ok(discount),
    }
}

fn net_total(o: Order) -> Result<Int, Reject> {
    let sub = check_subtotal(o)?;
    let disc = check_discount(o)?;
    Ok(sub - disc)
}`,
        },
      ],
    },
    {
      id: 'performance',
      heading: 'Zero-cost abstractions — measured and mechanized',
      blocks: [
        {
          kind: 'p',
          text: 'Every new language feature in 0.17 was benchmarked against unmodified 0.16 specs and backed by mechanized Z3 and cvc5 soundness proofs. Across 14 existing benchmark specs (5.20 million exact states, `--no-cache`, 1 worker), Spock 0.17.0 achieves a **0.981× geomean** vs. 0.16.0 (~2% faster). Rewriting seven real specs in idiomatic 0.17 style yields a **1.005× geomean** on the six algorithmic-equivalent specs and a **23.5× speedup** with `.reachable()`.',
        },
        {
          kind: 'table',
          caption: 'Modernizing 7 real specs to idiomatic 0.17 syntax (Apple M4 Pro, --no-cache, 1 worker, exact state parity)',
          headers: ['Spec', '0.17 features used', 'Exact states', '0.16 style', '0.17 style', 'Ratio'],
          numericCols: [2, 3, 4, 5],
          rows: [
            ['lamport_mutex', 'generic fn, guards, destructuring, HOFs, #ghost', '724,274', '1,014.4 ms', '1,035.9 ms', '1.021×'],
            ['bakery', 'match guards, destructuring, Set::all', '655,200', '934.8 ms', '943.2 ms', '1.009×'],
            ['paxos', 'Set::{filter,map,any,all}, destructuring', '189,315', '1,292.4 ms', '1,297.9 ms', '1.004×'],
            ['allocator_implementation', 'Set HOFs, generic fn, destructuring', '17,701', '912.3 ms', '912.2 ms', '1.000×'],
            ['readers_writers', 'Set HOFs, match guard, destructuring', '21,527', '484.2 ms', '480.9 ms', '0.993×'],
            ['bcast_byz', 'Set::{all,any}, destructuring, Rational', '14,469', '452.1 ms', '452.6 ms', '1.001×'],
            ['reachability_test', 'built-in .reachable(), Set::all', '—', '1,072.6 ms', '45.6 ms', '0.043× (23.5× faster)'],
          ],
        },
        {
          kind: 'p',
          text: 'Every new compiler and runtime optimization is backed by **8 mechanized SMT theorems** discharged by both Z3 and cvc5 (`crates/spock_smt/tests/optimization_proofs.rs`): HOF beta-reduction equivalence, single-arm `__apply` collapse, ghost non-interference & liveness COI stutter guards, linear `Rational` `LIRA` soundness & nonlinear refusal, `SmallRat` `QF_BV`/`QF_NIA` bijection and overflow-free ordering, GPU 64-bit `Rational` XOR overflow guards, and bitset Warshall/BFS equivalence universally quantified over all 65,536 4-vertex graphs.',
        },
      ],
    },
    {
      id: 'examples',
      heading: 'Nine new runnable examples',
      blocks: [
        {
          kind: 'p',
          text: 'Every new 0.17.0 feature ships with self-contained passing and intentionally failing models in `examples/`:',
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
            '`examples/token_bucket_rational.spock` — dual fractional token bucket (`5/3` & `7/4` refill) verified via BFS & `spock prove`.',
            '`examples/fee_split_rational.spock` — basis-point fee split conservation vs. integer rounding dust.',
            '`examples/fp_drift_vs_rational.spock` — side-by-side IEEE `f32` `0.1 × 10` drift & `f16` overflow-to-`NaN` bugs vs. exact `Rational`.',
          ],
        },
      ],
    },
    {
      id: 'upgrading',
      heading: 'Upgrading to 0.17.0 (automatic migration: |...| → fn(...) { ... })',
      blocks: [
        {
          kind: 'callout',
          title: 'Single breaking syntax change — auto-migrated by spock fmt',
          text: 'Spock 0.17.0 replaces legacy `|x| expr` and `|| expr` pipe closures with one uniform `fn(...) { ... }` syntax everywhere (HOFs, `eventually(...)`, `always(...)`, `leads_to(...)`, `weakly_fair(...)`, `strongly_fair(...)`, and `changes(...)`). Run `spock fmt` on your spec directory to rewrite every file automatically before running `spock check`.',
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
          kind: 'code',
          lang: 'terminal',
          code: `# Upgrade Spock
$ curl -fsSL https://spock.leostera.dev/install.sh | sh

# Or via Cargo / npm
$ cargo install --locked spock-cli --version 0.17.0
$ npm install -D spock-cli@0.17.0

# Auto-migrate legacy |...| closures and verify
$ spock fmt spec/ examples/
$ spock check spec/`,
        },
      ],
    },
  ],
};
