import type { ReleasePost } from '../types.ts';

export const V0_17: ReleasePost = {
  slug: 'v0.17',
  version: '0.17.0',
  tag: 'v0.17.0',
  prevTag: 'v0.16.0',
  date: '2026-12-12',
  dateLabel: 'Dec. 12, 2026',
  title: 'Exact rationals, sized floats, graph relations, and ghost state',
  summary:
    'Spock 0.17.0 expands what you can model cleanly — adding exact Rational numbers, sized IEEE/OCP floats (f8, f16, f32, f64), UTF-8 text, built-in graph reachability, non-interfering ghost state, Result + ?, and Metal GPU support for numeric search — while keeping zero runtime overhead.',
  ogImage: 'https://spocklang.dev/og/v0.17.png',
  intro: [
    'Spock 0.17.0 is out. Until now, modeling systems that deal in fractions, floating-point math, text protocols, or graph cycles meant reaching for awkward integer workarounds. This release brings those domains directly into `.spock` — along with everyday language tools like higher-order functions, generic helpers, `Result` + `?`, `match` guards, struct destructuring, and proof-only ghost state.',
    'All of it ships with zero runtime penalty on existing specs (a **0.98× geomean** vs. 0.16 across our regression suite), runs **33× to 60× faster** than TLC on rational models, and speeds up relational reachability by **23.5×**.',
    'If you already have Spock installed, you can upgrade to 0.17.0 with:',
  ],
  installCmd: 'curl -fsSL https://spocklang.dev/install.sh | sh',
  sections: [
    {
      id: 'rationals',
      heading: 'Exact fractions with Rational',
      blocks: [
        {
          kind: 'p',
          text: 'Real systems constantly deal in ratios that integers handle poorly: a Byzantine quorum needs more than `2/3` of nodes, a payment ledger splits a `3/1000` fee across accounts, and a rate limiter refills at `5/3` tokens per tick. In an integer-only model checker, you have to carry `[numerator, denominator]` pairs around by hand and write your own GCD reduction in every action — which makes specs noisy and slows state exploration to a crawl.',
        },
        {
          kind: 'p',
          text: 'Spock 0.17 adds a built-in **`Rational`** type for exact, automatically reduced fractions. You can construct fractions with `Rational::new(2, 3)`, convert integers with `.to_rational()`, or write exact decimal literals like `let half: Rational = 0.5;` — and then add, subtract, multiply, divide, and compare them without rounding errors or manual cross-multiplication.',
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
          kind: 'p',
          text: 'Under the hood, small rationals fit directly inside a single 64-bit machine word with zero heap allocation, spilling transparently to arbitrary-precision integers only if a numerator or denominator grows huge. When you run `spock prove` for an unbounded proof, linear rational constraints translate directly to Z3 and cvc5’s real-arithmetic solvers — while safely refusing nonlinear equations like `x * x == 2` where rational and real solutions could diverge.',
        },
        {
          kind: 'p',
          text: 'On explicit-state search, avoiding manual tuple-and-GCD encoding makes a huge difference. Here is Spock 0.17 compared against TLC on three rational models with exact state parity:',
        },
        {
          kind: 'table',
          caption: 'Explicit-state Rational BFS vs. TLC hand-encoded [num, den] + GCD (Apple M4 Pro, --no-cache)',
          headers: ['Model', 'Exact states', 'Spock 0.17 (1w)', 'Spock 0.17 (12w)', 'TLC (1w)', 'TLC (12w)', 'Speedup (1w)'],
          numericCols: [1, 2, 3, 4, 5, 6],
          rows: [
            ['Dual Token Bucket (5/3 & 7/4)', '13,094', '15.9 ms', '15.6 ms', '951.2 ms', '772.2 ms', '59.8×'],
            ['Fee-Split Ledger (3/1000)', '9,433', '25.9 ms', '15.0 ms', '1.53 s', '894.9 ms', '59.2×'],
            ['BFT Quorum Intersection (N = 8)', '50,690', '43.7 ms', '50.3 ms', '1.45 s', '1.22 s', '33.2×'],
          ],
        },
        {
          kind: 'p',
          text: 'For unbounded inductive invariants — proving conservation laws or capacity bounds for *any* number of steps — `spock prove` discharges the same rational specs in ~22 ms on both Z3 and cvc5:',
        },
        {
          kind: 'table',
          caption: 'Unbounded inductive Rational proofs vs. Dafny real (Apple M4 Pro)',
          headers: ['Model', 'Spock prove (Z3)', 'Spock prove (cvc5)', 'Dafny (real)', 'Raw Z3', 'Spock vs. Dafny'],
          numericCols: [1, 2, 3, 4, 5],
          rows: [
            ['Fee-Split Conservation (3/1000)', '22.4 ms', '23.2 ms', '982.4 ms', '8.1 ms', '43.9×'],
            ['Token Bucket Capacity (5/3 refill)', '21.8 ms', '22.5 ms', '937.8 ms', '7.7 ms', '43.0×'],
            ['3-Way Revenue Split (1/6 + 1/3 + 1/2 = 1)', '21.3 ms', '22.3 ms', '949.8 ms', '7.9 ms', '44.5×'],
          ],
        },
      ],
    },
    {
      id: 'floats-text-gpu',
      heading: 'Sized floats (f8, f16, f32, f64), UTF-8 text, and Metal GPU search',
      blocks: [
        {
          kind: 'p',
          text: 'Sometimes exact math is not what you want — you want to know what real hardware floating-point arithmetic will actually do in production. Spock 0.17 adds four sized float types: **`f8`**, **`f16`**, **`f32`**, and **`f64`**.',
        },
        {
          kind: 'p',
          text: '`f16`, `f32`, and `f64` match the IEEE 754 binary formats, complete with signed zero (`-0.0 == +0.0`), infinities, ties-to-even rounding, and canonical `NaN`. `f8` matches the OCP FP8 E4M3FN format commonly used in ML quantization. That means you can model control loops, sensor thresholds, or quantized math and let Spock catch real `0.1 × 10` rounding drift or overflow-to-`NaN` bugs — both through explicit search and through SMT floating-point proving (`f16`, `f32`, `f64`).',
        },
        {
          kind: 'p',
          text: 'Compared against CBMC’s floating-point verifier on three small `f32` models, Spock checks and finds bugs in single-digit milliseconds:',
        },
        {
          kind: 'table',
          caption: 'IEEE-754 f32 verification vs. CBMC float (Apple M4 Pro)',
          headers: ['Model', 'Verdict', 'Spock check (1w)', 'Spock prove (Z3)', 'CBMC (float)', 'Spock vs. CBMC'],
          numericCols: [2, 3, 4, 5],
          rows: [
            ['Guarded f32 Thermostat (safe)', 'safe', '7.5 ms', '21.6 ms', '224.7 ms', '29.9×'],
            ['IEEE f32 0.1×10 Drift', 'bug found', '6.8 ms', '—', '42.6 ms', '6.3×'],
            ['IEEE f32 Overflow → NaN', 'bug found', '7.2 ms', '—', '259.2 ms', '36.1×'],
          ],
        },
        {
          kind: 'p',
          text: 'Specs that model wire formats, route matching, or text protocols also no longer need to encode strings as arrays of integers. Spock 0.17 adds full Unicode **`Char`** (`\'A\'`, `\'λ\'`, `\'🖖\'`) and UTF-8 **`String`** values with standard string operations (slicing, prefix/suffix matching, concatenation, and character iteration), backed by SMT string theory for `spock prove`.',
        },
        {
          kind: 'p',
          text: 'Finally, `Rational`, `f32`, `f16`, and `Char` now run natively on Apple Silicon Metal GPUs (`--gpu`). The Metal backend disables fast-math shortcuts so `NaN` checks and ties-to-even rounding stay strictly IEEE-754 compliant, and uses checked 64-bit rational arithmetic that falls back cleanly to the CPU if a fraction ever overflows rather than wrapping silently:',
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
      heading: 'Higher-order functions and generic helpers',
      blocks: [
        {
          kind: 'p',
          text: 'As specs grow, you end up writing the same collection checks and transformations over and over — filtering sets of messages, folding sequences of sensor readings, or mapping values across a map. In Spock 0.17, functions and closures (`fn(x) { ... }`) are first-class values, and free functions can be generic (`fn map_seq<A, B>(...)`) with type inference.',
        },
        {
          kind: 'p',
          text: 'This makes specs much shorter without giving up model-checking guarantees:',
        },
        {
          kind: 'bullets',
          items: [
            '**Collection combinators everywhere:** `Set`, `Seq`, `Map`, `Option`, and `Result` all support familiar helpers like `.map`, `.filter`, `.fold`, `.any`, `.all`, `.find`, and `.and_then`.',
            '**Still hashable, comparable, and fast:** The compiler defunctionalizes function values across the whole program so every state remains decidably comparable and hashable for BFS, JIT, and SMT. Literal closures inline directly, and chained `Set` operations fuse into a single pass without allocating intermediate sets.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/generic_pipeline.spock — generic helpers and collection combinators',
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
      heading: 'Built-in graph reachability and relations',
      blocks: [
        {
          kind: 'p',
          text: 'Many distributed-systems invariants are really graph questions: does a lock wait-for graph contain a cycle? Can every node still reach the leader? Previously, expressing transitive closure in a spec meant writing a recursive fixpoint by hand and paying for repeated set unions at every state.',
        },
        {
          kind: 'p',
          text: 'In Spock 0.17, any set of pairs (`Set<(A, B)>`) supports built-in relational operators — including `.closure()` and `.rclosure()` for transitive closure, `.reachable(start)` for graph reachability, `.join(other)` for relation composition, plus `.domain()`, `.range()`, and `.transpose()`. Deadlock-freedom over a wait-for graph becomes a three-line invariant:',
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/wait_for_deadlock.spock — checking lock wait-for graphs for cycles',
          code: `fn acyclic_wait_for(self) -> Bool {
    let edges = self.wait_for_graph();
    let tr = edges.closure();
    all tx: Tx { !((tx, tx) in tr) }
        && all (tx, holder) in edges { !(tx in edges.reachable(holder)) }
}`,
        },
        {
          kind: 'p',
          text: 'Instead of evaluating nested loops in bytecode, `.closure()`, `.reachable()`, and `.join()` compile to dedicated native engine operations — using 64-bit bit-parallel graph traversal for graphs up to 64 vertices (with an exact BFS fallback for larger ones) and a linear hash-join for composition. Switching `specs/reachability_test.spock` from a hand-written fixpoint to `.reachable()` drops runtime from **1,072.6 ms down to 45.6 ms (23.5× faster)**.',
        },
      ],
    },
    {
      id: 'ghost-fields',
      heading: 'Ghost state for proofs without changing behavior',
      blocks: [
        {
          kind: 'p',
          text: 'When writing an invariant, you often need to remember history that the real system never stores — like the total amount ever deposited into an escrow, or the set of every message ever sent. If you add that counter as a normal field on `State`, two things go wrong: an action guard could accidentally read it and alter how your protocol behaves, and trace checking breaks because your real implementation never logs proof-only fields.',
        },
        {
          kind: 'p',
          text: 'Spock 0.17 solves this with **ghost fields**. Prefix any field on `State` with `#` (such as `#total_deposited`), and the typechecker statically proves non-interference: ghost fields can be inspected by invariants and used to update other ghost fields, but can never influence action guards, nondeterministic choices, or observable state.',
        },
        {
          kind: 'p',
          text: 'Marking proof-only state with `#` gives you three practical benefits:',
        },
        {
          kind: 'bullets',
          items: [
            '**Visually unmistakable:** Ghost fields carry `#` everywhere you declare, read, update, or destructure them (`self.#total_deposited`), so readers immediately know what belongs to the system vs. the proof.',
            '**Works seamlessly with real traces:** When `spock trace` validates logs from your production code, it automatically evolves omitted `#field` values alongside the trace.',
            '**Skipped automatically when unused:** Spock’s state-reduction passes (Cone-of-Influence, Partial-Order Reduction, and `spock prove`) automatically drop `#field`s that don’t affect the property being checked — now even on liveness, fairness, and symmetry models.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/escrow_ghost.spock — proving value conservation with #field ghost state',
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
      heading: 'Cleaner validation with Result, ?, match guards, and destructuring',
      blocks: [
        {
          kind: 'p',
          text: 'Real protocols spend a lot of code validating requests and unpacking state. Previously, chaining several checks meant nesting `match` expressions three or four levels deep.',
        },
        {
          kind: 'p',
          text: 'Spock 0.17 adds three familiar building blocks that keep multi-step logic flat without slowing down the engine:',
        },
        {
          kind: 'bullets',
          items: [
            '**Built-in `Result<T, E>` and `?`:** Return `Ok(value)` or `Err(reason)` and propagate errors with `?` (which also works on `Option<T>`). When a `match` immediately unpacks a freshly constructed `Result` or `Option`, the compiler skips allocating the wrapper altogether.',
            '**`match` guards:** Attach boolean conditions directly to match arms (`Order { subtotal, discount } if discount > subtotal => ...`), with adjacent guarded arms coalescing cleanly into a single pattern match.',
            '**Struct destructuring:** Unpack fields directly in `let`, `match`, `require let`, and function parameters (`let State { held, .. } = self;`). Destructuring `self` stays zero-copy under the hood so in-place state updates still fire directly.',
          ],
        },
        {
          kind: 'code',
          lang: 'spock',
          caption: 'examples/order_pipeline.spock — flat validation with Result, ?, guards, and destructuring',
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
      heading: 'Zero-cost abstractions, checked by Z3 and cvc5',
      blocks: [
        {
          kind: 'p',
          text: 'Expressive syntax only helps if you don’t hesitate to use it on large state spaces. Across 14 unmodified benchmark specs from 0.16 (5.20 million exact states, `--no-cache`), Spock 0.17.0 runs slightly faster overall (**0.981× geomean**).',
        },
        {
          kind: 'p',
          text: 'We also rewrote seven real specs in idiomatic 0.17 style — using HOFs, generic helpers, `match` guards, struct destructuring, ghost fields, `Rational`, and `.reachable()` — and checked exact state parity against their 0.16 versions. The six algorithmically identical specs sit right at **1.005× geomean** (essentially zero overhead), while `.reachable()` is **23.5× faster**:',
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
          text: 'Just as we proved 0.16’s state reductions sound in Lean 4, every new optimization in 0.17 is backed by **8 mechanized SMT theorems** verified by both Z3 and cvc5 (`crates/spock_smt/tests/optimization_proofs.rs`). Those proofs cover closure inlining, ghost non-interference and liveness-safe projection, linear rational soundness, unboxed small-rational packing and ordering, GPU 64-bit rational overflow checks, and bit-parallel graph reachability across all 65,536 four-vertex graphs — ensuring no fast path can silently hide a bug.',
        },
      ],
    },
    {
      id: 'examples',
      heading: 'Nine new runnable examples',
      blocks: [
        {
          kind: 'p',
          text: 'If you want to see these features in action — or try Spock for the first time — nine new self-contained specs are ready to run in `examples/`, each with both passing and intentionally failing models:',
        },
        {
          kind: 'bullets',
          items: [
            '`examples/quorum_rational.spock` — BFT supermajority quorum intersection using exact `Rational` arithmetic.',
            '`examples/token_bucket_rational.spock` — fractional rate limiter (`5/3` & `7/4` refill) verified with both BFS and `spock prove`.',
            '`examples/fee_split_rational.spock` — basis-point fee split conservation vs. integer rounding dust.',
            '`examples/fp_drift_vs_rational.spock` — side-by-side IEEE `f32` `0.1 × 10` drift and `f16` overflow-to-`NaN` bugs vs. exact `Rational`.',
            '`examples/protocol_frames.spock` — UTF-8 `String`/`Char` headers paired with `f32` thresholds.',
            '`examples/wait_for_deadlock.spock` — lock-ordering deadlock detection with `.closure()` and `.reachable()`.',
            '`examples/escrow_ghost.spock` — escrow value conservation using `#field` ghost state and destructuring.',
            '`examples/order_pipeline.spock` — multi-step validation with `Result<T, E>`, `?`, and `match` guards.',
            '`examples/generic_pipeline.spock` — generic functions, closures, and collection combinators.',
          ],
        },
      ],
    },
    {
      id: 'upgrading',
      heading: 'Upgrading to 0.17.0',
      blocks: [
        {
          kind: 'callout',
          title: 'One breaking syntax change — auto-migrated by spock fmt',
          text: 'To keep closures consistent everywhere, Spock 0.17.0 replaces legacy `|x| expr` and `|| expr` closures with `fn(...) { ... }`. Run `spock fmt` on your specs to migrate every file automatically before running `spock check`.',
        },
        {
          kind: 'p',
          text: 'Here is what `spock fmt` rewrites for you automatically:',
        },
        {
          kind: 'table',
          caption: 'Closure migration cheatsheet',
          headers: ['0.16 syntax', '0.17 syntax (auto-written by spock fmt)'],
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
          text: 'To upgrade and migrate an existing project:',
        },
        {
          kind: 'code',
          lang: 'terminal',
          code: `# Upgrade Spock
$ curl -fsSL https://spocklang.dev/install.sh | sh

# Or via Cargo / npm
$ cargo install --locked spock-cli --version 0.17.0
$ npm install -D spock-cli@0.17.0

# Auto-migrate legacy |...| closures and check your specs
$ spock fmt spec/ examples/
$ spock check spec/`,
        },
      ],
    },
  ],
};
