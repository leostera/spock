# RFD0011 - Spock in wasm, on Workers and Durable Objects

- Feature Name: `wasm`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-12-03

## Summary

spock checks specs inside Cloudflare Workers and Durable Objects, compiled to
`wasm32-unknown-unknown`. A Worker calls `check(spec, model)` or `trace(spec, model,
events)` from JavaScript and gets the report `spock check --json` gives. A Durable Object
checks its own transitions as it makes them, a step at a time. There, no code may be made
at run time, so the engine runs the compiled bytecode with the VM's loop instead of machine
code. The loop is a second backend of the one engine (RFD0004). It computes each instruction
with the same functions machine code calls, and natively it gives the same answers on every
model in `specs/`. It takes 2.3 times as long as machine code, at the median of RFD0004's
benchmark models, and a third of the time Pulley, Cranelift's interpreter, takes. A check
in wasm has one worker and no clock, so its budgets count states. The engine's part is
implemented (08419fc), and so are the crate's `check` and `trace`, with a JavaScript wrapper
that replaces the module's instance after a call that doesn't return (214acd4, 3f3ee09,
66b78bb, c732249), and the engine's trace sessions (ea0c5fb). On every model in `specs/`
that the module can check, it gives the native build's report (8a9a8ca), and with the
option `text`, what the native build prints (7f7cd57). Its first tables
are small, so a check of a few states takes about 10 MiB of a Worker's 128 MB (54ea5af).
In workerd too, a Worker gives the native build's reports, and a Durable Object checks its
own steps with `trace` (b3f14e6). `TraceSession`'s bindings and the budgets are next.

## Motivation

Leo set the direction on 2026-12-03: spock should run in Workers and Durable Objects,
with `check` and `trace` entry points for JavaScript, an incremental trace checker a
Durable Object can use on its own transitions, a compact `.wasm`, budgets, and the
native engine's answers.

The use cases:

- **A Durable Object that checks itself.** An object with a spec, such as a lock, a
  counter or a queue, validates each transition against the spec before it commits it.
  A transition the spec doesn't allow is rejected, with the reason, and the object's
  state stays as it was. This is RFD0008's trace validation, live and one step at a time.
- **Checking as a service.** A Worker checks a spec someone sends it and answers with
  the report, with no spock install: a playground, CI without a toolchain, or an agent
  that writes specs.
- **Traces from production.** A Worker validates traces that services send it, in RFD0008's
  format, without a batch job.

Three facts constrain the design.

- **No code may be made at run time.** Workers don't allow `eval()`, `new Function`,
  `WebAssembly.compile`, or `WebAssembly.instantiate` of a buffer, "for security reasons"
  (Cloudflare's Web standards page). A probe under `wrangler dev` (4.148.0) built the
  smallest module from bytes. `new WebAssembly.Module`, `WebAssembly.compile` and
  `WebAssembly.instantiate` all failed with "Wasm code generation disallowed by embedder".
  The engine's machine code is Cranelift's, made at run time in executable memory
  (RFD0004, slice 5). It can't run there, and neither could wasm made at run time.
- **One thread, 128 MB.** An isolate has 128 MB of memory and no threads.
- **CPU time, not wall time.** A request may use 30 s of CPU by default, and up to 5
  minutes with `limits.cpu_ms = 300000` on the paid plan. A Durable Object's allowance is
  reset by each request or WebSocket message it gets. Workers stop the clock during CPU
  work, so `Date.now()` doesn't advance while a check runs, and a check can't time itself.

## Goals

- **The native engine's answers, exactly:** the same report as `spock check --json` and
  `spock trace --json`, timings aside, by the same engine.
- **No second implementation of the meaning.** RFD0004 made spock one engine so that no
  construct has to be right twice (One engine). The loop must not become a second engine.
- **Fast enough to fill the memory.** In 128 MB, a check holds a few hundred thousand
  states. Checking them should take seconds, well inside 30 s of CPU.
- **Stops on a budget.** A check stops after a number of states, and says so, rather than
  running out of CPU or memory.
- **A compact `.wasm`.** A Worker may be 64 MiB, uncompressed, since 2026-09-04. A smaller
  module still starts faster.
- **Tested in workerd,** not only in node.

## Non-goals

- Threads in wasm. Workers have none.
- Proofs and symbolic checking (RFD0009) in wasm, in this RFD's first phase. `spock_smt`'s
  pure Rust prover followed in phase two. Z3 and cvc5 require subprocesses.
- The GPU (RFD0010), the cache (RFD0002), and the oracle (RFD0003) in wasm.
- Reading TLA+. spock reads only `.spock` files, in wasm too.

## Guide-level explanation

A Worker imports the module and checks a spec:

```ts
import { check, initSync } from "spock-wasm";
import wasm from "spock-wasm/spock_wasm_bg.wasm";
import source from "./counter.spock";

initSync({ module: wasm });

export default {
  async fetch(): Promise<Response> {
    const report = check(source, { model: "small", maxDistinct: 200_000 });
    return Response.json(report);
  },
};
```

`report` is what `spock check counter.spock --model small --json` prints: the outcome,
the counts, the depth and the counterexample. It is the actual report only: on main the
command also writes the suite's additive `expected`, `expectation_matched` and `passed`
fields (RFD0021), and the module grades no `expect`. A check that passes the budget stops
with an error that says so, as `--max-distinct` does.

A Durable Object checks its own steps. It opens a trace session on its spec, then pushes
each transition, as a line of RFD0008's format, before it commits it:

```ts
import { TraceSession } from "spock-wasm";
import source from "./counter.spock";

export class Counter extends DurableObject {
  session = new TraceSession(source, "counter", { state: { x: 0 } });
  x = 0;

  incr(by: string): number {
    const step = { action: "incr", args: [by], state: { x: this.x + 1 } };
    const verdict = this.session.push(step);
    if (!verdict.ok) throw new Error(verdict.reason);
    this.x += 1;
    return this.x;
  }
}
```

A step the spec allows is accepted, and the session keeps the states that match the trace
so far. A step it doesn't allow is rejected with RFD0008's explanation, and the session is
left as it was before the step.

On native builds, Spock uses machine code by default. Set `SPOCK_VM=1` to use the VM loop
instead, for example `SPOCK_VM=1 spock check model.spock --no-cache`. An unset or empty
`SPOCK_VM`, or exactly `SPOCK_VM=0`, uses machine code; any other nonempty value uses the VM.
Wasm always uses the VM, regardless of the flag.

`check` and `trace` are the crate's wrapper's, `spock.js` (The crate). `TraceSession` is
this RFD's design, and its names may change while it is written.

## Reference-level explanation

### Two backends (implemented, 08419fc)

`spock_engine` has a `Backend`:

```rust
pub enum Backend {
    /// Machine code, which Cranelift makes at run time.
    MachineCode,
    /// The VM's loop, which runs the bytecode an instruction at a time.
    Vm,
}
```

`check_on(program, options, backend)` and `validate_on(program, trace, options, backend)`
choose it. `check`, `seed` and `validate` keep their signatures. They take
`Backend::default()`, which uses the VM in wasm or when the native `SPOCK_VM` override
above is enabled.

The compiler is the same for both. It makes the same bytecode, `code::Inst`, and with
machine code it also gives that bytecode to Cranelift (`compile::machine_code`). In wasm,
the Cranelift crates aren't dependencies, and asking for machine code is an error.

The loop, `Vm::exec`, matches on each instruction and names every field of every
instruction, so an instruction added to the bytecode doesn't build until the loop runs it
too. An instruction's work is done once, by functions both backends call:

- **The operations** on values, `op1`, `op2`, `op3` and `build`, and the heap's.
- **The VM's methods** for the instructions with state: `call_fn`, `ret`, `fail`, `fresh`,
  `split`, `unsplit`, `emit`, `iter_range`, `stack_mark`, `stack_reset`, and the slot and
  field accessors. Machine code calls them through its helpers (`vm/native.rs`), and the
  loop calls them directly.
- **Inline.** What machine code does without a call, such as moves, jumps, tests and loop
  steps, the loop does in a line. Where machine code takes a fast path past a function,
  such as reading a slot or a small integer's index, the fast path must give the
  function's answer.

This is how the loop avoids being the second engine RFD0004 rejected. The meaning of a
construct lives in the compiler and the shared functions. The backends only decide how
the bytecode's control flow runs, and comparisons check that they agree:

- `tests/backends.rs`: both backends on every model in `specs/` but the 13 that a debug
  build takes over two seconds on, to 1,000 distinct states. It takes 4 s.
- `SPOCK_VM=1 cargo gc test -p spock_engine`: the engine's tests, with the answers they
  expect, on the loop.
- `redteam/engine/backend_diff.py specs`: `spock check --json` on both, every model, in
  full.

### One worker, on the caller's thread (implemented, 08419fc)

Wasm has no threads (`threads::THREADS` is false), so a search there has one worker.

A search with one worker runs it on the coordinator's thread, on every target. The
coordinator does the worker's part of each task itself, the initial states, a level, or a
liveness job, where it would otherwise wait at the workers' barriers (`Shared::run_task`).
The native tests at one worker therefore run the path wasm runs. Without threads, a check
runs on the caller's stack, not on a thread with a 256 MiB stack, and a table grows on
the caller's thread (`store::in_parallel`).

### No clock (implemented, 08419fc)

On `wasm32-unknown-unknown`, reading std's clock panics. `clock::Instant` is std's
`Instant` elsewhere, and there a moment whose durations are all zero. No answer depends on
time. The engine reports the time a check took as 0, and `spock_wasm` reports instead what
JavaScript's `performance.now()` measured around the engine's work (7f7cd57). Browsers and
node advance that clock while code runs. Workers don't, so that code can't time what it
shares a machine with, and there the time is still 0.

### Budgets (planned)

A check stops at `Options::max_distinct` distinct states, checked at the end of each
level, and RFD0008's `trace::Options::max_states` bounds a trace's frontier. Wasm adds
`max_generated`, a budget of successors computed, which bounds CPU time where the clock
can't: a level's work is in its successors, and a model with few distinct states can
compute many. Both budgets end the check with an error that names the budget, as
`--max-distinct` does. A budget is an option that changes the answer, so it is in the
report's cache key (RFD0002).

### Memory (measured: 8a9a8ca, 54ea5af; stopped at 2 GiB: 93d3f60)

A module's memory never shrinks, so its size after a check is what the check needed of a
Worker's 128 MB. `redteam/wasm/parity.py` measures it on every model (Validation).

In wasm, a table's memory is taken whole when it is made, where natively a page costs
nothing until it is used (`zeroed_slots`). So the tables start small in wasm (54ea5af). The
store and the seen set start at 2^14 slots rather than 2^20. A store's chunk is 2^16 words
rather than 2^20, with 2^13 chunks to an arena, which make the 4 GiB wasm32 has, and a seen
set's chunk is 2^12 states rather than 2^16. The tables grow as they fill, as natively. A
smaller chunk changes values' ids, and no answer: sets, maps and symmetry order values by
their contents (`order::cmp`), and the search keeps states in the order it finds them.

A check of 1,000 states or fewer now takes 9.1 to 17.2 MiB, 10.4 at the median, where it
took 25.9 to 61.2 MiB (60 models), and 8 MiB of it is the stack. The median model takes
11.8 MiB, and 129 of the 149 models the module checks fit in 128 MiB. Past 100,000 states,
a state takes 100 to 993 bytes, 271 at the median, and the largest check in `specs/` takes
577 MiB.

`max_distinct` bounds a search's states, not a liveness check's product graph, which grows
with the states and the property's automaton. bcast_folklore's `four` has 501,552 states,
and its check takes 7.6 GB natively. In wasm, a vector of its product passed wasm32's limit
of 2 GiB on one allocation, at 2,368 MiB, and the panic aborted the call, as
`RuntimeError: unreachable` (Unresolved: a memory budget).

The module's memory stops at 2 GiB (93d3f60), where wasm32 lets it grow to 4 GiB; 2 GiB is
also the largest allocation Rust makes in wasm32. The audit's sweep of the playground saw a
Firefox tab crash around a liveness check of 10 million states, which takes 5.1 GB natively
and ran the module's memory up to 4 GiB before it trapped, after 63 to 92 s in each
browser. An allocation the module's memory can't hold now throws an error that says
so, and asks for a new instance, as a refusal does (Calls that don't return); `spock.js`
makes it a `RangeError`. Before, a null from the allocator made Rust abort with no word of
why, as `RuntimeError: unreachable`. In node, run side by side, that check stops with the
error after 12.9 s at 1.95 GB, where it trapped after 77.3 s at 4.08 GB, and in Firefox, on
the audit's flow, after 12.5 s rather than 87.8 s. The tab didn't crash here on either. The
audit's liveness check of 2.5 million states peaks at 1.77 GB, and gives the same report.
bcast_folklore's `four` stops with the error at 1,344 MiB. The cap bounds what a browser's
tab gives the module; a Worker's isolate is stopped at 128 MB, long before it.

### Calls that don't return (implemented, 66b78bb, c732249, 585fa12, 4d1d18a)

A call into the module can stop without returning: at a trap, a `WebAssembly.RuntimeError`
to JavaScript, which is what a panic is in wasm, or when V8 runs out of its own stack and
throws a `RangeError`. Either way V8 unwinds the module's frames without their epilogues,
and the module's memory stays as the call left it. The stack pointer isn't restored, and
the allocator, or whatever else the call was changing, may be half done. The audit found
the first (P1-Z): at 3f3ee09, in node 26, a few checks too deep for V8's stack left every
later check on the instance throwing "memory access out of bounds". The second could make
a later check answer wrong.

So no call runs on an instance after one that stopped:

- **`spock.js` replaces the instance.** After any exception from the bindings but a
  `SpockError`, the module's own error for arguments it can't read, thrown once the call has
  returned, it makes a new instance of the compiled module with wasm-bindgen's
  `__wbg_reset_state`, and then rethrows. That takes under 0.1 ms at the median in node
  (0.06 to 0.10 ms in four runs of 50), and the old instance's memory goes with it: after
  garbage collection, node's resident memory is 62.2 MiB after 100 new instances, each
  checking a spec, and 64.1 MiB after 2,500. Until V8 collects it, though, a replaced
  instance keeps its memory, so calls failing in a burst hold more for a while.
  wasm-bindgen's glue keeps one instance per JavaScript module, so whatever imports
  `spock.js` in an isolate shares it, and a replacement is for all of them.
- **The module refuses every call into an instance that wasn't replaced.** A flag is set as
  a call starts and cleared as it returns, so a call that stopped leaves it set, until the
  instance is replaced. Each call is refused with an error that says why, and asks
  wasm-bindgen for a new instance after it (`handler::schedule_reinit`). The glue frees a
  call's answer after the call, outside the flag, and until 4d1d18a it copied a call's
  arguments in before it, so the allocator has a flag of its own: an allocation that finds
  the last one unfinished refuses its call the same way (c732249). Code that calls the
  bindings itself gets a refused call, or several where V8's stack is too short to ask for
  a new instance, and never an answer from an instance a call stopped in.

The audit found the first version wrong (P2-AW, at 66b78bb). A refusal cleared the flag:
`then_some(Call)` makes the guard before it asks, and drops it on a refusal. Where V8's
stack ran out as the refused call asked for a new instance, nothing replaced the instance,
and the next call ran on it. Each call that stopped there left the stack pointer lower,
until it left the module's memory and every call trapped with "memory access out of
bounds". The audit's `redteam/wasm/little_stack.mjs --raw` trapped so in each of its six
runs in node 26, as in each of four of ours, on chains 50 to 500 deep. With the fix, in six
runs of 40 rounds at five depths, 70,059 to 80,903 calls a run ended in a `RangeError` and
67,557 to 77,799 in a refusal, with no trap and no changed report. `spock.js` replaces the
instance after any exception, so it met neither: in 40 rounds, 162,936 `RangeError`s and no
changed report. `js/bindings.test.mjs` checked the bindings so, in a process of its own,
until a chain no longer nested in the engine's frames (6d37b74): its sweeps no longer lose
the request for a new instance, and the unit tests of `Call` and `Allocating` catch the bug.

The audit's sweep of the playground found a call that stopped another way. The glue copied
a string argument into the module before the call, and given anything else, a number or an
object, it took the length as 0 and asked the allocator to grow the dangling pointer that
gives: dlmalloc read out of bounds, and the call trapped. As the error left, the glue freed
the source, the allocator found its mark set, and the refusal, which blames JavaScript's
stack, took the trap's place. `spock.js` always passes strings. The bindings take their
arguments as JavaScript values and copy them in themselves, inside the call (4d1d18a): one
that isn't a string is a `SpockError` that names it, and the instance stays.

A deep spec was the audit's way to stop a call so. At dec9423, in node 26, a fresh instance
checked chains of `||`, `&&` and `+` up to 2,075 levels deep, of `else if` up to 2,074,
nested parentheses up to 2,225, and `0 - (0 - ..)` up to 1,519, and threw a `RangeError` a
level deeper. The front end grows its stack natively (dec9423), which it can't in wasm, so
there it limits nesting to 512 levels, with an error the report gives (f5d9673), and each of
those shapes stops at it. A call still runs out of V8's stack where its caller has used most
of it: the crate's tests check the most deeply nested spec the module takes, found when they
run, from as deep in JavaScript as they can go, and some of the calls overflow in the front
end's frames. The module's stack is 8 MiB (`.cargo/config.toml`), where Rust's default in
wasm is 1 MiB, and not the 64 MiB first planned: it is part of the module's memory, which a
Worker's 128 MB includes. At each of the depths above, V8's stack, about 1 MB, ran out
first.

JavaScriptCore gives a Worker less stack than V8 and SpiderMonkey do (the audit's P2-AZ, in
WebKit through Playwright: Safari's engine). There calls nested 150 deep ran out of it, as
did `any` steps 150 deep, `if` steps 250, `elif` steps and parentheses 300, and tuple types
350, all in the front end: its parser's `postfix`, `list`, `expr`, `binary_inner`, `branch`
and `type_expr_inner`, and its lowerer's `step` and `step_block`. Which depth passes
depends on which of JavaScriptCore's tiers runs those functions, and once other checks had
warmed them up, a `||` of 511 terms ran out too. Chromium and Firefox hold the 512 levels.
`spock.js` throws such a call as a `RangeError` that says what happened, with the engine's
error as its cause, and replaces the instance, so the next check gets its report (585fa12).

Since 52db0cf the front end lowers chains of `||`, `&&`, arithmetic and `else if` without
recursing, and in wasm charges each level of the other shapes by the stack it takes, so the
same specs check in every browser and in Workers: calls, `any` steps, patterns and nested
types under 100 deep, parentheses and tuple types under 200, `if` steps and `!` under 150,
`elif` steps and a step's lets under 300 (about 500 since 12de3e8), and flat chains about
500. Since 2e61f7c it
builds the error at the limit once its frames have unwound, and the error says that
nested calls, blocks and lists count as several levels. In each of WebKit, Chromium and
Firefox, all 464 checks of 232 nested specs, run forward and then reversed in one Worker,
gave a report or the error at the limit, and on every model in `specs/` the module still
gives the native build's report.

The engine's compiler recursed down a chain's left side too, one frame per term. Once the
front end charged each of a chain's links 2 levels in wasm (2414e02), a fresh WebKit Worker,
which starts the module in its baseline tier, ran out there on chains of 230 and 250 terms,
and a used one on chains of 190 and 210, below the limit. The compiler takes a chain in a
loop since 6d37b74, to the same code for every model in `specs/`. Then a fresh Worker ran
out at 450 terms in the front end's `Expr::visit`, which since 946b992 walks an explicit
stack, as its validator and `Program`'s drop do, so a link costs 1 level again: in WebKit,
cold and warm, and in Chromium and Firefox, chains of 500 terms check, and of 511 give the
error at the limit. The engine takes `else if`, and a block's or a step's lets and
`require`s, in a loop too since 071d47d: its compiler, its hoisting, the drop of the copies
it hoists in (`spock_ir::drop_step`, 76e4e12), and the naming of a trace's steps, to the
same code for every model in `specs/`. Charged 1 level each, they then ran out of a fresh
WebKit Worker's stack only at 450 and 500 `require`s in one action, in `spock_ir`'s
`Step::visit`, which `Program::recursive_action` runs on each action's body. It walks an
explicit stack since 12de3e8, and they cost 1 level: of 23 shapes, 200 to 510 levels deep,
each gave a report or the error at the limit in WebKit, fresh and used, and in fresh
Chromium and Firefox Workers, as did each of the sweep's 484 checks. The error says that
the limit is the wasm build's, and that the installed `spock` allows 12,000 levels
(946b992).

A WebKit Worker that has checked a few specs has less stack for the next than a fresh one,
or one that has checked dozens, probably because JavaScriptCore runs the module's functions
in its middle tier, BBQ, after a check or so, and in its optimizing tier after about 40. At
b051e19, with the limit lifted, 35de9ff7 found specs nested by hand that ran out of such a
Worker's stack, in the front end's frames, under the limit: sets in sets 102 deep, where the
limit took 167, a quantifier in a quantifier's body 83 (100), an `if` as an `if`'s condition
152 (167), and `Self { ..Self { .. } }` 151 (167). Since 77cdc5b the front end charges a
level in wasm by what it takes of a used WebKit Worker's stack: an expression 5, a block 4,
a prefix operator 3, and a set's or a map's braces 4, as a list's, so each nested shape
stops at least 1.5 times short of where a used Worker runs out, which 35de9ff7 found
unchanged at 77cdc5b with the limit lifted (quantifiers: 55 against 83). At 77cdc5b the
limit took 55 levels of sets, sequences, tuples, calls, indexing, `if`s in branches or
quantifiers in bodies, each nested in itself, 54 of `any` steps, 99 of parentheses, `if`s as
conditions or updates, 84 of types, 72 `==>`s, 45 of `0 - (..)` and 62 of `-(..)` or
`!(..)`, and chains, lets, `require`s and `else if`s of 483 to 498. In WebKit 27.2, a Worker
that first checked each of the 35 shapes with a limit 1, 2, 5, 10, 20 or 40 times at half
its limit checked it just under the limit twice, and gave the limit's error at it, in 3,360
checks with no overflow; with the module before 77cdc5b, the four shapes above ran out on 20
of their 24 pages. Chromium 159 and Firefox 159, after one check, did the same.

Chains of postfix links still ran out of a used WebKit Worker's stack under the limit, which
didn't count them: 180 `.push(0)`s, where the limit took 508 (the audit's P2-BA). Since
b3befe3 the parser charges each link, `.0`, `.f`, `.m(..)`, `[i]` or `(..)`, as an
expression, and a `match` as a block, and since 296ec5e the lowerer charges each expression
and step it takes too: a deep primary under a deep chain had passed the parser, which counts
the deeper of the two, while the lowerer recursed through both. At 296ec5e the limit takes
35 levels of calls; 48 or 49 of indexing, of tuples taken apart with `.0`, of blocks of
lets, and of `if`s as conditions followed by as many `.push(0)`s; 54 or 55 of sets,
sequences, tuples, `if`s, `match`es, `any` steps and quantifiers; 97 `.push(0)`s; 98 or 99
of updates, parentheses and conditions; 84 of types; 72 `==>`s; 45 of `0 - (..)`; 62 of
`-(..)` or `!(..)`; and chains, lets, `require`s and `else if`s of 478 to 498 (35de9ff7's
`limits.mjs`, on their 42 shapes with a limit). In WebKit 27.2, Chromium 159 and Firefox
159, 77f83bfd checked each of 59 shapes at half its limit, just under it twice, and at it,
with no overflow.

workerd, as wrangler runs it, gives V8 its default stack, 984 KB, as node does. There each
of the 23 shapes, at the deepest the module takes, checks in a fresh Worker, and all of
them in one. With V8's stack at 200 KB, 8 of them, one for each way of nesting, still
check, and at 120 KB a chain of 498 `+` runs out, so a Worker's calls have more than four
times the stack the deepest specs need (b3f14e6).

A `TraceSession` lives in its instance, so a replacement loses it. wasm-bindgen marks each
object with the instance it came from, so a lost session's finalizer doesn't free memory in
the new instance. A Durable Object would open a new session on the events it has.

### The crate (in part: 214acd4, 3f3ee09, 66b78bb, 7f7cd57, 4d1d18a)

`crates/spock_wasm` is a `cdylib` built with wasm-bindgen (decided by Leo, 2026-12-03). It
parses and type-checks a spec with `spock_syntax` and `spock_types`, which read no files
in wasm, and checks it with `spock_engine`. So it can't check a spec that uses another file
(RFD0005), as 34 of the 184 models in `specs/` do, and says that the wasm build checks only
the file it is given (946b992). Its reports are `spock check --json`'s and `spock trace
--json`'s, written by the same code, `spock_report::json`, which the JSON moved to from
`crates/spock/src/json.rs` (c6db20f). Its bindings, `check` and `trace`, take and give JSON
text, and take each argument as a JavaScript value, which must be a string (4d1d18a).
`js/spock.js` wraps them for JavaScript: options as an object, the report parsed, and a new
instance after a call that doesn't return. With the option `text`, a report also has as its
`text` what `spock check` or `spock trace` prints for it, without color, by the same code
(7f7cd57). JSON gives tuples, sets and sequences all as arrays, and maps as arrays of pairs,
so a page that shows a report needs the text to tell `{r1 -> Working}` from `[(r1,
Working)]`, and people expect errors with their source, and behaviors with each step's
changes, as `spock` prints them. The text's Spock quote was picked by a 64-bit hash taken as
a `usize`, which is 32 bits in wasm, so the module picked another quote than the native
build (b13f2d2). A Worker loads the module with Wrangler's static import, `import wasm from
"./spock_wasm_bg.wasm"`. The `wasm-release` profile builds it: release, with fat LTO, and
`strip = false`, since stripping drops the `target_features` section wasm-bindgen reads. At
7f7cd57 the module was 1.84 MB, and 604 KB gzipped. The text added 232 KB, and 78 KB
gzipped: 138 KB of it is annotate-snippets, which renders `spock`'s errors. At 93d3f60 it is
1.88 MB, and 614 KB gzipped.

`TraceSession` is RFD0008's validation, a step at a time. The engine's side is
`trace::Session` (ea0c5fb). `open` compiles the model. `push` takes the next event and
answers how many states the run could be in after it, or gives the report of why no
behavior matches it, and leaves the session as it was before. `behavior` gives a behavior
that matches the events so far. `trace::validate` is a client of it. Natively, a session's
calls run on a big stack, switched to for each call with corosensei (8fd33a5). A thread for
each call, as `validate` starts one for a whole trace, took 29 to 35 µs of a push of a
counter's event, the audit's P3, and the push now takes 0.5 µs at the median
(`crates/spock_engine/bench/session-push-2026-12-04.json`). A session holds no stack between
its calls (0089973): one is kept for the next call of any session, and a call while another
runs maps one of its own, as a thread did. With a stack in each, as at 8fd33a5, a thousand
sessions open at once took 264 MiB of address space each, and now take 8.3 MiB, their
stores' first tables (`session-stacks-2026-12-04.json`); a call that can't map a stack is an
error, not a panic. In wasm they run where they are called. The bindings are planned. A
session keeps each event's line and the states the run could be in after it, so its memory
grows with the trace (Unresolved).

### Validation (in part: 8a9a8ca, 2bf2499, e198aa2, b3f14e6)

- **Parity in wasm (implemented, 8a9a8ca).** `redteam/wasm/parity.py` runs every model in
  `specs/` with native `spock check --json`, and with the module under node through
  `spock.js`, and compares the reports, timings aside. It compares `spock trace --json` with
  the module's `trace` too, on `redteam/engine/trace_diff.py`'s traces: each counterexample
  as it is, its states alone, its actions alone and reversed, and lines that observe
  nothing. Since 2bf2499 it compares the module's text with what `spock check` and `spock
  trace` print, too. At 93d3f60, 149 models and 559 traces give the same reports and the
  same text, and none differ. 34 models use another file, which parity tells by the
  module's error for them (e198aa2), and bcast_folklore's `four` stops with the module's
  error for running out of memory (Memory).
- **workerd (implemented, b3f14e6).** `crates/spock_wasm/workerd` runs the module in
  workerd, through wrangler's `createTestHarness` and node's test runner. Its Worker
  imports the module, as a deployed one does, and answers `check` and `trace`. On every
  model in `specs/`, to 2,000 states, it gives native `spock check --json`'s report,
  timings aside, and `spock trace --json`'s on each counterexample, as it is and reversed:
  at 12de3e8, 150 models and 34 traces, and 34 models use another file. Its Durable Object
  keeps an account, and checks each step, with the account's trace so far, against the
  account's spec before it keeps it. It refuses a withdrawal the balance doesn't cover,
  which the object's own code takes as emptying the account, and stays as it was, and the
  native build reads the trace it kept as a behavior of the spec. Until `TraceSession` has
  bindings, it checks the whole trace at each step. The most deeply nested specs check
  there too (Calls that don't return). `@cloudflare/vitest-pool-workers`, first planned, is
  now `@cloudflare/vitest-plugin`, which needs vitest 4 or 5; wrangler's harness needs
  only wrangler.

## Drawbacks

- **Two backends to keep equal.** The functions they share carry most of the meaning, but
  the control flow is written twice, and machine code's fast paths can drift from the
  functions they skip. Only the comparisons above would notice.
- **The loop is slower.** It takes 1.95 to 3.03 times as long as machine code on RFD0004's
  models (Rationale). Natively that costs nothing, since machine code runs there. In wasm,
  only one core works, and a check of 10 million states would neither fit in 128 MB nor
  finish in 30 s of CPU.
- **Single-threaded in Workers.** A Worker can't spread a check over cores. Splitting one
  check across Durable Objects would take a distributed seen set.
- **One worker runs on the coordinator's thread natively too.** This changes how a native
  check with one worker runs, though not what it answers: `workers_diff.py` finds no
  difference at 1, 3 and 8 workers on 184 models.

## Rationale and alternatives

### The VM's loop (decided by Leo, 2026-12-03)

The loop RFD0004 retired on 2026-11-30 (42e983e) came back, rebuilt on the shared functions.
On RFD0004's benchmark models, at 08419fc, with 1 worker and medians of 3 runs, the two
engines taking turns on a shared machine (`bench/results/2026-12-03-08419fc-loop-jit.json`;
Pulley's column is `bench/results/2026-12-03-b079897-pulley-jit.json`'s):

| Model | Distinct states | Machine code (s) | Loop (s) | Loop / machine code | Pulley / machine code |
|---|---|---|---|---|---|
| paxos | 25 | 0.030 | 0.013 | 0.43 | 1.22 |
| cf1s_folklore | 2,057,174 | 3.717 | 7.238 | 1.95 | 3.94 |
| multi_paxos | 343,796 | 0.627 | 1.224 | 1.95 | 5.36 |
| paxos_commit | 1,321,761 | 4.048 | 8.048 | 1.99 | 5.65 |
| sailfish | 109,604 | 3.080 | 6.490 | 2.11 | 8.22 |
| vote_proof | 6,962 | 0.125 | 0.285 | 2.28 | 9.03 |
| bakery | 655,200 | 0.893 | 2.082 | 2.33 | 4.61 |
| lamport_mutex | 724,274 | 0.952 | 2.271 | 2.39 | 7.46 |
| game_of_life | 65,536 | 0.762 | 1.843 | 2.42 | 7.19 |
| slush | 9,886,336 | 13.127 | 38.678 | 2.95 | 8.32 |
| boulanger | 7,866,982 | 10.811 | 32.749 | 3.03 | 11.13 |

The ranges and medians are over the ten models past 25 states. Paxos's 25 take
milliseconds, most of them in making machine code.

- **Against machine code:** the loop takes 1.95 to 3.03 times as long, 2.30 at the median.
  On paxos it is faster, 0.013 s to 0.030 s, because it makes no machine code, which suits
  a Durable Object's small checks.
- **Against Pulley:** Pulley takes 2.6 to 4.9 times as long as the loop, 3.4 at the median.
- **Against the old loop:** the loop is as fast as it was before it was retired. It takes
  0.75 to 1.04 times the old loop's time, 0.92 at the median, against
  `bench/results/2026-11-29-3fe70cb-jit-vm.json`. Its ratio to machine code grew from 1.43
  at the median, because machine code got 1.3 to 2.4 times faster since, 1.7 at the median.

How fast the loop runs in V8 isn't measured yet. Pulley's loop ran about as fast in node as
natively, 13.9 ns an iteration against 13.3, which suggests the loop will too.

### Pulley (tried, `exp/pulley`)

Pulley is Cranelift's bytecode, run by an interpreter (`pulley-interpreter`), and the
Cranelift crates build for wasm32. The engine's lowering to Cranelift would then run in
wasm unchanged, with no second backend to keep equal. A spike ran it in node as wasm32. On
Pulley, the `pulley` feature (5c56e4d, on `exp/pulley`) passed all 202 engine tests, and
`backend_diff.py` found no difference from machine code on 184 models.

It was too slow. It takes 3.9 to 11.1 times as long as machine code on the ten models,
7.3 at the median (`bench/results/2026-12-03-b079897-pulley-jit.json`). In a profile of
sailfish, 89% of the samples are in Pulley's dispatch loop: the lowering inlines many small
operations, and each becomes an interpreted Pulley instruction. Pulley's tail-call
dispatch changed its times by 0.92 to 1.11 (`2026-12-03-b079897-pulley-tail-vs-match.json`).
Leo chose the loop for the speed, which means more can be checked in a Durable Object.

### Wasm made at run time (impossible)

Lowering a model to a wasm module and instantiating it, as a JIT to wasm, would run at
nearly native speed. workerd forbids making wasm at run time.

### Wasm made ahead of time (rejected)

A wasm module made from each spec before deployment, and deployed with the Worker, would
also run at nearly native speed. It needs a code generator to wasm beside the one to
Cranelift: a second lowering to keep equal, larger than the loop, and a build step for
every spec a Worker checks. A Worker couldn't check a spec it is sent.

### Machine code only (doing nothing)

spock wouldn't run in Workers. A Worker could call a native spock elsewhere instead, a
container or a server. That costs a network round trip and a deployment, and a Durable
Object couldn't validate its steps synchronously, inside its own transaction.

## Prior art

- **everystate** (0.4.3) builds its checker for `wasm32-unknown-unknown`. It walks a tree
  and runs closures it compiles from the spec, on one thread. It exports a plain C ABI
  (`es_alloc`, `es_add_module`, `es_check`, `es_conform`), imports `env.es_print` and
  `env.es_now`, makes a fresh instance per call, links with a 64 MiB stack, and weighs
  2.6 MB. spock takes the fresh instance from it, after a call that doesn't return rather
  than for each call.
- **spock_gpu's CPU evaluator** (`crates/spock_gpu/src/eval.rs`, RFD0010) is a second
  evaluator in the tree, kept equal to the engine by comparing answers, as the loop is.
- **RFD0004's VM.** The loop ran everything until 2026-11-30, and machine code was checked
  against it. Now the comparison goes both ways.

## Deployed Worker measurements, 2026-12-27

An isolated workers.dev deployment loaded the wasm-release build using
`initSync`. It had no account bindings. The [raw measurements](data/0011-worker-depth.json)
include the module digest and compatibility date. For each of the eight shapes
in [the deep test](../../crates/spock_wasm/workerd/test/deep.test.mjs), binary
search in Node located the largest accepted depth. The next larger input
produced the frontend's nesting diagnostic. A fresh request to the deployed
Worker then ran each accepted depth, starting with the nested conditionals.

All eight checks completed with two distinct states, including 55 nested
conditionals, 35 calls and a 492-term disjunction. This establishes headroom
for those inputs. It does not measure the host's stack in bytes or justify
reducing the wasm stack allocation.

The [linear stack measurements](data/0011-linear-stack.json) use the same
module under Node. Run `node js/stack.mjs` in `crates/spock_wasm` after
building the package. The test fills the reserved stack with two alternating
byte patterns between calls and records the lowest byte overwritten, including
the refused input at the next depth. Nested conditionals touched the deepest
location, 196,656 bytes below the initial stack pointer. This is a lower bound
on the stack pointer's maximum displacement. A function can reserve space it
never writes. Keep the 8 MiB allocation pending measurements of other paths,
including symbolic solving and trace sessions. The WebAssembly linear stack
and V8's host stack are separate limits.

The Worker also ran 20 two-state checks in a single synchronous loop.
`Date.now()` and `performance.now()` measured zero elapsed time across that
loop. Each shape and the last loop iteration reported zero seconds. Treat zero
as an unavailable CPU measurement in this environment. Use an external clock
for request latency and separate that measurement from model-checking time.
Both temporary deployments were removed.

## Local solver build and seven searches, 2026-12-27

The [private package](../../crates/spock_wasm/README.md) now exposes `prove` and
`check` with `symbolic: true` in addition to explicit search. Its in-process Rust
solver uses a single worker without a filesystem cache. A host that needs a hard
deadline can terminate the worker running a synchronous call.

Repeating `node js/stack.mjs` on this [wasm-release build](data/0011-stack-release.json)
touched 196,880 bytes at the deepest accepted conditional. This reruns the same
eight shapes. It gives no bound for the solver's own stack use.

The [search measurements](data/0011-v8-pinned.json) compare the native JIT, the
native VM and the Wasm VM on Node. The two VMs and the JIT agreed on all seven
explicit search reports after removing elapsed time and expectation metadata.
The Huang run exposed a wasm32 allocation bug. At chunk 16 a left shift wrapped
the next allocation size to zero. The corrected build completes all 1,165,101
generated states at depth 21.

| Spec | Model | Distinct | JIT (s) | VM (s) | V8 (s) |
| --- | --- | ---: | ---: | ---: | ---: |
| token_ring | six | 46,656 | 0.197 | 0.324 | 0.358 |
| acp_sb | valid | 54,944 | 0.202 | 0.326 | 0.444 |
| dijkstra_mutex | three | 90,882 | 1.651 | 2.137 | 3.166 |
| huang | five | 81,256 | 6.083 | 14.236 | 18.405 |
| simple_regular | eight | 277,726 | 0.418 | 1.839 | 1.667 |
| multi_paxos | small | 343,796 | 1.358 | 2.713 | 3.533 |
| btree | mc | 374,727 | 2.670 | 4.832 | 8.393 |

Each cell is the median checker time of three runs after one warm-up per mode.
Rotate the order of the modes by one position each round. For the CLI set
`SPOCK_VM=0` or `1` and run
`spock check PATH --model MODEL --workers 1 --json --no-cache --no-config --ignore-expect`.
For V8 load the package once with `initSync` and call `check(source, {model, path})`.
The CLI starts a new process each time, so the raw `wallMs` values include
different startup costs. The native release used 16 codegen units with LTO off.
The Wasm package was built later in the same development pass. The data file
identifies both artifacts by digest.

The Linux host ran other jobs. Its one-minute load average went from 27.78 to
21.79. The harness pinned Node and the child processes to logical CPU 15.
`cpuTicks` and `siblingTicks` count busy ticks from /proc/stat on CPUs 15 and 47,
including other work. The sibling had substantial activity during Huang. Repeat
on an idle machine with matched revisions before drawing speed conclusions.

## Quiet-core repeat, 2026-12-28

The [raw results](data/0011-v8-quiet.json) cover the same seven searches
with both binaries built from `e36c6b81`. The native release again used
16 codegen units with LTO off. The Wasm package used the `wasm-release` profile.
After building, run the [Linux harness](../../redteam/wasm/timing.mjs) at the
repository root with the CLI path, Wasm package directory and output JSON path.

The host had 64 logical CPUs. One-minute load averaged 4.53 at the start
and 6.54 at the end, with a maximum sample of 6.54 during the recorded
runs. Node and every child process ran on CPU 12. The other hardware thread on
the core, CPU 44, accumulated one busy tick (0.01 s) across
the 63 timed samples. The harness checks report equality before recording a
sample. Every search agreed across all three backends, including state counts
and depth.

| Spec | Model | JIT (s) | VM (s) | V8 (s) | V8 / JIT |
| --- | --- | ---: | ---: | ---: | ---: |
| token_ring | six | 0.159 | 0.269 | 0.292 | 1.84× |
| acp_sb | valid | 0.156 | 0.275 | 0.372 | 2.38× |
| dijkstra_mutex | three | 1.216 | 1.854 | 2.601 | 2.14× |
| huang | five | 4.808 | 11.866 | 15.108 | 3.14× |
| simple_regular | eight | 0.356 | 1.119 | 1.487 | 4.17× |
| multi_paxos | small | 1.104 | 2.311 | 2.974 | 2.69× |
| btree | mc | 2.339 | 4.062 | 6.532 | 2.79× |

The median of the seven per-model ratios was 2.69× for V8 and 1.76× for
the native VM relative to the native JIT. These are checker times after a
warm-up and three rotated rounds. They describe these seven finite models
on one Threadripper host. The earlier 31-model study used a different set.
No Worker CPU time is inferred from these Node measurements.

## Unresolved questions

### Before acceptance (for Leo)

- **The interface.** Leo chose wasm-bindgen. A plain C ABI, as everystate's, has no
  generated JavaScript and no version of the wasm-bindgen CLI to match.

### During implementation

- **The loop's speed in V8.** Under node, at a load of about 11, the module took 2.97 times
  as long as native machine code at the median, and 1.41 to 4.73 times, on the 31 models
  native takes 0.5 s or more for (54ea5af). See the seven-model quiet-core repeat above.
- **The `.wasm`'s size** with `opt-level = "z"`, against release's 1.88 MB.
- **A memory budget (for Leo).** The module stops at 2 GiB (Memory), which a browser's tab
  holds, and a Worker's 128 MB doesn't. `max_distinct` doesn't bound a liveness check's
  product (Memory), and a state takes 100 to 993 bytes. A comprehension's builder holds up
  to 256 MB (6ebbeb1), and its elements are interned as they are made, so one of 25 million
  tuples reaches 1.9 GB before its error. A budget in bytes, counted by the module's
  allocator and checked where `max_distinct` is and as the product grows, would end a check
  with an error that names it before the check outgrows a Worker.
- **A session's memory (for Leo).** A session keeps each event's line and states, so a
  Durable Object's session grows with its trace. Natively, `spock trace` on a counter's
  trace, which keeps the same and the trace too, peaks at 19.6 MiB at 10,000 events, 87.5
  MiB at 100,000, and 756 MiB at 1,000,000. A session that gives out its frontier, the
  states the run could be in, and opens from one, would keep a Durable Object's memory flat
  and outlive an eviction. A refusal would then explain only the steps since it opened.
- **The session's frontier.** A trace with hidden steps may keep many states between lines.
  `max_states` bounds it, and the right default for a Durable Object is to be measured.

### Out of scope

- Splitting a check across Durable Objects.
- External prover subprocesses in wasm.

## Future possibilities

- **A browser playground** now runs the module in a Web Worker, at spocklang.dev/try
  (`sites/spocklang.dev`, since 9acccce), and the audit sweeps it as it sweeps the
  engine.
- **Several files in wasm.** `use` reads the files a spec names (RFD0005, RFD0020), which the
  module can't. `spock_types::load_entry` now takes a reader and a source root from its caller
  (RFD0020), so the module could take the files as an option, with an in-memory reader, a
  page could edit several, and parity could cover the models in `specs/` that use another
  file. The module doesn't do so yet.
- **wasm threads**, where a host has them, through `SharedArrayBuffer`: the search's workers
  as wasm threads. Workers don't have them.
- **The loop natively** for very small checks, where making machine code takes longer than
  checking: paxos takes 0.013 s on the loop and 0.030 s on machine code.
- **Fused instructions.** Common sequences of instructions, run as one, would cut the
  loop's dispatch, as long as machine code makes the same of them.
