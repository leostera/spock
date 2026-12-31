# Spec-Driven Bug Hunting

This playbook governs spec-driven bug-hunting campaigns with Spock. Campaigns prioritise **`spock test` with `mode = dst` first**, then **`mode = drive`**, and use **`spock trace` / `spock trace gen`** and **`redteam/`** harnesses as supporting tools.

## Consent and scope

After installing `spock` (see [install.md](install.md)) and reading `spock skill`, ask this question and wait for the answer before writing project specs or changing implementation code:

> Do you want just the setup, or a spec-driven bug hunt? For the bug hunt, I'll map the project's documented behavior and interactions, write and check specs, use them to find bugs in the real implementation, capture each bug in a regression test, fix it, and replay the same inputs against the spec again — including inductive proofs where they apply. We can start with one subsystem you choose.

- If the user wants **setup only**, stop after confirming installation and explaining the commands. Do not silently start an autonomous bug hunt.
- If the user opts in, agree upfront on:
  1. The target subsystem
  2. The documented contracts to check against
  3. The permitted local test environment
  4. The time and resource budget
- Opt-in does not authorize production access, publishing, upstream issue filing, destructive operations, or unbounded work. Ask separately whenever any of those are needed.

## The 7-step bug-hunt loop

1. **Map the promised behavior.** Read the versioned docs, public APIs, and existing tests. Cover preconditions, replies, boundaries, lifecycle, and interactions sharing state — not just the happy path or a list of API names. Track what is unmodeled, modeled only, exercised, discrepant, or blocked. One passing model or one found bug isn't completion.
2. **Challenge the design.** Make small specs with explicit bounds. Check invariants, possible versus inevitable outcomes, deadlines, history, and probability as the question needs. A counterexample might reveal a spec error: establish the documented contract before calling it an implementation bug.
3. **Drive the real implementation.** Prioritise `spock test` (`mode = dst` first, then `mode = drive` with automatic `ddmin` shrinking). When integrating into an existing test runner, select and save concrete actions and arguments from the model (excluding predicted state) using `spock trace gen FILE --model NAME --inputs-only`, or a derived search model that negates a goal as an invariant (accepting only that exact named violation, with no unchecked obligations or exceeded limits). Always replay against the base conformance model, not a search invariant or synthetic probe.
4. **Turn a discrepancy into a test.** Observe replies and post-state immediately, including unchanged neighbors, from the real code — never from model predictions. Minimize the failing input, reproduce it on fresh state, and keep the nearest passing control. Confirm through the public API independently when feasible. Assert the real goal was reached: a matching finite prefix alone doesn't establish completion, liveness, or fairness.
5. **Repair and replay.** Run the same saved failing input and passing control before and after the fix, checking both the application's result and its trace against the spec. A regression test must fail before the fix and pass after it. If the spec was wrong, correct it against the contract, preserve the disagreement, and don't count a code bug. Never weaken a correct property or change the input to make the failure disappear.
6. **Prove what can be proved.** Add abstract models and inductive invariants where the contract supports an unbounded safety proof. Run `spock prove`, resolve failed or unknown obligations, and recheck after each change. A bounded search isn't an unbounded proof; a proof of the model isn't a proof of the Rust/JavaScript implementation; a trace match covers only the observed run. Report timeouts, unsupported features, and unchecked obligations as not checked, not passes.
7. **Repeat within the agreed scope.** Move to the next uncovered behavior or interaction. Finish with replayable tests, checked specs, fixes, and explicit residual gaps — not a claim that all code is correct. Ask before extending the agreed budget or scope.

## Primary workflow: `spock test` (`mode = dst`, then `mode = drive`)

Declare `test name { .. }` blocks alongside models in `.spock` files and run them with `spock test` (defaults to recursive `./spec`). Use `..base;` inside a `test` block to inherit settings from another test block.

### Priority 1: `mode = dst` (deterministic simulation testing)

Use `mode = dst` whenever the subsystem can run in a deterministic simulation harness — either compiled to WASI Preview 1 or Preview 2 (`runtime = wasm`, executed by the deterministic WASI host built into `spock` with zero extra binaries) or via a native runtime (`rust`, `go`, `bun`, `node`, `python`, `ruby`, `beam`, `exec`, or `js`). `entry` is resolved relative to the project root (nearest ancestor with `spock.toml`, `Cargo.toml`, `package.json`, `mix.exs`, `pyproject.toml`, `go.mod`, or the parent of `spec/`).

```spock
test wal_wasi_dst {
    model = wal_durable;
    mode = dst;
    runtime = wasm;               // built-in WASI P1/P2 host, or rust|go|bun|node|python|ruby|beam|exec
    entry = "build/wal.wasm";     // path from project root
    seeds = 50;                   // default: 100
    steps = 30;                   // default: 100
    faults = { crash: 20, drop: 15 }; // percentages 0..=100
    coverage = strict;            // strict (all actions + non-ghost fields) | partial
    expect = ok;                  // ok | diverges | coverage | invariant(Name) | property(Name)
}

test wal_bug_no_fsync {
    ..wal_wasi_dst;               // inherit base test and override fields
    args = ["--bug-no-fsync"];
    expect = diverges;
}
```

Supported `faults` keys (`0..=100`): `drop`, `reorder`, `duplicate`, `crash`, `partition`, `do_crash`, `do_evict`, `r2_err`, `kv_stale`, `cache_drop`.

How `mode = dst` executes each seed:

- In `runtime = wasm`, Spock injects `SPOCK_SEED`, `SPOCK_STEPS`, and `SPOCK_FAULTS` (JSON object) into the WASI guest environment.
- Inside the WASI sandbox, guests can open `/dev/spock_ctl`, write one JSON-line request, and read one JSON-line reply to control virtual time, fault injection, and snapshots:
  - `{"op":"ping"}`
  - `{"op":"time.now"}`, `{"op":"time.advance_ms","ms":100}`, `{"op":"time.jump_wall_ms","delta_ms":-500}`
  - `{"op":"vfs.power_loss"}`, `{"op":"vfs.inject_write_err","count":1}`, `{"op":"vfs.inject_torn_write","max_bytes":16}`, `{"op":"vfs.set_max_bytes","bytes":65536}`, `{"op":"vfs.corrupt_file","path":"/wal","offset":0}`, `{"op":"vfs.stats"}`
  - `{"op":"net.partition","node":1,"isolated":true}`, `{"op":"net.heal"}`, `{"op":"net.set_faults","drop_pct":15,"reorder_pct":20}`, `{"op":"net.stats"}`
  - `{"op":"faults.chaos","intensity":"medium"}`, `{"op":"faults.clear"}`
  - `{"op":"snapshot.save","name":"boot"}`, `{"op":"snapshot.restore","name":"boot"}`
  - `{"op":"trace.enable","channels":["vfs","net","clock","faults"]}`, `{"op":"trace.disable"}`, `{"op":"trace.read"}`
- The simulation writes observed NDJSON lines to stdout (`{"state":{...}}` for init, then `{"action":"...","args":[...],"state":{...}}` per step), and Spock validates every seed against the compiled model.
- Replay any failing seed deterministically:

```sh
spock test FILE --test NAME --local --seed N --steps S
```

- `--snapshot PATH_OR_ID` accepts a local `.snap` file path or cloud snapshot ID to branch WASI DST search from a captured state (note: local snapshot loading is not yet implemented; `--snapshot` currently requires a remote `spock cloud` target).

### Priority 2: `mode = drive` (closed-loop model-driven testing + `ddmin`)

When the implementation is easier to exercise interactively through a small harness process, use `mode = drive`. Spock drives the process step-by-step from enabled model actions, checks every observed state live, enforces coverage, and shrinks failures automatically with delta debugging (`ddmin`).

```spock
test ledger_drive {
    model = conserved;
    mode = drive;
    runtime = bun;                      // rust | js | bun | node | python | ruby | go | beam | exec
    entry = "driver/ledger.ts";         // resolved from project root
    args = ["--strict"];                // optional extra args passed to entry
    strategy = coverage;                // coverage | random (default: coverage)
    seeds = 50;
    steps = 30;
    faults = { drop: 10, reorder: 20 };
    shrink = true;                      // automatic ddmin shrinking (default: true)
    disabled_every = 4;                 // optional: probe strictly-disabled inputs every N steps
    coverage = strict;                  // strict | partial
    expect = ok;                        // ok | diverges | refused_enabled | coverage | invariant(Name) | property(Name)
}
```

#### JSON-lines stdio protocol

`spock test` spawns the driver once and exchanges one JSON object per line over stdin/stdout:

```text
-> {"op":"reset","run":0,"seed":0,"faults":{}}
<- {"state":{"free":2,"held":0}}
-> {"op":"step","action":"State::reserve","args":[]}
<- {"outcome":"took","state":{"free":1,"held":1},"saw":[]}
-> {"op":"quit"}
```

- **`action`**: The qualified spec action name (e.g. `"State::reserve"`; drivers may match on the short suffix after `"::"`).
- **`outcome`** (optional, defaults to `"took"`):
  - `"took"` — The driver executed the step; Spock validates the resulting `state`.
  - `"refused"` — The driver rejected the step (must leave `state` unchanged). Refusing a step that is enabled in all surviving candidate states fails with `refused_enabled`; refusing a strictly-disabled probe triggered by `disabled_every` passes.
  - `"unsupported"` — Drops that `(action, args)` pair for the remainder of the run.
- **`saw`** (optional array): Intermediate states observed mid-call (e.g. via callbacks or hooks). Spock checks each intermediate state and verifies that the final `state` follows from the last one.
- **`{"error":"..."}`**: Signals an unexpected driver failure and aborts the seed.
- **`ddmin` shrinking**: When `shrink = true` and a seed fails, Spock delta-debugs the driven step list, pre-validating every candidate against model preconditions, truncating to the minimal failing prefix, and preserving the original failure class.
- Replay a failing seed deterministically:

```sh
spock test FILE --filter NAME --seed N
```

### `spock test` CLI flags

| Flag | Purpose |
|---|---|
| `--test NAME` | Run or list only `test` blocks with this exact name |
| `--filter PATTERN` | Run or list tests whose name or `spec::name` contains `PATTERN` |
| `--runtime RUNTIME` | Filter tests by runtime (`wasm`, `rust`, `go`, `bun`, `node`, `python`, `ruby`, `beam`, `exec`, `js`) |
| `--mode dst\|drive` | Filter tests by execution mode |
| `--seed N` | Replay a single deterministic seed (overrides `seeds = N`) |
| `--seed-start N` | Starting seed index for a sweep (default `0`; conflicts with `--seed`) |
| `--seeds N` | Override the number of seeds per test (`seed_start..seed_start+N`; conflicts with `--seed`) |
| `--steps N` | Override the step budget per seed |
| `--snapshot PATH_OR_ID` | Local `.snap` path or cloud snapshot ID for branching WASI DST (cloud target only) |
| `--list` | List discovered `test` blocks without executing them |
| `--fail-fast` | Stop running remaining tests after the first failure |
| `--json` | Emit structured JSON results (for CI and editor plugins) |
| `--entry-bin ENTRY=PATH` | Map a test `entry` name to a prebuilt executable (repeatable) |
| `--runtime-cmd RUNTIME=CMD` | Map a `runtime` name to a custom driver command (repeatable) |
| `--root DIR` | Resolve `use` imports from `DIR` instead of the inferred source root |

## Supporting workflow: trace generation, instrumentation, and validation

Use `spock trace` and `spock trace gen` alongside unit/integration tests when you want to verify existing test suites or capture traces directly from real application code.

### Generate concrete traces

```sh
spock trace gen FILE --model NAME --strategy coverage --count 5 --steps 25
spock trace gen FILE --model NAME --inputs-only --out cases/inputs.jsonl
```

Key flags: `--strategy coverage|random|bfs`, `--count N`, `--steps N`, `--seed N`, `--goal FN`, `--project FN`, `--max-depth N`, `--limit N`, `--inputs-only` (omits predicted `"state"` so replay inputs stay separate from real observations), and `--out PATH`.

### Validate captured traces

```sh
spock trace spec/counter.spock run.jsonl --model safe \
  --require-all-actions --require-all-fields-every-state
```

Pass `-` to read NDJSON from stdin, or pass multiple trace files to check each from `init` while gating union action/field coverage across the suite. See [daemon.md](daemon.md) for `--daemon` / `--no-daemon` warm JIT reuse.

### Instrumentation rules

- Map every model state field to the code that owns it and log `action`, actual `args` (without `self`), and post-`state` **at the update** (while holding the lock or atomic boundary so another operation cannot interleave).
- **Never** fill in missing values from the spec or the test's expected state.
- Include fields the step should have left unchanged so accidental mutations are caught. Keep secrets and private payloads out of logs.
- Enforce **per-step field coverage** (`--require-all-fields-every-state` / `--require-fields-every-state`), not only aggregate coverage: aggregate field coverage alone can pass because a field was logged on a different step.

Example structured log at the commit point:

```js
console.info({ action: "cancel", args: [], state: { free: stock.free, held: stock.held } });
```

### Dev-only test-runner integrations

Keep Spock out of production dependencies:

- **Rust (`cargo test`):** Add under `[dev-dependencies]`:
  ```toml
  spock_trace = { version = "0.21", features = ["tracing"] }
  ```
  Capture existing `tracing` events (or `features = ["log"]` / `features = ["turmoil"]`) and gate coverage with:
  ```rust
  Coverage::new().require_all_actions().require_all_fields()
  ```
- **TypeScript / Vitest / Cloudflare Workers:** Install `vitest-spock` and `spock-cli` as `devDependencies`. Capture structured console logs with:
  ```ts
  spock({
    spec,
    model,
    captureConsole: true,
    requireAllActions: true,
    requireAllFields: true,
  });
  ```
  If only a subset of model fields is safely observable, pass `requireFields: [...]` to name the fields the test must observe. For OpenTelemetry spans or Cloudflare Workers Tail logs, use `createOtelSpanProcessor()` or `createSpockTailHandler({ session })`.

## Campaign tooling

- **`spock lint [PATHS...]`** — Catch modeling bugs (`dead-action`, `redundant-guard`, `dead-arm`) and state-space bloat (`--measure N`, `--no-search`, `--verbose`, `--json`).
- **`spock prove [PATHS...]`** — Run unbounded inductive invariant proofs (`--triage-depth 6`, `--solver native|z3|cvc5`, `--timeout SECS`).
- **`spock check --symbolic --depth N`** — Run bounded symbolic model checking via SMT up to depth `N`.
- **`redteam/` harnesses (in the Spock repo)** — Differential and fuzzing scripts including `redteam/differential.py`, `redteam/engine/{workers_diff,trace_roundtrip,backend_diff}.py`, `redteam/frontend/parser_mutate.py`, and `redteam/smt/abstract_fuzz.py`, with minimized regression specs stored in `redteam/repros/`.

## Keep verifying

- Run `spock spec/` and `spock test spec/` whenever a protocol, state machine, or implementation changes.
- If a test or trace diverges from the spec, fix the implementation or update and re-prove the spec first — never weaken an invariant to hide a bug.
- Whenever a modeled action or state field changes, update its instrumentation and DST/drive/trace test in the same change.
- Add this verification rule to the project's `AGENTS.md` so future contributors and agents maintain spec-code parity.

See [install.md](install.md) for setup and [daemon.md](daemon.md) for keeping `spock daemon` healthy during campaigns.
