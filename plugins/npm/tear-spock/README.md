# tear-spock

[`@anomaly/tear`](https://github.com/anomalyco/tear) deterministic simulation, model-based testing
(MBT), and property-based testing (PBT) bridge for [`spock`](https://github.com/leostera/spock)
runtime trace conformance (`spock trace`).

## Install

```sh
bun add --dev tear-spock spock-cli @anomaly/tear
# or
npm install --save-dev tear-spock spock-cli @anomaly/tear
```

This guide targets 0.22.0. Keep `tear-spock`, `spock-cli` (or your native `spock` binary), and
your `.spock` specs on the same release. For CLI setup, syntax, and the bug-hunting loop,
see [install.md](https://spocklang.dev/install.md), [syntax.md](https://spocklang.dev/syntax.md),
and [bug_hunting.md](https://spocklang.dev/bug_hunting.md).

## Why Tear + Spock

Tear drives real implementations through deterministic, seeded, concurrent executions, shrinks
failures to the shortest sequence of steps, and emits exact `tpbt1_…` replay tokens. Spock checks
the observed post-states against a formal `.spock` TLA specification — without writing a manual
shadow model in TypeScript.

When an implementation diverges from its `.spock` spec or violates an invariant, `tear-spock`
raises a Tear-compatible assertion failure (`SpockConformanceError`) at the exact offending step so
Tear shrinks the counterexample to the minimal failing sequence and prints a replay token.

## Model-Based Testing (`withSpock`)

Wrap any `@anomaly/tear/mbt` `test(...)` (local `host(...)` or multi-process `js()`,
`cloudflare()`, `browser()`, `effectHost()`):

```ts
import { choice, host, test } from "@anomaly/tear/mbt";
import { withSpock } from "tear-spock";

const ledger = host({
  open: () => new Warehouse(2),
  act: (app, action: "reserve" | "cancel") =>
    action === "reserve" ? app.reserve() : app.cancel(),
  observe: (app) => ({ free: app.free, held: app.held }),
});

export default withSpock(
  test({
    id: "stock-ledger",
    maxSteps: 12,
    hosts: { ledger },
    choices: (w) => [
      ...(w.snapshots.ledger.free > 0 ? [choice("reserve" as const)] : []),
      ...(w.snapshots.ledger.held > 0 ? [choice("cancel" as const)] : []),
    ],
    act: (w, action) => {
      w.hosts.ledger.send(action);
    },
  }),
  {
    spec: "./stock_ledger.spock",
    model: "conserved",
    observe: (w) => w.snapshots.ledger,
    action: (a) => a,
  },
);
```

Run it with `tear test`:

```sh
npx tear test warehouse.tear.ts --runs 50
# On failure, Tear shrinks the counterexample and prints a replay token:
npx tear test warehouse.tear.ts --replay tpbt1_...
```

### Concurrent and Multi-Host Tests

When `concurrency >= 2` or when multiple hosts step in one tick, omit `action` (or return
`undefined`) so `tear-spock` records unlabeled `{ state }` observations and lets `spock trace`
match valid interleavings and hidden steps. Provide `step: (actions, w) => ...` if you want custom
mapping for concurrent rounds.

Set `validate: "end"` (or a predicate `(w) => boolean`) if you prefer validating once at the end of
each trial instead of after every step (`"every-step"`, the default).

## Property-Based Testing (`createSpockTrace` + `assertConformsSync`)

Use `createSpockTrace()` and `assertConformsSync()` inside `@anomaly/tear/pbt` properties so Tear's
PBT shrinker shrinks random command sequences directly against your `.spock` spec:

```ts
import { gen, property } from "@anomaly/tear/pbt";
import { assertConformsSync, createSpockTrace } from "tear-spock";

property(
  gen.array(gen.oneOf(gen.constant("reserve"), gen.constant("cancel")), { maxLength: 8 }),
  (ops) => {
    const app = new Warehouse(2);
    const trace = createSpockTrace().init({ free: app.free, held: app.held });
    for (const op of ops) {
      if (op === "reserve" && app.free > 0) {
        app.reserve();
        trace.step({ free: app.free, held: app.held }, "reserve", []);
      } else if (op === "cancel" && app.held > 0) {
        app.cancel();
        trace.step({ free: app.free, held: app.held }, "cancel", []);
      }
    }
    assertConformsSync(trace, { spec: "./stock_ledger.spock", model: "conserved" });
  },
).check({ maxRuns: 50 });
```

## Binary Resolution

`tear-spock` resolves the native `spock` executable in order:

1. `options.spockBin`
2. `process.env.SPOCK_BIN`
3. Native binary vendored in `spock-cli`
4. `spock` on `PATH`

Missing binaries and invalid specs throw `SpockConformanceError` without a Tear assertion payload
so Tear reports them as a test defect rather than a shrunk implementation bug.
