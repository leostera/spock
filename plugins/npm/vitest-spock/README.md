# vitest-spock

Vitest matchers, trace recorder, and Cloudflare Workers / Durable Objects bridge for
[`spock`](https://github.com/leostera/spock) runtime trace conformance (`spock trace`).

## Install

```sh
bun add --dev vitest-spock spock-cli
# or
npm install --save-dev vitest-spock spock-cli
```

For a complete project with a spec, an implementation, and a test you can deliberately break, see the [installed consumer example](https://github.com/leostera/spock/tree/main/npm/e2e).

## CLI version and model checks

This guide targets 0.22.0. Keep the package, native CLI and specs from the same release
or checkout. Specs using `exists`, `Nat` and rooted imports need the 0.14.0 CLI, not
0.13.0. See the [install guide](https://spocklang.dev/install.md),
[syntax reference](https://spocklang.dev/syntax.md),
[bug-hunting guide](https://spocklang.dev/bug_hunting.md), and
[migration guide](https://spocklang.dev/migration.md).

Model-regression checks and runtime conformance answer different questions. In 0.14.0,
`spock check` / `prove` grade `expect`; an expected bug can pass that suite while
its actual report remains a violation. The Node `runSpockCheck` and `runSpockProve`
transports request `--ignore-expect` and return raw actual statuses/reports. They do not
convert a known counterexample into an implementation pass. `runSpockTrace` and
`toConformTo` keep trace semantics: a model's `expect` cannot waive a bad observation.
A finite matching trace does not establish liveness, complete capture or all-runs correctness.

Use `./spec` for a new project's default model directory; explicit paths such as the
examples below remain supported. Declaring `Nat` does not make arbitrary JavaScript
numbers nonnegative or losslessly represent integers beyond `Number.MAX_SAFE_INTEGER`.
Observe real post-state at the step boundary, including unchanged fields; do not record
predictions from the model as if they came from the implementation.

## Node Vitest

```ts
// vitest.config.ts
import { resolve } from "node:path";
import { defineConfig } from "vitest/config";
import { spock } from "vitest-spock/node";

export default defineConfig({
  plugins: [
    spock({
      rootDir: resolve(import.meta.dirname),
      // Optional zero-boilerplate mode: auto-capture existing console JSON logs in every test
      // spec: "specs/counter.spock",
      // model: "two",
      // captureConsole: true,
      // requireAllActions: true,
      // requireAllFields: true,
    }),
  ],
});
```

```ts
// counter.test.ts
import { expect, test } from "vitest";
import { createTrace } from "vitest-spock";

test("counter conforms to spec", async () => {
  const trace = createTrace({ n: 0 });
  trace.step("inc", { n: 1 });
  trace.step("inc", { n: 2 });
  await expect(trace).toConformTo("specs/counter.spock", { model: "two" });
});
```

## Cloudflare Workers & Durable Objects (`@cloudflare/vitest-plugin`)

Validate traces directly inside `workerd` tests with real Durable Objects, R2, and alarms —
no separate Node Miniflare harness or `esbuild` glue required.

```ts
// vitest.config.ts
import { resolve } from "node:path";
import { cloudflareTest } from "@cloudflare/vitest-plugin";
import { defineConfig } from "vitest/config";
import { spockServiceBinding } from "vitest-spock/cloudflare";

export default defineConfig({
  plugins: [
    cloudflareTest({
      main: "./tests/worker.ts",
      miniflare: {
        serviceBindings: {
          ...spockServiceBinding({ rootDir: resolve(import.meta.dirname, "../..") }),
        },
        // ...existing durableObjects, r2Buckets, bindings
      },
    }),
  ],
  test: {
    setupFiles: ["vitest-spock/cloudflare/setup"],
  },
});
```

```ts
// tests/storage/projections.test.ts (runs inside workerd!)
import { expect, test } from "vitest";
import { createTrace } from "vitest-spock";

test("ProjectionDO conforms to spec", async () => {
  const trace = createTrace({ status: "Running", delivered: [] });
  // ...drive real Durable Objects & alarms...
  trace.step("deliver_ok", { delivered: [0] });
  await expect(trace).toConformTo("specs/projection-dlq.spock", { model: "fixed_dlq_enabled" });
});
```

### Zero-instrumentation hooks (Console, OpenTelemetry, Cloudflare Workers Tail)

- **`spock({ captureConsole: true, spec, model, requireAllActions: true })`** / **`autoVerifyConsole(...)`**: automatically captures existing structured `console.log`/`info`/`debug` JSON logs (Workers Logs, Pino JSON) across every Vitest test and enforces suite-level coverage in `afterAll`.
- **`createOtelSpanProcessor()`**: structural OpenTelemetry `SpanProcessor` (zero `@opentelemetry/*` dep, `workerd`-safe) converting existing OTel spans and span events into traces.
- **`createSpockTailHandler({ session })`** (`vitest-spock/cloudflare/emitter`): 1-line Cloudflare Tail Worker (`export default createSpockTailHandler({ session: "main" })`) that forwards existing `console.log({ ... })` Workers Logs from auxiliary Workers and Durable Objects into `env.SPOCK_TRACE`.
- **`fromWorkersTail(items)`**: extracts a `Trace` from Cloudflare `TailItem[]` logs (`wrangler tail --format json`).

### Optional live emission from inside Durable Objects

Import `vitest-spock/cloudflare/emitter` in Worker/DO code (zero Vitest or Node dependencies;
becomes a zero-cost no-op in production when `env.SPOCK_TRACE` is unbound):

```ts
// Inside a Durable Object
import { createTraceSink } from "vitest-spock/cloudflare/emitter";

const sink = createTraceSink(this.env, "my-session");
await sink.step("deliver_ok", { delivered: [0] });
```

```ts
// Inside a workerd Vitest test
import { startSpockSession } from "vitest-spock/cloudflare/setup";

const session = await startSpockSession("my-session");
// ...drive Durable Objects...
await expect(session).toConformTo("specs/projection-dlq.spock", { model: "fixed_dlq_enabled" });
```

## Deterministic Simulation Testing (`vitest-spock/dst`)

Import `vitest-spock/dst` (zero Node or Vitest dependencies) to write deterministic simulation harnesses for `spock test` (`mode = dst; runtime = wasm;`) targeting SpiderMonkey WASI P2 (`spock-dst-wasm`) or any Web-Standard HTTP control plane:

```ts
import { Spy, createBarrier, createSpy, runDst } from "vitest-spock/dst";

runDst(async ({ ctl, rng, emit, steps }) => {
  await ctl.traceEnable(["requests", "faults", "clock"]);
  await ctl.httpMock({ prefix: "https://sync.example.test/v1/push", status: 200, json: { ok: true } });
  await ctl.faultsChaos("high", ["http"]);
  await ctl.timeAdvanceMs(5_000);       // instant virtual time warp
  await ctl.timeJumpWallMs(-30_000);    // NTP wall-clock skew

  const onCommit = createSpy((id: number) => id).sequence([Spy.throwError(new Error("transient"))]);
  const barrier = createBarrier();      // deterministic async microtask interleaving

  emit.init({ pending: 0, acked: 0 });
  // ...drive client steps & emit transitions...
});
```

See [`examples/dst-spidermonkey`](examples/dst-spidermonkey/) for a complete runnable SpiderMonkey WASI P2 example with a `.spock` spec containing both a passing multi-seed `coverage = strict` test and an `expect = diverges` concurrency race bug test.

## Subpath exports

| Import | Environment | Purpose |
|---|---|---|
| `vitest-spock` | Universal (`workerd` + Node) | `createTrace`, `toConformTo`, `checkTrace`, `createCoverageTracker`, `captureConsole`, `autoVerifyConsole`, `createOtelSpanProcessor`, `fromWorkersTail`, DST SDK, types |
| `vitest-spock/dst` | Universal (SpiderMonkey WASI P2, `workerd`, Node) | `DstCtl`, `DstRng`, `DstEmitter`, `createSpy`, `Spy`, `createBarrier`, `flushMicrotasks`, `runDst` |
| `vitest-spock/node` | Node | `spock()` plugin, `setupNodeSpock`, `findSpockBinary`, `runSpockTrace`, `runSpockCheck`, `runSpockProve` |
| `vitest-spock/node/setup` | Node `setupFiles` | Auto-registers Node transport and `toConformTo` matcher |
| `vitest-spock/cloudflare` | Node (`vitest.config.ts`) | `spockServiceBinding({ rootDir, spockBin?, binding?, onMissingBinary? })` |
| `vitest-spock/cloudflare/setup` | `workerd` `setupFiles` | Auto-registers `env.SPOCK_TRACE` transport, `toConformTo`, and exports `startSpockSession` |
| `vitest-spock/cloudflare/emitter` | `workerd` / Production | Zero-dep, zero-cost-in-prod `emitSpock`, `createTraceSink`, `forwardWorkersTail`, `createSpockTailHandler` |
