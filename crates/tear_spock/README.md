# tear_spock

Rust bridge between [`tear`](https://github.com/anomalyco/tear) model-based / property-based
testing and [`spock`](https://github.com/leostera/spock) runtime trace conformance
(`spock_trace`).

## Install

```toml
[dev-dependencies]
tear_spock = { version = "0.22" }
```

This guide targets 0.22.0. Keep `tear_spock`, `spock_trace`, and your `.spock` specs on the same
release. For CLI setup, syntax, and the bug-hunting loop, see
[install.md](https://spocklang.dev/install.md), [syntax.md](https://spocklang.dev/syntax.md), and
[bug_hunting.md](https://spocklang.dev/bug_hunting.md).

## Model-Based Testing (`SpockTrial`)

Inside a `tear-host` `Test`, record actions in `act` and validate observed post-states in `check`:

```rust
use serde_json::json;
use tear_spock::{Spec, SpockTrial};

const LEDGER: Spec<'static> = Spec::new("examples/stock_ledger.spock", Some("conserved"));

let mut trial = SpockTrial::new(LEDGER);

// Boot (step 0)
trial.check_step(0, json!({ "free": 2, "held": 0 })).unwrap();

// Step 1
trial.record_action(1, "reserve", ()).unwrap();
trial.check_step(1, json!({ "free": 1, "held": 1 })).unwrap();
```

On divergence or invariant violation, `check_step` returns a `ConformanceFailure` with
`is_assertion() == true`, a Tear assertion name (`spock.diverges`, `spock.invariant`, etc.), and
`to_failure_wire()` JSON compatible with `tear_host::Failure::assert(&err.name, &err.message)` so
Tear shrinks the failing sequence cleanly.

For concurrent rounds (`concurrency >= 2`), recording multiple actions on the same `step`
automatically emits an unlabeled `{ state }` observation so Spock matches valid interleavings and
hidden steps.

## Property-Based Testing (`SpockProperty`)

Inside `#[tear_pbt::test]` (or `quickcheck` / `proptest`), assert conformance per generated
command sequence so the shrinker minimizes failing runs directly against your `.spock` spec:

```rust
use serde_json::json;
use tear_spock::{Spec, SpockProperty};

const LEDGER: Spec<'static> = Spec::new("examples/stock_ledger.spock", Some("conserved"));

let prop = SpockProperty::new(LEDGER);
prop.init(json!({ "free": 2, "held": 0 }))
    .step("reserve", (), json!({ "free": 1, "held": 1 }))
    .step("cancel", (), json!({ "free": 2, "held": 0 }));
prop.assert_conforms();
```
