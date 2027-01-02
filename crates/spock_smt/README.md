# spock_smt

Bounded symbolic checking and automatic inductive proofs for
[spock](https://github.com/leostera/spock) (RFD0009), as a Rust library.

`spock_smt` takes a lowered [`spock_ir::Program`] and answers with typed reports:

- **`prove(&program, &options)`** splits an inductive proof into its obligations —
  initiation (`Init => Ind`), consecution (`Ind /\ Next => Ind'`) per `(action, conjunct)`,
  safety (`Ind => invariants`), and step properties — runs them in parallel, and decodes any
  counterexample to induction (CTI) into concrete pre/post states.
- **`check_symbolic(&program, &options)`** unrolls `Init /\ Next` up to `options.depth` and
  reports the shortest violation it finds.
- **`prove_with_progress`** and **`triage_failure_ctis_with_progress`** return the same
  reports while emitting typed live progress to a caller's observer.

```toml
[dependencies]
spock_smt = "0.22"
spock_ir = "0.22"
spock_types = "0.22" # front end: .spock source -> spock_ir::Program
```

`spock_types` and `spock_ir` are separate crates: `spock_types` parses and type-checks `.spock`
source and lowers one model into a `spock_ir::Program`, which `spock_smt` then encodes to
SMT-LIB2 and checks with the built-in pure-Rust solver (`Solver::Native`, the default) or an
external `z3` / `cvc5`.

## Loading a model

`spock_types` has two ways to get a `Program`: concrete for state-space checking
(`load_all`), and abstract for `prove` / `check_symbolic` (`load_abstract`). Both take the
source text, its path (used in diagnostics and to resolve `use`), and an optional model name;
`None` selects the file's only model. `load` is `load_all` reduced to its first diagnostic.

```rust
use spock_ir::Program;

fn load_inline(source: &str, model: Option<&str>) -> Program {
    // Concrete: every constant and abstract type is bound. Use for `spock check`-style
    // exploration, or for models that need no unbound declarations.
    spock_types::load_all("inline.spock", source, model).expect("valid spec")
}

fn load_for_proof(source: &str, model: Option<&str>) -> Program {
    // Abstract: unbound `type T;` and `const C: Ty;` stay abstract, as `spock prove` and
    // `spock check --symbolic` read them.
    spock_types::load_abstract("inline.spock", source, model).expect("valid abstract spec")
}
```

For a file on disk, read it and pass the path; `use`d modules are resolved from disk through
`spock_types::Disk` under the source root inferred from the path (`SourceRoot::infer`,
which anchors at the nearest ancestor directory named `spec`):

```rust
let path = "spec/counter.spock";
let source = std::fs::read_to_string(path)?;
let program = spock_types::load_abstract(path, &source, Some("two_procs"))?;
```

To control the source root or supply modules without touching disk, implement
`spock_types::Files` and call `load_entry` with an explicit `Entry`:

```rust
use std::collections::BTreeMap;
use spock_types::{Constants, Entry, Files, SourceRoot};

struct Memory(BTreeMap<String, String>);

impl Files for Memory {
    fn read(&self, path: &str) -> Result<String, String> {
        self.0.get(path).cloned().ok_or_else(|| format!("not supplied: {path}"))
    }
}

let files = Memory(BTreeMap::from([(
    "spec/lib/math.spock".to_owned(),
    "fn max(a: Int, b: Int) -> Int { if a > b { a } else { b } }".to_owned(),
)]));
// `use lib::math;` resolves to `spec/lib/math.spock`; items are named `math::max`.
let source = "use lib::math;\n/* ...model calling math::max... */";
let root = SourceRoot::new("spec");
let entry = Entry { path: "spec/main.spock", source, root: &root, files: &files };
let loaded = spock_types::load_entry(entry, Some("monotone"), Constants::Abstract)?;
let program: spock_ir::Program = loaded.program;
// `loaded.expect` is the model's `expect` setting; `loaded.check` is false for `check = false`.
```

`load_all_with` is `load_all` with a caller-supplied `Files` reader, still using
`SourceRoot::infer(path)`. `load_with_expect_abstract` / `load_with_expect` return the `Loaded`
wrapper (with `expect` and `check`) for the in-memory path, and `load_parsed` takes an
already-parsed `spock_syntax::ast::File`. Lowering validates the model it lowers, and
`program.validate()` is public for a program you built or modified by hand.

## Proving by induction

`prove` returns a `ProveReport` and never panics on a bad model; every outcome is data.

```rust
use spock_smt::{ProveOptions, ProveOutcome, Solver, prove};

let options = ProveOptions { solver: Solver::Native, no_cache: true, ..ProveOptions::default() };
let report = prove(&program, &options);

match &report.outcome {
    ProveOutcome::Proved => { /* every obligation proved; vacuity checks passed */ }
    ProveOutcome::Failed { failures } => {
        for failure in failures {
            // failure.kind: ObligationKind (InitInductive, StepInductive, SafetyInvariant, ...)
            // failure.label: e.g. "State::reset preserves State::at_least_three"
            // failure.cti.pre / .cti.post: Option<DecodedState> (pre is None for initiation)
        }
    }
    ProveOutcome::Unknown { unknowns } => {
        for unknown in unknowns {
            // unknown.label, unknown.reason (e.g. "timeout", "nonlinear arithmetic incomplete")
        }
    }
    ProveOutcome::Aborted { reason } => {
        // whole-proof deadline passed or cancel token cancelled; see AbortReason
    }
    ProveOutcome::Error { message, span } => { /* encoding or solver error */ }
}
```

`ProveOptions` fields (all public, `Default` gives the values below):

| Field | Default | Meaning |
|---|---|---|
| `solver` | `Solver::default_from_env()` | `Solver::Native` (built-in, no external binary), `Solver::Z3`, or `Solver::Cvc5`. `default_from_env()` honors `SPOCK_SMT_SOLVER=native\|z3\|cvc5`. |
| `timeout` | 10 s | Per-obligation solver timeout. `Duration::ZERO` disables the limit. |
| `workers` | 0 | Maximum parallel solver workers; 0 means automatic (`Solver::default_proof_workers`). |
| `check_vacuity` | `true` | Check that the model's assumptions are satisfiable and an initial state exists. |
| `dump_smt` | `false` | Record SMT-LIB2 transcripts on failures/unknowns (also disables the EPR fast path). |
| `no_cache` | `false` | Skip the on-disk per-VC proof cache. |
| `cache_dir` | `None` | Override the cache base directory (VCs live under `<dir>/smt`). |
| `deadline` | `None` | Whole-proof wall-clock deadline. Once it passes, queued obligations stop starting, running solver queries are cut short, and the outcome is `ProveOutcome::Aborted { reason: AbortReason::DeadlineExceeded }`. `None` means no whole-proof limit: `timeout` still bounds each obligation on its own. |
| `cancel` | `None` | Whole-proof `Option<CancelToken>`; calling `CancelToken::cancel()` on any clone interrupts the proof the same way, with `AbortReason::Cancelled`. |

`timeout` applies to each obligation, `workers` bounds parallelism, and `deadline` /
`cancel` bound the proof as a whole. Both whole-proof controls are process-local and are
not serialized with the options. On bare wasm there is no host clock, so a deadline never
fires there; cancellation still does.

`ProveReport` carries the counts (`obligations`, `proved`, `failed`, `unknown`), every
`unknowns` entry (kept even when the outcome is `Failed`), `proved_total_maps` (map fields
proved total on their key type and folded into `TypeOK`), `elapsed`, and `outcome`.
`ProveOutcome::exit_code()` maps an outcome to the CLI's exit code (0 proved, 10 vacuous,
12 invariant/inductive failure, 13 step property, 15 unknown or aborted, 150 error).

### Reading a counterexample

A `Cti` holds `pre: Option<DecodedState>` and `post: Option<DecodedState>` (plus
`decode_error` when a witness falls outside the 64-bit values Spock can print). A
`DecodedState` has `action: Option<ActionId>`, `args: Vec<Value>`, and `fields: Vec<Value>` in
the state struct's declaration order. Format a value as a spock literal with
`value.show(&program)`:

```rust
let spock_ir::TypeDefKind::Struct(fields) = &program.types[program.state.index()].kind else {
    unreachable!("the state is always a struct")
};
let text = fields
    .iter()
    .zip(&post.fields)
    .map(|(field, value)| format!("{} = {}", field.name, value.show(&program)))
    .collect::<Vec<_>>()
    .join(", ");
```

### Is the CTI a real bug or a weak invariant?

`triage_failure_ctis(&program, &report, &options)` searches from `init` for each failure's
pre-state and returns one `Option<CtiReachability>` per failure, in order:

- `CtiReachability::Reachable { witness }` — the pre-state is reachable in `witness.len() - 1`
  steps: a real violation.
- `CtiReachability::Unreachable { depth }` — no behavior of at most `depth` steps reaches it:
  strengthen the `inductive = [...]` list.
- `None` — inconclusive (depth 0, an encoding/solver error, or no decoded pre-state).

`TriageOptions` has `solver`, `max_depth` (default 6), and `timeout` (default 2 s per depth).
For models with abstract sorts or constants, prefer `triage_failure_ctis`: unlike
`triage_cti_reachability` (which triages one `DecodedState` directly), it also checks that the
reaching trace and the failing step share one model instance. When there is more than one
failure, triage runs them in parallel under a bounded total budget of
`max(options.timeout * 2, 3s)` with each query capped at `options.timeout.min(750ms)`.

### Live progress

`prove_with_progress(&program, &options, &observer)` takes any `ProveObserver` — a `Sync`
closure `Fn(ProveEvent)` implements it — and delivers events under a lock before returning
the same `ProveReport` as `prove`. Events are `ProveEvent::Phase(ProvePhase)`,
`EprProved { obligations }`, `Planned(ObligationPlan)`, `ObligationStarted { id, kind, label }`,
`DecodingCti { id }`, and `ObligationFinished { id, kind, label, outcome, finished }`, where
`outcome` is `ObligationOutcome::{Proved(ProofSource), Failed, Unknown { reason }, Error { message }}`
and `ProofSource` is `Solver` or `Cache`. `triage_failure_ctis_with_progress` reports the
matching `TriageEvent` stream to a `TriageObserver`.

## Bounded symbolic checking

`check_symbolic(&program, &options)` returns a `SymbolicReport` (`depth_checked`, `elapsed`,
`outcome`, `trace_decode_error`, `smt`). `SymbolicOptions` has `solver`, `depth` (default 10),
`timeout` (per `check-sat`, default 30 s), and `dump_smt`. `SymbolicOutcome` distinguishes
`Ok`, `AssumptionViolated { name }`, `InvariantViolated { name, trace }`,
`ContractViolated { name, post, span, trace }`, `PropertyViolated { name, trace }`,
`Unknown { depth, reason }`, and `Error { message, span, trace }`. A `trace` is a
`Vec<DecodedState>`; when `trace_decode_error` is set, the trace is a prefix. Use
`load_abstract` for symbolic checking, as the CLI does.

`check_symbolic_with_cache` exposes the inductive lemma cache controls (`no_cache`,
`cache_dir`) that `check_symbolic` fixes to its defaults.

## Solvers

`Solver::Native` is the default: a pure-Rust CDCL(T) solver with no external dependency.
`Solver::Z3` and `Solver::Cvc5` run external binaries (`Solver::binary()` names them,
`Solver::install_hint()` says how to install them). `ProveOptions::default()` and
`SymbolicOptions::default()` start from `Solver::default_from_env()`, so an embedder that needs
a fixed backend should set `solver` explicitly.

## Walkthrough: `examples/induction.rs`

[`examples/induction.rs`](examples/induction.rs) is a self-contained embedder example:

```console
$ cargo run -p spock_smt --example induction
monotone: Proved (obligations: 3, proved: 3, failed: 0, unknown: 0)
lossy: Failed with 1 counterexample(s) to induction (obligations: 3, proved: 2, failed: 1, unknown: 0)
  consecution: State::reset preserves State::at_least_three
    pre:  matched = 3
    post: matched = 0
nonlinear: Unknown for 1 obligation(s) (obligations: 3, proved: 2, failed: 0, unknown: 1)
  State::step preserves State::square_nonnegative: nonlinear arithmetic incomplete
```

The source is embedded in the example as a string. It models a high-water mark `matched`
that starts at `3` and, on each step, chooses an `ack` from `0..2048` and sets
`matched = max(matched, ack)`. The example then loads three models of that spec with
`spock_types::load_abstract` and proves each with `Solver::Native` and `no_cache: true`:

1. **`monotone`** — `next = State::step`, `inductive = [State::at_least_three]` where
   `at_least_three(self)` is `self.matched >= 3`. The proof has three obligations: initiation
   (`State::init#1 establishes State::at_least_three`), consecution
   (`State::step preserves State::at_least_three`), and the safety implication
   (`inductive implies State::at_least_three`). The safety implication is discharged
   statically because the inductive list is the invariant itself, leaving two queued solver
   obligations, both proved. The report is `ProveOutcome::Proved`.
2. **`lossy`** — `next = State::reset`, which replaces `matched` with the chosen `ack`
   instead of joining it. Initiation still holds, but consecution fails: the solver returns a
   two-state CTI with `pre.matched = 3` (satisfying the invariant) and `post.matched = 0`
   (the successor that breaks it). The report is `ProveOutcome::Failed { failures }`, and the
   failure's `kind` is `ObligationKind::StepInductive`.
3. **`nonlinear`** — an invariant `self.matched * self.matched >= 0`. The native solver
   cannot decide the nonlinear obligation, so it does not guess: the report is
   `ProveOutcome::Unknown { unknowns }` with `reason = "nonlinear arithmetic incomplete"`,
   while the linear initiation obligation is still proved (the safety implication is
   discharged statically, as above).

Distinguishing the three outcomes is the point: `Proved` is a proof; `Failed` gives a concrete
`Cti` you can print or triage with `triage_failure_ctis`; `Unknown` names each undecided
obligation and why (a `timeout`, an unsupported fragment, or `evaluation order`) so an
embedder can fall back to bounded search or raise the timeout rather than treat it as a
failure.
