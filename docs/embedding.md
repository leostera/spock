# Embedding spock in Rust

The Rust embedding path is three crates:

- `spock_types` parses `.spock` source, checks its types, and lowers one model into a
  `spock_ir::Program`.
- `spock_ir` is the checked model the backends read (`Program`, `Value`, `DecodedState`
  fields, `TypeDefKind`, ...).
- `spock_smt` proves inductive invariants (`prove`) and runs bounded symbolic checks
  (`check_symbolic`), returning typed reports.

The full guide lives with the crate:
[`crates/spock_smt/README.md`](../crates/spock_smt/README.md). It covers loading a model
from memory or files (`spock_types::load_all`, `load_abstract`, `load_entry` with an explicit
`Entry` and a `Files` reader), `ProveOptions` and `SymbolicOptions`, the result types
(`ProveReport`, `ProveOutcome`, `Failure`, `Cti`, `UnknownObligation`, `SymbolicReport`,
`CtiReachability`), CTI triage, live progress observers, and a walkthrough of the runnable
example:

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

The example source is [`crates/spock_smt/examples/induction.rs`](../crates/spock_smt/examples/induction.rs).
The CLI's proof and symbolic modes (`spock prove`, `spock check --symbolic`) use these same
functions and reports; see [RFD0009](rfds/RFD0009-contracts-and-proofs.md).
