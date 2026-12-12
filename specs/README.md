# specs

Specs written in spock. Most are ports of TLA+ specs in
[tlaplus/Examples](https://github.com/tlaplus/Examples) (MIT), each with the models of the TLC
config it was ported from.

The corpus deliberately lives in plural `specs/`; the CLI's project default is singular
`./spec`. Select this corpus explicitly, for example `spock check specs/ --filter hanoi`.
Use the 0.17.0 CLI with the `v0.17.0` corpus. For a 0.13.0 binary,
use the `v0.13.0` files instead; see the [migration guide](../docs/migration.md).

Check and prove now share selectors and expectation grading. For raw outcomes (including
12/13 on expected counterexamples), use `spock check FILE --model NAME --ignore-expect`.
`spock_oracle` selects this raw interface automatically when the binary supports it;
its comparison is of actual verdicts and states, not whether a regression was expected.

`pairs.json` lists the ports for the oracle (RFD0003): each entry is a spec and model here, and
the TLA+ spec and config it was ported from, relative to a checkout of tlaplus/Examples.
`unported` names the properties of the config the port doesn't say yet; no pair has any now.
A config's `SYMMETRY` is the port's `symmetry = [..]`, of the atom types it permutes.
`"symmetry": false` would mark a port that leaves it out, for the oracle to run TLC without it
too; no pair has it now.
A spec's ASSUMEs are the port's `assumptions = [..]`, but for what its types make true, such as
that a set of atoms is finite or a constant is a set of acceptors.
A config that checks only ASSUMEs pairs with a model of assumptions alone, which has no states;
an ASSUME that prints a value is the assumption that the value is the one TLC prints.
A port that refines another, as its config's `PROPERTY H!Spec` checks, uses the other's file
and names its `spec` in `refines` (RFD0005).
`"action_composition": true` turns on TLC's experimental `\cdot`, which the config's spec
uses, as tlaplus/Examples' CI does. `"tlc": false` marks a model that one-worker TLC takes too
long or too much disk on; the oracle holds the port to everystate's answer instead.
`"specification"` and `"properties"` check a spec or properties the config lists in its
comments instead of its own, such as properties it says are wrong, so that the oracle shows
spock finds what violates them.

Every spec here parses and every model lowers on each `cargo gc test`, and the engine's tests
check a few small ports against TLC's answers. The oracle checks every pair against TLC
itself, run as tlaplus/Examples' CI runs it, and against everystate (`--everystate` or on
`PATH`, or `--no-everystate` for TLC alone); RFD0003 says where it looks for TLC and the
modules TLC needs, and how to fetch them:

```console
$ cargo gc build --release -p spock-cli -p spock_oracle
$ target/release/spock_oracle --examples <tlaplus/Examples>
```
