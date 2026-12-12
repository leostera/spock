# Numerical verification benchmarks (`Rational` & IEEE `f32`)

Head-to-head benchmarks for Spock 0.17's exact `Rational` and IEEE-754 `f32` types against tools that actually support rationals/reals or floating-point verification:

- **Track 1 — Explicit-state `Rational` BFS**: Spock (`check`, native canonical `Rational`) vs **TLC** (hand-encoded `<<num, den>>` pairs + recursive Euclidean `Gcd` — TLA+ has no runnable `Reals` module). Exact distinct state-count parity is asserted on every model.
- **Track 2 — Unbounded inductive `Rational` (`LIRA`) proofs**: Spock (`prove --solver z3` / `--solver cvc5`) vs **Dafny** (`real`) vs raw **Z3** / **cvc5** SMT-LIB2.
- **Track 3 — IEEE-754 `f32` verification**: Spock (`check` & `prove --solver z3`) vs **CBMC** (`float`).

## Run

```sh
cargo gc build --release -p spock-cli
bun bench/numbers/run.ts
```

Results are saved to `bench/results/numbers.json`.
