# Spock Papers

Two companion single-column LaTeX papers, revised for the latest released artifact **v0.13.0** (2026-12-05, [`979374b3`](https://github.com/leostera/spock/tree/v0.13.0)). Language/implementation scope and source counts are pinned to that tag; benchmark measurements retain their original historical build and machine provenance, not a v0.13 remeasurement.

1. **`typed-tla.tex` → `typed-tla.pdf`** (<https://spocklang.dev/typed-tla.pdf>)
   *Typed Temporal Logic of Actions* — formal foundations (syntax, static typing rules, nominal fixed-width integers `u8..u64`/`i8..i64` alongside `Int` and `Range`, signedness-aware canonical total order and deterministic short-circuiting `choose`, big-step partial operational semantics across checked/wrapping/saturating arithmetic and bitwise shifts, type soundness, stuttering invariance and exact finite-state decision procedures across $\Box/\Diamond/\leadsto/\mathsf{WF}/\mathsf{SF}$, past-time LTL + stutter-idempotent finite-bitmask monitoring, step-bounded `within(k)`, CTL branching time and $\mathrm{CTL}\setminus X$ stuttering bisimulation, qualitative MDP probability `random` + `almost_surely` with exact $\mathbb{N}$ cylinder bounds, $\mathsf{wd}$-INV inductive proof calculus, total-map/interval static discharge, EPR fragment, parametric machine-integer refinement, and sound & complete action-labeled frontier trace refinement; mathematical meta-theory mechanized in 12,087 lines of pure Lean 4 (20 modules plus the root audit module, with 101 axiom-audit queries) under `formal/TypedTLA/`; these proofs do not verify the Rust checker or an application implementation).

2. **`spock.tex` → `spock.pdf`** (<https://spocklang.dev/paper.pdf>)
   *Spock: Statically Typed Temporal Logic of Actions with Native Compilation, Automatic Proofs, and Trace Conformance* — companion systems & tutorial paper (language ergonomics, Cranelift JIT exact-state engine, pure-Rust EPR/CDCL/RUP + Z3/cvc5 prover, Rust/TypeScript trace collectors, oracle parity, benchmarks, and 16 rounds of independent adversarial differential auditing).

## Compatibility with main

The papers, their examples and their PDFs describe v0.13.0 and are not revised for unreleased
changes on main. There, a Boolean existential is written `exists` and `any` only chooses steps
([RFD0019](../docs/rfds/RFD0019-choice-and-existentials.md)); `Nat` is a reserved, unbounded
nonnegative type, so a user alias named `Nat` must be renamed
([RFD0018](../docs/rfds/RFD0018-natural-numbers.md)); `use` names a module path from one
source root ([RFD0020](../docs/rfds/RFD0020-rooted-modules.md)); and `check` (which bare
`spock` runs) and `prove` share discovery and grade `expect`, with `--ignore-expect` for
the actual-outcome exit codes the papers quote
([RFD0021](../docs/rfds/RFD0021-unified-suites-and-proof-progress.md)). See the
[migration guide](../docs/migration.md). The Lean mechanization adds no theorem for these
changes ([formal/TypedTLA](../formal/TypedTLA/README.md#scope)).

## Rechecking the GPU measurements

The [GPU benchmark follow-up](../docs/rfds/RFD0010-gpu-model-checking.md#paxoscommit-follow-up-2026-12-27)
records the exact PaxosCommit counts and raw timings for `two_rms` on an M1 Ultra
and an RTX 2080 Ti. It also describes the difference between the checked
predicates in the two supplied configurations. The paper retains the original
M4 Pro measurements. Use the follow-up for current reproducibility details.

## Citing this work

If you use Spock, Typed TLA, or the Lean 4 mechanization in research, talks, benchmarks, or derivative tools, please cite the relevant paper below (also available via GitHub's **Cite this repository** button in [`CITATION.cff`](../CITATION.cff)):

```bibtex
@misc{ostera2026spock,
  author       = {Leandro Ostera},
  title        = {Spock: Statically Typed Temporal Logic of Actions with Native Compilation, Automatic Proofs, and Trace Conformance},
  howpublished = {Technical Report, \url{https://spocklang.dev/paper.pdf}},
  year         = {2026}
}

@misc{ostera2026typedtla,
  author       = {Leandro Ostera},
  title        = {Typed Temporal Logic of Actions},
  howpublished = {Technical Report, \url{https://spocklang.dev/typed-tla.pdf}},
  year         = {2026}
}
```

## Build

```sh
brew install tectonic
tectonic -X compile typed-tla.tex
tectonic -X compile spock.tex
```

After compiling, keep the served copies identical to the paper artifacts (this does not deploy the website):

```sh
cp spock.pdf ../sites/spock.leostera.dev/public/paper.pdf
cp typed-tla.pdf ../sites/spock.leostera.dev/public/typed-tla.pdf
```

`typed-tla.tex` uses ACM `acmart` (`acmsmall,nonacm`) and `spock.tex` uses standard `article` + `mathpazo` + `inconsolata`; both build with `tectonic` or `pdflatex` + `bibtex`.
