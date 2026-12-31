# spock-cli

Prebuilt native binaries for [`spock`](https://github.com/leostera/spock) — a modern, statically typed, natively compiled model checking and proof language.

## Install

```sh
bun add -D spock-cli
# or
npm install -D spock-cli
```

No `postinstall` scripts, no `trustedDependencies`, no platform subpackages, and no Rust toolchain required — all platform binaries are bundled directly in `spock-cli`.

## Usage

This guide describes **0.21.0**. Keep the npm package, native CLI and specs at the same
release. For the full progressive-disclosure guide, start at
[install.md](https://spocklang.dev/install.md); see also
[syntax.md](https://spocklang.dev/syntax.md),
[migrate_from_tla.md](https://spocklang.dev/migrate_from_tla.md),
[migrate_from_quint.md](https://spocklang.dev/migrate_from_quint.md),
[daemon.md](https://spocklang.dev/daemon.md),
[bug_hunting.md](https://spocklang.dev/bug_hunting.md), and the
[migration guide](https://spocklang.dev/migration.md) when upgrading from older releases.

Run every model recursively under the project's `./spec` directory, in parallel and cached.
Each model is graded against its `expect`, including expected failures:

```sh
bun run spock
```

Or add a script to `package.json`:

```json
{
  "scripts": {
    "specs": "spock"
  }
}
```

Other commands:

```sh
bun run spock spec/                         # all models in this directory
bun run spock check spec/ --quiet            # dots/E, unexpected details, summary
bun run spock check spec/ --filter shard --workers 2
bun run spock check spec/counter.spock       # all models, not only a single-model file
bun run spock check spec/counter.spock --model safe --gpu
bun run spock prove spec/ --model safe       # applicable inductive obligations
bun run spock check spec/counter.spock --model bug --ignore-expect --json
bun run spock test spec/                     # run `test name { .. }` blocks (WASI DST / drive)
bun run spock trace spec/counter.spock run.jsonl --model safe
bun run spock lint spec/                     # lint specs for modeling bugs & state bloat
bun run spock migrate Foo.tla Foo.cfg        # migrate TLA+ or Quint specs into .spock
bun run spock fmt --check spec/              # formatting only; no model checking
bun run spock init                           # create spock.toml without overwriting
bun run spock daemon start                   # local daemon (warm JIT cache, OOM watchdog)
bun run spock mcp                            # MCP server over stdio
bun run spock lsp                            # stdio authoring language server
bun run spock skill                          # print coding-agent SKILL.md
```

Full reports retain expected counterexamples. `--quiet` changes presentation, not grading.
Check/prove `--json` emits actual-report JSONL with `expected`, `expectation_matched` and
`passed`; bare `spock` is `spock check`, and `spock test` runs `test name { .. }` blocks
against real code. Use `--ignore-expect`
for raw engine exits.
The default check/prove exits are 0/matched, 1/unexpected, 15/incomplete and 150/error.
Unknown/unchecked work or an empty proof scope does not become a proof success. A CTI can
be unreachable; proof progress counts real obligations, not explored states.

Modules resolve from one containing `spec` root, otherwise the entry directory, or an
explicit `--root DIR`. Boolean quantification uses `exists`; `any` chooses steps. `Nat`
includes zero, with unbounded SMT arithmetic and explicit CPU i64 overflow limits.

`spock init [DIR]` creates a commented `spock.toml`. Bare `spock` and `spock check`
load the nearest config up to the Git root: `[check].max_distinct` caps exploration and
`[check].gpu` requests GPU with CPU fallback. CLI flags override fields independently;
`--config FILE` selects one config and `--no-config` ignores it. Unknown keys are errors.
Other commands do not load this configuration; it does not relocate `./spec` or imports.

## Save a model-selected regression input

When you want an implementation to exercise a particular behavior, keep the search separate from the model used to check the implementation. For example, a stream model can define `late_replay` as “after three publishes and completion, the late subscriber got the last two and then completion.” Only the search model adds `State::no_late_replay` (the negation of that goal) as an invariant. A counterexample to **that exact invariant** supplies the test inputs. An unrelated violation is not a test case.

Pin once from the project root. The command creates plain JSON; the test that consumes it can be Python, Go, TypeScript, or any other language:

```sh
./node_modules/.bin/spock-pin replay.spock --model seek_late_replay \
  --invariant State::no_late_replay --out cases/late-replay.json
```

For a goal about a *transition*, use `--step-property State::name` instead of `--invariant`. Only a matching step-property counterexample is accepted, not an arbitrary temporal failure with the same exit code. Or call the same helper in JavaScript:

```js
import { pinActions } from "spock-cli/pin-actions.mjs";

pinActions("cases/late-replay.json", {
  spec: "replay.spock", model: "seek_late_replay", invariant: "State::no_late_replay",
  maxDistinct: 160,
});
```

The file is a JSON array of `{ action, args }` in order, excluding Init. An empty array means the goal already held at Init; still check the application's initial state. This npm helper asks its bundled native checker for raw actual-outcome exits with
`--ignore-expect`, even when a search model's failure is expected. It runs on one worker (defaults: 10,000 states, 10 seconds). A pass, a different violation, unchecked obligations, exceeded limits or an unsafe integer argument cannot create a case. An existing file is never replaced. Commit the inputs alongside the spec (including imports), the observation code and the dependency lockfile. **Replay the file; don't regenerate it in the test.**

For each replay, start a fresh implementation, capture its initial state, dispatch each action with its saved arguments, then snapshot the actual post-state immediately (including unchanged fields). Feed those observations to the local `spock trace` against the model *without* the search invariant. Never copy the checker's predicted states into the observation log. A finite match is not proof of liveness or of other executions.

## Platforms

- macOS arm64 (`darwin-arm64`)
- macOS x64 (`darwin-x64`)
- Linux x64 (`linux-x64`, static musl)
- Linux arm64 (`linux-arm64`, static musl)
- Windows x64 (`win32-x64`)

For NVIDIA CUDA on Linux, use a [glibc build](https://github.com/leostera/spock#nvidia-gpus-on-linux)
and invoke it directly with `--gpu`. The npm wrapper always runs the bundled
binary, which uses the CPU on Linux.
