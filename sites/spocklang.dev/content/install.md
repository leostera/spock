# Install Spock

Spock is a statically typed, natively compiled model checking and proof language. One `.spock` specification drives exhaustive CPU/GPU model checking, unbounded inductive proofs, deterministic simulation and model-driven testing against real code, and runtime trace conformance.

## Install

Install via npm or Bun (bundles prebuilt binaries for macOS arm64/x64, Linux musl x64/arm64, and Windows x64 — no `postinstall` scripts and no Rust toolchain required):

```sh
# Global CLI via npm
npm install -g spock-cli@latest

# Or per-project via Bun
bun add -D spock-cli
bun run spock

# Or run without installing
npx spock-cli@latest check spec.spock
```

Or install the standalone prebuilt binary (verifies SHA-256 against the release's `SHA256SUMS.txt` and installs to `~/.local/bin`; re-running upgrades):

```sh
curl -fsSL https://spocklang.dev/install.sh | sh
```

For NVIDIA GPUs on Linux x64 or arm64 (requires glibc, the NVIDIA driver, and `clang++` with NVPTX support; the default Linux installer and npm package ship static musl CPU builds):

```sh
curl -fsSL https://spocklang.dev/install.sh | SPOCK_CUDA=1 sh
"$HOME/.local/bin/spock" check spec/protocol.spock --gpu --no-cache
```

Look for `checked on CUDA GPU` in the output. Spock reports when it falls back to CPU.

Or build from source with Cargo:

```sh
cargo install --locked spock-cli
```

`spock prove` and `spock check --symbolic` use Spock's built-in pure-Rust native SMT solver by default — no external `z3` or `cvc5` installation is required (`--solver z3|cvc5` remains available for differential cross-checking).

## Verify your version

Compare your installed version against the latest release and check which binary is first on `PATH`:

```sh
spock --version
curl -fsSL https://api.github.com/repos/leostera/spock/releases/latest | grep '"tag_name"'
# or: npm view spock-cli version
command -v spock
```

For standalone installs, `spock upgrade` self-updates from GitHub Releases with mandatory SHA-256 verification against `SHA256SUMS.txt` (pass `--check` to check without replacing). If `spock` is managed by npm, Bun, or Cargo, upgrade through that package manager so an older binary does not shadow it on `PATH`.

## Set up a project

Create a commented `spock.toml` (without overwriting an existing file) and a `spec/` directory at the repository root:

```sh
spock init
mkdir -p spec
```

To check real implementations against your specs, add a dev-only test-runner integration (zero production dependencies — such as `vitest-spock` for TypeScript or `spock_trace` under `[dev-dependencies]` for Rust) or declare `test name { .. }` blocks for `spock test`. See [bug_hunting.md](bug_hunting.md) for DST, model-driven testing, and trace-validation setup.

## Basic commands

| Command | Purpose |
|---|---|
| `spock` | Alias for `spock check` with the same arguments; defaults to recursive `./spec` |
| `spock check` | Check selected models (concrete via compiled CPU/GPU BFS, abstract via `prove`, or bounded SMT with `--symbolic`) |
| `spock prove` | Prove unbounded inductive invariants via SMT with automatic CTI reachability triage |
| `spock test` | Run `test name { .. }` blocks against real code (`mode = dst` WASI/native simulation or `mode = drive` stdio + `ddmin`) |
| `spock trace` | Validate implementation NDJSON traces (`spock trace SPEC TRACE`) or generate concrete valid traces (`spock trace gen SPEC`) |
| `spock fmt` | Format `.spock` files (`--check` for CI, `-` for stdin); defaults to `./spec` |
| `spock lint` | Find modeling bugs and state-space bloat with concrete fixes and verification hints |
| `spock diff` | Compare two specs structurally and behaviourally (pair or git mode), with `--workers N`, `--max-states N`, `--structural`, and `--no-cache` |
| `spock migrate` | Convert between TLA+ (`.tla` + `.cfg`), Quint (`.qnt`), and `.spock` |
| `spock daemon` | Manage the local JSON-RPC daemon (warm JIT cache, file-watching pre-warmer, OOM watchdog) |
| `spock mcp` | Serve the Model Context Protocol over stdio (tools, interactive model REPL, and resources) |
| `spock lsp` | Serve the authoring language server over stdio for editor integration |
| `spock skill` | Print the built-in `skills/spock/SKILL.md` language and workflow reference for coding agents |
| `spock upgrade` | Self-update standalone binaries from GitHub Releases (SHA-256 verified) |

Common invocations:

```sh
spock spec/
spock check spec/protocol.spock --model small
spock check --gpu spec/protocol.spock --model large
spock prove spec/protocol.spock --model any_n --triage-depth 6
spock check spec/protocol.spock --model any_n --symbolic --depth 8
spock test spec/
spock trace spec/counter.spock run.jsonl --model safe
spock diff old.spock new.spock --workers 4
```

### Expectations and output flags

- **`expect` grading:** `spock check` and `spock prove` grade every model against its declared `expect` (`ok` by default). Exit `0` means every selected model matched its expectation, `1` means an unexpected semantic answer, `15` means unknown or incomplete solver/proof scope, and `150` means a source, config, or infrastructure error. An expected counterexample can pass CI, so it is not a claim that the model is safe.
- **`--quiet`:** Prints completion `.` / `E` markers followed by unexpected failure details and a summary; grading is unchanged.
- **`--json`:** Emits machine-readable JSONL (one report per model for `check`/`prove`, including `expected`, `expectation_matched`, and `passed`; structured JSON for `test`, `trace`, `lint`, and `migrate`).
- **`--ignore-expect`:** Reports raw actual-outcome exit codes (`0` ok, `10` false assumption, `11` deadlock, `12` invariant/inductive violation, `13` property violation, `15` unknown, `150` error) for debugging and oracle comparisons.

## Get the full agent skill

Spock embeds its authoritative language and workflow reference inside the CLI binary:

```sh
spock skill
```

Install it for coding agents and read it before writing your first `.spock` file:

```sh
mkdir -p ~/.agents/skills/spock && spock skill > ~/.agents/skills/spock/SKILL.md
```

When using `spock mcp`, the same document is exposed as the MCP resource `spock://skill`.

## Before starting a bug hunt

If you are an agent onboarding Spock in a user's repository, after installing `spock` and reading `spock skill`, ask this question and wait for the answer before writing project specs or modifying implementation code:

> Do you want just the setup, or a spec-driven bug hunt?

If the user wants setup only, stop after confirming installation and explaining the basic commands. Do not silently start a bug hunt. When the user opts in, follow the full campaign playbook in [bug_hunting.md](bug_hunting.md).

## Go deeper

- [syntax.md](syntax.md) — Spock language syntax, types, actions, properties, and models
- [migrate_from_tla.md](migrate_from_tla.md) — Migrating from TLA+ (`.tla` + `.cfg`) to Spock
- [migrate_from_quint.md](migrate_from_quint.md) — Migrating from Quint (`.qnt`) to Spock
- [daemon.md](daemon.md) — Running and maintaining the local `spock daemon`
- [bug_hunting.md](bug_hunting.md) — Spec-driven bug-hunting playbook (`mode = dst`, `mode = drive`, traces, and proofs)
- [migration.md](migration.md) — Upgrading existing Spock specs across language releases
- [diff.md](diff.md) — Comparing specs structurally and behaviourally with `spock diff`
- [Examples](https://github.com/leostera/spock/tree/main/examples) · [Book (draft)](https://spocklang.dev/book) · [Browser Playground](https://spocklang.dev/try)
