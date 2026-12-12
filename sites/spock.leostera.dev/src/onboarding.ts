/**
 * /install.md: what an agent reads when someone pastes the onboarding prompt. Installs spock,
 * prints the built-in language reference (`spock skill`), and walks through CPU/GPU checking,
 * unbounded proving with CTI triage, and coverage-gated production trace validation.
 */
import { EXAMPLES_CATALOGUE, EXAMPLES_VERSION, FEATURE_EXAMPLES, exampleSource } from './preview.ts';

export const ORIGIN = 'https://spock.leostera.dev';

export const INSTALL_GUIDE_PATH = '/install.md';
/** The user-facing guide for upgrading existing 0.13.0 specs to Spock 0.14.0 and later. */
export const MIGRATION_GUIDE = 'https://github.com/leostera/spock/blob/main/docs/migration.md';
export const onboardPrompt = `Fetch and follow the instructions at ${ORIGIN}${INSTALL_GUIDE_PATH} to set up spock in this project.`;

export const onboarding = `# spock: statically typed, natively compiled model checking and proofs

spock is a modern, statically typed, natively compiled model checking and proof language
combining Rust-like syntax with TLA+'s logic of actions. One \`.spock\` spec drives four
verification modes:

1. \`spock check\` (and \`spock check --gpu\`) — exhaustive 100%-exact-state model checking
   compiled via Cranelift JIT on CPU and Apple Silicon Metal 3.2 / Linux NVIDIA CUDA/PTX on GPU
   (zero lossy 64-bit fingerprints; parallel BFS; temporal liveness & weak/strong fairness;
   symmetry reduction; fail-closed fallback to CPU).
2. \`spock prove\` — automatic unbounded inductive invariant proofs over all N using a built-in
   pure-Rust EPR/CDCL/RUP prover + Z3/cvc5 SMT-LIB2 fallback, with well-definedness (wd-INV)
   guards, automatic CTI reachability triage (\`--triage-depth 6\`), and per-VC BLAKE3 caching.
3. \`spock check --symbolic --depth k\` — bounded symbolic model checking via SMT.
4. \`spock trace\` — runtime trace conformance linking real Rust (\`spock_trace\`) and TypeScript /
   Vitest / Cloudflare Workers (\`vitest-spock\`) executions back to the spec with action/field/
   stutter coverage gates.

## Install globally

For normal project onboarding, use the latest release. The workflow below uses released
features, and \`spock skill\` describes the binary that prints it. Compare the installed version with the latest one:

\`\`\`sh
spock --version   # prints e.g. "spock ${EXAMPLES_VERSION}", or fails if spock isn't installed
curl -fsSL https://api.github.com/repos/leostera/spock/releases/latest | grep '"tag_name"'
# or: npm view spock-cli version
\`\`\`

If both name the same version, skip to Set up for your project. If spock is missing or older,
install or upgrade it globally. The prebuilt binary (macOS arm64/x64, Linux musl x64/arm64) is
checked against its release's SHA-256 and goes to \`~/.local/bin\`; running it again upgrades:

\`\`\`sh
curl -fsSL https://spock.leostera.dev/install.sh | sh
\`\`\`

If spock came from Cargo or npm, upgrade it the same way, so an old copy doesn't stay first on
the PATH (npm's package bundles all five platform binaries, with no postinstall):

\`\`\`sh
cargo install --locked --force spock-cli
# or: npm install -g spock-cli@latest
# or, without installing: npx spock-cli@latest check spec.spock
\`\`\`

Then run \`spock --version\` again and check it prints the latest version; if not, \`command -v
spock\` shows which copy runs.

For \`spock prove\` and \`--symbolic\` beyond the built-in EPR fragment, install Z3 (or cvc5):

\`\`\`sh
brew install z3    # macOS
# or: apt-get install z3
\`\`\`

## Set up for your project

Initialize a \`spock.toml\` and \`spec/\` directory in the repository root:

\`\`\`sh
spock init
mkdir -p spec
\`\`\`

Then install the dev-only test-runner integration matching your project's stack (zero production
dependencies):

- **TypeScript / Vitest / Cloudflare Workers:**
  \`\`\`sh
  npm install -D vitest-spock spock-cli
  \`\`\`
- **TypeScript / Tear (model-based & property-based testing with shrinking):**
  \`\`\`sh
  npm install -D tear-spock spock-cli @anomaly/tear
  \`\`\`
- **Rust / \`cargo test\` (tracing, log, OTLP) & Tokio Turmoil simulation:**
  \`\`\`sh
  cargo add --dev spock_trace --features tracing
  # add deterministic network simulation:
  cargo add --dev spock_trace --features turmoil
  \`\`\`
- **Rust / Tear (\`SpockTrial\` & \`SpockProperty\`):**
  \`\`\`sh
  cargo add --dev tear_spock
  \`\`\`
- **Any other language** (Go, pytest, Jest, Ruby, Elixir, Erlang, Gleam, Kotlin, C#, Swift):
  pipe observed NDJSON post-states into \`spock trace spec/<model>.spock - --model <name> --json\`.
  Under \`--json\`, both stdout and stderr emit strictly single-line JSON (safe even when merged).

## Learn the language

spock ships its full, authoritative language and workflow reference inside the binary:

\`\`\`sh
spock skill
\`\`\`

Read the output of \`spock skill\` before writing your first \`.spock\` file. It covers types,
structs, tagged sums, sets/maps/sequences, actions, invariants, liveness/fairness, inductive
proofs, GPU checking, and trace validation in full.

## Examples from Spock ${EXAMPLES_VERSION}

The [examples catalogue](${EXAMPLES_CATALOGUE}) points to the v${EXAMPLES_VERSION} tag.
Read these examples online or check them with the installed CLI. The
[browser playground](${ORIGIN}/try) has its own build and example list. For project specs, use
only syntax described by the installed binary's \`spock skill\`, unless the project explicitly
targets a preview checkout.

${FEATURE_EXAMPLES.map(({ topic, question, file, chapter, chapterTitle }) =>
  `- **${topic}:** ${question} [${file}](${exampleSource(file)}) · [${chapterTitle}](${ORIGIN}${chapter})`,
).join('\n')}

## Choose how far to go — ask the user

After installing spock and reading \`spock skill\`, ask this question and wait for the answer
before writing project specs or changing implementation code:

> Do you want just the setup, or a spec-driven bug hunt? For the bug hunt, I'll map the
> project's documented behavior and interactions, write and check specs, use them to find
> bugs in the real implementation, capture each bug in a regression test, fix it, and
> replay the same inputs against the spec again — including inductive proofs where they
> apply. We can start with one subsystem you choose.

If the user wants **setup only**, stop after confirming installation and explaining the
commands. Do not silently start an autonomous bug hunt. If the user opts in, agree on the
subsystem, documented contracts, permitted local test environment, and time/resource budget.
The opt-in does not authorize production access, publishing, upstream issue filing,
destructive operations, or unbounded work. Ask separately when those are needed.

### The spec-driven bug-hunt loop

1. **Map the promised behavior.** Read the versioned docs, public APIs and existing tests.
   Cover preconditions, replies, boundaries, lifecycle and interactions sharing state —
   not just the happy path or a list of API names. Track what is unmodeled, modeled only,
   exercised, discrepant or blocked. One passing model or one found bug isn't completion.
2. **Challenge the design.** Make small specs with explicit bounds. Check invariants,
   possible versus inevitable outcomes, deadlines, history and probability as the question
   needs. A counterexample might reveal a spec error: establish the documented contract
   before calling it an implementation bug.
3. **Drive the real implementation.** Select and save concrete actions and arguments from
   the model, excluding predicted state. Use \`spock generate FILE --model NAME --json\`
   to list action, guard and write opportunities without searching; add \`--search\` or
   \`--test ID\` to search within a budget. Keep unreached, unsupported and truncated work
   visible. Alternatively, a derived search model can negate a goal as an invariant:
   accept only that exact named violation, with no unchecked obligations or exceeded limits.
   Replay against the base conformance model, not a search invariant or synthetic probe.
4. **Turn a discrepancy into a test.** Observe replies and post-state immediately, including
   unchanged neighbors, from the real code — never from model predictions. Minimize the
   failing input, reproduce it on fresh state, and keep the nearest passing control. Confirm
   through the public API independently when feasible. Assert the real goal was reached:
   a matching finite prefix alone doesn't establish completion, liveness or fairness.
5. **Repair and replay.** Run the same saved failing input and passing control before and
   after the fix, checking both the application's result and its trace against the spec.
   A regression test must fail before the fix and pass after it. If the spec was wrong,
   correct it against the contract, preserve the disagreement, and don't count a code bug.
   Never weaken a correct property or change the input to make the failure disappear.
6. **Prove what can be proved.** Add abstract models and inductive invariants where the
   contract supports an unbounded safety proof. Run \`spock prove\`, resolve failed or
   unknown obligations, and recheck after each change. A bounded search isn't an unbounded
   proof; a proof of the model isn't a proof of the Rust/JavaScript implementation; a trace
   match covers only the observed run. Report timeouts, unsupported features and unchecked
   obligations as not checked, not passes.
7. **Repeat within the agreed scope.** Move to the next uncovered behavior or interaction.
   Finish with replayable tests, checked specs, fixes and explicit residual gaps, not a
   claim that all code is correct. Ask before extending the agreed budget or scope.

## Workflow in a project

1. Put specs in \`spec/<protocol>.spock\` with concrete models for \`spock check\` and abstract
   (open \`type\`/\`const\`) models for \`spock prove\`, with \`expect = ok;\` or
   \`expect = invariant(State::foo);\` expectations.
2. Run every spec and model in one command:

\`\`\`sh
spock spec/
\`\`\`

   Bare \`spock\` is \`spock check\` with the same arguments and defaults to \`./spec\`,
   recursively. It runs concrete models through the compiled model checker and abstract
   models through \`spock prove\`, caching unchanged results automatically. Both grade
   each model's \`expect\`; an expected counterexample is not a claim that the model is safe.

3. Check a single model on CPU, GPU (Metal on macOS / CUDA on Linux), or symbolically:

\`\`\`sh
spock check spec/protocol.spock --model small
spock check --gpu spec/protocol.spock --model large
spock prove spec/protocol.spock --model any_n --triage-depth 6
spock check spec/protocol.spock --model any_n --symbolic --depth 8
\`\`\`

   In 0.14.0 these grade each model's \`expect\`. Add \`--ignore-expect\` for raw
   actual-outcome exits, or \`--quiet\` for dots/E and unexpected details.

4. Instrument the real implementation, then connect its logs to the test plugin.

   Map the state fields in the model to the code that owns them. Always extend the existing
   structured logs or spans there to include all safely observable state relevant to the model,
   including fields a step should leave unchanged. Record the initial state, then each modeled
   step in order for that run: its \`action\`, actual \`args\` (without \`self\`), and resulting
   \`state\`. Take the snapshot at the update so another operation cannot change what you report.

   For example, in the warehouse cancellation code, log the counts from the committed stock
   record. Logging just \`cancel\` cannot tell the plugin whether the reserved unit came back:

\`\`\`js
console.info({ action: "cancel", args: [], state: { free: stock.free, held: stock.held } });
\`\`\`

   Have the test drive the real system and capture those events. Never fill in missing values
   from the spec or the test’s expected state. Keep secrets and private payloads out of logs.
   If a field cannot be observed safely, omit it and say what the test therefore cannot check.
   Assert that the exercised step emitted the required fields: aggregate field coverage alone
   can pass because a field appeared on a different step.

5. Check the captured trace against the model:

- **Rust (\`cargo test\`):** add \`spock_trace = { version = "0.17", features = ["tracing"] }\`
  under \`[dev-dependencies]\` (zero production dependency). Hook existing \`tracing\` / \`log\`
  events, OTLP/JSON spans, or JSON logs and enforce coverage with
  \`Coverage::new().require_all_actions().require_all_fields()\`.
- **TypeScript / Vitest / Cloudflare Workers:** install \`vitest-spock\` and \`spock-cli\` as
  devDependencies. For structured console logs, use \`spock({ spec, model, captureConsole: true,
  requireAllActions: true, requireAllFields: true })\`. If only part of the model is observable,
  use \`requireFields\` to name the fields the test must see. Spans and Workers Tail logs can
  be mapped with \`createOtelSpanProcessor()\` or \`createSpockTailHandler({ session })\`.

## Keep verifying

Run \`spock spec/\` whenever a protocol, state machine, or implementation changes. If a
trace diverges from the spec, fix the code or update and re-prove the spec first—never weaken
an invariant to hide a bug. When a modeled action or field changes, update its instrumentation
and trace test in the same change. Add this rule to the project's \`AGENTS.md\`.

## New in Spock 0.14.0

These features shipped in 0.14.0. Keep the CLI and specs at the same release;
the [migration guide](${MIGRATION_GUIDE}) covers moving existing 0.13.0 specs.

- **\`exists\` and \`any\`.** \`exists x: T { .. }\` is the Boolean "there is" quantifier. \`any\`
  only chooses steps in actions; 0.14.0 rejects it in a \`Bool\` expression. One binder can list
  several arms: \`any p: Proc { self.a(p), self.b(p) }\` takes either step for each \`p\`, from
  the same state. 0.13.0 has no \`exists\` and writes the Boolean question with \`any\`.
- **\`Nat\`.** \`0, 1, 2, …\`, including zero. \`+\`, \`*\`, \`/\` and \`%\` of two naturals give a
  \`Nat\`; subtraction and negation give an \`Int\`. An \`Int\` crossing into a \`Nat\` (or
  \`.to_nat()\`) is checked: a negative value is an error, never clamped or wrapped.
  \`spock check\` keeps a \`Nat\` in a checked signed 64-bit integer, so overflow is an error;
  \`spock prove\` and \`--symbolic\` treat it as unbounded. Enumerate a finite range or set, not
  all of \`Nat\`. \`spock check --gpu\` declines specs that use \`Nat\`, which then need the CPU check.
- **Rooted \`use\`.** \`use lib/ledger;\` reads \`lib/ledger.spock\` under one source root for the
  whole check, whichever file the \`use\` is in: \`--root DIR\` if given, else the entry file's
  nearest ancestor directory named \`spec\`, else the entry file's own directory. Items take
  the last segment's prefix, \`ledger::Account\`, or an alias: \`use lib/ledger as l;\`.
  Absolute paths, \`..\`, symlinks that escape the root and import cycles are errors; shared
  dependencies are fine. In 0.13.0, \`use name;\` reads \`name.spock\` next to the importing file.
- **One suite for \`check\` and \`prove\`.** Each takes files or directories (by default
  \`./spec\`, recursively), an exact \`--model NAME\` across files, a substring \`--filter\`,
  and one total \`--workers N\` budget (else \`SPOCK_WORKERS\`, else one per core). Bare
  \`spock\` is \`spock check\` with the same arguments. \`spock test\` is removed: run
  \`spock check\` with the same arguments. Each model is graded against its \`expect\`, \`ok\`
  by default. Exit 0 means every model matched, 1 that one gave an unexpected answer, 15
  unknown or incomplete solver work and 150 errors or an empty selection.
  Unknown and unchecked results, errors, and proofs with no obligations never match.
  - Full output prints every report, including counterexamples a model expects.
    \`--quiet\` prints \`.\` or \`E\` per model, then the unexpected details and a summary.
  - \`--ignore-expect\` gives raw actual-outcome exits (12 for a violated invariant, and so
    on), for debugging and oracle comparisons.
  - \`spock check --json\` and \`spock prove --json\` print one report per model as JSON lines,
    with \`expected\`, \`expectation_matched\` and \`passed\`.
  - In 0.13.0, \`check\` and \`prove\` exit with the raw outcome codes and bare \`spock\`
    tests the current directory.
- **Proof progress.** \`spock prove\` shows each model's phase and elapsed time on stderr and,
  once its obligations are planned, how many have finished. It counts obligations, never
  states; \`--quiet\` and \`--json\` turn it off. A counterexample to induction may start in an
  unreachable state. A consecution CTI never matches \`expect = invariant(..)\`, even when
  triage reaches its pre-state (\`spock prove\` exits 15). A matching initiation failure
  is a reachable violation; a finite \`spock check\` can also exhibit one.
- **\`spock fmt\`** formats specs and helper libraries (by default \`./spec\`);
  \`spock fmt --check\` exits 1 if any would change. \`spock fmt -\` formats stdin.
  Comments are preserved; variants are vertical, small \`if\` expressions stay compact,
  record updates with fields and multi-element model property lists are multiline.
  Invalid syntax prevents batch writes; formatting is not a model check.
- **\`spock init\` and project defaults.** \`spock init [DIR]\` creates a commented
  \`spock.toml\` without overwriting. Set \`[check].max_distinct\` to cap exploration and
  \`[check].gpu = true\` to try GPU with CPU fallback. Bare \`spock\` and \`spock check\`
  load the nearest config up to the Git root. Explicit flags override each field;
  \`--config FILE\` selects one file and \`--no-config\` opts out. Unknown keys are errors.
  Other commands do not load this config, and it does not relocate \`./spec\` or imports.
- **Authoring tools.** \`spock lsp\` supplies compiler diagnostics, hover, inlay types,
  formatting, symbols and definitions without model checking or proving. The Neovim plugin
  lives in [\`editors/spock.nvim\`](https://github.com/leostera/spock/tree/main/editors/spock.nvim). Tree-sitter and regex highlighting
  work without the CLI. The repository's VS Code extension is not on the Marketplace.
- **Ten test-runner demos.** The [integration examples](https://github.com/leostera/spock/tree/v${EXAMPLES_VERSION}/integrations)
  cover Go, pytest, Jest, Ruby, Elixir, Erlang, Gleam, Kotlin, C# and Swift. They are
  unpublished examples, not new integration packages; each checks independently observed
  implementation state with \`spock trace\`.
`;
