# Installed project tests

Does a developer who installs Spock in a new TypeScript project see a real test go red when the implementation breaks its spec?

The default registry fixture is a **pinned historical control**, not a test of unreleased
main. To validate a release candidate, use its exact CLI and matcher tarballs as shown
below; do not substitute new `Nat`/`exists` specs into an older installed binary. Main's
suite commands grade `expect`, while trace conformance still checks actual observations.
The input-pinning helper explicitly requests raw checker exits before accepting a named
counterexample. See [install](https://spocklang.dev/install.md) and [migration](https://spocklang.dev/migration.md).

Run the gate from the repository root on macOS or Linux with Node 22.18+ (or a current LTS), npm, Bun 1.4.4, and access to the public npm registry:

```sh
node npm/e2e/run.mjs
```

The driver creates two temporary projects outside the checkout. It gives them a fresh home and no `SPOCK_BIN`, Cargo install, or global npm bin. It installs dependencies **before** writing the [warehouse spec](consumer/specs/warehouse.spock), implementation, and tests into each project:

- **npm + Vitest:** `npm ci` installs the pinned CLI, Vitest and `vitest-spock`. The [config](consumer/vitest.config.ts) uses the public plugin. The [test](consumer/warehouse.vitest.test.ts) verifies that discovery found this installation, records observed state from the implementation and awaits the real `toConformTo` matcher.
- **Bun + Node:** `bun install` installs only `spock-cli`. Both `bun:test` and `node:test` feed the same observations to the project's local `spock trace --json` command. These are CLI integrations, not a Bun or Node matcher package.

Both projects invoke the installed `spock` command to check the model first. Each runner then runs the **same positive assertion** three times: reserve and cancel correctly; drop the credit on cancel; return it again. The driver requires actual runner exits **0 → 1 → 0**. The middle run must fail on the named test with a divergence on line 3 (only 2/3 observations matched), not because of an import error, a skipped test, a missing binary or a timeout. The fixture never edits the model to make the implementation pass. Each command has a deadline and the projects are removed on completion.

To inspect the Vitest failure yourself, copy [`consumer/`](consumer) to a new directory, `cd` there and run:

```sh
npm ci --ignore-scripts
npm run model
npm run test:vitest
E2E_DROP_CREDIT=1 npm run test:vitest   # exits 1: cancel left free at 1, expected 2
npm run test:vitest                     # passes again with the credit returned
```

**Runtime and declarations are separate checks.** `node npm/e2e/run.mjs --typecheck` also compiles the installed consumer with the [config loaded before the test](consumer/tsconfig.json). The pinned registry `vitest-spock@0.12.0` passes the runtime loop but fails that TypeScript check with TS2339 (`toConformTo` missing). The fix is in the matcher declaration on main. Running a test that strips TypeScript without type-checking would miss this.

The release workflow always runs the runtime and config-first checks before publication. It also runs the candidate's installed `spock x types` on the warehouse model and compiles a [trace fixture](consumer/generated-trace.probe.ts) against the generated declarations. Valid observations must compile; an unknown action, wrong arity, transition used as an initializer, unknown field, or wrong field type must not. The pinned v0.12.0 control predates `spock x types` and is unchanged.

To run the same checks on two exact tarballs:

```sh
node npm/e2e/run.mjs --pin-actions --cli dist/npm-tarballs/spock-cli.tgz --matcher dist/npm-tarballs/vitest-spock.tgz
```

The release workflow includes `--pin-actions` to test the installed `spock-pin` command and `pinActions` API in the plain project. State and transition goals must produce action-only inputs; a branching diagnostic with the same exit code must not. Pinning inputs does not guarantee the real application reaches the goal: a different initial state or nondeterministic transition can still conform. Assert the relevant goal against actual observations if the test requires it. Omit that flag to reproduce the original gate for older tarballs that predate the helper. In tarball mode the npm consumer checks the installed lockfile entries' SHA-512 integrity against the supplied files. The CLI-only consumer must get the same native checker with Bun. Nothing in this test publishes packages or deploys a service.

## Verify the public release

Once both npm packages are tagged `latest` and the crates are published, run the [read-only verifier](../../.github/scripts/verify_release.py) on an Apple Silicon Mac with Python 3.11 or newer. Supply the peeled tag commit, the ID of its successful Release workflow run, and the **original ZIP** of that run's `npm-tested-tarballs` artifact. An extracted and re-zipped directory will not match the Actions digest.

```sh
python3 .github/scripts/verify_release.py --go --tag "$TAG" --commit "$COMMIT" \
  --run-id "$RUN_ID" --tested-zip "$TESTED_ZIP"
```

The verifier compares both public npm tarballs to the exact files tested by CI, checks all five GitHub archives against the published checksums and npm binaries, and checks each published crate's checksum and source commit. It runs the tagged recovery example with the verified macOS ARM64 binary; it does not execute the other four targets. Run it while the Actions artifact is available and this version is still npm's `latest`. It needs no publishing credentials and does not replace the fresh installed-project tests.
