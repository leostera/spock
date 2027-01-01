# RFD0025 - Release automation

- Feature Name: `release-automation`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-12-08

## Summary

`bun run release --version X.Y.0` prepares, tags and follows one Spock release.
It runs only from the actual `main` clone when that clone is clean and equal to
a freshly fetched `origin/main`. It writes and pushes a version commit. When
`main` CI passes on that exact commit, it pushes one immutable annotated tag
`vX.Y.0`. The tag starts the `Release` workflow, which builds and tests every
artifact once, then publishes to crates.io, npm and GitHub Releases from a
single protected job. A separate `Verify release`
workflow then checks the public artifacts independently. Pushes to `main` never
publish anything.

## Motivation

The 0.13.0 release was done by hand from a laptop. The same version had to agree
across Cargo, the lockfile, two npm packages, native archives, the WASM
playground and the site. An interrupted release could leave the channels
disagreeing, and nothing recorded which bytes had been tested. A release has to
be repeatable, has to stop before publishing anything it has not tested, and has
to be recoverable without rebuilding or relabeling artifacts.

## Goals

- One command for the operator, with every irreversible step approved by name.
- Every published byte is built and tested once, from the tag's source commit.
- Publishing uses short-lived trusted credentials: no long-lived registry tokens
  and no fallback to a local login.
- An interrupted release can be resumed against the original run's artifacts.
- The release is complete only when an independent public verification succeeds.

## Non-goals

- Patch releases, prereleases or backports. Versions are canonical `X.Y.0`.
- Rolling back, yanking, retagging or overwriting a published version.
- A generic release framework for other repositories.

## Guide-level explanation

```sh
bun run release --version 0.14.0 --plan     # read-only: show the edits
bun run release --version 0.14.0            # prepare, wait for CI, tag
bun run release --version 0.14.0 --status   # read-only progress
bun run release --version 0.14.0 --resume   # continue after an interruption
bun run release --version 0.14.0 --resume --retry-failed --confirm v0.14.0
```

Without a terminal, `--confirm v0.14.0` is required for any mutation. With a
terminal, the command asks for the exact tag twice: once before the version
commit and once before the tag. Pushing the tag is the release: nothing asks
for approval afterwards. Cargo, npm and GitHub publish as soon as staging passes.

```mermaid
flowchart TD
  A[clean actual main == origin/main] --> B[plan and apply version edits]
  B --> C[bun run test:release, commit, push main]
  C --> D[CI passes on exact commit]
  D --> E[annotated tag vX.Y.0]
  E --> F[Release: build/test once, frozen manifest]
  F --> G[protected apply: crates, npm, GitHub]
  G --> H[Verify release on public artifacts]
```

## Reference-level explanation

### Architecture and boundaries

- `scripts/release.ts` is the local coordinator. `scripts/release/versions.ts`
  plans complete-file version edits without writing anything.
- `.github/scripts/release/model.ts` holds the shared version, tag, SHA and
  manifest parsers and `checkVersions`. Nothing else may define its own.
- `.github/scripts/release-ci.ts` runs `check-versions`, `preflight`,
  `manifest`, `reconcile` and `apply --channel crates|npm|github`.
- `.github/workflows/ci.yml` checks pull requests and pushes to `main`. It
  never publishes.
- `.github/workflows/release.yml` runs on tag pushes. Its staging jobs are
  unprivileged. One job in the `release` environment applies every channel.
- `.github/workflows/verify-release.yml` runs on `workflow_run` after
  `Release`. It has read-only permissions, validates the producer run and the
  original npm artifact ZIP before checking out any source, and then runs
  `.github/scripts/verify_release.py`.

### Data model and interfaces

The release manifest records the tag, version, source SHA, run ID and staging
attempt, plus the size and SHA-256 of every artifact:

- seven native archives and `SHA256SUMS.txt`;
- `spock-cli.tgz` and `vitest-spock.tgz`;
- twelve `.crate` files.

GitHub release assets are exactly the seven archives and `SHA256SUMS.txt`. The
repository has immutable releases enabled, which lock assets the moment a release
is published. So the assets are attached to a draft, checked against the
manifest, and only then is the draft published. v0.14.0 was published before its
assets and stays without them; it shipped through crates.io and npm only.

Registries accept an upload before they serve it, and npm regularly takes
minutes. After a successful upload, the publisher waits up to 15 minutes for the
exact bytes to appear. The upload itself is never repeated.

The npm CLI bundles the five portable builds, including static musl binaries
for Linux x64 and arm64. GitHub also ships glibc builds for both Linux
architectures. These can load the NVIDIA driver at runtime. The release
job checks dynamic linking and driver lookup on each native Linux runner.
Public verification checks all seven archives against the checksums,
compares the five bundled binaries with npm, and checks the architecture
and glibc loader of the other two. A GPU host is still needed to test CUDA
execution.

The manifest and provenance stay as Actions artifacts.

The fifteen published crates are `spock_cache`, `spock_ir`, `spock_syntax`,
`spock_engine`, `spock_smt`, `spock_types`, `spock_check`, `spock_gpu`,
`spock_lint`, `spock_lsp`, `spock_migrate`, `spock_report`, `spock-cli`,
`spock_trace` and `tear_spock`. `spock_oracle`, `spock_wasm`, `spock_dst_wasm`
and `spock_diff` are never published, but their lock entries move with the
workspace version.

### Lifecycle and failure semantics

1. **Freeze.** The command refuses to run from linked worktrees, branches other
   than `main`, the wrong origin, staged, unstaged or untracked changes, or a
   stale `origin/main`. It never stashes, resets or works from a second clean
   checkout.
2. **Prepare.** The planner either produces every edit or refuses. Unreleased
   copy (such as "on current main" feature claims) and site promotion paths need
   a person to classify them first; the planner never rewrites them globally.
   Edits are compare-and-swap: every file must still hold its planned contents,
   symlinks are rejected, and a partial write is left visible rather than rolled
   back.
3. **Gate.** `bun run test:release` and the CI run for the pushed commit must
   pass. Before tagging, the maintainer runs the official oracle baseline
   (`spock_oracle --baseline`). CI does not claim to run it.
4. **Tag.** The tag is created only if it is absent locally and remotely. It is
   annotated, signed off by Leo's identity, and points at the frozen SHA. If a
   local tag exists after a failed push, the command stops: push the original
   tag after inspecting it, never recreate it.
5. **Stage.** Staging builds the seven native targets, packs the npm packages,
   and packages the crates once, then freezes the manifest.
6. **Apply.** Before the first publication, the job checks:
   - the protected environment;
   - that the tag and source SHA match;
   - that `main` CI passed on that SHA;
   - every artifact hash;
   - all-provider reconciliation.

   For each channel, artifacts that are absent get published. Artifacts that
   are present must match the frozen bytes; anything else stops the release.
7. **Verify.** Public verification is the only signal that the release is complete.

Recovery: `--resume` is read-only status unless `--retry-failed` is given. A
retry reruns only the failed jobs of the original completed run, so the original
artifacts are reused, and only while the freeze still holds. A conflicting
publication stops for manual reconciliation. Nothing rolls back.

### Invariants

- The tag version, Cargo, lockfile, npm sources, compiled binaries and packed
  artifacts all agree. Workflow dispatch inputs can never relabel them.
- No published byte comes from a different build than the tested manifest.
- `main` pushes never publish or deploy.
- A missing or misconfigured credential fails closed before the first mutation
  whenever it can be detected without a write.
- No path or credential is accepted from untrusted run metadata without parsing
  it first.

### Compatibility and migration

Consumer Node floors and package names are unchanged. The old manual steps are
replaced. `dist/` is not a release input.

### Security, privacy, and observability

- crates.io and npm use trusted publishing (OIDC) bound to `leostera/spock`,
  `release.yml` and the `release` environment. Tokens are requested only after
  staging and dry runs. `CARGO_HOME` and npm configuration are ephemeral, and
  persisted or legacy credentials are rejected.
- The `release` environment has no reviewer: whoever can push a `v*` tag can
  release. It allows only `v*` tags, which is what the OIDC trust relies on.
- Trusted publishing cannot create a crate. A new crate is published once by its
  owner from a local checkout, then given trusted publishing; until then the
  release stops before any upload. `spock_lsp` went through this in v0.14.0.
- Every step logs identities and digests, never credentials or response bodies.

### Rollout and validation

Locally: the Bun tests for the coordinator, planner, publisher and
verifier; actionlint; and the oracle baseline. What can only be
proven by a real release:

- that the first npm OIDC publication is trusted;
- that Cargo repacks byte-for-byte on the runners;
- that the native runners build and test all seven targets.

## Operator runbook

1. Land the automation on `main` and wait for CI to pass on that commit.
2. Check the trusted publishers:
   - npm `spock-cli` and `vitest-spock`: GitHub Actions, `leostera/spock`,
     `release.yml`, environment `release`. A newly created npm trust must be
     used within two days. If the window lapses, recreate it; never publish a
     test version.
   - All twelve crates: the same repository, workflow and environment.
3. For a release that adds a crate, publish that crate once by hand and add its
   trusted publisher before tagging.
4. `bun run release --version X.Y.0 --plan`. Review any manual promotion paths.
5. Run the oracle baseline, then `bun run release --version X.Y.0`.
6. Watch `--status` until `Verify release` succeeds. If a job fails, fix the
   cause and run `--resume --retry-failed`; published bytes are skipped.
7. Deploy the site from the released commit: `cd sites/spocklang.dev && bun run deploy`.

## Drawbacks

- More workflow code to maintain than a manual checklist.
- The first release also exercises several paths for the first time.

## Rationale and alternatives

- **git-twig release:** it has no generic release API; it is a maintainer
  skill plus repository-specific CI. Spock keeps a small coordinator of its own
  that follows the same discipline.
- **Publish on `main` pushes:** rejected. A release must be an explicit,
  deliberate and immutable tag.
- **Long-lived registry tokens with a local-login fallback:** rejected. Short
  OIDC credentials and failing closed are safer.

## Unresolved questions

- Whether to enable "require trusted publishing" for crates after 0.14.0.
- Whether to remove admin bypass from the `release` environment.
