# RFD0024 - Project configuration

- Feature Name: `project-configuration`
- Status: Draft
- Author: Leo Ostera
- Start Date: 2026-12-08

## Summary

`spock init [DIR]` creates a commented `spock.toml`, without replacing an existing
file. `spock` and `spock check` read `[check]` defaults from that file. Explicit CLI
flags override project values, which override built-in defaults. This describes
Spock v0.14.0; v0.13.0 has neither this command nor configuration loading.

## Motivation

A project should not need a shell wrapper to keep its exploration limit or GPU
preference consistent between people and CI. A misspelled setting must not silently
remove a limit, and a limit must never turn incomplete checking into a proof.

## Guide-level explanation

```sh
spock init
```

The starter file leaves the state limit commented out and keeps GPU checking off;
set `gpu = true` to opt in, and it falls back to the CPU whenever a model or machine
is ineligible. It also lists the next steps after initialization. Edit it to share
your project's preferences:

```toml
[check]
max_distinct = 1_000_000
gpu = false
```

```sh
spock check                              # use the project's defaults
spock check --max-distinct 2_000_000      # override just the limit
spock check --gpu                        # try GPU checking (CPU fallback)
spock check --no-gpu                     # use CPU even when gpu = true
spock check --config ci/spock.toml       # select exactly this file
spock check --no-config                  # use only CLI and built-in defaults
```

The same options work with bare `spock`. Settings affect explicit-state `check`,
not `prove`, `trace`, `generate`, `fmt`, `types` or `lsp`. Those tools do not read the
configuration, so a broken checker configuration cannot prevent editing or fixing
source. `--symbolic` selects SMT and does not inherit a GPU request. Explicit
`--gpu --symbolic` remains a CLI conflict.

## Reference-level explanation

### Discovery and scope

Starting at the current working directory, look for `spock.toml` in each ancestor.
Use the nearest file, without merging ancestors. Stop after checking the directory
that contains `.git` (a directory or worktree marker file), or the filesystem root.
An unreadable file, dangling config symlink or invalid TOML is an error, not a cue
to try an ancestor. `--config PATH` reads only that path, relative to the working
directory, and requires it to exist. `--no-config` performs no configuration I/O.
The two flags conflict.

Discovery is invocation-relative, not relative to each selected spec. Config does
not change the current directory, suite discovery, explicit input paths or the
source-root policy in RFD0020. A config found above the current directory does not
make bare `spock` search a different `./spec`. There is no global configuration,
environment expansion, arbitrary argument array or executable configuration.

### Typed settings and precedence

A maintained TOML parser deserializes directly into the configuration types. Both
the document and `[check]` reject unknown fields; duplicate keys, wrong types,
negative counts and out-of-range integers are errors. Empty documents and omitted
fields preserve built-in behavior. Counts use the CLI's `u64` domain; a zero limit
still stops with an error and cannot pass. Configuration errors name the path,
print on stderr and exit 150 before source discovery or checking; stdout remains
empty, including with `--json`.

| Setting | CLI override | Built-in default |
|---|---|---|
| `[check].max_distinct` | `--max-distinct N` | no explicit state-count cap |
| `[check].gpu` | `--gpu` / `--no-gpu` | false |

Resolve settings once at the command boundary, then pass the effective values to
the existing suite engine. The engine does not read TOML. A GPU preference means
try the existing GPU path and fall back to CPU when unavailable or ineligible,
not require a GPU. The existing budget, expectation, raw exit and cache contracts
remain authoritative. Configured limits are real limits, including with a warm
cache; incomplete work is never reported as a successful proof.

### Initialization

`spock init` writes only `spock.toml` under the named directory (default `.`),
creating the directory when needed. It does not generate specs, start checking,
modify Git, install tools or publish anything. Stage a complete starter in the
same directory and persist it without clobbering the destination. Existing files,
symlinks and directories at `spock.toml` are all refused, including when another
initializer wins a race. An error exits 150. Successful initialization prints the
created path and exits zero. No `--force` escape hatch is provided.

## Invariants and tests

- No config is equivalent to old behavior; bare and explicit `check` agree.
- CLI values win independently; overriding a limit does not erase a GPU preference.
- Unknown settings and malformed files fail before any source is checked.
- Nearest config wins, Git boundaries stop discovery, and explicit selection never
  falls back after a missing or bad file.
- `init` cannot overwrite existing bytes or follow a destination symlink to write.
- End-to-end checks observe the real exploration limit and GPU fallback path; the
  merged settings are also unit-tested without requiring GPU hardware.
- A warm cache cannot defeat a configured cap, and a cap is not a proof.
- Other tools remain usable with malformed configuration.

## Drawbacks

- Only two checker settings are supported initially. New keys require typed fields,
  documentation and tests rather than allowing arbitrary CLI tokens.
- Invocation-relative discovery means a command launched outside a project does
  not acquire that project's settings merely by checking a file inside it.
- Initialization creates the requested directory even if publishing the manifest
  later fails; it never removes pre-existing content to recover.

## Rationale and alternatives

- Shell wrappers are explicit but make shared defaults harder to discover and need
  separate invocation conventions for people, editors and CI.
- Merging every ancestor makes the effective limit harder to explain. One nearest
  manifest is enough; explicit CLI flags are the escape hatch.
- Changing the suite root to the manifest directory would make ordinary relative
  paths surprising and silently replace the RFD0020/0021 contracts.
- Supporting every command now would multiply precedence and cache interactions.
  Keep this slice restricted to explicit-state checking.

## Prior art

Cargo and other developer tools use a project-local TOML file rather than an
executable settings file. RFD0020 keeps import rooting independent, and RFD0021
already provides the suite execution boundary where defaults can be resolved.
