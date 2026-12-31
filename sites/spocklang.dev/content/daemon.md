# Spock Daemon (`spock daemon`)

`spock daemon` is a long-lived local JSON-RPC 2.0 server that keeps compiled models warm across invocations and supervises resource usage.

## What it does

- **Local JSON-RPC 2.0 server:** Listens on a per-user Unix domain socket (`0o600` permissions, verifying same-UID peers via `getpeereid` on macOS/BSD or `SO_PEERCRED` on Linux) or over `--stdio` on any platform.
- **Warm Cranelift JIT cache:** A dedicated engine actor thread caches compiled model sessions along with fingerprints of the entry spec and all transitively `use`-imported `.spock` files, avoiding repeated compilation across trace checks and interactive sessions.
- **File-watching pre-warmer:** Watches registered `.spock` files and directories recursively and automatically re-warms modified models on save.
- **OOM watchdog:** A background memory watchdog polls host memory every 150 ms against both any configured `--max-memory` / `$SPOCK_MAX_MEMORY` ceiling and the host's automatic available-RAM safety reserve (10% of total RAM, clamped to 512 MiB..=4 GiB, capped at half of RAM on small containers). Under memory pressure it clears the warm JIT cache and stops checks cleanly with `Out of available memory`.
- **Client backing:** Backs `spock mcp` (which auto-starts the daemon on connect) and opportunistic `spock trace` / `spock trace gen` runs.

The daemon enforces bounded concurrency and retention: 16 MiB max RPC line size, up to 64 concurrent Unix clients, up to 128 live sessions (evicted after 30 minutes idle), and a ring buffer of the 50 most recent violations.

## Commands

Global flags accepted before or after any `spock daemon` subcommand:

- `--socket PATH` — Override the Unix domain socket path.
- `--json` — Emit machine-readable JSON output.

### `spock daemon start`

Start the background daemon (idempotent if already running):

```sh
spock daemon start
spock daemon start --watch spec/
```

- `--watch PATH` (repeatable) — Register directories or `.spock` files and pre-warm them immediately.
- `--gpu` (Linux glibc builds only) — Pre-warm the resident CUDA worker before returning. Note that the CUDA worker is disabled if `--max-memory` / `SPOCK_MAX_MEMORY` is configured, because a separate worker process cannot enforce the daemon's own RSS ceiling.

### `spock daemon stop`

Gracefully stop the running daemon (exits `0` even if not running):

```sh
spock daemon stop
```

### `spock daemon status`

Inspect the running daemon (exits non-zero if not running):

```sh
spock daemon status
spock daemon status --json
```

Human output prints the daemon version, PID, uptime, socket path, request/pre-warm/cache/watch/session counts, cached model hit counts and compile times, and up to 5 recent violations.

`spock daemon status --json` prints the full status object, including:
- `memory_rss_bytes`, `memory_available_bytes`, `memory_limit_bytes`
- `cached_models` (`spec`, `model`, `hits`, `compile_ms`)
- `watched_dirs`
- `active_sessions`
- `recent_violations` (up to 50 recent check, proof, and trace violations)

### `spock daemon watch PATH`

Register a `.spock` file or directory for recursive live pre-warming on save (auto-starts the daemon if not running):

```sh
spock daemon watch spec/
```

### `spock daemon serve`

Run the daemon in the foreground on a Unix domain socket or stdin/stdout:

```sh
spock daemon serve --watch spec/ --max-memory 4G --idle-secs 300
spock daemon serve --stdio
```

- `--socket PATH` — Bind a specific Unix domain socket.
- `--stdio` — Serve JSON-RPC 2.0 over stdin/stdout (works on all platforms, including Windows).
- `--watch PATH` (repeatable) — Initial files or directories to watch and pre-warm.
- `--max-memory SIZE` — Physical memory ceiling (e.g. `16G`, `4096M`, `512MiB`, `75%`); stops checks cleanly with `Out of available memory`. Also read from `SPOCK_MAX_MEMORY`.
- `--idle-secs N` — Auto-exit after `N` seconds of inactivity (`0`, the default, runs until stopped).

## Socket path and overrides

When `--socket PATH` is not passed, `spock` resolves the Unix domain socket in this order:

1. `$SPOCK_DAEMON_SOCKET` (explicit environment override)
2. `$XDG_RUNTIME_DIR/spock/spockd.sock` (Linux / XDG)
3. `<temp_dir>/spockd-<uid>/spockd.sock` (macOS and fallback, inside a `0o700` per-user directory)

Verify the active socket path, version, and memory stats with:

```sh
spock daemon status --json
```

The server refuses symlinked socket directories, foreign ownership, non-`0o700` permissions on the default socket directory, and group/world-writable custom `--socket` directories.

## Upkeep runbook

1. **Start after install or login:**
   ```sh
   spock daemon start --watch spec/
   ```
2. **Restart after upgrading `spock`:** A running daemon keeps serving the binary version it was launched with. After `npm install -g spock-cli@latest`, `install.sh`, `spock upgrade`, or `cargo install`, restart it:
   ```sh
   spock daemon stop && spock daemon start --watch spec/
   ```
3. **Watch spec directories:** Add project spec directories with `spock daemon watch spec/` so edits re-warm in the background before your next `spock trace` or MCP call.
4. **Cap memory on constrained hosts or containers:** Launch the daemon with `--max-memory` (or export `SPOCK_MAX_MEMORY` before starting) so checks stop cleanly before hitting container or host OOM limits:
   ```sh
   spock daemon serve --max-memory 4G --watch spec/
   ```
5. **Auto-exit for ephemeral agents:** In CI jobs or short-lived coding-agent sandboxes, run with an idle timeout so no daemon lingers after the session ends:
   ```sh
   spock daemon serve --idle-secs 300 --watch spec/
   ```
6. **Check health periodically:** Use `spock daemon status --json` to inspect `memory_rss_bytes`, `memory_available_bytes`, `memory_limit_bytes`, warm JIT cache hits, `watched_dirs`, and `recent_violations`.
7. **Stop when unneeded:** Run `spock daemon stop` to release memory and remove the socket lock cleanly.

## Client usage

- **`spock trace` and `spock trace gen`:** Opportunistically connect to an already-running daemon for warm JIT reuse and fall back cleanly to local execution if no daemon is running or an opportunistic RPC call fails.
  - `--daemon` — Require the daemon (auto-starting it if not running; errors if unavailable).
  - `--no-daemon` — Force local execution even when a daemon is running.
  - `--socket PATH` — Target a specific daemon socket.
  - Local-only options (`--max-hidden`, `--support-only`, `--require-terminal`, `--complete`, `--require-all-fields-every-state`, `--require-fields-every-state`, `--observe-fields`, multi-file traces, and `spock trace gen --inputs-only`) always execute locally.
- **`spock mcp [--socket PATH] [--root DIR]`:** Serves MCP over stdio and connects to (or auto-starts) `spock daemon` on the resolved socket. Exposes `spock://daemon/status`, `spock://violations`, and `spock://skill` resources alongside the MCP verification and interactive REPL tools.

## Troubleshooting

| Symptom | Likely cause | Fix |
|---|---|---|
| `spock daemon is not running (...)` | Daemon has not been started, exited after `--idle-secs`, or was stopped. | Run `spock daemon start` (or `spock daemon serve ...`). |
| Client cannot see a running daemon | Socket mismatch between daemon and client (`--socket`, `SPOCK_DAEMON_SOCKET`, or differing `XDG_RUNTIME_DIR` / `TMPDIR`). | Compare `spock daemon status --json` with the client's `--socket` and `SPOCK_DAEMON_SOCKET`. Ensure socket directory permissions are `0o700` (default) and not group/world-writable or symlinked. |
| Unexpected behavior or old version after upgrade | Stale daemon process from before `spock` was upgraded. | Compare `spock --version` with `spock daemon status`, then run `spock daemon stop && spock daemon start`. |
| Check stops with `Out of available memory` | Process RSS hit `--max-memory` / `SPOCK_MAX_MEMORY`, or host available RAM dropped below the safety reserve. | Inspect `memory_rss_bytes`, `memory_available_bytes`, and `memory_limit_bytes` in `spock daemon status --json`. Bound the spec's state space (range types, constraints, or `--max-distinct`), adjust `--max-memory`, or stop other memory-heavy processes. |
| Investigating recent failures across sessions | Recent check, proof, and trace failures are recorded in the daemon ring buffer. | Run `spock daemon status` (last 5) or `spock daemon status --json` (up to 50 in `recent_violations`), or read `spock://violations` via `spock mcp`. |

See [install.md](install.md) for installation and upgrades, and [bug_hunting.md](bug_hunting.md) for spec-driven verification campaigns.
