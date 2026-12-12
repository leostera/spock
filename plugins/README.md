# Spock Ecosystem Plugins

Publishable ecosystem packages organized by package registry (`plugins/<registry>/<package>/`). Each registry shares a zero- or minimal-dependency core trace library plus thin, idiomatic test-framework adapters, strict coverage defaults, rich `why:` + `trace:` failure diagnostics, and standalone runnable passing & failing examples (`examples/stock_ledger/`).

| Registry | Package | Path | Description |
| --- | --- | --- | --- |
| `hexpm` | `spock` | [`hexpm/spock`](hexpm/spock/) | Shared BEAM core + Erlang (`?SPOCK`, `:telemetry`, `gen_event`) |
| `hexpm` | `ex_unit_spock` | [`hexpm/ex_unit_spock`](hexpm/ex_unit_spock/) | Elixir ExUnit (`use Spock`, `@spock`, `:telemetry`) |
| `hexpm` | `gleeunit_spock` | [`hexpm/gleeunit_spock`](hexpm/gleeunit_spock/) | Gleam (`use <- spock.expect(...)`, Erlang & JS) |
| `go` | `spocktest` | [`go/spocktest`](go/spocktest/) | Go `testing` + `log/slog` (`spocktest.Expect`, `t.Cleanup`) |
| `pypi` | `spock-trace` | [`pypi/spock-trace`](pypi/spock-trace/) | Shared pure-Python core (`logging`, `structlog`, OTel, `contextvars`) |
| `pypi` | `pytest-spock` | [`pypi/pytest-spock`](pypi/pytest-spock/) | pytest plugin (`@pytest.mark.spock`, `spock` fixture) |
| `npm` | `spock-trace` | [`npm/spock-trace`](npm/spock-trace/) | Shared JS/TS core (`diagnostics_channel`, `EventEmitter`, OTel) |
| `npm` | `jest-spock` | [`npm/jest-spock`](npm/jest-spock/) | Jest matcher & lifecycle adapter (`toConformTo`, `spockTest`) |
| `npm` | `vitest-spock` | [`npm/vitest-spock`](npm/vitest-spock/) | Vitest matchers & Cloudflare Workers / Durable Objects bridge |
| `npm` | `tear-spock` | [`npm/tear-spock`](npm/tear-spock/) | Tear DST, model-based & property-based testing bridge |
| `rubygems` | `spock-trace` | [`rubygems/spock-trace`](rubygems/spock-trace/) | Shared pure-Ruby core (`Logger`, `ActiveSupport::Notifications`) |
| `rubygems` | `minitest-spock` | [`rubygems/minitest-spock`](rubygems/minitest-spock/) | Minitest adapter (`assert_spock`, `expect_spock`) |
| `swiftpm` | `xctest-spock` | [`swiftpm/xctest-spock`](swiftpm/xctest-spock/) | Multi-product SwiftPM package (`SpockTrace`, `SpockLogging`, `XCTestSpock`) |
| `nuget` | `Spock.Trace` | [`nuget/Spock.Trace`](nuget/Spock.Trace/) | Shared .NET 8 core (`ActivityListener`, `ILogger`) |
| `nuget` | `Spock.Xunit` | [`nuget/Spock.Xunit`](nuget/Spock.Xunit/) | xUnit adapter (`SpockAssert.Conforms`, `SpockCoverageFixture`) |
| `maven` | `spock-trace` | [`maven/spock-trace`](maven/spock-trace/) | Shared Kotlin/JVM core (SLF4J, OTel, Coroutines) |
| `maven` | `spock-junit5` | [`maven/spock-junit5`](maven/spock-junit5/) | JUnit 5 Extension (`@SpockSpec`, `SpockExtension`) |

## Requirements

Use the Spock 0.17.0 CLI with these plugins from `v0.17.0` (found via `SPOCK_BIN` or `PATH`). All packages execute `spock trace <spec> - --json` and validate the v1 JSON report and exit codes (`0`, `12`, `13`, `14`, `16`, `150`).

See [`.github/workflows/plugins.yml`](../.github/workflows/plugins.yml) for the exact CI commands per ecosystem.
