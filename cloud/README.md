# Spock Cloud

Spock Cloud is the Cloudflare Workers + Containers + KeystoneDB deployment in
this directory. Its canonical public origin is `https://cloud.spocklang.dev`;
`spock-cloud.leostera.dev` remains an alias for legacy clients.

## Container network policy

Runner and verifier containers run **with outbound internet by default**, so a
campaign can install a repository's dependencies and run its tests. Airgapped
mode is an explicit opt-in:

- In the **New Campaign** form, the **Airgapped** checkbox is unchecked by
  default. Its help text states that no outbound network is available and
  dependencies cannot be installed. Cloning an airgapped campaign preserves the
  checked state.
- REST and MCP callers pass `airgapped: true` on campaign creation, repo scans,
  finding submission, or finding verification. Only a literal boolean `true`
  opts in; absent, `false`, strings, and other truthy values remain
  internet-enabled.
- Findings submitted from an airgapped campaign always verify airgapped, even
  if the verify call does not request it (stricter mode wins).
- Explore `run_cmd` has a 60 s cap in airgapped mode and 300 s when internet is
  enabled. `SPOCK_AIRGAPPED=1` is set inside airgapped containers; a missing
  variable is treated as airgapped so legacy containers fail closed.
- Durable Object names are partitioned by network mode, and a running container
  whose recorded mode disagrees with a request is stopped and restarted before
  reuse.

The implementation lives in `src/network_policy.ts`; the UI checkbox is in
`web/NewCampaignView.tsx`.

## Durable campaign session logs (R2)

Every autonomous campaign session is archived durably to the dedicated R2
bucket `spock-campaign-logs` (binding `CAMPAIGN_LOGS`, configurable via
`SPOCK_CAMPAIGN_LOGS_BUCKET`). The `CampaignAgent` Durable Object writes
directly to R2 through the binding (containers never need R2 credentials).
Writes are best-effort: an R2 outage is logged/ignored and never crashes,
pauses, or delays a campaign. If the binding is absent (local/dev), archival
is a no-op; if only `SNAPSHOTS` is bound, the archive falls back to it under the
`campaigns/` prefix.

Key layout (listable by repo/date/campaign):

```text
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/events/<seq>.json          incremental append-only events
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/iterations/iter-000001.json  per-iteration transcript summary
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/blobs/<seq>-<tool>.json     full large tool outputs
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/artifacts/<kind>/<name>     patches, reports, specs, tool outputs, verifier logs
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/artifacts/index.json        artifact manifest (key/size/sha256/content-type/kind)
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/findings/<finding-id>.json  finding record + evidence + verification
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/findings/index.json
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/fixes/<finding-id>.json     fix patch + branch/commit/PR/issue/shepherd state
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/fixes/index.json
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/logs.json                   full structured log entries
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/log.jsonl                   final consolidated transcript (one JSON event per line)
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/summary.json                per-campaign mining metrics
campaigns/<owner>/<repo>/<YYYY-MM-DD>/<campaign-id>/manifest.json               final run record/manifest
index/campaigns/<campaign-id>.json                                              global index entry pointing at R2 keys
index/campaigns.jsonl                                                           append-only global corpus index (rewritten atomically)
```

Event schema (`log.jsonl` and `events/*.json`): one JSON event per line with
`seq`, `ts`, `iteration`, `type` (`session_start`, `assistant`, `tool_result`,
`log`, `status`, `error`, `retry`), `campaign_id`/`campaignId`, `jobId`, `repo`,
and `commit`. Events include the initial system/user prompt, each assistant
message (content, reasoning/thinking when the model returns it, full tool-call
inputs, token usage), each tool result (per-result truncation at 24,000 chars
with a marker and `full_output_key` for the complete blob), structured log
lines, retries, errors, and status/budget transitions. Final manifests record
campaign id, user, repo/commit, model + provider, prompt version/hash,
start/end timestamps, wall-clock, iterations, token in/out, estimated cost,
outcome/stop reason, finding ids, findings/fixes/verifier results, and the
artifact list with links to every archived object.

Archived objects are written incrementally (per event/iteration/tool result,
artifact, finding) so a crash or cap still leaves a recoverable record;
`log.jsonl`, `logs.json`, `summary.json`, `manifest.json`, indexes, and the
global index are consolidated when the campaign reaches a terminal status.
Later GitHub publishing updates `fixes/<finding-id>.json` with PR/issue URLs,
branch/commit, triage, and review follow-ups when the finding belongs to a
campaign.

Retrieval:

- MCP `spock_cloud_campaign_logs` reads the R2 archive (falling back to live DO
  logs when no archive exists yet). Pass `include_archive: true` for the
  manifest/object listing/download URL template, and `archive_object` to fetch
  a specific object inline (`manifest.json`, `summary.json`, `log.jsonl`,
  `logs.json`, `events/...`, `iterations/...`, `artifacts/...`, `findings/...`,
  `fixes/...`, `blobs/...`).
- REST `GET /v1/campaigns/:id/logs` (and `/api/campaigns/:id/logs`) keeps the
  existing `{ logs }` response and adds `source` (`r2`/`live`) and `manifest`;
  `?include_archive=1` adds the archive manifest/object list.
- REST `GET /v1/campaigns/:id/logs/archive` lists archived objects;
  `GET /v1/campaigns/:id/logs/download?object=<relative_key>` downloads an
  archived object. Portal admin routes
  `/api/campaigns/:id/logs/{archive,download}` are also available.
- All campaign log reads are ownership-gated: operator/admin callers can read
  any campaign; user-scoped callers can read only campaigns for repositories in
  their allowlist (or campaigns they own).

Retention: campaign logs are kept durably with no automatic expiry by default.
No R2 lifecycle/expiration rule is configured on `spock-campaign-logs`; the
existing artifact GC cron only sweeps `artifacts/*` in the `SNAPSHOTS` bucket,
never `campaigns/*` or `index/*`.

Corpus export:

```sh
cd cloud
node scripts/export-campaign-logs.mjs --out ./campaign-corpus
node scripts/export-campaign-logs.mjs --repo owner/repo --date 2026-12-31 --manifests-only
node scripts/export-campaign-logs.mjs --index-only
```

The script uses the authenticated `cf` CLI (`cf r2 objects list/get`), mirrors
the R2 key layout under the output directory, and writes `corpus.jsonl` (one
manifest per campaign) for offline prompt/model/cost analysis. You can also use
`cf r2 objects list --bucket-name spock-campaign-logs --prefix campaigns/` and
`cf r2 objects get --bucket-name spock-campaign-logs <key> --text` directly.

Backfill: existing campaigns archived before this feature have logs only in
their Durable Object storage (capped to the last 400 entries; there is no D1
`campaign_logs` table in this codebase), so they are not automatically
backfilled. New campaigns are archived from session start; a future optional
backfill could replay still-live DO logs into the same key layout.

## Connecting agents to MCP (`/mcp`)

`https://cloud.spocklang.dev/mcp` is a Streamable HTTP MCP server authenticated
with a Spock Cloud device bearer token (`Authorization: Bearer <token>`), minted
in the web UI under **Onboard your agent** (`POST /api/tokens`). Spock Cloud does
not run an OAuth authorization server; the login UI uses GitHub OAuth for the
portal session only.

- `/.well-known/oauth-protected-resource` (and `/mcp` suffix) publishes RFC 9728
  protected-resource metadata with `bearer_methods_supported: ["header"]` and no
  `authorization_servers`.
- `/.well-known/oauth-authorization-server` and `/.well-known/openid-configuration`
  return an explicit JSON `404` instead of the SPA HTML.
- Unauthenticated `/mcp` responses return `401` with
  `WWW-Authenticate: Bearer realm="spock-cloud", resource_metadata="https://cloud.spocklang.dev/.well-known/oauth-protected-resource"`.

In mcpfs, add the connection in **API Key / Headers** mode (the OAuth mode will
not work because there is no OAuth AS), or from the CLI:

```sh
mcpfs add spock-cloud https://cloud.spocklang.dev/mcp --auth
# or non-interactively:
printf 'Authorization=Bearer %s\n' "$SPOCK_MCP_TOKEN" | \
  mcpfs add spock-cloud https://cloud.spocklang.dev/mcp --header-stdin
```


## Admin-only campaign starts

Only admins may start new campaigns in Spock Cloud. Non-admins can still sign in,
connect repositories, configure DST schedules/time budgets/auto-PR settings, view
campaigns, logs, findings and advisories, pause/resume/stop existing campaigns on
repositories they maintain, and run inline `spock_cloud_check` / `spock_cloud_prove`
(those are not campaigns).

Admin identity is resolved by `isAdmin(identity, env)` in `src/auth.ts`, which is the
single source of truth for REST, MCP and the web UI. An identity is an admin when any
of these holds:

- Its portal session or device token resolves to `UserTier === "admin"` (set by an
  existing admin via `PUT /api/admin/users/:id/tier`).
- It is an operator-scoped device token (`scope: "operator"`), or an operator-deployment
  identity (Cloudflare Access, static `SPOCK_CLOUD_TOKEN`, local dev).
- Its GitHub login or numeric GitHub user ID is listed in `SPOCK_ADMIN_GITHUB_LOGINS`
  or `SPOCK_ADMIN_GITHUB_IDS` (comma-separated). Both are optional Cloudflare Worker
  text bindings wired through `cloudflare.config.ts`; when unset there is **no**
  implicit owner/default admin, so a fresh deployment fails closed (nobody is an admin
  until an operator token or tier is granted).

Gated paths (non-admins get HTTP `403` with
`{ "error": "campaigns can only be started by admins" }`, or an MCP `isError: true`
tool result with the same message):

- Portal UI `POST /api/repos/scan` ("New Campaign", bulk launch, "Run", clone-and-launch).
- Portal UI `POST /api/campaigns` and `POST /api/campaigns/:id/start` (already admin-gated).
- Operator/legacy REST `POST /api/repos/scan`, `POST /api/campaigns`, `POST /v1/campaigns`,
  `POST /v1/campaigns/:id/start`.
- Public `/v1` non-admin callers: `POST /v1/campaigns` and `POST /v1/campaigns/:id/start`.
- MCP tools `spock_cloud_repo_scan`, `spock_cloud_campaign_create`, and
  `spock_cloud_campaign_start` (including legacy aliases such as `spock_repo_scan`).
  Non-admin `tools/list` omits these admin-only tools entirely (and publishing tools
  too); calling a hidden tool by name still returns the server-side tool error.

Decisions:

- **Schedules**: configuring a schedule (`trigger: on_push | on_release | nightly | manual`,
  default trigger, time budget) is allowed for non-admins. Schedule execution is not a
  manual start path; any future scheduler firing an already-configured schedule should
  be treated as pre-authorized by the repo's admin-configured schedule. (Today the
  Worker only has a cron for artifact GC/stale-finding reaping; no schedule firing is
  implemented yet.)
- **Existing campaign control**: pause, resume and stop/cancel of an existing campaign
  remain allowed for admins and for maintainers of the campaign's repository
  (`/api/repos/scan/stop`, `/api/campaigns/:id/:action`, MCP `spock_cloud_campaign_stop`).
  These are controls on already-created campaigns, not starting new ones.
- **Inline checks/proofs**: `spock_cloud_check` and `spock_cloud_prove` (and `/v1/check`,
  `/v1/prove`, `/api/prove`) are not campaigns and remain available to non-admins.
- **Web UI**: non-admins see no "New campaign"/"Run"/"Clone" launch buttons (disabled
  admin-only controls keep an explanatory tooltip) and an informational banner explains
  that campaigns can only be started by admins yet. Direct navigation to `/campaigns/new`
  shows the banner and disables the Start button.
- **GitHub publishing is admin-only too**: publishing a finding to GitHub as an issue/PR
  or private GHSA draft, and manual PR shepherd follow-up polls, are gated to admins
  (`{ "error": "publishing findings requires an admin" }`, HTTP `403` or MCP tool error).
  This covers `POST /api/findings/:id/publish`, `POST /api/findings/:id/shepherd/poll`,
  `POST /v1/findings/:id/publish`, `POST /v1/findings/:id/shepherd/poll`, and MCP
  `spock_cloud_finding_publish` (including legacy aliases). Non-admins can still read
  findings and their details; server-side PR shepherd steps triggered by GitHub webhooks
  or by an admin's publish action remain automatic and are not user-triggerable.


## v1 flow: connect repo -> campaign -> findings -> GitHub issues / PRs

The end-to-end v1 product flow is:

1. **Connect a repository** (GitHub OAuth portal or `spock_cloud_repo_connect`) with a
   schedule (`on_push | on_release | nightly | manual`) and auto-PR preference.
2. **An admin runs a campaign** (`spock_cloud_campaign_create` / portal "New Campaign")
   on that connected repository.
3. Campaign findings are submitted with a standalone repro test and minimal fix patch,
   mechanically verified in the verifier sandbox, and triaged by Clef-2 security triage.
4. **Findings are published to GitHub** on the target repository, either manually
   (admin only) or automatically when the connected repo has **Auto-open Fix PRs**
   (`allowAutoPr`) enabled and triage routes the finding to `public_pr`.

Publishing requires:

- The finding is `verified` (or `review` with a `verifiedAt` timestamp), has a non-empty
  `repro_cmd`, and its repo is **connected** in Spock Cloud.
- Clef-2 security triage ran without error. Security findings (`private_advisory`) are
  **fail-closed** to Private GHSA drafts and can never be published as a public issue or PR.
- The `spock-for-github` GitHub App (App ID `6240955` by default) is installed on the
  target repository and the Worker has `GITHUB_APP_PRIVATE_KEY` configured
  (`GITHUB_APP_ID` overrides the default app ID). `GITHUB_FALLBACK_TOKEN` is an optional
  local/dev fallback when the App is not installed.
- The caller is an **admin** (`isAdmin(identity, env)`): `POST /api/findings/:id/publish`,
  `POST /v1/findings/:id/publish`, `POST /api/findings/:id/shepherd/poll`,
  `POST /v1/findings/:id/shepherd/poll`, and MCP `spock_cloud_finding_publish` return
  `403` / MCP tool error for non-admins. UI publish buttons are shown on verified public
  findings; the server enforces the admin check either way.

Publish modes (`POST .../findings/:id/publish` body `{ "mode": ... }`, or MCP
`spock_cloud_finding_publish` `mode`):

- `issue` - opens one GitHub Issue with the report, evidence (repo, base SHA, finding id,
  dedup key, severity, repro/fix file lists), repro command, and a hidden dedup marker
  (`<!-- spock-cloud:dedup:<dedupKey> -->`). Stored as `githubIssueUrl` /
  `disclosureState: "issue_opened"`.
- `pr` - optionally opens the linked Issue first (`open_issue_first`, default true when
  the GitHub App is installed), then pushes an exact 2-commit branch (`test: reproduce ...`
  and minimal `fix: ...`) off the finding's `base_sha` and opens a Draft PR via the GitHub
  App installation token. Stored as `prUrl` / `githubPrNumber` / `status: "pr_opened"`;
  the PR shepherd Durable Object is started automatically.
- `auto` (default) - `pr` when the fail-closed gate allows a public PR, otherwise a
  Private GHSA Draft for security findings.
- `ghsa` - Private GHSA Draft only.

Idempotency and errors:

- Stored `githubIssueUrl` / `prUrl` / `ghsaUrl` are reused on retry without calling
  GitHub again; `status: "pr_opened"` findings can be re-published safely.
- Issues are deduplicated by the hidden dedup marker (searched across repo issues before
  creation) and the issue URL is persisted as soon as the issue is created, before PR
  creation, so a failed PR step never causes a duplicate issue on retry.
- A `422` "branch already exists" / "PR already exists" response is handled by returning
  the existing PR for that branch; GitHub label `422`s retry without labels.
- Missing GitHub App credentials return `503` with the required
  `GITHUB_APP_PRIVATE_KEY` guidance; unconnected repos return `409`; GitHub `404`/`429`
  status and `retry-after` are propagated.

## Checks

Run from `cloud/`:

```sh
npm ci --no-audit --no-fund
npm run types
npm run typecheck
npm test
npm run test:responsive
```

`npm test` runs the Node test suite (including `test/network_policy.test.mjs`).
`npm run test:responsive` runs the Playwright mobile/tablet/desktop layout
suite against the local Vite preview server.
