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
