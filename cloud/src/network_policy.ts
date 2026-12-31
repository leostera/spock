// Container network policy for Spock Cloud (SpockRunner + VerifierSandbox).
//
// Default: containers run WITH outbound internet so campaigns can install a
// project's dependencies (pip / npm / cargo / go modules) and execute its code
// and tests. `airgapped: true` is an explicit opt-in that restores the strict
// no-network posture (`enableInternet: false`).
//
// Invariant: only a literal boolean `true` turns on airgapped mode. Anything
// else (absent, false, "true", 1, null) means internet-enabled. The parsed
// value is the single source of truth for both container start sites, the
// Durable Object name partition, the container env, and the agent prompt.
//
// Neither mode injects secrets into containers.

/** Parsed, trusted network mode for one campaign / job / verification. */
export type ContainerNetworkMode = "internet" | "airgapped";

/** Default when a request or stored record does not opt in to airgapped mode. */
export const DEFAULT_AIRGAPPED = false;

/** Parse an untrusted `airgapped` field. Only a literal `true` opts in. */
export function parseAirgapped(value: unknown): boolean {
  return value === true;
}

export function networkModeFor(airgapped: boolean): ContainerNetworkMode {
  return airgapped ? "airgapped" : "internet";
}

/**
 * The `enableInternet` flag passed to `ctx.container.start(...)` at BOTH
 * container start sites (SpockRunner and VerifierSandbox).
 */
export function containerEnableInternet(airgapped: boolean): boolean {
  return !airgapped;
}

/** Env exposed to the container controller so it can adapt (e.g. offline flags). */
export function containerNetworkEnv(airgapped: boolean): { SPOCK_AIRGAPPED: "1" | "0" } {
  return { SPOCK_AIRGAPPED: airgapped ? "1" : "0" };
}

/**
 * Durable Object names are partitioned by network mode so an airgapped request
 * never lands on a container that was started with internet (and vice versa).
 * Airgapped names keep the historical (pre-internet) names; internet-enabled
 * names get a `net-` prefix.
 */
export function verifierSandboxName(
  instanceType: string,
  repoArtifactHash: string,
  airgapped: boolean,
): string {
  const base = `verifier-v2-${instanceType}-${repoArtifactHash.slice(0, 8)}`;
  return airgapped ? base : `net-${base}`;
}

export function runnerPoolName(baseName: string, airgapped: boolean): string {
  return airgapped ? baseName : `net-${baseName}`;
}

/**
 * Whether a running container (started with `runningAirgapped`) must be
 * restarted to satisfy a request for `wantAirgapped`.
 *
 * `undefined` means the mode is unknown: the container was started before this
 * policy existed, when every container was airgapped. Reusing it is always
 * safe (it is at least as strict as any request), so it is not restarted; it
 * converges to the requested mode on its next cold start. Legacy containers
 * only live under the airgapped (historical) Durable Object names anyway.
 */
export function containerNeedsNetworkRestart(
  runningAirgapped: boolean | undefined,
  wantAirgapped: boolean,
): boolean {
  if (runningAirgapped === undefined) return false;
  return runningAirgapped !== wantAirgapped;
}

/** Max explore `run_cmd` timeout: installs need longer than airgapped probes. */
export function exploreRunCmdMaxTimeoutSec(airgapped: boolean): number {
  return airgapped ? 60 : 300;
}
