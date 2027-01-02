import type { CheckerMatrixGroup, CheckerMatrixRow, HeroBar, HeroPlatform, HeroTab, MatrixCell } from '../matrix-schema.ts';
import cases from './cases.json';
import snapshot from '../results/2026-12-31-checkers.json';

const comparisons = [
  {
    key: 'two_phase_9', slug: 'two-phase-9', id: 'two-phase', label: 'TwoPhase',
    rubric: 'TwoPhase', detail: '9 RMs', title: 'Two-Phase Commit (9 RMs)',
    summary: 'Can one participant commit while another aborts? All ports check for conflicting decisions across nine resource managers.',
  },
  {
    key: 'tcommit_14', slug: 'tcommit-14', id: 'tcommit', label: 'TCommit',
    rubric: 'TCommit', detail: '14 RMs', title: 'Transaction Commit (14 RMs)',
    summary: 'If one of fourteen resource managers aborts a transaction, can another still commit it? This model checks the abstract commit protocol.',
  },
  {
    key: 'readers_writers_4', slug: 'readers-writers-4', id: 'readwrite', label: 'ReadWrite',
    rubric: 'ReadersWriters', detail: '4 actors', title: 'Readers-Writers (4 actors)',
    summary: 'Several readers can share a resource. Check that a writer always has exclusive access.',
  },
  {
    key: 'ewd426_7', slug: 'ewd426-7', id: 'tokenring', label: 'TokenRing',
    rubric: 'EWD426 TokenRing', detail: '7 nodes', title: 'EWD426 Token Ring (7 nodes)',
    summary: 'From every starting configuration, does the seven-node ring eventually stabilize and stay stable? Every port checks this temporal property with weak fairness.',
  },
] as const;

type Sample = { generated: number; distinct: number; seconds: number[] } | { status: string };
type Counts = { generated: number; distinct: number };
type Tool = keyof typeof snapshot.versions;
const timeout = snapshot.timeout;

export function verifiedTime(sample: Sample | undefined, expected: Counts): MatrixCell {
  if (!sample) return { kind: 'na', label: 'no run' };
  if ('status' in sample) return { kind: 'err', label: sample.status === 'timeout' ? `>${timeout} s` : 'error' };
  if (sample.generated !== expected.generated || sample.distinct !== expected.distinct) {
    return { kind: 'err', label: 'mismatch' };
  }
  const times = sample.seconds;
  if (!Array.isArray(times) || times.some((s) => !Number.isFinite(s) || s <= 0 || s > timeout) ||
      times.length !== (times[0]! >= 15 ? 1 : 3)) {
    return { kind: 'err', label: 'incomplete' };
  }
  return { kind: 'ok', secs: Math.min(...times) };
}

// Validate each configuration independently. A failed check on one machine
// cannot shadow a completed check on another, or contribute an elapsed time.
export function fastestRun(samples: readonly (Sample | undefined)[], expected: Counts) {
  let cell: MatrixCell = { kind: 'na', label: 'no run' };
  let index = 0;
  for (const [i, sample] of samples.entries()) {
    const candidate = verifiedTime(sample, expected);
    if (cell.kind === 'na' || (candidate.kind === 'ok' && (cell.kind !== 'ok' || candidate.secs < cell.secs))) {
      cell = candidate;
      index = i;
    }
  }
  return { cell, index };
}

export const version = snapshot.versions.spock;
export const date = snapshot.date;
export const platforms = snapshot.platforms;
export const machine = `${platforms.map((p) => p.machine).join(' / ')}`;

// Snapshot keys are the display names (sTLA+, TLC, Quint); matrix row keys are lowercase.
const names = [
  ['spock', 'spock'], ['sTLA+', 'stla'], ['warpspec', 'warpspec'], ['manyan', 'manyan'],
  ['everystate', 'everystate'], ['TLC', 'tlc'], ['Quint', 'quint'], ['ttla', 'ttla'],
] as const;

function buildPlatform(platform: (typeof platforms)[number]): HeroPlatform {
  const tabs = comparisons.map(({ key, id, label, title }) => {
    const model = cases[key];
    const results = platform.results[key] as Record<string, Sample | undefined>;
    const bars = names.map(([key]): HeroBar => {
      const cell = verifiedTime(results[key], model);
      const kind = key === 'spock' ? 'spock' : 'other';
      return cell.kind === 'ok'
        ? { checker: key, secs: cell.secs, kind }
        : { checker: key, status: cell.label ?? 'no run', kind };
    });
    bars.sort((a, b) => (a.secs ?? Number.MAX_VALUE) - (b.secs ?? Number.MAX_VALUE));
    return { id, label, title, states: `${model.distinct.toLocaleString('en-US')} states`, bars };
  });
  return { id: platform.id, label: platform.label, machine: platform.machine, tabs };
}

export const heroPlatforms: HeroPlatform[] = platforms.map(buildPlatform);
export const heroTabs = heroPlatforms[0]!.tabs;

function featuredRows(platform: (typeof platforms)[number]): CheckerMatrixRow[] {
  return comparisons.map(({ key, slug, rubric, detail, summary }) => {
    const model = cases[key];
    const results = platform.results[key] as Record<string, Sample | undefined>;
    const cells = Object.fromEntries(
      names.map(([key, rowKey]) => [rowKey, verifiedTime(results[key], model)]),
    ) as Record<(typeof names)[number][1], MatrixCell>;
    const scale = model.distinct.toLocaleString('en-US');
    const bars = names.map(([key, rowKey]) => ({ checker: key, cell: cells[rowKey]! }));
    const valid = bars.flatMap(({ checker, cell }) => (cell.kind === 'ok' ? [{ checker, secs: cell.secs, ours: checker === 'spock' }] : []));
    const fastest = valid.length ? Math.min(...valid.map((v) => v.secs)) : undefined;
    const ranked = valid
      .map(({ checker, secs, ours }) => ({
        label: checker, secs, ours,
        ratioLabel: secs === fastest ? 'best' : `${(secs / fastest!).toFixed(2)}×`,
      }))
      .sort((a, b) => a.secs - b.secs);
    return {
      // Keep existing macOS links; every other host needs its own drawer and share URL.
      slug: platform.id === 'macos' ? slug : `${platform.id}-${slug}`,
      rubric, detail, scale, ...cells, summary,
      specPath: `specs/${model.base}.spock`,
      reproduceCmd: `python3 bench/featured/run.py ${key} --tool all --workers ${platform.workers}`,
      telemetry: {
        facts: [
          { label: 'Distinct states', value: scale },
          { label: 'Generated states', value: model.generated.toLocaleString('en-US') },
          { label: 'Workers', value: String(platform.workers) },
          { label: 'Host', value: platform.machine },
        ],
        barsTitle: `Best wall time per tool · ${platform.label} · lower is better`,
        bars: ranked,
        barsCaption: 'Same-host comparison. Multipliers compare each elapsed time to the fastest completed run. Small differences can vary between runs.',
      },
    };
  });
}

function platformGroup(platform: (typeof platforms)[number]): CheckerMatrixGroup {
  return {
    title: `Spock v${version} · ${platform.label} · Best time per tool · ${date}`,
    machine: platform.machine,
    platform: platform.id,
    rows: featuredRows(platform),
  };
}

export const featuredGroup: CheckerMatrixGroup = platformGroup(platforms[0]!);
export const platformGroups: CheckerMatrixGroup[] = platforms.map(platformGroup);
