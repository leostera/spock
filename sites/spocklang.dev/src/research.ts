/**
 * /research — Technical reports, companion papers, BibTeX citations, and Lean 4
 * mechanization index for spock and Typed TLA.
 */
import { esc } from './html.ts';
import { byline, pageHero, pageShell, REPO, sectionBand } from './ui.ts';

export interface ResearchPaper {
  readonly id: string;
  readonly title: string;
  readonly date: string;
  readonly author: string;
  readonly company: string;
  readonly artifact: string;
  readonly description: string;
  readonly pdfUrl: string;
  readonly texUrl: string;
  readonly bibtex: string;
}

export const RESEARCH_PAPERS: readonly ResearchPaper[] = [
  {
    id: 'typed-tla',
    title: 'Typed Temporal Logic of Actions',
    date: 'December 2026',
    author: 'Leandro Ostera',
    company: 'Cloudflare',
    artifact: 'v0.13.0',
    description:
      'Formal foundations of Typed TLA: a many-sorted algebraic type system over mathematical integers, bounded ranges, and nominal fixed-width bitvectors (u8..u64, i8..i64); signedness-aware canonical total order making choose deterministic and states canonical; big-step partial operational semantics with explicit evaluation errors across checked, wrapping, and saturating arithmetic; linear-time LTL with weak and strong fairness, past-time LTL with a stutter-idempotent finite-bitmask monitor, non-stuttering step-bounded within(k), branching-time CTL ∖ X over progressing behaviors, and qualitative MDP probability (random vs. demonic any) with floating-point-free graph decision procedures; the wd-INV inductive proof calculus with a decidable EPR fragment; and sound & complete frontier trace refinement. Core meta-theory mechanized in pure Lean 4 with zero sorry, zero Mathlib, and zero custom axioms.',
    pdfUrl: '/typed-tla.pdf',
    texUrl: `${REPO}/blob/main/docs/papers/typed-tla.tex`,
    bibtex: `@techreport{ostera2026typedtla,
  title       = {Typed Temporal Logic of Actions},
  author      = {Ostera, Leandro},
  institution = {Cloudflare},
  year        = {2026},
  month       = dec,
  url         = {https://spocklang.dev/typed-tla.pdf}
}`,
  },
  {
    id: 'spock-systems',
    title:
      'Spock: Statically Typed Temporal Logic of Actions with Native Compilation, Automatic Proofs, and Trace Conformance',
    date: 'December 2026',
    author: 'Leandro Ostera',
    company: 'Cloudflare',
    artifact: 'v0.13.0',
    description:
      'Companion systems and tutorial paper presenting Spock: lowering a Rust-like typed specification language to a single typed IR (spock_ir) that drives five verification paths — a Cranelift JIT exact-state model checker with parallel BFS, Tarjan SCC liveness, symmetry reduction, and BLAKE3 caching; a bit-packed Metal/CUDA GPU checker (spock_gpu) with exact-state storage and radix-partitioned SLC waves; an automatic inductive prover combining a pure-Rust EPR/CDCL/RUP solver with warm Z3/cvc5 backends, wd-INV obligations, total-map inference, and CTI reachability triage; bounded symbolic checking; and action-labeled trace conformance connecting real Rust and TypeScript tests back to the specification.',
    pdfUrl: '/paper.pdf',
    texUrl: `${REPO}/blob/main/docs/papers/spock.tex`,
    bibtex: `@techreport{ostera2026spock,
  title       = {Spock: Statically Typed Temporal Logic of Actions with Native Compilation, Automatic Proofs, and Trace Conformance},
  author      = {Ostera, Leandro},
  institution = {Cloudflare},
  year        = {2026},
  month       = dec,
  url         = {https://spocklang.dev/paper.pdf}
}`,
  },
];

interface LeanModule {
  readonly file: string;
  readonly topic: string;
  readonly theorems: string;
}

const LEAN_MODULES: readonly LeanModule[] = [
  {
    file: 'Order.lean',
    topic: 'Canonical total order & well-ordered choose',
    theorems: 'Val.lt_trichotomy, well_order_fin, chooseMin_ext, forall_order_indep',
  },
  {
    file: 'Eval.lean',
    topic: 'Big-step partial semantics & type soundness',
    theorems: 'type_soundness, mapLookup_updateMapEntries_same',
  },
  {
    file: 'BitVec.lean',
    topic: 'Fixed-width u8..u64 / i8..i64 & shift guards',
    theorems: 'wrapping_arith_total, saturating_arith_total, checked_wrapping_saturating_agree, math_int_refines_bv',
  },
  {
    file: 'Actions.lean',
    topic: 'Nondeterministic actions (require, any, one_of)',
    theorems: 'action_type_soundness, wd_action_adequacy, disabled_require_short_circuits',
  },
  {
    file: 'Structs.lean',
    topic: 'Record projection/update & enum variant lowering',
    theorems: 'projFieldExpr_hasType, eval_projFieldExpr, eval_matchArmsExpr',
  },
  {
    file: 'Temporal.lean',
    topic: 'Stuttering invariance (□, ◇, ⇝, WF, SF)',
    theorems: 'stuttering_invariance, weakFair_iff_formula, strongFair_iff_formula',
  },
  {
    file: 'FairCycle.lean',
    topic: 'Finite-graph fair-cycle search under WF & SF',
    theorems: 'fairBuchi_iff_fairCycleWitness',
  },
  {
    file: 'Tableau.lean',
    topic: 'NNF LTL-to-Büchi tableau & product reduction',
    theorems: 'satisfiesNNF_toNNF, tableau_sound_and_complete, ltl_violation_iff_product_fairCycle',
  },
  {
    file: 'Past.lean',
    topic: 'Past-time LTL & stutter-idempotent bitmask monitor',
    theorems: 'stutterEquiv_past_invariance, pastMonitor_sound, pastMonitor_stutter_idempotent',
  },
  {
    file: 'Bounded.lean',
    topic: 'Non-stuttering within(k) & k-round DP procedures',
    theorems: 'stutterEquiv_bounded_invariance, possiblyWithin_iff_bfs, inevitablyWithin_iff_dp, leadsToWithin_iff_dp',
  },
  {
    file: 'Branching.lean',
    topic: 'CTL ∖ X stuttering bisimulation & fixed points',
    theorems: 'stutterBisim_holds_iff, possibly_iff_lfp, alwaysPossibly_iff_reachable_lfp, inevitably_iff_lfp',
  },
  {
    file: 'Probability.lean',
    topic: 'Qualitative MDP probability (almost_surely, traps)',
    theorems: 'almostSurely_iff_no_trap_before_target, markov_almostSurely_iff, almostSurely_cylinder_bound',
  },
  {
    file: 'Inductive.lean',
    topic: 'wd-INV proof calculus & two-stage strengthening',
    theorems: 'wd_adequacy, wd_inv_sound, two_stage_strengthening_sound, math_int_refines_i64',
  },
  {
    file: 'EPR.lean',
    topic: 'Many-sorted EPR Herbrand grounding & decidability',
    theorems: 'decideEPR_iff_satisfiable, epr_satisfiable_decidable, epr_validVC_decidable',
  },
  {
    file: 'Refinement.lean',
    topic: 'Stuttering refinement mappings (refines .. via)',
    theorems: 'RefinementMapping.comp, refinement_safety, refinement_temporal',
  },
  {
    file: 'Symmetry.lean',
    topic: 'Canonical orbit quotients & choose boundary',
    theorems: 'symmetry_quotient_sound_and_complete, choose_breaks_symmetry_counterexample',
  },
  {
    file: 'Constraints.lean',
    topic: 'State & action constraint interior-prefix semantics',
    theorems: 'constrained_sound, constrained_iff_interior_prefix, naive_prefilter_unsound_witness',
  },
  {
    file: 'Trace.lean',
    topic: 'Action-labeled frontier trace conformance',
    theorems: 'frontier_sound_and_complete, frontier_empty_monotone, unenabled_label_cannot_step',
  },
  {
    file: 'COI.lean',
    topic: 'Cone-of-Influence dead-field projection & replay',
    theorems: 'coi_safety_sound_and_complete, coi_shortest_violation_depth, coi_deadlock_sound_and_complete, coi_trace_replay_complete',
  },
  {
    file: 'POR.lean',
    topic: 'BFS Ample-Set Partial-Order Reduction (Peled C1/C3)',
    theorems: 'disjoint_rw_implies_indep, por_safety_sound_and_complete, por_deadlock_sound_and_complete, por_without_c3_unsound_counterexample',
  },
  {
    file: 'TypeCheck.lean',
    topic: 'Structural typing of core expressions and actions',
    theorems: 'infer_sound, checkAction_sound, infer_hint_witness, checkAction_error_witness',
  },
  {
    file: 'Fixpoint.lean',
    topic: 'Finite-state least fixed points & stabilization',
    theorems: 'iterate_stabilizes, lfp_fixed, lfp_least',
  },
  {
    file: 'DeadlineSplit.lean',
    topic: 'Bounded response failures on progressing paths',
    theorems: 'DeadlineSplit.miss_iff, DeadlineSplit.dp_failure_iff, DeadlineSplit.boundary_witness, DeadlineSplit.progress_required',
  },
  {
    file: 'TemporalOps.lean',
    topic: 'Assume–guarantee, temporal hiding, and fair prefixes',
    theorems: 'guarantees_composition, guarantees_on_fair_paths_iff, safety_existsVar_iff_belief_nonempty, kv_ranking_complete',
  },
  {
    file: 'TemporalContracts.lean',
    topic: 'Source contracts, TLA+ while-plus, and separating examples',
    theorems: 'tlaWhilePlus_iff, whilePlus_progress_counterexample, vacuity_requires_definedness',
  },
  {
    file: 'TemporalAdequacy.lean',
    topic: 'Concrete separating examples for temporal claims',
    theorems: 'guarantees_model_agreement_insufficient, hidden_step_required',
  },
  {
    file: 'LiveProjection.lean',
    topic: 'Live projection SCC update and accepting edges',
    theorems: 'live_satisfies_rule, mask_iff_live, masked_accepting_run_iff, fast_path_iff',
  },
  {
    file: 'SleepSets.lean',
    topic: 'Sequential breadth-first sleep sets',
    theorems: 'sleep_bfs_exact, disjoint_footprints_sleep_sound, sleep_two_flags_exact',
  },
  {
    file: 'Float.lean',
    topic: 'Canonical floats, ordering, extrema, and rounding',
    theorems: 'FloatVal.fromBits_canonical, FloatVal.totalCmp_eq_iff, FloatVal.negZero_lt_posZero',
  },
  {
    file: 'Rational.lean',
    topic: 'Exact normalized rational arithmetic',
    theorems: 'Rat.add_sound, Rat.mul_sound, smallRat_roundtrip, smallRat_cross_mul_no_i64_overflow',
  },
  {
    file: 'Ghost.lean',
    topic: 'Ghost taint, erasure, and conditional fairness transfer',
    theorems: 'ghost_taint_expr_noninterf, ghost_erasure_safety_iff, ghost_erasure_fair_liveness_iff',
  },
  {
    file: 'TraitsSROA.lean',
    topic: 'Linear consumption, effect summaries, and SROA shape isomorphism',
    theorems: 'linearity_no_double_consume, sroaStateIso, sroa_safety_deadlock_iff, sroa_temporal_iff',
  },
  {
    file: 'Views.lean',
    topic: 'Concrete view traces and conditional quotient safety/depth',
    theorems: 'view_explorer_concrete_trace_sound, view_congruence_safety_sound_and_complete, view_congruence_shortest_depth_exact',
  },
  {
    file: 'ClosuresTry.lean',
    topic: 'Registered closures at equal fuel and Result hoisting',
    theorems: 'defunc_eval_equiv, try_hoist_equiv, try_short_circuit_skips_rhs, try_hygiene_no_capture',
  },
  {
    file: 'CoverageTransforms.lean',
    topic: 'Stuttering probes, guard splits, and write-goal coverage',
    theorems: 'probe_augment_reach_iff, probe_first_witness_is_shortest, splitRequire_eval_eq, writeGoal_sound_and_complete',
  },
  {
    file: 'GpuLowering.lean',
    topic: 'Balanced short-circuit folds and masked set packing',
    theorems: 'foldBalancedBin_sound, packWideSet_in_domain_exact, packWideSet_skip_zero_possible_counterexample',
  },
  {
    file: 'CollectionDomains.lean',
    topic: 'Finite unions, powersets, total maps, and GPU mask agreement',
    theorems: 'mem_flattenSets, mem_powersetVals, mem_mapsVals, powersetVals_gpu_iff',
  },
  {
    file: 'TypeDirectedOpts.lean',
    topic: 'Constructor tags and bounded bit packing',
    theorems: 'smallCtor1_ne_emptySet, packBitFields_roundtrip, hybridSeenPack_injective',
  },
  {
    file: 'HoistCaching.lean',
    topic: 'Hoisting, lazy caching, let sinking, and invariant-guard breaks',
    theorems: 'lazy_cached_equiv_exact, pure_step_let_sink_equiv, invariant_guard_break_equiv, vm_memo_sound',
  },
  {
    file: 'LazySets.lean',
    topic: 'Lazy set consumers, emptiness, count, membership, and Op2::Disjoint',
    theorems: 'lazyMin_comp_eq, eval_inter_isEmpty_eq, disjointMerge_eq_all_not_mem, eval_mem_setInter_eq',
  },
  {
    file: 'LazyDomains.lean',
    topic: 'Pascal rank-interval subset slicing and guarded map narrowing',
    theorems: 'pascalRankInterval_slice_eq_filter, kSubsets_mem_iff, binomPrefixSum_all',
  },
  {
    file: 'CompactGraph.lean',
    topic: 'Compact word arena, CSR adjacency, and representative projection',
    theorems: 'compactInternList_equiv_eager, csr_build_succs_eq, repProjectAB_partition_iff',
  },
  {
    file: 'GraphIso.lean',
    topic: 'Verified graph isomorphism, refinement, twins, and orbit pruning',
    theorems: 'verifyBijection_iff, iso_preserves_activeCellRefineSeq, twin_class_reindexing_preserves_iso, verified_orbit_pruning_sound',
  },
  {
    file: 'BisimSim.lean',
    topic: 'Paige–Tarjan bisimulation, HML witnesses, quotients, and certificates',
    theorems: 'paigeTarjan_sound_and_complete, split_dag_hml_sound, completedSim_quotient_iff, verifySupportCert_sound, verifyRankCert_sound',
  },
];

function paperRow(paper: ResearchPaper): string {
  return `<article class="paper-row" aria-labelledby="paper-${paper.id}">
  <div class="paper-row-top">
    <h2 id="paper-${paper.id}"><a href="${paper.pdfUrl}">${esc(paper.title)}</a></h2>
    <div class="paper-row-actions">
      <a class="paper-btn paper-btn-primary" href="${paper.pdfUrl}">pdf</a>
      <a class="paper-btn" href="${paper.texUrl}">tex</a>
      <button type="button" class="paper-btn" data-copy="${esc(paper.bibtex)}" data-toast="Copied BibTeX for ${esc(paper.title)}">bibtex</button>
    </div>
  </div>
  ${byline([esc(paper.date), esc(paper.author), esc(paper.company), `Artifact <code>${esc(paper.artifact)}</code>`])}
  <p class="paper-row-desc">${esc(paper.description)}</p>
</article>`;
}

export function researchPage(): string {
  const leanRows = LEAN_MODULES.map(
    (m) => `<tr>
      <td><a href="${REPO}/blob/main/formal/TypedTLA/TypedTLA/${m.file}"><code>${esc(m.file)}</code></a></td>
      <td>${esc(m.topic)}</td>
      <td class="lean-thms"><code>${esc(m.theorems)}</code></td>
    </tr>`,
  ).join('\n');

  return pageShell({
    active: 'research',
    title: 'Research — spock',
    ogUrl: 'https://spocklang.dev/research',
    description:
      'Technical reports, companion papers, BibTeX citations, and Lean 4 formal proofs behind spock and Typed TLA.',
    body: [
      pageHero({
        id: 'research-title',
        title: 'Research',
        col: 'prose',
        ledeHtml: 'Technical reports, mechanized Lean 4 proofs, and design documents behind Spock and Typed TLA.',
      }),
      sectionBand({
        label: 'Papers',
        col: 'prose',
        content: `<div class="paper-list">\n${RESEARCH_PAPERS.map(paperRow).join('\n')}\n</div>`,
      }),
      sectionBand({
        id: 'lean',
        labelledBy: 'lean-heading',
        col: 'prose',
        content: `<div class="subpage-sec-head">
        <h2 id="lean-heading">Mechanized in Lean 4</h2>
        <p>
          <a href="${REPO}/tree/main/formal/TypedTLA"><code>formal/TypedTLA</code></a> verifies the core meta-theory of Typed TLA — plus Cone-of-Influence projection, BFS Ample-Set Partial-Order Reduction, lazy set/domain lowerings, compact graph storage, graph isomorphism, and bisimulation/simulation verifiers — in <strong>34,817 lines of pure Lean 4</strong> across 47 files (45 proof modules plus the root index and audit) with zero <code>sorry</code>, zero Mathlib, standard axioms only, checked in CI on every push.
        </p>
      </div>
      <div class="table-card col-breakout cl-table-wrap">
        <table class="lean-table">
          <thead>
            <tr>
              <th>Module</th>
              <th>Scope</th>
              <th>Key theorems</th>
            </tr>
          </thead>
          <tbody>
            ${leanRows}
          </tbody>
        </table>
      </div>
      <p class="subpage-note">
        Scope: these proofs establish mathematical properties of the calculus, decision procedures, and reduction algorithms. They do not formally verify the Rust implementation, Cranelift/Metal codegen, SMT solver, or application code. For language and engine design records, see <a href="${REPO}/tree/main/docs/rfds"><code>docs/rfds/</code></a> (RFD0001–RFD0028).
      </p>`,
      }),
    ].join('\n\n'),
  });
}
