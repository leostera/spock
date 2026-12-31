# Typed TLA in Lean 4

This directory formalizes parts of the [Typed TLA paper](../../docs/papers/typed-tla.tex)
and later Spock language and model-checking designs. The paper describes the v0.16
artifact. See [proof scope and open obligations](PROOF_SCOPE.md) for the assumptions,
counterexamples and implementation boundaries of each module.

## Verification

From this directory with the toolchain in `lean-toolchain`, run

```sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh TypedTLA
```

The build elaborates the proofs. [Audit.lean](Audit.lean) checks that each
`TypedTLA/` source module is imported and scans the transitive axioms of each
compiled project declaration, including private helpers. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The final command replays the
compiled declarations in a fresh kernel. The selected `#print axioms` queries
in [TypedTLA.lean](TypedTLA.lean) help inspect individual results.

These checks establish validity in the given formalization. They cannot show
that premises are achievable, that a model matches the intended theory or that
the Rust parser, compiler, search engine, SMT encoder and device backends
implement those definitions. In particular, uses of Lean's `Nat` do not establish
the semantics of Spock's `Nat` type.

## Does this verify the Rust implementation?

No. The [proof scope](PROOF_SCOPE.md) lists the assumptions for each result.
For example, a reachability theorem can assume an initial set and a step
relation. If lowering drops a guard, the theorem can still hold for the wrong
relation. Running a specification of an algorithm, as in
[`ddmin`](../../specs/ddmin.spock) and its
[conformance test](../../crates/spock/tests/ddmin_conformance.rs), provides
evidence about the tested inputs.

A useful implementation proof would connect a small Rust operation to its
mathematical specification and state the representation invariant at its call
sites. Another approach is to validate the output of each run. For a finite
safety check a validator needs the original initial states, transitions and
property. It can replay a failing trace or check that a proposed set contains
every initial state, is closed under every enabled step, and implies the
property. If the validator consumes only the checker's lowered program, the
source-to-program translation remains a separate obligation. Liveness needs
additional evidence about cycles, stuttering and fairness.

These are possible approaches. This project makes no commitment to a Verus
port or to replacing Rust code with extracted Lean. See
[the implementation discussion](https://github.com/leostera/spock/issues/61)
for related work.

## Selected results

| Result | Source | Identifiers |
|---|---|---|
| Core types, values and expressions | `TypedTLA/Syntax.lean` | `HasValType`, `HasType`, `EnvOk` |
| Strict total order `≺_τ` & `DecidableEq Val` | `TypedTLA/Order.lean` | `Val.cmp_eq_iff`, `Val.cmp_swap`, `Val.cmp_lt_trans`, `Val.lt_trichotomy` |
| Minimum of a nonempty finite subset | `TypedTLA/Order.lean` | `well_order_fin`, `chooseMin_ext` |
| Order independence for a total Boolean predicate | `TypedTLA/Order.lean` | `forall_order_indep` |
| Structural typing of core expressions and actions with untrusted hints | `TypedTLA/TypeCheck.lean` | `infer_sound`, `checkAction_sound`, `infer_hint_witness`, `checkAction_error_witness` |
| Widened type of successful evaluations and canonical set equality | `TypedTLA/Eval.lean` | `type_soundness`, `mapLookup_updateMapEntries_same`, `canonSet_strict`, `canonSet_eq_iff` |
| Comprehension filter counterexample | `TypedTLA/Eval.lean` | `comprehension_filter_counterexample` |
| Stuttering invariance for the core temporal logic | `TypedTLA/Temporal.lean` | `stuttering_invariance` |
| Step duality with both operands negated and the two constant companion cases | `TypedTLA/Temporal.lean` | `neg_alwaysStep`, `neg_eventuallyStep`, `alwaysStep_false_iff`, `eventuallyStep_true_iff` |
| `WF` and `SF` are formulas of the logic | `TypedTLA/Temporal.lean` | `weakFair_iff_formula`, `strongFair_iff_formula` |
| Adequacy of expression `wd` | `TypedTLA/Inductive.lean` | `wd_adequacy` |
| Reachable invariant definedness and safety under the induction obligations | `TypedTLA/Inductive.lean` | `wd_inv_sound`, `reachable_wd_induction` |
| Two-stage strengthening as premise weakening for arbitrary predicates | `TypedTLA/Inductive.lean` | `two_stage_strengthening_sound` |
| Inductive total-map and interval discharge | `TypedTLA/Inductive.lean` | `total_map_interval_discharge_sound` |
| Trace transfer under overflow freedom and initial and step agreement | `TypedTLA/Inductive.lean` | `math_int_refines_i64`, `empty_overflow_region_counterexample` |
| Frontier characterization for nonempty observation prefixes | `TypedTLA/Trace.lean` | `frontier_sound_and_complete` |
| Monotonicity of Frontier Emptiness | `TypedTLA/Trace.lean` | `frontier_empty_monotone` |
| Label inclusion, strictness and disabled labels | `TypedTLA/Trace.lean` | `unenabled_label_cannot_step`, `frontier_forget_labels`, `trace_strict_label_witness` |
| Finite-State Least Fixed Points & Stabilization | `TypedTLA/Fixpoint.lean` | `iterate_stabilizes`, `lfp_fixed`, `lfp_least` |
| CTL Progress Semantics (`WeakFair Next`) & Deadlock Sensitivity | `TypedTLA/Branching.lean` | `unfair_inevitably_degenerate`, `deadlock_blocks_inevitably` |
| Selected CTL fixed points under progress or explicit fairness hypotheses | `TypedTLA/Branching.lean` | `possibly_iff_lfp`, `alwaysPossibly_iff_reachable_lfp`, `alwaysImpPossibly_iff_reachable_lfp`, `inevitably_iff_lfp`, `potentiallyAlways_iff_not_lfp`, `possiblyFair_iff_lfp` |
| Path-level stutter bisimulation and limits for next operators | `TypedTLA/Branching.lean` | `sameNonStutter_holds_iff`, `rawEX_not_selfLoop_invariant`, `stutterBisim_holds_iff`, `possiblyNext_not_stutterBisim_invariant` |
| Past locality and stuttering invariance on their respective fragments | `TypedTLA/Past.lean` | `pastOnly_prefix_local`, `once_recurrence`, `historically_recurrence`, `since_recurrence`, `stutterEquiv_past_invariance`, `previously_not_stutter_invariant` |
| Boolean past monitor for once, historically and since | `TypedTLA/Past.lean` | `pastMonitor_sound`, `pastMonitor_stutter_idempotent` |
| Bounded `within(k)` Non-Stuttering Step Counting vs Raw Index Trivialization | `TypedTLA/Bounded.lean` | `stutterRefines_changesBetween`, `rawWithinEventually_not_stutter_invariant`, `rawWithinEventually_trivializes_on_fair_tla`, `stutterEquiv_bounded_invariance` |
| Bounded response failures on progressing paths | `TypedTLA/DeadlineSplit.lean` | `DeadlineSplit.miss_iff`, `DeadlineSplit.dp_failure_iff`, `DeadlineSplit.boundary_witness`, `DeadlineSplit.progress_required` |
| Bounded BFS & `k`-Round DP Decision Procedures (`EF_{≤k}`, `AF_{≤k}`, `⇝_{≤k}`) | `TypedTLA/Bounded.lean` | `possiblyWithin_iff_bfs`, `possiblyWithin_iff_raw_steps`, `inevitablyWithin_iff_dp`, `leadsToWithin_iff_dp` |
| Finite-state greatest fixed points | `TypedTLA/Probability.lean` | `gfp_fixed`, `gfp_greatest` |
| Qualitative support attractor, avoiding traps and specializations | `TypedTLA/Probability.lean` | `positivelyExists_iff_supportReach`, `almostSurely_iff_no_trap_before_target`, `markov_almostSurely_iff`, `demonic_almostSurely_iff_inevitably` |
| Step-fair runs and uniform-branching cylinder bounds | `TypedTLA/Probability.lean` | `almostSurely_sound_stepFair`, `almostSurely_cylinder_bound`, `not_almostSurely_cylinder_lower_bound` |
| Fixed-width integer round trips and signed order | `TypedTLA/BitVec.lean`, `TypedTLA/Order.lean` | `bvToIntVal_inBounds`, `bvToIntVal_ofInt_eq`, `bv_valLt_iff`, `i8_signed_order_witness` |
| Fixed-width arithmetic, shift guards and conditional trace transfer | `TypedTLA/BitVec.lean`, `TypedTLA/Eval.lean`, `TypedTLA/Inductive.lean` | `type_soundness`, `wd_adequacy`, `wrapping_arith_total`, `saturating_arith_total`, `bitwise_total`, `checked_wrapping_saturating_agree`, `checked_overflow_iff_err`, `shift_guard_iff_nonneg_lt_width`, `i8_min_div_neg_one_err`, `u8_checked_shl_vs_wrapping_shl`, `i8_ashr_vs_u8_lshr`, `u8_three_modes_witness`, `math_int_refines_bv` |
| Widened action typing and defined enumeration | `TypedTLA/Actions.lean` | `action_type_soundness`, `wd_action_adequacy`, `disabled_require_short_circuits` |
| Refinement mappings and temporal pullback under fairness transfer | `TypedTLA/Refinement.lean` | `RefinementMapping.comp`, `refinement_preserves_nextOrStutter`, `refinement_safety`, `refinement_temporal` |
| Symmetry Reduction & Canonical Orbit Quotients (`choose` Non-Equivariance, RFD0007) | `TypedTLA/Symmetry.lean` | `symmetry_quotient_sound_and_complete`, `choose_breaks_symmetry_counterexample` |
| State and Step Constraints (`CONSTRAINT` / `ACTION_CONSTRAINT` Boundary vs Naive Pre-Filtering) | `TypedTLA/Constraints.lean` | `constrained_sound`, `constrained_iff_interior_prefix`, `naive_prefilter_unsound_witness` |
| Fair Büchi acceptance and existence of a fair stutter or closed walk | `TypedTLA/FairCycle.lean` | `fairBuchi_iff_fairCycleWitness` |
| NNF and fair-cycle reduction for state-based LTL | `TypedTLA/Tableau.lean` | `satisfiesNNF_toNNF`, `tableau_sound_and_complete`, `ltl_violation_iff_product_fairCycle` |
| Satisfiability of the function-free, prenex, sorted EPR target fragment | `TypedTLA/EPR.lean` | `decideEPR_iff_satisfiable`, `epr_satisfiable_decidable`, `epr_validVC_decidable`, `epr_solver_litmus` |
| Positional records and nested variant operations under freshness assumptions | `TypedTLA/Structs.lean` | `projFieldExpr_hasType`, `eval_projFieldExpr`, `eval_rebuildSub`, `injectVariantExpr_hasType`, `eval_injectVariantExpr`, `eval_matchArmsExpr`, `matchArmsExpr_hasType` |
| Projection, shortest depth and trace replay under COI lifting conditions | `TypedTLA/COI.lean` | `coi_k_step_reach_iff`, `coi_safety_sound_and_complete`, `coi_shortest_violation_depth`, `coi_deadlock_sound_and_complete`, `coi_deadlock_at_depth_iff`, `coi_trace_replay_complete`, `coi_inductive_sound_and_complete`, `coi_stutter_liveness_counterexample`, `coi_nonvacuous_witness`, `coi_dead_guard_violation_counterexample` |
| Partial-order reduction under field, ample-set and discovery conditions | `TypedTLA/POR.lean` | `disjoint_rw_implies_indep`, `disjoint_writes_obs_implies_invisible`, `disabled_dependent_implies_peled_C1`, `por_reach_subset_full`, `por_safety_sound_and_complete`, `por_deadlock_sound_and_complete`, `por_without_c3_unsound_counterexample`, `por_nonvacuous_witness`, `por_disabled_dependent_nonvacuous_witness`, `por_bounded_depth_unsound_counterexample`, `por_reach_subset_full` |
| Sequential breadth-first sleep sets under deterministic actions, closure and commutation | `TypedTLA/SleepSets.lean` | `sleep_bfs_exact`, `disjoint_footprints_sleep_sound`, `sleep_two_flags_exact`, `sleep_constraint_writer_unsound` |
| Canonical floats, ordering, extrema and integer rounding lemmas | `TypedTLA/Float.lean` | `FloatVal.fromBits_canonical`, `FloatVal.fromBits_idempotent`, `FloatVal.nan_unique_canonical`, `FloatVal.totalKeyBV_toInt_eq`, `FloatVal.totalKey_inj`, `FloatVal.totalCmp_eq_iff`, `FloatVal.totalCmp_swap`, `FloatVal.totalLt_irrefl`, `FloatVal.totalLt_trans`, `FloatVal.totalLt_trichotomy`, `FloatVal.negZero_lt_posZero`, `FloatVal.f8_canonical_nan_greatest`, `FloatVal.floatMin_comm`, `FloatVal.floatMax_comm`, `FloatVal.floatMin_assoc`, `FloatVal.floatMax_assoc`, `FloatVal.floatMin_signed_zero`, `FloatVal.floatMax_signed_zero`, `parse_small_float_scale_div_exact`, `rne_round_decision_correct`, `double_rounding_f8_witness` |
| Exact rational arithmetic and bounded inline-word comparisons | `TypedTLA/Rational.lean` | `Rat.zero_den_eq_one`, `Rat.mkNorm_cross_mul`, `Rat.eq_iff_cross_mul`, `Rat.cmp_eq_iff`, `Rat.cmp_swap`, `Rat.lt_irrefl`, `Rat.lt_trans`, `Rat.lt_trichotomy`, `Rat.add_sound`, `Rat.sub_sound`, `Rat.mul_sound`, `Rat.div_sound`, `Rat.add_comm`, `Rat.add_assoc`, `Rat.mul_comm`, `Rat.mul_assoc`, `Rat.add_neg_cancel`, `Rat.mul_div_cancel`, `smallRat_roundtrip`, `smallRat_inj`, `smallRat_cross_mul_no_i64_overflow` |
| Taint, erasure and conditional fairness transfer for ghost fields | `TypedTLA/Ghost.lean` | `ghost_taint_expr_noninterf`, `ghost_taint_check_sound`, `ghost_erasure_safety_iff`, `ghost_erasure_deadlock_iff`, `ghost_erasure_ltl_iff`, `ghost_erasure_fair_liveness_iff`, `ghost_only_stutter_liveness_counterexample`, `ghost_taint_erasure_valid` |
| Explicit consumption, conservative effect summaries and shape-restricted record flattening | `TypedTLA/TraitsSROA.lean` | `linearity_no_double_consume`, `canStop_sound`, `performsEffect_sound`, `commit_rule_sound`, `commit_rule_necessary_counterexample`, `sroa_unflatten_flatten_eq`, `sroa_flatten_unflatten_eq`, `sroa_k_step_reach_iff`, `sroa_safety_deadlock_iff`, `sroa_temporal_iff`, `sroa_fairness_iff`, `sroa_trace_unflatten_iff`, `sroaStateIso` |
| Concrete view traces and conditional quotient safety and depth | `TypedTLA/Views.lean` | `view_explorer_concrete_trace_sound`, `view_congruence_reach_iff`, `view_congruence_safety_sound_and_complete`, `view_congruence_shortest_depth_exact`, `view_symmetry_equivariant_congruence`, `view_symmetry_commuting_rep_congruence`, `view_noncongruent_drops_violation_counterexample`, `view_noncongruent_breaks_liveness_counterexample` |
| Registered closures at equal fuel and fresh `Result` hoisting | `TypedTLA/ClosuresTry.lean` | `defunc_eval_equiv`, `hof_beta_reduce_equiv`, `defunc_capture_preservation`, `try_hoist_equiv_gen`, `try_hoist_equiv`, `try_short_circuit_skips_rhs`, `try_hygiene_no_capture` |
| Execution of stuttering guard and write probes and transfer of minimality | `TypedTLA/CoverageTransforms.lean` | `probe_augment_reach_iff`, `probe_augment_minDist_iff`, `probe_augment_safety_iff`, `probe_first_witness_is_shortest`, `probe_step_property_counterexample`, `splitRequire_eval_eq`, `splitRequire_atomic`, `uniqueCause_goal_iff`, `uniqueCause_any_goal_iff`, `shortCircuit_goal_iff`, `uniqueCause_implies_shortCircuit`, `shortCircuit_avoids_undef_witness`, `tailCall_wrapper_sound_and_complete`, `writeGoal_sound_and_complete`, `writeGoal_vs_guardGoal_separation_witness`, `writeGoal_blame_drop_preserves_remaining` |
| Finite unions, powersets, total maps and agreement with mask enumeration | `TypedTLA/CollectionDomains.lean` | `mem_flattenSets`, `mem_powersetVals`, `mem_mapsVals`, `powersetVals_gpu_iff`, `maps_empty_witness` |
| Balanced short-circuit folding and masked set operations | `TypedTLA/GpuLowering.lean` | `foldBalancedBin_sound`, `packWideSet_in_domain_exact`, `packWideSet_skip_zero_possible_counterexample` |
| Constructor tags and bounded bit packing | `TypedTLA/TypeDirectedOpts.lean` | `smallCtor1_ne_emptySet`, `packBitFields_roundtrip`, `hybridSeenPack_injective` |
| Safety and general temporal guarantees, fair prefixes and step endpoints | `TypedTLA/TemporalOps.lean` | `guarantees_composition`, `safety_guarantees_iff_monitor`, `guarantees_general_ltl_iff`, `StepNBA.withValuation_prefix_iff`, `StepNBA.guarantees_iff`, `fair_prefix_iff`, `guarantees_on_fair_paths_iff` |
| Hidden-variable beliefs, projection and complementation under their respective hypotheses | `TypedTLA/TemporalOps.lean` | `safety_existsVar_iff_belief_nonempty`, `projNba_accepts_iff_exists_witness`, `miyano_hayashi_weak_complement_iff`, `kv_ranking_complete` |
| Hoisting, lazy caching, let sinking and invariant-guard breaks | `TypedTLA/HoistCaching.lean` | `lazy_cached_equiv_exact`, `pure_step_let_sink_equiv`, `invariant_guard_break_equiv`, `vm_memo_sound` |
| Pascal rank-interval subset slicing and guarded map narrowing | `TypedTLA/LazyDomains.lean` | `pascalRankInterval_slice_eq_filter`, `kSubsets_mem_iff`, `binomPrefixSum_all` |
| Lazy set consumers, emptiness, count, membership and disjointness | `TypedTLA/LazySets.lean` | `lazyMin_comp_eq`, `eval_inter_isEmpty_eq`, `disjointMerge_eq_all_not_mem`, `eval_mem_setInter_eq` |
| Compact word arena, CSR adjacency and representative projection | `TypedTLA/CompactGraph.lean` | `compactInternList_equiv_eager`, `csr_build_succs_eq`, `repProjectAB_partition_iff` |
| Verified graph isomorphism, active-cell refinement, twins and orbit pruning | `TypedTLA/GraphIso.lean` | `verifyBijection_iff`, `iso_preserves_activeCellRefineSeq`, `twin_class_reindexing_preserves_iso`, `verified_orbit_pruning_sound` |
| Paige–Tarjan bisimulation, HML witnesses, quotients and certificates | `TypedTLA/BisimSim.lean` | `paigeTarjan_sound_and_complete`, `split_dag_hml_sound`, `completedSim_quotient_iff`, `verifySupportCert_sound`, `verifyRankCert_sound` |

## Contributions from Josh Vera

The proof-scope corrections in `Inductive` and `BitVec` adapt
[Josh Vera’s review](https://github.com/vrai-lang/vrai/commit/3a1bcf00655993f9b0efcc30153efc09ded02462)
and the finite collection enumerators in `CollectionDomains` come from
[his Typed TLA set operations](https://github.com/vrai-lang/vrai/commit/da09445151e6ad21d1bcf332657987f37ad24f5a).
Both contributions use the [MIT license](VRAI-LICENSE).

The sequential sleep-set model and proof adapt [the Lean portion of Josh Vera’s
Spock fork](https://github.com/joshvera/spock/commit/25a7cee399c84b092cf210e54a245d079817ee37).
