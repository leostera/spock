import TypedTLA.Syntax
import TypedTLA.Order
import TypedTLA.Eval
import TypedTLA.Temporal
import TypedTLA.Inductive
import TypedTLA.Trace
import TypedTLA.Fixpoint
import TypedTLA.Branching
import TypedTLA.Past
import TypedTLA.Bounded
import TypedTLA.DeadlineSplit
import TypedTLA.Probability
import TypedTLA.BitVec
import TypedTLA.Actions
import TypedTLA.TypeCheck
import TypedTLA.Refinement
import TypedTLA.Symmetry
import TypedTLA.Constraints
import TypedTLA.FairCycle
import TypedTLA.EPR
import TypedTLA.Tableau
import TypedTLA.Structs
import TypedTLA.COI
import TypedTLA.POR
import TypedTLA.SleepSets
import TypedTLA.Float
import TypedTLA.Rational
import TypedTLA.Ghost
import TypedTLA.TraitsSROA
import TypedTLA.Views
import TypedTLA.ClosuresTry
import TypedTLA.CoverageTransforms
import TypedTLA.GpuLowering
import TypedTLA.CollectionDomains
import TypedTLA.TypeDirectedOpts
import TypedTLA.TemporalOps
import TypedTLA.TemporalContracts
import TypedTLA.TemporalAdequacy
import TypedTLA.LiveProjection
import TypedTLA.HoistCaching
import TypedTLA.LazySets
import TypedTLA.LazyDomains
import TypedTLA.CompactGraph
import TypedTLA.GraphIso
import TypedTLA.BisimSim

/-!
# Typed Temporal Logic of Actions — Lean 4 Mechanization

Root module importing the formal results of Typed TLA. The queries below show
the dependencies of selected results. `Audit.lean` checks every declaration.
-/

-- Axiom audit (checked during `lake build`)
#print axioms TypedTLA.well_order_fin
#print axioms TypedTLA.chooseMin_ext
#print axioms TypedTLA.forall_order_indep
#print axioms TypedTLA.type_soundness
#print axioms TypedTLA.canonSet_strict
#print axioms TypedTLA.canonSet_eq_iff
#print axioms TypedTLA.comprehension_filter_counterexample
#print axioms TypedTLA.short_circuit_choose_example
#print axioms TypedTLA.tdiv_neg_example
#print axioms TypedTLA.mapLookup_updateMapEntries_same
#print axioms TypedTLA.stuttering_invariance
#print axioms TypedTLA.alwaysStep_false_iff
#print axioms TypedTLA.eventuallyStep_true_iff
#print axioms TypedTLA.neg_alwaysStep
#print axioms TypedTLA.neg_eventuallyStep
#print axioms TypedTLA.weakFair_iff_formula
#print axioms TypedTLA.strongFair_iff_formula
#print axioms TypedTLA.mem_flattenSets
#print axioms TypedTLA.flattenSets_isSome
#print axioms TypedTLA.mem_powersetVals
#print axioms TypedTLA.mem_mapsVals
#print axioms TypedTLA.mem_powersetMasks
#print axioms TypedTLA.powersetVals_gpu_iff
#print axioms TypedTLA.maps_empty_witness
#print axioms TypedTLA.wd_adequacy
#print axioms TypedTLA.wd_inv_sound
#print axioms TypedTLA.reachable_wd_induction
#print axioms TypedTLA.two_stage_strengthening_sound
#print axioms TypedTLA.total_map_interval_discharge_sound
#print axioms TypedTLA.math_int_refines_i64
#print axioms TypedTLA.empty_overflow_region_counterexample
#print axioms TypedTLA.frontier_sound_and_complete
#print axioms TypedTLA.frontier_empty_monotone
#print axioms TypedTLA.unenabled_label_cannot_step
#print axioms TypedTLA.frontier_forget_labels
#print axioms TypedTLA.trace_strict_label_witness
-- v0.13: Fixed points, Branching-time (CTL), Past-time, and Bounded `within(k)`
#print axioms TypedTLA.iterate_stabilizes
#print axioms TypedTLA.lfp_fixed
#print axioms TypedTLA.lfp_least
#print axioms TypedTLA.unfair_inevitably_degenerate
#print axioms TypedTLA.deadlock_blocks_inevitably
#print axioms TypedTLA.possibly_iff_lfp
#print axioms TypedTLA.alwaysPossibly_iff_reachable_lfp
#print axioms TypedTLA.alwaysImpPossibly_iff_reachable_lfp
#print axioms TypedTLA.inevitably_iff_lfp
#print axioms TypedTLA.potentiallyAlways_iff_not_lfp
#print axioms TypedTLA.possiblyFair_iff_lfp
#print axioms TypedTLA.sameNonStutter_holds_iff
#print axioms TypedTLA.rawEX_not_selfLoop_invariant
#print axioms TypedTLA.stutterBisim_holds_iff
#print axioms TypedTLA.possiblyNext_not_stutterBisim_invariant
#print axioms TypedTLA.pastOnly_prefix_local
#print axioms TypedTLA.stutterEquiv_past_invariance
#print axioms TypedTLA.previously_not_stutter_invariant
#print axioms TypedTLA.pastMonitor_sound
#print axioms TypedTLA.pastMonitor_stutter_idempotent
#print axioms TypedTLA.stutterRefines_changesBetween
#print axioms TypedTLA.rawWithinEventually_not_stutter_invariant
#print axioms TypedTLA.rawWithinEventually_trivializes_on_fair_tla
#print axioms TypedTLA.stutterEquiv_bounded_invariance
#print axioms TypedTLA.possiblyWithin_iff_bfs
#print axioms TypedTLA.possiblyWithin_iff_raw_steps
#print axioms TypedTLA.inevitablyWithin_iff_dp
#print axioms TypedTLA.leadsToWithin_iff_dp
#print axioms TypedTLA.DeadlineSplit.miss_iff
#print axioms TypedTLA.DeadlineSplit.dp_failure_iff
#print axioms TypedTLA.DeadlineSplit.boundary_witness
#print axioms TypedTLA.DeadlineSplit.progress_required
-- v0.13: Qualitative probability (MDPs, attractors, traps, StepFair, cylinder bounds)
#print axioms TypedTLA.gfp_fixed
#print axioms TypedTLA.gfp_greatest
#print axioms TypedTLA.positivelyExists_iff_supportReach
#print axioms TypedTLA.almostSurely_iff_no_trap_before_target
#print axioms TypedTLA.markov_almostSurely_iff
#print axioms TypedTLA.demonic_almostSurely_iff_inevitably
#print axioms TypedTLA.almostSurely_sound_stepFair
#print axioms TypedTLA.almostSurely_cylinder_bound
#print axioms TypedTLA.not_almostSurely_cylinder_lower_bound
-- v0.13: Fixed-width machine integers (`u8..u64`, `i8..i64`)
#print axioms TypedTLA.bvToIntVal_inBounds
#print axioms TypedTLA.bvToIntVal_ofInt_eq
#print axioms TypedTLA.bv_valLt_iff
#print axioms TypedTLA.i8_signed_order_witness
#print axioms TypedTLA.wrapping_arith_total
#print axioms TypedTLA.saturating_arith_total
#print axioms TypedTLA.bitwise_total
#print axioms TypedTLA.checked_wrapping_saturating_agree
#print axioms TypedTLA.checked_overflow_iff_err
#print axioms TypedTLA.shift_guard_iff_nonneg_lt_width
#print axioms TypedTLA.i8_min_div_neg_one_err
#print axioms TypedTLA.u8_checked_shl_vs_wrapping_shl
#print axioms TypedTLA.i8_ashr_vs_u8_lshr
#print axioms TypedTLA.u8_three_modes_witness
#print axioms TypedTLA.math_int_refines_bv
-- Actions, Refinement mappings, Symmetry reduction, Constraints, and Fair-Cycle search
#print axioms TypedTLA.action_type_soundness
#print axioms TypedTLA.infer_sound
#print axioms TypedTLA.checkAction_sound
#print axioms TypedTLA.infer_hint_witness
#print axioms TypedTLA.checkAction_error_witness
#print axioms TypedTLA.wd_action_adequacy
#print axioms TypedTLA.disabled_require_short_circuits
#print axioms TypedTLA.RefinementMapping.comp
#print axioms TypedTLA.refinement_preserves_nextOrStutter
#print axioms TypedTLA.refinement_safety
#print axioms TypedTLA.refinement_temporal
#print axioms TypedTLA.symmetry_quotient_sound_and_complete
#print axioms TypedTLA.choose_breaks_symmetry_counterexample
#print axioms TypedTLA.constrained_sound
#print axioms TypedTLA.constrained_iff_interior_prefix
#print axioms TypedTLA.naive_prefilter_unsound_witness
#print axioms TypedTLA.fairBuchi_iff_fairCycleWitness
-- EPR Decidability (Proposition 8.5)
#print axioms TypedTLA.decideEPR_iff_satisfiable
#print axioms TypedTLA.epr_satisfiable_decidable
#print axioms TypedTLA.epr_validVC_decidable
#print axioms TypedTLA.epr_solver_litmus
-- LTL-to-Büchi Tableau & End-to-End Finite-State Liveness (RFD0006)
#print axioms TypedTLA.satisfiesNNF_toNNF
#print axioms TypedTLA.tableau_sound_and_complete
#print axioms TypedTLA.ltl_violation_iff_product_fairCycle
-- Named `struct` records & multi-arm `enum` variants lowering
#print axioms TypedTLA.projFieldExpr_hasType
#print axioms TypedTLA.eval_projFieldExpr
#print axioms TypedTLA.eval_rebuildSub
#print axioms TypedTLA.injectVariantExpr_hasType
#print axioms TypedTLA.eval_injectVariantExpr
#print axioms TypedTLA.eval_matchArmsExpr
#print axioms TypedTLA.matchArmsExpr_hasType
-- Cone-of-Influence (COI) dead-field projection & concrete trace replay
#print axioms TypedTLA.coi_k_step_reach_iff
#print axioms TypedTLA.coi_safety_sound_and_complete
#print axioms TypedTLA.coi_shortest_violation_depth
#print axioms TypedTLA.coi_deadlock_sound_and_complete
#print axioms TypedTLA.coi_deadlock_at_depth_iff
#print axioms TypedTLA.coi_trace_replay_complete
#print axioms TypedTLA.coi_inductive_sound_and_complete
#print axioms TypedTLA.coi_stutter_liveness_counterexample
#print axioms TypedTLA.coi_nonvacuous_witness
#print axioms TypedTLA.coi_dead_guard_violation_counterexample
-- Safety & deadlock BFS Ample-Set Partial-Order Reduction (C0/C1/C2/C3-BFS)
#print axioms TypedTLA.disjoint_rw_implies_indep
#print axioms TypedTLA.disjoint_writes_obs_implies_invisible
#print axioms TypedTLA.disabled_dependent_implies_peled_C1
#print axioms TypedTLA.por_reach_subset_full
#print axioms TypedTLA.por_safety_sound_and_complete
#print axioms TypedTLA.por_deadlock_sound_and_complete
#print axioms TypedTLA.por_without_c3_unsound_counterexample
#print axioms TypedTLA.por_nonvacuous_witness
#print axioms TypedTLA.por_disabled_dependent_nonvacuous_witness
#print axioms TypedTLA.por_bounded_depth_unsound_counterexample
#print axioms TypedTLA.sleep_covered
#print axioms TypedTLA.sleep_bfs_exact
#print axioms TypedTLA.indep_diamond
#print axioms TypedTLA.disjoint_footprints_sleep_sound
#print axioms TypedTLA.sleep_nonvacuous
#print axioms TypedTLA.sleep_two_flags_exact
#print axioms TypedTLA.sleep_constraint_writer_unsound
-- v0.16-v0.17: Sized Floats (`f8`, `f16`, `f32`, `f64`)
#print axioms TypedTLA.FloatVal.fromBits_canonical
#print axioms TypedTLA.FloatVal.fromBits_idempotent
#print axioms TypedTLA.FloatVal.nan_unique_canonical
#print axioms TypedTLA.FloatVal.totalKeyBV_toInt_eq
#print axioms TypedTLA.FloatVal.totalKey_inj
#print axioms TypedTLA.FloatVal.totalCmp_eq_iff
#print axioms TypedTLA.FloatVal.totalCmp_swap
#print axioms TypedTLA.FloatVal.totalLt_irrefl
#print axioms TypedTLA.FloatVal.totalLt_trans
#print axioms TypedTLA.FloatVal.totalLt_trichotomy
#print axioms TypedTLA.FloatVal.negZero_lt_posZero
#print axioms TypedTLA.FloatVal.f8_canonical_nan_greatest
#print axioms TypedTLA.FloatVal.floatMin_comm
#print axioms TypedTLA.FloatVal.floatMax_comm
#print axioms TypedTLA.FloatVal.floatMin_assoc
#print axioms TypedTLA.FloatVal.floatMax_assoc
#print axioms TypedTLA.FloatVal.floatMin_signed_zero
#print axioms TypedTLA.FloatVal.floatMax_signed_zero
#print axioms TypedTLA.parse_small_float_scale_div_exact
#print axioms TypedTLA.rne_round_decision_correct
#print axioms TypedTLA.double_rounding_f8_witness
-- v0.16-v0.17: Exact Rationals (`Rational` / `SmallRat`)
#print axioms TypedTLA.Rat.zero_den_eq_one
#print axioms TypedTLA.Rat.mkNorm_cross_mul
#print axioms TypedTLA.Rat.eq_iff_cross_mul
#print axioms TypedTLA.Rat.cmp_eq_iff
#print axioms TypedTLA.Rat.cmp_swap
#print axioms TypedTLA.Rat.lt_irrefl
#print axioms TypedTLA.Rat.lt_trans
#print axioms TypedTLA.Rat.lt_trichotomy
#print axioms TypedTLA.Rat.add_sound
#print axioms TypedTLA.Rat.sub_sound
#print axioms TypedTLA.Rat.mul_sound
#print axioms TypedTLA.Rat.div_sound
#print axioms TypedTLA.Rat.add_comm
#print axioms TypedTLA.Rat.add_assoc
#print axioms TypedTLA.Rat.mul_comm
#print axioms TypedTLA.Rat.mul_assoc
#print axioms TypedTLA.Rat.add_neg_cancel
#print axioms TypedTLA.Rat.mul_div_cancel
#print axioms TypedTLA.smallRat_roundtrip
#print axioms TypedTLA.smallRat_inj
#print axioms TypedTLA.smallRat_cross_mul_no_i64_overflow
-- v0.16-v0.17: `#field` Ghost Fields & Non-Interference
#print axioms TypedTLA.ghost_taint_expr_noninterf
#print axioms TypedTLA.ghost_taint_check_sound
#print axioms TypedTLA.ghost_taint_erasure_valid
#print axioms TypedTLA.ghost_erasure_safety_iff
#print axioms TypedTLA.ghost_erasure_deadlock_iff
#print axioms TypedTLA.ghost_erasure_ltl_iff
#print axioms TypedTLA.ghost_erasure_fair_liveness_iff
#print axioms TypedTLA.ghost_only_stutter_liveness_counterexample
-- v0.16-v0.17: Traits, Linearity, Inter-Procedural Commit Rule & SROA Flattening
#print axioms TypedTLA.linearity_no_double_consume
#print axioms TypedTLA.canStop_sound
#print axioms TypedTLA.performsEffect_sound
#print axioms TypedTLA.commit_rule_sound
#print axioms TypedTLA.commit_rule_necessary_counterexample
#print axioms TypedTLA.sroa_unflatten_flatten_eq
#print axioms TypedTLA.sroa_flatten_unflatten_eq
#print axioms TypedTLA.unflattenOne_matchesShape
#print axioms TypedTLA.sroaStateIso
#print axioms TypedTLA.sroa_k_step_reach_iff
#print axioms TypedTLA.sroa_safety_deadlock_iff
#print axioms TypedTLA.sroa_temporal_iff
#print axioms TypedTLA.sroa_fairness_iff
#print axioms TypedTLA.sroa_trace_unflatten_iff
-- v0.16-v0.17: RFD0007 State Views (`view = ..`)
#print axioms TypedTLA.view_explorer_concrete_trace_sound
#print axioms TypedTLA.view_congruence_reach_iff
#print axioms TypedTLA.view_congruence_safety_sound_and_complete
#print axioms TypedTLA.view_congruence_shortest_depth_exact
#print axioms TypedTLA.view_symmetry_equivariant_congruence
#print axioms TypedTLA.view_symmetry_commuting_rep_congruence
#print axioms TypedTLA.view_noncongruent_drops_violation_counterexample
#print axioms TypedTLA.view_noncongruent_breaks_liveness_counterexample
-- v0.16-v0.17: Defunctionalized HOFs / Closures & `Result<T, E>` / `?` Hoisting
#print axioms TypedTLA.defunc_eval_equiv
#print axioms TypedTLA.hof_beta_reduce_equiv
#print axioms TypedTLA.defunc_capture_preservation
#print axioms TypedTLA.try_hoist_equiv_gen
#print axioms TypedTLA.try_hoist_equiv
#print axioms TypedTLA.try_div_truncates
#print axioms TypedTLA.try_short_circuit_skips_rhs
#print axioms TypedTLA.try_hygiene_no_capture
-- v0.16-v0.17: RFD0016 Guard & Write Coverage Transforms
#print axioms TypedTLA.probe_augment_reach_iff
#print axioms TypedTLA.probe_augment_minDist_iff
#print axioms TypedTLA.probe_augment_safety_iff
#print axioms TypedTLA.probe_first_witness_is_shortest
#print axioms TypedTLA.probe_step_property_counterexample
#print axioms TypedTLA.splitRequire_eval_eq
#print axioms TypedTLA.splitRequire_atomic
#print axioms TypedTLA.uniqueCause_goal_iff
#print axioms TypedTLA.uniqueCause_any_goal_iff
#print axioms TypedTLA.shortCircuit_goal_iff
#print axioms TypedTLA.uniqueCause_implies_shortCircuit
#print axioms TypedTLA.shortCircuit_avoids_undef_witness
#print axioms TypedTLA.tailCall_wrapper_sound_and_complete
#print axioms TypedTLA.writeGoal_sound_and_complete
#print axioms TypedTLA.writeGoal_vs_guardGoal_separation_witness
#print axioms TypedTLA.writeGoal_blame_drop_preserves_remaining
-- v0.18: GPU Lowering Soundness (Slush & Boulanger Lowering Rules)
#print axioms TypedTLA.foldBinSC_sound
#print axioms TypedTLA.foldBalancedBin_sound
#print axioms TypedTLA.pairPass_eval_eq
#print axioms TypedTLA.foldBinSC_or_right_true_counterexample
#print axioms TypedTLA.foldBinSC_and_right_false_counterexample
#print axioms TypedTLA.unpackMask_mem_iff
#print axioms TypedTLA.powersetMasks_length
#print axioms TypedTLA.powersetMasks_complete
#print axioms TypedTLA.constDiff_sound
#print axioms TypedTLA.constDiff_disjoint_drop_counterexample
#print axioms TypedTLA.ifConstSets_sound
#print axioms TypedTLA.packWideSet_preserves_eval_err
#print axioms TypedTLA.packWideSet_oob_triggers_range_viol
#print axioms TypedTLA.packWideSet_in_domain_exact
#print axioms TypedTLA.packWideSet_skip_zero_possible_counterexample
-- v0.19: Type-Directed Engine & GPU Optimizations
#print axioms TypedTLA.nextFairness_taken_edge_iff
#print axioms TypedTLA.nextFairness_taken_stutter_iff
#print axioms TypedTLA.nextFairness_taken_subaction_counterexample
#print axioms TypedTLA.denseVariant_encode_lt_total
#print axioms TypedTLA.denseVariant_decode_encode
#print axioms TypedTLA.denseVariant_encode_inj
#print axioms TypedTLA.gatherBitsN_lt
#print axioms TypedTLA.scatter_gather_eq_and
#print axioms TypedTLA.gather_scatter_eq_self
#print axioms TypedTLA.maskedBitSet_inj
#print axioms TypedTLA.constCoord_reach_bijection
#print axioms TypedTLA.mixedRadix_encode_lt_prod
#print axioms TypedTLA.mixedRadix_decode_encode
#print axioms TypedTLA.mixedRadix_encode_inj
#print axioms TypedTLA.mixedRadix_set_eq
#print axioms TypedTLA.fieldInterval_roundtrip
#print axioms TypedTLA.fieldInterval_oob_faults
#print axioms TypedTLA.fieldInterval_inj
#print axioms TypedTLA.fieldInterval_wrap_counterexample
#print axioms TypedTLA.bitset_mem_empty
#print axioms TypedTLA.bitset_mem_singleton
#print axioms TypedTLA.bitset_mem_union
#print axioms TypedTLA.bitset_mem_inter
#print axioms TypedTLA.bitset_mem_diff
#print axioms TypedTLA.bitset_eq_iff
#print axioms TypedTLA.bitset_subset_iff
#print axioms TypedTLA.bitset_card_eq
#print axioms TypedTLA.bitset_lex_order_iff
#print axioms TypedTLA.encodeNamedSmallSet_low32
#print axioms TypedTLA.encodeNamedSmallSet_testBit
#print axioms TypedTLA.contiguous_word_step_exact
#print axioms TypedTLA.deferred_resolve_exact
#print axioms TypedTLA.natGpu_add_sound
#print axioms TypedTLA.natGpu_sub_sound
#print axioms TypedTLA.natGpu_sub_underflow_traps
#print axioms TypedTLA.natGpu_underflow_counterexample
#print axioms TypedTLA.bvGpu_add_exact
#print axioms TypedTLA.bvGpu_sub_exact
#print axioms TypedTLA.smallCtor1_roundtrip
#print axioms TypedTLA.smallCtor1_injective
#print axioms TypedTLA.smallCtor1_tag_exact
#print axioms TypedTLA.smallCtor1_ne_emptySet
#print axioms TypedTLA.packBitFields_roundtrip
#print axioms TypedTLA.hybridSeenPack_injective
#print axioms TypedTLA.symmetry_reach_equivariant
#print axioms TypedTLA.symmetry_quotient_safety_iff
#print axioms TypedTLA.symmetry_breaking_counterexample
-- v0.20: Temporal Quantification (`\EE`, `\AA`) & prefix guarantees (RFD0027)
#print axioms TypedTLA.stutterEquiv_iff_canon_eq
#print axioms TypedTLA.safetyClosure_extensive
#print axioms TypedTLA.safetyClosure_idempotent
#print axioms TypedTLA.guarantees_isSafety
#print axioms TypedTLA.guarantees_eq_closures
#print axioms TypedTLA.guarantees_implies_closure_imp
#print axioms TypedTLA.fair_prefix_iff
#print axioms TypedTLA.guarantees_on_fair_paths_iff
#print axioms TypedTLA.guarantees_composition
#print axioms TypedTLA.guarantees_stutter_invariant
#print axioms TypedTLA.Guarantees.satisfiable
#print axioms TypedTLA.guarantees_false_iff
#print axioms TypedTLA.guarantees_eventually_state_iff
#print axioms TypedTLA.guarantees_eventually_step_iff
#print axioms TypedTLA.guarantees_eventually_equal_counterexample
#print axioms TypedTLA.guarantees_one_way_counterexample
#print axioms TypedTLA.safetySpec_with_inv_iff
#print axioms TypedTLA.safetySpec_isSafety
#print axioms TypedTLA.envOk_stutter_step
#print axioms TypedTLA.safety_guarantees_iff_monitor
#print axioms TypedTLA.safety_guarantees_iff_monitor_nonempty
#print axioms TypedTLA.guarantees_strict_vs_imp_witness
#print axioms TypedTLA.existsVar_stutter_invariant
#print axioms TypedTLA.forallVar_stutter_invariant
#print axioms TypedTLA.forallVar_iff_neg_existsVar_neg
#print axioms TypedTLA.konig_lemma
#print axioms TypedTLA.safety_existsVarSync_iff_beliefSync_nonempty
#print axioms TypedTLA.beliefStep_stutter_idempotent
#print axioms TypedTLA.beliefAt_stutterRefines
#print axioms TypedTLA.safety_existsVar_iff_belief_nonempty
#print axioms TypedTLA.prophecy_existsVar_witness
#print axioms TypedTLA.forallVar_iff_product
#print axioms TypedTLA.forallVarSync_iff_product
-- v0.20 Phase 2: General LTL `guarantees`, NBA Projection, Live Pruning, Degeneralization,
-- Miyano–Hayashi Weak Complementation, and Kupferman–Vardi Rank-Based Complementation
#print axioms TypedTLA.predCard_mono
#print axioms TypedTLA.predCard_strict_lt
#print axioms TypedTLA.predCard_eq_zero_iff
#print axioms TypedTLA.GraphReach.trans
#print axioms TypedTLA.GraphReachPlus.toReach
#print axioms TypedTLA.GraphReachPlus.trans_reach
#print axioms TypedTLA.GraphReach.trans_plus
#print axioms TypedTLA.SameScc.refl
#print axioms TypedTLA.SameScc.symm
#print axioms TypedTLA.SameScc.trans
#print axioms TypedTLA.run_eventually_in_scc
#print axioms TypedTLA.nba_isLive_iff_canReachAccCycle
#print axioms TypedTLA.live_prune_preserves_language
#print axioms TypedTLA.gba_live_prune_preserves_language
#print axioms TypedTLA.tnba_live_prune_preserves_language
#print axioms TypedTLA.gba_degen_preserves_language
#print axioms TypedTLA.gba_scc_degen_preserves_language
#print axioms TypedTLA.prefixSubset_iff_finiteRun
#print axioms TypedTLA.safetyClosureAut_liveSubset_iff
#print axioms TypedTLA.safetyClosureAut_prefix_iff
#print axioms TypedTLA.safetyClosureAut_accepts_iff
#print axioms TypedTLA.guarantees_general_ltl_iff
#print axioms TypedTLA.guarantees_general_ltl_bfs_iff
#print axioms TypedTLA.guarantees_implies_imp_of_safety
#print axioms TypedTLA.guarantees_liveness_decomp_iff
#print axioms TypedTLA.StepNBA.withValuation_accepts_iff
#print axioms TypedTLA.StepNBA.withValuation_prefix_iff
#print axioms TypedTLA.StepNBA.guarantees_iff
#print axioms TypedTLA.stutterEquiv_common_refinement
#print axioms TypedTLA.projNba_accepts_iff_stutterRefines_witness
#print axioms TypedTLA.projNba_accepts_iff_exists_witness
#print axioms TypedTLA.miyano_hayashi_weak_complement_iff
#print axioms TypedTLA.kv_ranking_sound
#print axioms TypedTLA.kv_ranking_breakpoint_iff
#print axioms TypedTLA.all_out_acc_even_rank_sound
#print axioms TypedTLA.all_out_acc_even_rank_iff
#print axioms TypedTLA.kv_ranking_complete_tight
#print axioms TypedTLA.kv_ranking_complete_cyclic_scc
#print axioms TypedTLA.kv_ranking_complete_nonAcc
#print axioms TypedTLA.kv_ranking_complete

-- Source contracts and witnesses that distinguish weaker semantics
#print axioms TypedTLA.tlaWhilePlus_iff
#print axioms TypedTLA.tlaWhilePlus_of_safety
#print axioms TypedTLA.whilePlus_progress_counterexample
#print axioms TypedTLA.vacuity_requires_definedness
#print axioms TypedTLA.projected_fairness_counterexample
#print axioms TypedTLA.guarantees_model_agreement_insufficient
#print axioms TypedTLA.hidden_step_required
#print axioms TypedTLA.StepTNBA.mixed_cycle_counterexample
#print axioms TypedTLA.projected_weak_initial_bits
#print axioms TypedTLA.LiveProjection.fast_path_iff
#print axioms TypedTLA.LiveProjection.split_loops
-- Engine hoist, lazy caching, let sinking, and invariant-guard loop break soundness
#print axioms TypedTLA.req_and_split_equiv
#print axioms TypedTLA.req_and_short_circuit_witness
#print axioms TypedTLA.lazy_cached_equiv_exact
#print axioms TypedTLA.eager_hoist_unsound_on_fallible_empty_counterexample
#print axioms TypedTLA.pure_step_let_sink_equiv
#print axioms TypedTLA.fallible_let_sink_counterexample
#print axioms TypedTLA.pure_expr_let_sink_ite_then_equiv
#print axioms TypedTLA.pure_expr_let_sink_ite_else_equiv
#print axioms TypedTLA.pure_expr_let_sink_and_equiv
#print axioms TypedTLA.pure_expr_let_sink_or_equiv
#print axioms TypedTLA.pure_expr_let_sink_imp_equiv
#print axioms TypedTLA.invariant_guard_break_equiv
#print axioms TypedTLA.nested_invariant_guard_break_equiv
#print axioms TypedTLA.fallible_prefix_break_counterexample
#print axioms TypedTLA.any_branch_break_counterexample
#print axioms TypedTLA.mapUpdate_infallible
#print axioms TypedTLA.matchSum_infallible
#print axioms TypedTLA.vm_memo_sound
-- Lazy set consumer, emptiness, count, membership, and each_bind lowerings
#print axioms TypedTLA.lazyMin_comp_eq
#print axioms TypedTLA.lazyMax_comp_eq
#print axioms TypedTLA.lazyMin_id_earlyExit_eq
#print axioms TypedTLA.lazyMin_range_eq
#print axioms TypedTLA.lazyMax_range_eq
#print axioms TypedTLA.subset_range_iff_min_max
#print axioms TypedTLA.eval_inter_isEmpty_eq
#print axioms TypedTLA.disjointMerge_eq_all_not_mem
#print axioms TypedTLA.eval_diff_isEmpty_iff_subset
#print axioms TypedTLA.eval_comp_isEmpty_shortCircuit_eq
#print axioms TypedTLA.comp_isEmpty_shortCircuit_unsound_counterexample
#print axioms TypedTLA.eval_comp2_isEmpty_shortCircuit_eq
#print axioms TypedTLA.comp2_isEmpty_shortCircuit_unsound_counterexample
#print axioms TypedTLA.countFiltered_eq_comp_card
#print axioms TypedTLA.eval_comp_id_card_eq
#print axioms TypedTLA.mem_elements_iff
#print axioms TypedTLA.mem_unionAll_iff
#print axioms TypedTLA.eval_exists_dep_unordered_eq
#print axioms TypedTLA.eval_forall_dep_unordered_eq
#print axioms TypedTLA.exists_dep_unordered_unsound_counterexample
#print axioms TypedTLA.eval_mem_comp_id_eq
#print axioms TypedTLA.eval_mem_setUnion_eq
#print axioms TypedTLA.eval_mem_setInter_eq
#print axioms TypedTLA.eval_mem_setDiff_eq
#print axioms TypedTLA.eval_mem_mapDom_iff_lookup
#print axioms TypedTLA.mem_cartesian_pair_iff
#print axioms TypedTLA.mem_cartesian_inl_iff
#print axioms TypedTLA.canonSet_filter_eq_of_strict
#print axioms TypedTLA.each_bind_comp_id_canonical
#print axioms TypedTLA.each_bind_diff_canonical
#print axioms TypedTLA.each_bind_inter_canonical
#print axioms TypedTLA.each_bind_inter_symm
-- Lazy domains, Pascal k-subsets, guarded maps, and multi-EXCEPT linearity
#print axioms TypedTLA.binomPrefixSum_all
#print axioms TypedTLA.binom_step_exact
#print axioms TypedTLA.kSubsets_length
#print axioms TypedTLA.mem_kSubsets_iff
#print axioms TypedTLA.unrankKSubset_eq_getElem
#print axioms TypedTLA.unrankSubset_eq_getElem
#print axioms TypedTLA.pascalRankInterval_bounds
#print axioms TypedTLA.pascalRankInterval_slice_eq_filter
#print axioms TypedTLA.pascalRankInterval_mem_iff
#print axioms TypedTLA.pascalRankInterval_empty_of_gt
#print axioms TypedTLA.pascalRankInterval_empty_of_gt_n
#print axioms TypedTLA.pascalRankInterval_full_of_ge_n
#print axioms TypedTLA.pascalRankInterval_nonempty
#print axioms TypedTLA.subset_bounds_decomp_iff
#print axioms TypedTLA.subset_bounds_decomp_unique
#print axioms TypedTLA.subset_member_notmember_iff
#print axioms TypedTLA.subset_card_decomp_iff
#print axioms TypedTLA.subset_union_disjoint_order_iso
#print axioms TypedTLA.subset_seq_guard_exact
#print axioms TypedTLA.subset_fallible_bound_counterexample
#print axioms TypedTLA.guarded_maps_per_key_iff
#print axioms TypedTLA.guarded_maps_uniform_iff
#print axioms TypedTLA.guarded_maps_empty_domain_vacuous
#print axioms TypedTLA.pinned_maps_lex_iso
#print axioms TypedTLA.mixedRadixProduct_length
#print axioms TypedTLA.mixedRadixUnrank_eq_getElem
#print axioms TypedTLA.mixedRadix_stream_eq_product
#print axioms TypedTLA.maps_missing_key_counterexample
#print axioms TypedTLA.range_stream_eq_eager
#print axioms TypedTLA.set_type_stream_eq_eager
#print axioms TypedTLA.product_type_stream_eq_eager
#print axioms TypedTLA.partial_map_odometer_not_canonical
#print axioms TypedTLA.slot_update_stale_next_counterexample

-- Compact ExploredGraph word-arena, CSR adjacency, and representative canonicalization
#print axioms TypedTLA.arenaSlice_append_left
#print axioms TypedTLA.arenaSlice_append_self
#print axioms TypedTLA.compactLookup_eq_eagerLookup
#print axioms TypedTLA.compactInternOne_equiv_eager
#print axioms TypedTLA.compactInternList_equiv_eager
#print axioms TypedTLA.compactIntern_unkeyed_equiv_eager
#print axioms TypedTLA.compactArena_collision_safe_witness
#print axioms TypedTLA.csr_build_offsets_len
#print axioms TypedTLA.csr_build_edgeCount
#print axioms TypedTLA.csr_build_succs_eq
#print axioms TypedTLA.csr_padTo_succs_eq
#print axioms TypedTLA.repLookup_eq_eagerCanonLookup
#print axioms TypedTLA.repInternOne_equiv_eager
#print axioms TypedTLA.repProjectAB_labels_eq_eager
#print axioms TypedTLA.repProjectAB_lazy_pred_eq_eager
#print axioms TypedTLA.repProjectAB_partition_iff
#print axioms TypedTLA.repProjectAB_collision_witness

-- Graph isomorphism: bijection verifier, directed active-cell refinement, twin reduction, orbit pruning
#print axioms TypedTLA.verifyBijection_sound
#print axioms TypedTLA.verifyBijection_complete
#print axioms TypedTLA.verifyBijection_iff
#print axioms TypedTLA.iso_preserves_selfLoop
#print axioms TypedTLA.iso_preserves_outDegree
#print axioms TypedTLA.iso_preserves_inDegree
#print axioms TypedTLA.iso_preserves_reach
#print axioms TypedTLA.iso_preserves_sameScc
#print axioms TypedTLA.iso_preserves_sccSize
#print axioms TypedTLA.iso_preserves_initReachIn
#print axioms TypedTLA.iso_preserves_initialSig
#print axioms TypedTLA.iso_preserves_outDegIntoCell
#print axioms TypedTLA.iso_preserves_inDegFromCell
#print axioms TypedTLA.iso_preserves_activeCellSplit
#print axioms TypedTLA.iso_preserves_activeCellRefineSeq
#print axioms TypedTLA.color_histogram_mismatch_not_iso
#print axioms TypedTLA.refinement_histogram_mismatch_not_iso
#print axioms TypedTLA.twin_swap_is_automorphism
#print axioms TypedTLA.twin_class_reindexing_preserves_iso
#print axioms TypedTLA.verified_orbit_pruning_iff
#print axioms TypedTLA.verified_orbit_pruning_sound
#print axioms TypedTLA.non_fixing_automorphism_pruning_unsound_counterexample
#print axioms TypedTLA.unverified_perm_pruning_unsound_counterexample
-- Paige–Tarjan bisimulation, split-DAG HML, quotient simulation, certificates
#print axioms TypedTLA.bisim_respects_initial
#print axioms TypedTLA.initial_stable_wrt_univ
#print axioms TypedTLA.paigeTarjan_split_preserves_bisim
#print axioms TypedTLA.paigeTarjan_three_way_equiv
#print axioms TypedTLA.paigeTarjan_three_way_preserves_bisim
#print axioms TypedTLA.paigeTarjan_derived_coarser_than_bisim
#print axioms TypedTLA.stable_partition_is_bisimulation
#print axioms TypedTLA.paigeTarjan_sound_and_complete
#print axioms TypedTLA.bisim_preserves_hml
#print axioms TypedTLA.initLiveFormula_iff
#print axioms TypedTLA.split_dag_hml_sound
#print axioms TypedTLA.completedSim_strict_dead_iff
#print axioms TypedTLA.completedSim_quotient_iff
#print axioms TypedTLA.completedSim_quotient_strict_iff
#print axioms TypedTLA.completedSim_quotient_stutter_iff
#print axioms TypedTLA.verifySupportCert_sound
#print axioms TypedTLA.verifyRankCert_sound
#print axioms TypedTLA.omitting_deadlock_breaks_completedSim
#print axioms TypedTLA.non_monotone_rank_breaks_rankCert
#print axioms TypedTLA.live_initial_hml_bug_counterexample
