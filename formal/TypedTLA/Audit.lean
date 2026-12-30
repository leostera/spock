import Lean
import TypedTLA

/-!
# Audit the transitive dependencies of the entire mechanization

Run `lake build && lake env lean Audit.lean`. Scan the compiled project modules
rather than a hand-maintained list of public theorem names. Private helper
theorems and generated declarations are included. The first pass audits the trust
boundary. The second checks the form of selected examples. Meaningful
hypotheses and faithful models require separate review.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  -- A new source file cannot silently miss the import tree and the audit.
  for path in ← System.FilePath.walkDir "TypedTLA" do
    unless path.extension == some "lean" do continue
    let mod := (path.withExtension "").components.foldl Name.str .anonymous
    unless env.header.moduleNames.contains mod do
      throwError "Module {mod} is missing from the TypedTLA imports"
    modules := modules + 1
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`TypedTLA).isPrefixOf mod do continue
    checked := checked + 1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"
    if let .thmInfo _ := info then
      thms := thms + 1
  if thms == 0 || modules == 0 then throwError "No project theorems or modules found"
  logInfo m!"Checked {checked} declarations, including {thms} theorems in {modules} modules."

/- Each row pairs a conditional reduction with a concrete distinguishing
example in PROOF_SCOPE.md. A transfer theorem may have assumptions. Its
witness must still prove the paired observations outright, even after
unfolding the leading local definitions. This check cannot tell whether
the observations capture every case in the source language. -/
run_cmd do
  let cases := [
    (``TypedTLA.sleep_bfs_exact, ``TypedTLA.sleep_two_flags_exact),
    (``TypedTLA.sleep_bfs_exact, ``TypedTLA.sleep_constraint_writer_unsound),
    (``TypedTLA.mem_mapsVals, ``TypedTLA.maps_empty_witness),
    (``TypedTLA.math_int_refines_i64, ``TypedTLA.empty_overflow_region_counterexample),
    (``TypedTLA.tlaWhilePlus_of_safety, ``TypedTLA.whilePlus_progress_counterexample),
    (``TypedTLA.safety_guarantees_iff_monitor, ``TypedTLA.vacuity_requires_definedness),
    (``TypedTLA.guarantees_general_ltl_bfs_iff, ``TypedTLA.guarantees_model_agreement_insufficient),
    (``TypedTLA.StepNBA.row_live_iff, ``TypedTLA.StepNBA.row_uniformity_counterexample),
    (``TypedTLA.enabled_on_view, ``TypedTLA.projected_fairness_counterexample),
    (``TypedTLA.safety_existsVar_iff_belief_nonempty, ``TypedTLA.hidden_step_required),
    (``TypedTLA.LiveProjection.fast_path_iff, ``TypedTLA.StepTNBA.mixed_cycle_counterexample)]
  Elab.Command.liftTermElabM do
    for (claim, witness) in cases do
      let .thmInfo _ ← getConstInfo claim | throwError "{claim} is not a theorem"
      let .thmInfo proof ← getConstInfo witness | throwError "{witness} is not a theorem"
      let goal ← Meta.whnf proof.type
      unless goal.isAppOfArity ``And 2 do
        throwError "{claim}: {witness} must prove a conjunction without premises, got {goal}"
    logInfo m!"Checked {cases.length} unconditional witnesses."
