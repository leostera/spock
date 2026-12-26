import Lean
import TypedTLA

/-!
# Audit the transitive dependencies of the entire mechanization

Run `lake build && lake env lean Audit.lean`. Scan the compiled project modules
rather than a hand-maintained list of public theorem names. Private helper
theorems and generated declarations are included. This checks the trust
boundary only. Meaningful hypotheses and faithful models require separate review.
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
