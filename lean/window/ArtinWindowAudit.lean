import ArtinProgressions
import Lean.Util.CollectAxioms

#check Artin.short_window_of_ap
#print axioms Artin.artin_summable
#print axioms Artin.artin_tail
#print axioms Artin.artinConstant_eq_tsum
#print axioms Artin.totient_sum_error_le
#print axioms Artin.window_margin
#print axioms Artin.primeWindow_mem
#print axioms CaiGrhPrimeAP.grh_piIocAP_error
#print axioms Artin.center_of_progressions
#print axioms Artin.short_window_of_ap
#print axioms Conjectures.Goldbach.GrhProgressionError
#print axioms Artin.progression_of_zeros

open Lean

run_cmd do
  let file ← IO.FS.realPath (← getFileName)
  let some dir := file.parent | throwError "Missing window directory"
  let mut pending : Std.HashSet String := {}
  for entry in ← dir.readDir do
    if entry.fileName.endsWith ".lean" &&
      !#["ArtinFullWindow.lean", "ArtinWindowAudit.lean", "ArtinFinalAudit.lean"].contains entry.fileName then
      pending := pending.insert (entry.fileName.dropEnd 5).toString
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless pending.contains mod.toString do continue
    pending := pending.erase mod.toString
    modules := modules + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Local postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
      count := count + 1
  unless pending.isEmpty do throwError "Missing modules {pending.toList}"
  logInfo m!"Window reduction: {modules} modules, {count} declarations"
