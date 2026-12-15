import ArtinFullWindow
import Lean.Util.CollectAxioms

#check Artin.short_window
#print axioms LFunction_eq_zero_re
#print axioms Artin.progression_input
#print axioms Artin.short_window

open Lean

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``LFunction_eq_zero_re, ``Artin.progression_input, ``Artin.short_window] do
    let axioms ← collectAxioms name
    unless axioms.size == allowed.size && axioms.all (fun ax => allowed.contains ax) do
      throwError "Unexpected axioms for {name}: {axioms}"
  let env ← getEnv
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `ArtinFullWindow do continue
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Local postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
      count := count + 1
  unless count ≥ 2 do throwError "Missing window theorems"
  logInfo m!"ArtinFullWindow: {count} declarations"
