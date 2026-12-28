import Lean
import Lean.Replay
import Six.Main

/-! Follow only the three endpoints and their dependencies. Replay the
resulting constants, including upstream proofs, into an empty Lean kernel
environment. Quot supplies its own auxiliary declarations. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let goals := [`Diameter250.Faster.alternating_diameter_622,
    `Diameter250.Faster.words_622, `Diameter250.Faster.diameter_622]
  let mut todo := goals
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut axs : Array Name := #[]
  let mut mods : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if cs.contains n then continue
    let some ci := env.find? n | throwError "Unknown constant {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Invalid dependency {n}"
    cs := cs.insert n ci
    if ci.isAxiom then axs := axs.push n
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if m.getRoot == `Six then mods := mods.insert m
    if let .inductInfo t := ci then todo := t.all ++ t.ctors ++ todo
    if let .quotInfo _ := ci then todo := `Quot :: todo
    for d in ci.getUsedConstantsAsSet do
      if !cs.contains d then todo := d :: todo
  axs := axs.qsort Name.lt
  unless axs == (#[`propext, `Classical.choice, `Quot.sound].qsort Name.lt) do
    throwError "Unexpected axioms {axs}"
  unless cs.contains `BGT.Gap.Power.certified_endpoint do
    throwError "Expected the upstream growth certificate"
  IO.println s!"Endpoints use {cs.size} constants from {mods.size} Six modules and upstream. Axioms {axs}"
  let empty ← Lean.mkEmptyEnvironment
  let rebuilt ← empty.toKernelEnv.replay ((cs.erase `Quot.mk).erase `Quot.lift |>.erase `Quot.ind)
  for n in goals ++ [`Quot, `Quot.mk, `Quot.lift, `Quot.ind] do
    let some ci := rebuilt.find? n | throwError "Missing declaration {n}"
    unless cs[n]? == some ci do throwError "Replay mismatch {n}"
  IO.println "Empty-environment kernel replay passed for all three 6.22 endpoints."
