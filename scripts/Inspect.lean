import Lean
import Radius

/-!
Read-only proof dependency inspection. Run this script on the compiled project.
The project itself does not import this script. The traversal uses declaration
types, proof terms, opaque values and inductive information directly.
-/
open Lean

namespace Inspect

def owner (env : Environment) (modules : Array Name) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => modules[i.toNat]!
  | none => .anonymous

def localMod (m : Name) : Bool :=
  (`Radius).isPrefixOf m || (`Reduction).isPrefixOf m || (`Babai).isPrefixOf m || (`Vtlean).isPrefixOf m

def inspectProof (env : Environment) (root : Name) (edges : Bool) : IO Unit := do
  let names := env.allImportedModuleNames
  let mut todo : List Name := [root]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  let mut modules : Std.HashSet Name := {}
  let mut localCount := 0
  let mut thms := 0
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | throw (IO.userError s!"Missing declaration {c}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe or partial declaration {c}")
    if ci.isAxiom then axioms := axioms.push c
    let ds := ci.getUsedConstantsAsSet.toArray
    let mod := owner env names c
    if localMod mod then
      modules := modules.insert mod
      localCount := localCount + 1
      if let .thmInfo _ := ci then thms := thms + 1
      if edges then
        let deps := (ds.filter fun d => localMod (owner env names d)).qsort Name.lt
        IO.println s!"NODE\t{mod}\t{c}\t{String.intercalate " " (deps.toList.map toString)}"
    for d in ds do
      if !seen.contains d then todo := d :: todo
  let ax := axioms.qsort Name.lt
  IO.println s!"ROOT\t{root}\t{seen.size} declarations\t{modules.size} project modules\t{localCount} project declarations\t{thms} project theorems\t{ax}"
  unless ax == (#[`propext, `Classical.choice, `Quot.sound].qsort Name.lt) do
    throw (IO.userError s!"Unexpected axioms in {root}")

run_cmd do
  let env ← getEnv
  inspectProof env `Babai.simple_scale_step false
  inspectProof env `Babai.simple_proper false
  inspectProof env `Babai.simple_growth false
  inspectProof env `Babai.simple_min false
  inspectProof env `Babai.diameter false
  inspectProof env `Babai.alternating_scale_step false
  inspectProof env `Babai.alternating_square false
  inspectProof env `Babai.alternating_all true
  inspectProof env `Babai.alternating_volume_reduction false
  inspectProof env `Babai.alternating_four_thirds false
  inspectProof env `Babai.Alt.Seed.single false
  inspectProof env `Babai.Alt.Seed.Shortfall.half false
  inspectProof env `Babai.Alt.Seed.phase false
  inspectProof env `Babai.Alt.Boot.Simple.logarithmic_alternative false
  inspectProof env `Babai.Alt.Boot.Simple.close_order false
  inspectProof env `Babai.Alt.Boot.from_first false
end Inspect
