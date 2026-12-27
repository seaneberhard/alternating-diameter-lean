import Lean
import Faster.Main

/-!
Read-only check of the new proof terms, adapted from diameter/audit/Inspect.lean in
seaneberhard/alternating-diameter-lean. No project module imports this file.
Traverse all used constants, including imported libraries, for each statement.
The final table lists declarations owned by this project or either growth package.
-/
open Lean

namespace DiameterAudit

def owner (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def localModule (m : Name) : Bool :=
  ["Faster", "Thirteen", "Improved", "Bridge", "Sharp", "Reduction", "Quantitative", "Shared", "GroupDiameter",
    "Diameter"].contains m.getRoot.toString

def growthModule (m : Name) : Bool :=
  ["PowerGap", "GrowthGap"].contains m.getRoot.toString

def tracked (env : Environment) (c : Name) : Bool :=
  let m := owner env c
  localModule m || growthModule m

def inspect (env : Environment) (root : Name) (needsGrowth : Bool)
    (combined : NameSet) : IO NameSet := do
  let mut todo : List Name := [root]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  let mut modules : Std.HashSet Name := {}
  let mut localCount := 0
  let mut thms := 0
  let mut growth := 0
  let mut combined := combined
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | throw (IO.userError s!"Missing declaration {c}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"Unsafe or partial declaration {c}")
    if ci.isAxiom then axioms := axioms.push c
    let m := owner env c
    if localModule m then
      modules := modules.insert m
      localCount := localCount + 1
      if let .thmInfo _ := ci then thms := thms + 1
    if growthModule m then growth := growth + 1
    if tracked env c then combined := combined.insert c
    for d in ci.getUsedConstantsAsSet do
      if !seen.contains d then todo := d :: todo
  let ax := axioms.qsort Name.lt
  IO.println s!"ROOT\t{root}\t{seen.size} total\t{modules.size} local modules\t{localCount} local declarations\t{thms} local theorems\t{growth} growth declarations\t{ax}"
  unless ax == (#[`propext, `Classical.choice, `Quot.sound].qsort Name.lt) do
    throw (IO.userError s!"Unexpected axioms in {root}")
  unless seen.contains `BGT.Gap.Power.certified_endpoint == needsGrowth do
    throw (IO.userError s!"Unexpected growth dependency in {root}")
  if !needsGrowth && growth != 0 then
    throw (IO.userError s!"Unexpected growth module in {root}")
  return combined

run_cmd do
  let e ← getEnv
  let s ← inspect e `Diameter250.Faster.from_growth_fast false {}
  for n in [`Diameter250.Faster.pair_transport, `Diameter250.Faster.packing,
      `Diameter250.Faster.local_mass, `Diameter250.Faster.fix_pairs,
      `Diameter250.Faster.pair_weight, `Diameter250.Faster.quick_width,
      `Diameter250.Shuffle.short_ramp, `Diameter250.Faster.short_pair_kernel,
      `Diameter250.Fast.end_cost_quick, `Diameter250.Faster.opening, `Diameter250.Faster.fixed_exit, `Diameter250.Faster.mid_exit,
      `Diameter250.Faster.wide_routing_strong, `Diameter250.Faster.telescope, `Diameter250.Faster.commuter_step,
      `Diameter250.Faster.stab_step, `Diameter250.Faster.long_list, `Diameter250.Faster.forecast_fast,
      `Diameter250.Faster.promote, `Diameter250.XIII.upgrade,
      `Babai.Alt.Reading.Insert.uniform_insertion,
      `Babai.gram_lists, `Babai.Alt.Reading.Arrow.trace_bound13,
      `Babai.Alt.Reading.Plain.pair_saving, `Babai.Alt.Reading.tail_saving,
      `Babai.Alt.Reading.marker_difference_fast, `Babai.Alt.Reading.Thirteen.random_damp_sq] do
    unless s.contains n do throwError "Missing proof dependency {n}"
  IO.println "All required intermediate theorems are present in the proof."
  let _ ← inspect e `Diameter250.Faster.diameter_fast true s
  let _ ← inspect e `Diameter250.Faster.words_fast true {}

end DiameterAudit
