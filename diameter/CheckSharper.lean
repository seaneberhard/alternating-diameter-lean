import Lean
import Sharper

/-!
Proof dependency check for exponent 10.76160, adapted from diameter/audit/Inspect.lean in
seaneberhard/alternating-diameter-lean. No project module imports this file.
Traverse all used constants, including imported libraries, for each statement.
The two bounds both require the certified growth theorem.
-/
open Lean

namespace SharperAudit

def owner (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def localModule (m : Name) : Bool :=
  m.getPrefix.isAnonymous ||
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
  let s ← inspect e `Diameter250.Faster.diameter_sharper true {}
  for n in [
      `Diameter250.Faster.Independent.FineMain.general,
      `Diameter250.Faster.Independent.PairStart.ordinary,
      `Diameter250.Faster.Independent.NextVariable.opening,
      `Diameter250.Faster.Independent.NextReach.short_ramp,
      `Diameter250.Faster.Independent.TargetTable.transport,
      `Diameter250.Faster.Independent.UniversalStart.main,
      `Diameter250.Faster.Independent.FineAt.start_at,
      `Diameter250.Faster.Independent.FinePromotion.promote,
      `Diameter250.Faster.Independent.FineForecast.forecast_fine,
      `Diameter250.Faster.Independent.EdgeRead.decode,
      `Babai.Alt.SoftLevel,
      `Babai.Alt.soft_layers,
      `Babai.Alt.Reading.Thirteen.oneBatchSoft,
      `Babai.Alt.Reading.Arrow.posterior_fine,
      `Babai.Alt.Reading.tail_soft,
      `Diameter250.Faster.Independent.FastFixed.exit,
      `Diameter250.Faster.Independent.DirectVolume.exit,
      `Diameter250.Faster.Independent.WeightedGap.gap,
      `Diameter250.Faster.Independent.LowClimb.climb] do
    unless s.contains n do throwError "Missing proof dependency {n}"
  IO.println "All required intermediate theorems occur in the proof."
  let _ ← inspect e `Diameter250.Faster.words_sharper true {}

end SharperAudit
