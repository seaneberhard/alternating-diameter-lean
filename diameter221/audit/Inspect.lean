import Lean
import Diameter

/-!
Read-only check of the proof terms, adapted from scripts/Inspect.lean in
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
  ["Improved", "Bridge", "Sharp", "Reduction", "Quantitative", "Shared", "GroupDiameter",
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
  let s ← inspect e `Diameter250.section_four_fast false {}
  let s ← inspect e `Diameter250.alternating_diameter_sharp true s
  let s ← inspect e `Diameter250.alternating_diameter true s
  let names := s.toArray.qsort Name.lt
  for k in names do
    let some ci := e.find? k | throwError "Unknown declaration {k}"
    let r ← findDeclarationRanges? k
    let start := r.map (fun a => a.range.pos.line) |>.getD 0
    let stop := r.map (fun a => a.range.endPos.line) |>.getD 0
    let kind := match ci with | .thmInfo _ => "thm" | _ => "other"
    let ds := (ci.getUsedConstantsAsSet.toArray.filter (tracked e)).qsort Name.lt
    IO.println s!"NODE\t{owner e k}\t{k}\t{kind}\t{start}\t{stop}\t{String.intercalate " " (ds.toList.map toString)}"

end DiameterAudit
