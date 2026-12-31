import Lean.Replay
import Lean
import Lifting.ActualLift

/-!
# Kernel check for the pair-to-tuple lift

The check follows the approach of CheckSix and ReplaySix on adam/faster-diameter.
Every theorem in the lift, including both collections of extracted lemmas, is a root, including auxiliary proofs.
The diameter result is conditional on word growth and the post-opening step. The check rejects new axioms,
partial or unsafe proof dependencies and missing companion modules.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let source ← getEnv
  let mut modules : Std.HashSet Name := {}
  let mut claims : List Name := []
  for (n, info) in source.constants do
    let some origin := source.getModuleIdxFor? n | continue
    let owner := source.header.moduleNames[origin.toNat]!
    unless [`Lifting, `Join185, `Route, `Subset].contains owner.getRoot do continue
    if info.isAxiom then throwError "Axiom found in {owner} at {n}"
    if let .thmInfo _ := info then
      claims := n :: claims
      modules := modules.insert owner
  if modules.size != 29 then throwError "Expected 29 modules with theorems, found {modules.size}"
  let mut graph : Std.HashMap Name ConstantInfo := {}
  let mut hypotheses : List Name := []
  let mut frontier := claims
  while !frontier.isEmpty do
    let n := frontier.head!
    frontier := frontier.tail!
    if graph.contains n then continue
    let some info := source.find? n | throwError "Unresolved proof dependency {n}"
    if info.isPartial || info.isUnsafe then throwError "Unsafe or partial dependency {n}"
    graph := graph.insert n info
    if info.isAxiom then hypotheses := n :: hypotheses
    if let .inductInfo fam := info then frontier := fam.ctors ++ fam.all ++ frontier
    for dep in info.getUsedConstantsAsSet do
      if !graph.contains dep then frontier := dep :: frontier
    if let .quotInfo _ := info then frontier := `Quot :: frontier
  let actual := hypotheses.toArray.qsort Name.lt
  let permitted := #[`propext,`Classical.choice,`Quot.sound].qsort Name.lt
  if actual != permitted then throwError "Unexpected axiom set {actual}"
  IO.println s!"Checked {claims.length} theorem declarations including auxiliaries, from {modules.size} modules."
  IO.println s!"The {graph.size} declarations in the dependency graph use {actual}."
  let initial ← mkEmptyEnvironment
  let mut input := graph
  for aux in [`Quot.ind,`Quot.mk,`Quot.lift] do input := input.erase aux
  let replayed ← initial.toKernelEnv.replay input
  for claim in claims do
    let some checked := replayed.find? claim | throwError "Missing theorem {claim}"
    if graph[claim]? != some checked then throwError "Changed theorem {claim}"
  IO.println "The Lean kernel replayed the companion proofs in an empty environment."

