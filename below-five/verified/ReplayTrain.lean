import Lean.Replay
import OrbitPins.Diameter
import Amplify.Plenty
import Incidences.Exclude
import ClassWalk.Tests
import InnerClass.Mark
import NoAbelian.Result
import Turn.Theorem
import CoprimeOrbit.Sylow
import SeePrime.Result
import RegularCells.Prime
import PrimeCounts.Sum
import Intersections.Result
import Families.Multiplicity
import Copies.Result
import InsideGrowth.Force
import SmallAction.Fixity
import Maximal.Ambient
import Budgets.First
import Batch.Singleton
import Vacancy.Consequence
import Parameters.Complete
import Actions.Full
import OrderJoin.Large
import Merge.Find
import Lean
import FromWord.Combined
import Structure.Combined

/-!
# Kernel verification of the training and the return to word length

The test replays all theorems of the training and the final comparison in a fresh
environment. It includes the complete backward dependency graph of the diameter
theorem, with explicit growth and series hypotheses.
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
    unless [`Formation, `Final, `Refine, `FromWord, `Residual, `Structure, `Merge, `OrderJoin, `Actions, `Parameters, `Vacancy, `Batch, `Budgets, `Maximal, `SmallAction, `InsideGrowth, `Copies, `Families, `Intersections, `PrimeCounts, `RegularCells, `SeePrime, `CoprimeOrbit, `Turn, `NoAbelian, `InnerClass, `ClassWalk, `Incidences, `Amplify, `OrbitPins].contains owner.getRoot do continue
    if info.isAxiom then throwError "Axiom found in {owner} at {n}"
    if let .thmInfo _ := info then
      claims := n :: claims
      modules := modules.insert owner
  unless claims.contains `Six.Relative.term_relative do throwError "Missing Six.Relative.term_relative"
  unless claims.contains `Six.Relative.costs do throwError "Missing Six.Relative.costs"
  unless claims.contains `Six.Relative.cheap do throwError "Missing Six.Relative.cheap"
  unless claims.contains `Six.Column.population do throwError "Missing Six.Column.population"
  unless claims.contains `Six.Column.amplify do throwError "Missing Six.Column.amplify"
  unless claims.contains `Ten.Passage.Chain.Short.reduce5 do throwError "Missing Ten.Passage.Chain.Short.reduce5"
  unless claims.contains `Six.CostTrain.checkedAll do throwError "Missing Six.CostTrain.checkedAll"
  unless claims.contains `Ten.Passage.Chain.Short.fullTest do throwError "Missing Ten.Passage.Chain.Short.fullTest"
  unless claims.contains `Six.WordProgress.nextFast do throwError "Missing Six.WordProgress.nextFast"
  unless claims.contains `Ten.Passage.Chain.Short.payOrImprove do throwError "Missing Short.payOrImprove"
  unless claims.contains `Ten.Passage.Chain.Short.paidStart do throwError "Missing Short.paidStart"
  unless claims.contains `Ten.Passage.Chain.Short.retune do throwError "Missing Short.retune"
  unless claims.contains `FromSeed.diameter do throwError "Missing FromSeed.diameter"
  unless claims.contains `Ten.Passage.Chain.Residual.arrange do throwError "Missing Residual.arrange"
  unless claims.contains `Ten.Passage.Chain.Residual.delayed do throwError "Missing Residual.delayed"
  unless claims.contains `Ten.Passage.Chain.Residual.afterFixed do throwError "Missing Residual.afterFixed"
  unless claims.contains `Ten.Passage.Chain.Residual.innerBound do throwError "Missing Residual.innerBound"
  unless claims.contains `ShortCycles.diameter do throwError "Missing ShortCycles.diameter"
  unless claims.contains `ShortCycles.obstruction do throwError "Missing ShortCycles.obstruction"
  unless claims.contains `ShortCycles.remaining do throwError "Missing ShortCycles.remaining"
  unless claims.contains `WeightedTree.Setting.find do throwError "Missing WeightedTree.Setting.find"
  unless claims.contains `WeightedTree.Rules.finish do throwError "Missing WeightedTree.Rules.finish"
  unless claims.contains `TwoReadings.twoSided do throwError "Missing TwoReadings.twoSided"
  unless claims.contains `TwoReadings.many do throwError "Missing TwoReadings.many"
  unless claims.contains `TwoReadings.internal do throwError "Missing TwoReadings.internal"
  unless claims.contains `TwoReadings.pack do throwError "Missing TwoReadings.pack"
  unless claims.contains `TwoReadings.order do throwError "Missing TwoReadings.order"
  unless claims.contains `TwoReadings.lift_order do throwError "Missing TwoReadings.lift_order"
  unless claims.contains `JoinActions.compare do throwError "Missing JoinActions.compare"
  unless claims.contains `JoinActions.stage do throwError "Missing JoinActions.stage"
  unless claims.contains `JoinActions.transport do throwError "Missing JoinActions.transport"
  unless claims.contains `JoinActions.join do throwError "Missing JoinActions.join"
  unless claims.contains `JoinActions.join_full do throwError "Missing JoinActions.join_full"
  unless claims.contains `JoinScale.assemble do throwError "Missing JoinScale.assemble"
  unless claims.contains `JoinScale.obstruction do throwError "Missing JoinScale.obstruction"
  unless claims.contains `Vacancy.dense do throwError "Missing Vacancy.dense"
  unless claims.contains `Vacancy.sparse do throwError "Missing Vacancy.sparse"
  unless claims.contains `Vacancy.transfer do throwError "Missing Vacancy.transfer"
  unless claims.contains `Vacancy.refinement do throwError "Missing Vacancy.refinement"
  unless claims.contains `Vacancy.situated do throwError "Missing Vacancy.situated"
  unless claims.contains `Pinned.Plan.produce do throwError "Missing Pinned.Plan.produce"
  unless claims.contains `Pinned.Plan.singleton do throwError "Missing Pinned.Plan.singleton"
  unless claims.contains `BatchCost.blocks do throwError "Missing BatchCost.blocks"
  unless claims.contains `BatchCost.initial do throwError "Missing BatchCost.initial"
  unless claims.contains `BatchCost.start do throwError "Missing BatchCost.start"
  unless claims.contains `SparseAction.class_two do throwError "Missing SparseAction.class_two"
  unless claims.contains `SparseAction.ambient do throwError "Missing SparseAction.ambient"
  unless claims.contains `SparseAction.Bounds.intersection do throwError "Missing SparseAction.Bounds.intersection"
  unless claims.contains `SparseAction.fixity do throwError "Missing SparseAction.fixity"
  unless claims.contains `SparseAction.estimate do throwError "Missing SparseAction.estimate"
  unless claims.contains `SparseAction.Station.take do throwError "Missing SparseAction.Station.take"
  unless claims.contains `SparseAction.advance do throwError "Missing SparseAction.advance"
  unless claims.contains `SeriesCost.forced do throwError "Missing SeriesCost.forced"
  unless claims.contains `SeriesCost.alternative do throwError "Missing SeriesCost.alternative"
  unless claims.contains `SeriesCost.cost do throwError "Missing SeriesCost.cost"
  unless claims.contains `Vacancy.refinement10 do throwError "Missing Vacancy.refinement10"
  unless claims.contains `JoinScale.assemble10 do throwError "Missing JoinScale.assemble10"
  unless claims.contains `Copies.prepare do throwError "Missing Copies.prepare"
  unless claims.contains `Copies.first do throwError "Missing Copies.first"
  unless claims.contains `Copies.Across.select do throwError "Missing Copies.Across.select"
  unless claims.contains `Copies.Sample.order do throwError "Missing Copies.Sample.order"
  unless claims.contains `Families.exclude do throwError "Missing Families.exclude"
  unless claims.contains `Families.Scheme.finish do throwError "Missing Families.Scheme.finish"
  unless claims.contains `Families.multiplicity do throwError "Missing Families.multiplicity"
  unless claims.contains `Families.first do throwError "Missing Families.first"
  unless claims.contains `Intersections.basis do throwError "Missing Intersections.basis"
  unless claims.contains `Intersections.restart do throwError "Missing Intersections.restart"
  unless claims.contains `Intersections.four do throwError "Missing Intersections.four"
  unless claims.contains `Intersections.required do throwError "Missing Intersections.required"
  unless claims.contains `PrimeCounts.fixed_part do throwError "Missing PrimeCounts.fixed_part"
  unless claims.contains `PrimeCounts.impossible do throwError "Missing PrimeCounts.impossible"
  unless claims.contains `PrimeCounts.Profile.expand do throwError "Missing PrimeCounts.Profile.expand"
  unless claims.contains `RegularCells.cell_fixed do throwError "Missing RegularCells.cell_fixed"
  unless claims.contains `RegularCells.profile do throwError "Missing RegularCells.profile"
  unless claims.contains `RegularCells.forced do throwError "Missing RegularCells.forced"
  unless claims.contains `SeePrime.Series.hit do throwError "Missing SeePrime.Series.hit"
  unless claims.contains `SeePrime.detect do throwError "Missing SeePrime.detect"
  unless claims.contains `SeePrime.order do throwError "Missing SeePrime.order"
  unless claims.contains `SeePrime.required do throwError "Missing SeePrime.required"
  unless claims.contains `CoprimeOrbit.class_bound do throwError "Missing CoprimeOrbit.class_bound"
  unless claims.contains `CoprimeOrbit.Profile.observe do throwError "Missing CoprimeOrbit.Profile.observe"
  unless claims.contains `CoprimeOrbit.Profile.sections do throwError "Missing CoprimeOrbit.Profile.sections"
  unless claims.contains `Turn.Place.choose do throwError "Missing Turn.Place.choose"
  unless claims.contains `Turn.descend do throwError "Missing Turn.descend"
  unless claims.contains `Turn.normalizer_bound do throwError "Missing Turn.normalizer_bound"
  unless claims.contains `NoAbelian.inexpensive do throwError "Missing NoAbelian.inexpensive"
  unless claims.contains `NoAbelian.lone do throwError "Missing NoAbelian.lone"
  unless claims.contains `NoAbelian.Strict.abelian do throwError "Missing NoAbelian.Strict.abelian"
  unless claims.contains `NoAbelian.Strict.common do throwError "Missing NoAbelian.Strict.common"
  unless claims.contains `NoAbelian.required do throwError "Missing NoAbelian.required"
  unless claims.contains `InnerClass.rich do throwError "Missing InnerClass.rich"
  unless claims.contains `InnerClass.marked do throwError "Missing InnerClass.marked"
  unless claims.contains `ClassWalk.tests do throwError "Missing ClassWalk.tests"
  unless claims.contains `ClassWalk.small do throwError "Missing ClassWalk.small"
  unless claims.contains `ClassWalk.realize do throwError "Missing ClassWalk.realize"
  unless claims.contains `Incidences.main do throwError "Missing Incidences.main"
  unless claims.contains `Incidences.Sources.lower do throwError "Missing Incidences.Sources.lower"
  unless claims.contains `Incidences.upper do throwError "Missing Incidences.upper"
  unless claims.contains `Amplify.prepare do throwError "Missing Amplify.prepare"
  unless claims.contains `SparseAction.cross_order do throwError "Missing SparseAction.cross_order"
  unless claims.contains `OrbitPins.excluded do throwError "Missing OrbitPins.excluded"
  unless claims.contains `OrbitPins.eventually_small do throwError "Missing OrbitPins.eventually_small"
  unless claims.contains `sub_five_of_growth do throwError "Missing sub_five_of_growth"
  unless claims.contains `Six.MomentMask.prior_mixes do throwError "Missing Six.MomentMask.prior_mixes"
  unless claims.contains `Six.AmplifyLength.weighted do throwError "Missing Six.AmplifyLength.weighted"
  unless claims.contains `Six.Training.driving do throwError "Missing Six.Training.driving"
  unless claims.contains `Six.Training.restore do throwError "Missing Six.Training.restore"
  unless claims.contains `Six.Training.amplify do throwError "Missing Six.Training.amplify"
  unless claims.contains `Ten.Passage.Chain.Short.reduce0 do throwError "Missing Ten.Passage.Chain.Short.reduce0"
  unless claims.contains `Ten.Passage.Chain.Short.reduce3 do throwError "Missing Ten.Passage.Chain.Short.reduce3"
  if modules.size < 304 then throwError "Missing training modules, found {modules.size}"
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
  IO.println "The Lean kernel replayed the training and diameter proofs in an empty environment."

