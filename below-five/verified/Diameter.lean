import PowerGap.UniformAssemble
import Reduction.Balls
import FromWord.Combined
import Structure.Combined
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

/-!
# The input on word growth

This module obtains the finite simple group estimate from the public
PowerGap certificates at 15/4 and 3.999. The definition below deliberately describes
the conclusion using lists, so it does not depend on an alphabet convention.
-/
open Real Vtlean.NonVN Vtlean.FiniteSimple
noncomputable section
namespace DirectGrowth

def inWords {G : Type} [Group G] (A : Finset G) (R : ℝ) (g : G) :=
  ∃ w : List G, (∀ a ∈ w, a ∈ A ∨ a⁻¹ ∈ A) ∧ (w.length:ℝ) ≤ R ∧ w.prod = g

def WordGrowth : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 5 ≤ n → ∀ A : Finset (alternatingGroup (Fin n)),
    Subgroup.closure (A : Set (alternatingGroup (Fin n))) = ⊤ →
    ∀ R : ℝ, 1 ≤ R → (∃ g, ¬inWords A R g) →
      ∃ Z : Finset (alternatingGroup (Fin n)), c*log R^(3.75:ℝ) ≤ log (Z.card:ℝ) ∧
        ∀ g ∈ Z, inWords A R g

theorem sameBall {G : Type} [Group G] (A : Finset G) (R : ℝ) :
    BGT.Gap.Power.ball A R = ball A R := rfl

theorem fromPower : WordGrowth := by
  obtain ⟨_,_,_,_,all⟩ := Growth.Uniform.common_below_four.{0}
    (α:=3.999) (by norm_num) (by norm_num)
  have c := (all 3.75 (by norm_num) (by norm_num)).1
  refine ⟨_,c.positive,?_⟩
  intro n hn A gen R hr outside
  let _ : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (α:=Fin n) (by rw [Nat.card_fin]; omega)
  have na : ¬ IsMulCommutative (alternatingGroup (Fin n)) := by
    intro h
    exact bot_ne_top ((alternatingGroup.center_eq_bot
      (α:=Fin n) (by rw [Nat.card_fin]; omega)).symm.trans (Subgroup.center_eq_top_iff.mpr h))
  have pos : 0 ≤ R := zero_le_one.trans hr
  have far : R ≤ ((SimpleGraph.mulCayley (A:Set (alternatingGroup (Fin n)))).diam:ℝ) := by
    obtain ⟨x,hx⟩ := outside
    exact le_of_not_gt fun close => hx ((mem_ball_iff pos).mp ((diam_le_iff gen pos).mp close.le x))
  have h := c.simple A gen na R hr far
  rw [sameBall] at h
  exact ⟨ball A R,h.le,fun _ hg => (mem_ball_iff pos).mp hg⟩

theorem wordInput : Ten.Passage.Chain.WordGrowth := fromPower


theorem strongInput : ShortNormal.StrongGrowth := by
  obtain ⟨c,_,hc,_,all⟩ := Growth.Uniform.common_below_four.{0}
    (α:=3.999) (by norm_num) (by norm_num)
  have cert := (all 3.999 (by norm_num) le_rfl).1
  refine ⟨c,hc,?_⟩
  intro n hn A gen R hr far
  let _ : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (α:=Fin n) (by rw [Nat.card_fin]; omega)
  have na : ¬ IsMulCommutative (alternatingGroup (Fin n)) := by
    intro h
    exact bot_ne_top ((alternatingGroup.center_eq_bot
      (α:=Fin n) (by rw [Nat.card_fin]; omega)).symm.trans (Subgroup.center_eq_top_iff.mpr h))
  have h := cert.simple A gen na R hr far
  rw [sameBall] at h
  exact h.le

#print axioms strongInput

end DirectGrowth
end

theorem diameter_with_short_word :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ →
      (∃ w : List (alternatingGroup (Fin n)), (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
        (w.length:ℝ) ≤ (n:ℝ)^(0.100:ℝ) ∧ n < orderOf w.prod) →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧
        ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length:ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧ w.prod = g :=
  FromSeed.diameter DirectGrowth.wordInput

#print axioms diameter_with_short_word
/-- The first condition is an order test. The second counts all letters in
proper cycles. The third counts letters in cycles whose lengths are neither
the order nor half of it. Either kind of excess also gives a sub-five bound. -/
theorem diameter_with_cycle_witness :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ → ShortCycles.Witness S →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧
        ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length:ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧ w.prod = g :=
  ShortCycles.diameter DirectGrowth.wordInput

open Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain in
theorem consequences_of_large_diameter :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley S).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, ShortCycles.Counterexample S ξ :=
  ShortCycles.obstruction DirectGrowth.wordInput

#print axioms diameter_with_cycle_witness
#print axioms consequences_of_large_diameter

open Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain in
theorem structural_consequences :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley S).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, ShortCycles.Remaining S ξ :=
  ShortCycles.remaining DirectGrowth.wordInput DirectGrowth.strongInput

#print axioms structural_consequences

#print axioms WeightedTree.Setting.find

#print axioms TwoReadings.order
#print axioms TwoReadings.lift_order

#print axioms JoinActions.compare
#print axioms JoinActions.stage
#print axioms JoinActions.join_full

#print axioms JoinScale.assemble
#print axioms JoinScale.obstruction

open Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain in
theorem refinement_consequences (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley S).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, ShortCycles.Remaining S ξ ∧
        Vacancy.Uniform (FromSeed.motion ξ) r :=
  Vacancy.situated DirectGrowth.wordInput DirectGrowth.strongInput r

#print axioms Vacancy.dense
#print axioms Vacancy.refinement
#print axioms refinement_consequences

#print axioms Pinned.Plan.produce
#print axioms Pinned.Plan.singleton

open Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain in
theorem first_failure :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley S).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, BatchCost.Initial S ξ :=
  BatchCost.initial DirectGrowth.wordInput DirectGrowth.strongInput

#print axioms BatchCost.blocks
#print axioms first_failure

#print axioms SparseAction.class_two
#print axioms SparseAction.ambient
#print axioms SparseAction.Bounds.intersection

#print axioms SparseAction.fixity

noncomputable section
namespace DirectGrowth
open BGT.Gap.Power

theorem chain {G : Type} [Group G] {H : Subgroup G} {B : Finset G}
    (a : SeriesAt B H) : SeriesCost.Chain B H := by
  induction a with
  | start => exact .start
  | step _ sub _ witness ih => exact ih.step sub witness

theorem seriesInput : SeriesCost.Input.{0} := by
  obtain ⟨c,_,hc,_,all⟩ := Growth.Uniform.common_below_four.{0}
    (α:=3.999) (by norm_num) (by norm_num)
  have cert := (all 3.999 (by norm_num) le_rfl).1
  refine ⟨c,hc,?_⟩
  intro G _ _ A gen R high small
  exact chain (cert.series A gen R high small)

end DirectGrowth
end

#print axioms DirectGrowth.seriesInput
#print axioms Vacancy.refinement10
#print axioms SeriesCost.forced

open Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
  ShortNormal FromSeed BatchCost Copies in
theorem repeated_actions :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Remaining W ξ → (∀ u ∈ U, u⁻¹ ∈ U) →
      (∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
      ∀ a b, Pair U a b → (motion ξ).dist a ≤ (n:ℝ)^(1.072:ℝ) →
      (n:ℝ)^(0.999:ℝ) < ((heavy (span U a) (span U b) (target n 0.304)).card:ℝ) →
      ∃ X, Prepared (span U a) (span U b) (motion ξ) 1.073 0.57 0.304 X :=
  Copies.first DirectGrowth.seriesInput

#print axioms Copies.Across.select
#print axioms Copies.Sample.order
#print axioms repeated_actions

#print axioms Families.Scheme.finish
#print axioms Families.multiplicity

open Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
  ShortNormal FromSeed BatchCost Copies in
theorem multiplicity_bound :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k},
      ShortCycles.Remaining W ξ → (∀ u ∈ U, u⁻¹ ∈ U) →
      (∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ)) →
      ∀ a b, Pair U a b → (motion ξ).dist a ≤ (n:ℝ)^(1.072:ℝ) →
      Families.Light U a b 0.304 :=
  Families.first DirectGrowth.seriesInput


#print axioms multiplicity_bound

open Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain FromSeed in
theorem fourth_restart :
    ∀ᶠ n : ℕ in atTop, ∀ W : Set (A n), Subgroup.closure W = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley W).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, BatchCost.Initial W ξ ∧
        ∃ X U a b, Intersections.Output (motion ξ) X U a b :=
  Intersections.required DirectGrowth.wordInput DirectGrowth.strongInput DirectGrowth.seriesInput

#print axioms Intersections.basis
#print axioms Intersections.four
#print axioms fourth_restart

#print axioms PrimeCounts.fixed_part
#print axioms PrimeCounts.impossible
#print axioms PrimeCounts.Profile.expand

#print axioms RegularCells.cell_fixed
#print axioms RegularCells.profile
#print axioms RegularCells.forced

noncomputable section
namespace DirectGrowth
open BGT.Gap.Power

theorem normalSeries {G : Type} [Group G] {H : Subgroup G} {B : Finset G}
    (a : SeriesAt B H) : SeePrime.Series B H := by
  induction a with
  | start => exact .start
  | step _ sub norm witness ih => exact ih.step sub norm witness

theorem normalInput : SeePrime.Input.{0} := by
  obtain ⟨c,_,hc,_,all⟩ := Growth.Uniform.common_below_four.{0}
    (α:=3.999) (by norm_num) (by norm_num)
  have cert := (all 3.999 (by norm_num) le_rfl).1
  refine ⟨c,hc,?_⟩
  intro G _ _ A gen R high small
  exact normalSeries (cert.series A gen R high small)

end DirectGrowth
end

#print axioms DirectGrowth.normalInput

#print axioms SeePrime.Series.hit
#print axioms SeePrime.detect
#print axioms SeePrime.order

open Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain FromSeed ShortNormal in
theorem extended_orders :
    ∀ᶠ n : ℕ in atTop, ∀ W : Set (A n), Subgroup.closure W = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley W).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, BatchCost.Initial W ξ ∧
        ∃ X U a b, Intersections.Output (motion ξ) X U a b ∧
          SeePrime.Limited (motion ξ) (span U a) ∧ SeePrime.Limited (motion ξ) (span U b) :=
  SeePrime.required DirectGrowth.wordInput DirectGrowth.strongInput DirectGrowth.normalInput

#print axioms extended_orders

#print axioms CoprimeOrbit.certificate
#print axioms CoprimeOrbit.class_bound
#print axioms CoprimeOrbit.Profile.observe
#print axioms CoprimeOrbit.Profile.sections

#print axioms Turn.Place.choose
#print axioms Turn.descend
#print axioms Turn.normalizer_bound

#print axioms NoAbelian.inexpensive
#print axioms NoAbelian.lone
#print axioms NoAbelian.Strict.abelian
#print axioms NoAbelian.Strict.common
#print axioms NoAbelian.required

open Filter Babai.Alt Vtlean.NonVN Diameter250 Ten.Test Ten.Passage.Chain FromSeed ShortNormal in
theorem abelian_obstruction :
    ∀ᶠ n : ℕ in atTop, ∀ W : Set (A n), Subgroup.closure W = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley W).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, BatchCost.Initial W ξ ∧
        ∃ X U a b, NoAbelian.Restrictions (motion ξ) X U a b :=
  NoAbelian.required DirectGrowth.wordInput DirectGrowth.strongInput DirectGrowth.normalInput

#print axioms abelian_obstruction

#print axioms InnerClass.rich
#print axioms InnerClass.marked

#print axioms ClassWalk.tests

#print axioms Incidences.main

#print axioms Amplify.prepare

open Filter in
/-- Uniform eventual estimate with coefficient one. -/
theorem alternating_diameter_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ → ((SimpleGraph.mulCayley S).diam:ℝ) ≤ (n:ℝ)^(4.798:ℝ) :=
  OrbitPins.eventually_small DirectGrowth.wordInput DirectGrowth.strongInput DirectGrowth.normalInput

/-- One absolute constant for the diameter and word bounds over all degrees
and generating sets, with all growth and series inputs discharged. -/
theorem alternating_diameter :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧
        ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length:ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧ w.prod = g :=
  sub_five_of_growth DirectGrowth.wordInput DirectGrowth.strongInput DirectGrowth.normalInput

#print axioms alternating_diameter_eventually
#print axioms alternating_diameter

#print axioms Ten.Passage.Chain.Residual.arrange
#print axioms Ten.Passage.Chain.Residual.delayed
#print axioms Ten.Passage.Chain.Residual.afterFixed
#print axioms Ten.Passage.Chain.Residual.innerBound
#print axioms Ten.Passage.Chain.Short.payOrImprove
#print axioms Ten.Passage.Chain.Short.paidStart
#print axioms Ten.Passage.Chain.Short.retune
#print axioms Six.CostTrain.checkedAll
#print axioms Ten.Passage.Chain.Short.fullTest
#print axioms Six.WordProgress.nextFast
#print axioms Six.MomentMask.prior_mixes
#print axioms Six.AmplifyLength.weighted
#print axioms Six.Training.driving
#print axioms Six.Training.restore
#print axioms Six.Training.amplify
#print axioms Ten.Passage.Chain.Short.reduce0
#print axioms Ten.Passage.Chain.Short.reduce3
#print axioms Six.Relative.term_relative
#print axioms Six.Relative.costs
#print axioms Six.Relative.cheap
#print axioms Six.Column.population
#print axioms Six.Column.amplify
#print axioms Ten.Passage.Chain.Short.reduce5
