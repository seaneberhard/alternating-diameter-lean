import SeePrime.Order

/-!
# Uniform order bounds on both normal subgroups
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace SeePrime
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit

def Limited (d : Gauge (A n)) (H : Subgroup (A n)) :=
  ∀ g ∈ H, d.dist g ≤ (n:ℝ)^(0.55:ℝ) → orderOf g ≤ n

theorem both (growth : Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
        {a b : A n} {X : Finset (Fin n)},
      ShortCycles.Remaining W ξ → Intersections.Output (motion ξ) X U a b →
      Limited (motion ξ) (span U a) ∧ Limited (motion ξ) (span U b) := by
  filter_upwards [order growth,BatchCost.sizes] with n price h
  intro k W U ξ a b X bad out
  have cheap : ∀ u ∈ U, (motion ξ).dist u ≤ (n:ℝ)^(0.0005:ℝ) :=
    fun _ hu => (out.outside hu).1.trans (rpow_le_rpow_of_exponent_le h.one (by norm_num))
  have pair := out.fail.orbits
  have swap : Pair U b a := ⟨fun _ u _ v => (pair.commute _ v _ u).symm,pair.second,pair.first⟩
  exact ⟨fun _ mem => price bad pair out.fail.memA cheap mem,
         fun _ mem => price bad swap out.fail.memB cheap mem⟩

theorem chain_of_series {G : Type*} [Group G] [Finite G] {H : Subgroup G} {B : Finset G}
    (h : Series B H) : SeriesCost.Chain B H := by
  induction h with
  | start => exact .start
  | step _ sub _ w ih => exact ih.step sub w

theorem Input.ordinary (input : Input.{0}) : SeriesCost.Input.{0} := by
  obtain ⟨c,pos,cert⟩ := input
  exact ⟨c,pos,fun A gen R hi lo => chain_of_series (cert A gen R hi lo)⟩

theorem required (growth : WordGrowth) (strong : StrongGrowth) (series : Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ W : Set (A n), Subgroup.closure W = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley W).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, BatchCost.Initial W ξ ∧
        ∃ X U a b, Intersections.Output (motion ξ) X U a b ∧
          Limited (motion ξ) (span U a) ∧ Limited (motion ξ) (span U b) := by
  filter_upwards [Intersections.required growth strong series.ordinary,both series] with n find bound
  intro W gen big
  obtain ⟨k,ξ,init,X,U,a,b,out⟩ := find W gen big
  exact ⟨k,ξ,init,X,U,a,b,out,bound init.1 out⟩

#print axioms both
#print axioms required
end SeePrime
end
