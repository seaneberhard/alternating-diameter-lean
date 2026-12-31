import NoAbelian.Lone

/-!
# The two short normal closures and the abelian obstruction
-/
open Finset Equiv Real Filter WeightedTree Copies Intersections
open Ten.Reload Ten.Passage.Chain Ten.Passage.Chain.Residual
open Ten.Law Babai.Alt Vtlean.NonVN Diameter250 Ten.Test FromSeed ShortNormal
open scoped Classical
noncomputable section
namespace NoAbelian
variable {n k m p : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U W : Set (A n)} {ξ : SumSpace (A n) k}
local notation "Fix" => Ten.Passage.Reduce.fixed
local notation "O" => Ten.LocalBreak.orbit


structure Restrictions (d : Gauge (A n)) (X : Finset (Fin n)) (U : Set (A n))
    (a b : A n) : Prop extends Output d X U a b where
  first : Tight d (span U a)
  second : Tight d (span U b)
  cheap : Clear d U
  single : Strict d U

theorem restrict (growth : SeePrime.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {W U : Set (A n)} {ξ : SumSpace (A n) k}
        {a b : A n} {X : Finset (Fin n)},
      ShortCycles.Remaining W ξ → Output (motion ξ) X U a b →
      Restrictions (motion ξ) X U a b := by
  filter_upwards [lone growth,SeePrime.both growth,eliminate,tighten] with n one bound all small
  intro k W U ξ a b X bad out
  obtain ⟨l,r⟩ := bound bad out
  exact ⟨out,small bad out.fail.orbits.first.small l,small bad out.fail.orbits.second.small r,
    all bad out,one bad out⟩

theorem required (growth : WordGrowth) (strong : StrongGrowth) (series : SeePrime.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ W : Set (A n), Subgroup.closure W = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley W).diam:ℝ) →
      ∃ k, ∃ ξ : SumSpace (A n) k, BatchCost.Initial W ξ ∧
        ∃ X U a b, Restrictions (motion ξ) X U a b := by
  filter_upwards [Intersections.required growth strong series.ordinary,restrict series]
    with n find upgrade
  intro W gen big
  obtain ⟨k,ξ,init,X,U,a,b,out⟩ := find W gen big
  exact ⟨k,ξ,init,X,U,a,b,upgrade init.1 out⟩

#print axioms restrict
#print axioms required
end NoAbelian
end
