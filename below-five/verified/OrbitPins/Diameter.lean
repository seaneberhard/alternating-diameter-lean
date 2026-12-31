import OrbitPins.Contradiction

/-!
# Sub-five diameter with explicit inputs

The growth and series inputs are discharged by the growth project
in the direct assembly. The conclusion applies to every generating set.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual
open ShortNormal FromSeed WeightedTree Pinned BatchCost Copies Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace OrbitPins
variable {n k m : ℕ} {a b : A n} {p β δ z : ℝ} {d : Gauge (A n)} {H K : Subgroup (A n)}
    {X : Finset (Fin n)} {W U : Set (A n)} {ξ : SumSpace (A n) k}



theorem eventually_small (growth : WordGrowth) (strong : StrongGrowth) (series : SeePrime.Input.{0}) :
    ∀ᶠ n : ℕ in atTop, ∀ W : Set (A n), Subgroup.closure W = ⊤ →
      ((SimpleGraph.mulCayley W).diam:ℝ) ≤ (n:ℝ)^(4.798:ℝ) := by
  filter_upwards [NoAbelian.required growth strong series,excluded series.ordinary]
    with n necessary impossible
  intro W gen
  by_contra! large
  obtain ⟨k,ξ,base,X,U,a,b,out⟩ := necessary W gen large
  exact impossible base.1 out

theorem diameter (growth : WordGrowth) (strong : StrongGrowth) (series : SeePrime.Input.{0}) :
    Ten.Terminal.ProvedFor 4.798 :=
  Ten.Terminal.allSizes (by norm_num) (eventually_small growth strong series)

end OrbitPins
end

theorem sub_five_of_growth (growth : Ten.Passage.Chain.WordGrowth)
    (strong : ShortNormal.StrongGrowth) (series : SeePrime.Input.{0}) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧
        ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length:ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧ w.prod = g :=
  OrbitPins.diameter growth strong series

#print axioms OrbitPins.eventually_small
#print axioms sub_five_of_growth

