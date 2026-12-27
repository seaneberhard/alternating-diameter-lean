import PowerBase

noncomputable section
open Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.MiniLift
open BuildWalk PowerBase

/-- Symmetrising preserves the correlation of a function with itself.
The wait halves the Dirichlet form. -/
theorem step_D {n : ℕ} (μ : Law (A n)) (f : Tuples n 2 → ℝ) :
    D (BuildWalk.step μ) f = μ.ex (Coord.dev f) / 4 := by
  have idcorr : corr f f (1 : A n) = Babai.energy f := by
    simp only [corr, one_smul, Babai.energy, sq]
  have invcorr : (μ.ex fun h => corr f f h⁻¹) = μ.ex (corr f f) :=
    μ.ex_congr (corr_inv f f)
  have dev : μ.ex (Coord.dev f) = 2 * D μ f := PowerBase.displacement μ f
  rw [dev, D, step_ex, moving_ex, idcorr, invcorr, D]
  ring

end Diameter250.Faster.Independent.MiniLift
end
