import MiniLift
import MiniCost

noncomputable section
open Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.MiniGap
open PowerBase

/-- A uniform lower bound on the expected displacement of centred unit tests
gives a gap for the lazy symmetric step, including when the centred space is zero. -/
theorem gap_of_unit {n : ℕ} {μ : Law (A n)} {d : ℝ}
    (h : ∀ f : Tuples n 2 → ℝ, Babai.centered f → Babai.energy f = 1 →
      d ≤ μ.ex (Coord.dev f)) :
    Gap (BuildWalk.step μ) (Tuples n 2) (d/4) := by
  intro f hf
  rcases (Babai.energy_nonneg f).eq_or_lt with he | he
  · rw [← he, mul_zero]
    exact D_nonneg _ _
  obtain ⟨g,hg,hu,scale⟩ := MiniCost.normalize f hf he
  rw [MiniLift.step_D, μ.ex_congr scale, μ.ex_const_mul, div_mul_eq_mul_div, mul_comm d]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h g hg hu) he.le) (by norm_num)

end Diameter250.Faster.Independent.MiniGap
end
