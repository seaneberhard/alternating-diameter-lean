import LazyDefect

noncomputable section
open Finset Real Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.MiniCost

/-- Normalizing a centred scalar test scales its entire displacement
profile by the reciprocal of the counting energy. -/
theorem normalize {n : ℕ} (f : Tuples n 2 → ℝ) (hc : Babai.centered f)
    (h : 0 < Babai.energy f) :
    ∃ g : Tuples n 2 → ℝ, Babai.centered g ∧ Babai.energy g = 1 ∧
      ∀ a : A n, Coord.dev f a = Babai.energy f * Coord.dev g a := by
  obtain ⟨hc', hu⟩ := Babai.Law.normalize f hc h
  refine ⟨_, hc', hu, fun a => ?_⟩
  have scale (c : ℝ) : Coord.dev (fun t => c * f t) a = c ^ 2 * Coord.dev f a := by
    simp only [Coord.dev, ← mul_sub, mul_pow, mul_sum]
  rw [scale, inv_pow, sq_sqrt h.le, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]


end Diameter250.Faster.Independent.MiniCost
end
