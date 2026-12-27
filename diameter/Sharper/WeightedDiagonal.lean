import Resample

/-!
# Diagonal mass under weighted resampling

Each occupied fibre contributes at most the largest atom of the source law.
-/

noncomputable section

open Finset
namespace Diameter250.Faster.Independent.WeightedDiagonal

variable {W V : Type*}

theorem diagonal_support (μ : Law W) (f : W → V) (m : ℝ) (bound : ∀ w, μ.mass w ≤ m) :
    (Resample.joint μ f).pr (fun z => z.1 = z.2) ≤ (μ.map f).support.card * m := by
  rw [Resample.diagonal]
  calc
    _ ≤ (μ.map f).ex (fun v => m / (μ.map f).mass v) := by
      rw [Law.ex_map]
      exact μ.ex_mono fun w =>
        div_le_div_of_nonneg_right (bound w) ((μ.map f).mass_nonneg (f w))
    _ = ∑ _v ∈ (μ.map f).support, m := by
      rw [Law.ex_eq_sum_support]
      exact sum_congr rfl fun v hv => mul_div_cancel₀ _ (Law.mem_support.mp hv)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem diagonal (μ : Law W) (f : W → V) [Fintype V] (m : ℝ) (bound : ∀ w, μ.mass w ≤ m) :
    (Resample.joint μ f).pr (fun z => z.1 = z.2) ≤ Fintype.card V * m := by
  obtain ⟨w, _⟩ := μ.support_nonempty
  exact (diagonal_support μ f m bound).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
      ((μ.mass_nonneg w).trans (bound w)))


end Diameter250.Faster.Independent.WeightedDiagonal
