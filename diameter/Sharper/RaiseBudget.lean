import OpenCore

noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.RaiseBudget
open Core

/-- The same tolerance works for both relabellings independently of the shape
of the input array and the size of the alphabet. -/
theorem «change» {C δ : ℝ} (hc : 1 ≤ C) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n : ℕ} [NeZero n] {P : Type} [Fintype P]
      {X : Arr P n} {b V : Law (A n)}, b.ex (err X) + V.ex (err X) ≤ ε →
      2 * Real.sqrt (C * b.ex (err X)) ≤ δ ∧ 2 * Real.sqrt (C * V.ex (err X)) ≤ δ := by
  have hp : 0 < C := zero_lt_one.trans_le hc
  refine ⟨(δ / 2) ^ 2 / C, by positivity, ?_⟩
  intro n _ P _ X b V h
  have pos (μ : Law (A n)) : 0 ≤ μ.ex (err X) := by
    unfold err Core.dist
    exact μ.ex_nonneg _ fun _ => Law.ex_nonneg _ _ fun _ =>
      sum_nonneg fun _ _ => sq_nonneg _
  have bound (x : ℝ) (hx : x ≤ (δ / 2) ^ 2 / C) :
      2 * Real.sqrt (C * x) ≤ δ := by
    have hs : C * x ≤ (δ / 2) ^ 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp hx
    have hu := Real.sqrt_le_sqrt hs
    rw [Real.sqrt_sq (by positivity : 0 ≤ δ / 2)] at hu
    linarith only [hu]
  exact ⟨bound _ ((le_add_of_nonneg_right (pos V)).trans h),
    bound _ ((le_add_of_nonneg_left (pos b)).trans h)⟩

end Diameter250.Faster.Independent.RaiseBudget
end
