import OpenCore

namespace Diameter250.Faster.Independent.CapCentre
open Finset Diameter250.Faster.Independent.Core

/-- The constant projection is bounded by the row energy cap times the
average support fraction. Only the output line of the cap is used. -/
theorem centre_support {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
    {D : ℝ} {X : Arr P n} (hX : ∀ z i, 0 ≤ X z i) (h : lines X D) :
    centre X ≤ D * (unif (Input P n)).ex
      (fun z => (unif (Fin n)).ex (fun i => if 0 < X z i then (1 : ℝ) else 0)) := by
  rw [centre, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun z => ?_
  rw [ex_unif, Fintype.card_fin, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  let b : Fin n → ℝ := fun i => if 0 < X z i then 1 else 0
  have hb (i : Fin n) : b i ^ 2 = b i := by
    by_cases hi : 0 < X z i <;> simp [b, hi]
  have hx (i : Fin n) : X z i * b i = X z i := by
    by_cases hi : 0 < X z i
    · simp [b, hi]
    · rw [le_antisymm (le_of_not_gt hi) (hX z i), zero_mul]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (X z) b
  have hn : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have bound := cs.trans (mul_le_mul_of_nonneg_right (h.1 z) hn)
  simp only [hx, hb] at bound
  exact bound


end Diameter250.Faster.Independent.CapCentre
