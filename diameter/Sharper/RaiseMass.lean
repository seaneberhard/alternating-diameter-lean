import StarBase

/-! Selecting a bounded excess of the squared array. -/
noncomputable section
namespace Diameter250.Faster.Independent.RaiseMass
open Core StarBase

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P] {X : Arr P n} {M T W : ℝ}

/-- Convert the counting sum over the output to the fully normalised mean. -/
theorem tail (X : Arr P n) (W : ℝ) :
    weight (ker X (W/n)) = avgF (fun z a => max 0 ((n:ℝ) * X z a ^ 2 - W)) := by
  unfold weight avgF
  apply Law.ex_congr
  intro z
  rw [sum_eq_card_mul_ex_unif, Fintype.card_fin, ← Law.ex_const_mul]
  apply Law.ex_congr
  intro a
  rw [ker, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_zero, mul_sub,
    ← mul_div_assoc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

theorem selected (hT : 0 < T) (hl : M ≤ weight (ker X (T/n)))
    (hu : weight (ker X (W/n)) ≤ M / 2) :
    M / 2 ≤ avgF (fun z a => min (max 0 ((n:ℝ)*X z a ^ 2 - T)) W) := by
  rw [tail] at hl hu
  refine le_trans (b := avgF (fun z a => max 0 ((n:ℝ)*X z a ^ 2 - T)) -
      avgF (fun z a => max 0 ((n:ℝ)*X z a ^ 2 - W))) (by linarith only [hl, hu]) ?_
  unfold avgF
  rw [← Law.ex_sub]
  apply Law.ex_mono
  intro z
  rw [← Law.ex_sub]
  apply Law.ex_mono
  intro a
  have h : 0 ≤ (n:ℝ) * X z a ^ 2 := by positivity
  refine le_min (sub_le_self _ (le_max_left _ _)) ?_
  rw [sub_le_iff_le_add]
  have hw := le_max_right (0:ℝ) ((n:ℝ) * X z a ^ 2 - W)
  exact max_le (by linarith only [hw, h]) (by linarith only [hw, hT])

theorem empty (hu : ∀ z a, (n:ℝ)*X z a ^ 2 ≤ W) : weight (ker X (W/n)) = 0 := by
  rw [tail]
  have h (z : Input P n) (a : Fin n) : max 0 ((n:ℝ) * X z a ^ 2 - W) = 0 :=
    max_eq_left (sub_nonpos.mpr (hu z a))
  simp only [avgF, h, Law.ex_const]

end Diameter250.Faster.Independent.RaiseMass
end
