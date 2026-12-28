import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Short differences

Lines 1464–1472 of paper.tex use the same sum of squares twice. The estimate
for ordered pairs includes the diagonal, as required for the fibre bound.
-/

namespace Six.TracePair

open Finset

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable (x : ι → E)

theorem mean_sq_identity :
    ∑ i, ∑ j, ‖x i - x j‖ ^ 2 =
      2 * (Fintype.card ι : ℝ) * (∑ i, ‖x i‖ ^ 2) - 2 * ‖∑ i, x i‖ ^ 2 := by
  simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  ring

theorem mean_sq_le :
    ∑ i, ∑ j, ‖x i - x j‖ ^ 2 ≤ 2 * (Fintype.card ι : ℝ) * ∑ i, ‖x i‖ ^ 2 := by
  rw [mean_sq_identity]
  exact sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _))

theorem sum_sq_le {s : ℝ} (hx : ∀ i, ‖x i‖ ≤ s) :
    ∑ i, ∑ j, ‖x i - x j‖ ^ 2 ≤ 2 * (Fintype.card ι : ℝ) ^ 2 * s ^ 2 := by
  calc
    _ ≤ _ := mean_sq_le x
    _ ≤ 2 * (Fintype.card ι : ℝ) * ∑ _i : ι, s ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hx i) _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- At least the stated fraction of ordered pairs have short difference. -/
theorem many_pairs {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hx : ∀ i, ‖x i‖ ≤ s) :
    (1 - 2 / a ^ 2) * (Fintype.card ι : ℝ) ^ 2 ≤
      ((univ.filter fun p : ι × ι => ‖x p.1 - x p.2‖ ≤ a * s).card : ℝ) := by
  have hden : 0 < (a * s) ^ 2 := by positivity
  rw [← sum_boole]
  calc
    _ = (Fintype.card ι : ℝ) ^ 2 - (2 * (Fintype.card ι : ℝ) ^ 2 * s ^ 2) / (a * s) ^ 2 :=
      by field_simp
    _ ≤ (Fintype.card ι : ℝ) ^ 2 - (∑ i, ∑ j, ‖x i - x j‖ ^ 2) / (a * s) ^ 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_right (sum_sq_le x hx) hden.le) _
    _ = ∑ p : ι × ι, (1 - ‖x p.1 - x p.2‖ ^ 2 / (a * s) ^ 2) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
        mul_one, ← sum_div, Fintype.sum_prod_type, pow_two]
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      split
      · exact sub_le_self _ (div_nonneg (sq_nonneg _) hden.le)
      · rename_i hp
        exact sub_nonpos.mpr ((one_le_div hden).mpr
          (pow_le_pow_left₀ (by positivity) (not_le.mp hp).le _))

/-- Fixing one member of the fibre still gives many distinct differences. -/
theorem many_from_one [Nonempty ι] {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hx : ∀ i, ‖x i‖ ≤ s) :
    ∃ i : ι, (1 - 2 / a ^ 2) * (Fintype.card ι : ℝ) ≤
      ((univ.filter fun j : ι => ‖x i - x j‖ ≤ a * s).card : ℝ) := by
  have h : (∑ _i : ι, (1 - 2 / a ^ 2) * (Fintype.card ι : ℝ)) ≤
      ∑ i : ι, ((univ.filter fun j : ι => ‖x i - x j‖ ≤ a * s).card : ℝ) := by
    have h' := many_pairs x ha hs hx
    rw [← sum_boole, Fintype.sum_prod_type] at h'
    simp only [sum_boole] at h'
    rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm, ← pow_two]
    exact h'
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨i, hi⟩

end Six.TracePair
