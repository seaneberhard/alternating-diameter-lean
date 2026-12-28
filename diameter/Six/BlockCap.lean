import Six.BlockRound
import Six.BlockNext
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The four tuple-size caps

The strict bounds of paper.tex, lines 2741–2777 and 2810–2832, follow by
summing the midpoint estimate for the reciprocals. This avoids expanding
the 131072-term upper limit in the first row.
-/

namespace Six.BlockCap

open Real Six.BlockRound Six.BlockNext
noncomputable section

private theorem midpoint_step {x : ℝ} (hx : 0 ≤ x) :
    1 / (x + 1) ≤ log (x + 1 + 1/2) - log (x + 1/2) := by
  have hp : 0 < x + 1/2 := by positivity
  rw [← Real.log_div (by positivity) hp.ne',
    show (x + 1 + 1/2) / (x + 1/2) = 1 + 1 / (x + 1/2) by field_simp; ring]
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity))
  exact le_of_eq (by field_simp; ring)

theorem midpoint {u v : ℕ} (huv : u ≤ v) :
    H u v ≤ log (((v : ℝ) + 1/2) / ((u : ℝ) + 1/2)) := by
  rw [Real.log_div (by positivity) (by positivity)]
  unfold H
  induction huv with
  | refl => simp
  | @step j huj ih =>
    rw [Finset.sum_Ioc_succ_top huj, Nat.cast_succ]
    linarith only [ih, midpoint_step (Nat.cast_nonneg (α := ℝ) j)]

private theorem upper {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + (x / y - 1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith only [h]

private theorem lower {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    log y + 2 * (x/y - 1) / (x/y - 1 + 2) ≤ log x := by
  have h := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr ((one_le_div hy).mpr hyx))
  rw [show 1 + (x/y - 1) = x/y by ring,
    Real.log_div (hy.trans_le hyx).ne' hy.ne'] at h
  linarith only [h]

def harmUpper : Fin 4 → ℝ := ![6.92759, 2.75817, 2.02798, 1.694630]
def scaleLower : Fin 4 → ℝ := ![3.47258, 1.39624, 1.06471, 0.936092]

theorem harmonic_le (i : Fin 4) : H (d i) (M i) ≤ harmUpper i := by
  refine (midpoint (d_lt_M i).le).trans ?_
  fin_cases i <;> norm_num [M, d, harmUpper]
  · apply (upper (y := 2^10) (by norm_num) (by norm_num)).trans
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · apply (upper (y := 2^4) (by norm_num) (by norm_num)).trans
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · apply (upper (y := 2^3) (by norm_num) (by norm_num)).trans
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  · apply (upper (y := 3^3 / 5) (by norm_num) (by norm_num)).trans
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
    linarith only [Real.log_three_lt_d9, Real.log_five_gt_d9]

theorem log_S_lower (i : Fin 4) : scaleLower i ≤ log (S i) := by
  fin_cases i <;> norm_num [S, scaleLower]
  · refine le_trans ?_ (lower (y := 2^5) (by norm_num) (by norm_num))
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  · refine le_trans ?_ (lower (y := 2^2) (by norm_num) (by norm_num))
    rw [Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  · refine le_trans ?_ (lower (y := 2^3 * 3^2 / 5^2) (by norm_num) (by norm_num))
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  · refine le_trans ?_ (lower (y := 5 / 2) (by norm_num) (by norm_num))
    rw [Real.log_div (by norm_num) (by norm_num)]
    norm_num
    linarith only [Real.log_five_gt_d9, Real.log_two_lt_d9]

/-- The auxiliary tuples have a strict margin at every row of the table. -/
theorem auxiliary_cap (i : Fin 4) :
    Real.exp ((B i + 0.000003) * H (d i) (M i)) < nu i := by
  have hn : 1 ≤ nu i := by fin_cases i <;> norm_num [nu]
  apply (Real.lt_log_iff_exp_lt (zero_lt_one.trans_le hn)).mp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (harmonic_le i)
    (add_nonneg (B_pos i).le (by norm_num))) ?_
  refine lt_of_lt_of_le ?_ (lower zero_lt_one hn)
  fin_cases i <;> norm_num [B, harmUpper, nu]

/-- The multiplicative tuple-size cost of a full block fits the radius exponent. -/
theorem G_lt (i : Fin 4) :
    G (d i) (M i) (B i) < (S i) ^ (a i) := by
  refine lt_of_le_of_lt (G_le_exp _ _ (B_pos i).le) ?_
  rw [Real.rpow_def_of_pos (S_pos i), Real.exp_lt_exp]
  have ha : 0 ≤ a i := by fin_cases i <;> norm_num [a]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (harmonic_le i) (B_pos i).le) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (log_S_lower i) ha)
  fin_cases i <;> norm_num [B, harmUpper, a, scaleLower]

end
end Six.BlockCap
