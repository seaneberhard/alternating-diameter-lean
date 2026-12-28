import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The four multipliers from paper.tex 2741–2746, used also at lines 3244–3267.
Upper bounds use the tangent to log at 32, 4, 72/25 and 5/2 respectively. -/

namespace Six.BlockLog

open Real

private lemma tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + (x / a - 1) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  exact sub_le_iff_le_add'.mp h

theorem first : log 32.22 ≤ 3.472611 := by
  have h := tangent (x := 32.22) (a := 2^5) (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9]

theorem second : log 4.04 ≤ 1.396295 := by
  have h := tangent (x := 4.04) (a := 2^2) (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9]

theorem third : log 2.9 ≤ 1.064735 := by
  have h := tangent (x := 2.9) (a := 2^3 * 3^2 / 5^2) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]

theorem fourth : log 2.55 ≤ 0.936291 := by
  have h := tangent (x := 2.55) (a := 5 / 2) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  norm_num at h
  linarith only [h, Real.log_five_lt_d9, Real.log_two_gt_d9]

end Six.BlockLog
