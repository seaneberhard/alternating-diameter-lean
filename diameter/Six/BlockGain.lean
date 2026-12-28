import Six.BlockHarm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Lower bounds for the four block gains

The inequality at lines 2775–2778 of the paper uses the four rows of lines
2742–2749.  The trapezoidal bound for `1/x` controls the longer blocks.
On the two shorter blocks we evaluate only small rational sums.
-/

namespace Six.BlockGain

open Finset Six.BlockHarm

/-- The logarithm estimate from Shared/LinearAlgebra/Estimates.lean. -/
private theorem log_trapezoid {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - x⁻¹) / 2 :=
  (Real.self_le_sinh_iff.2 (Real.log_nonneg hx)).trans (Real.sinh_log (by linarith)).le

theorem gain_step_lower {x B : ℝ} (hx : 0 < x) (hB : 0 ≤ B) :
    Real.log (x + 1) - Real.log x - ((1 + B) / 2) * (1 / x - 1 / (x + 1)) ≤
      1 / (x + 1) - B / (2 * (x + 1) ^ 2) := by
  rw [← Real.log_div (by positivity) hx.ne']
  have h := log_trapezoid (x := (x + 1) / x) ((le_div_iff₀ hx).mpr (by linarith))
  refine le_trans (sub_le_sub_right h _) ?_
  rw [inv_div]
  field_simp
  linarith

theorem gain_lower {d M : ℕ} {B : ℝ} (hd : 0 < d) (hdM : d ≤ M) (hB : 0 ≤ B) :
    Real.log ((M : ℝ) / d) - ((1 + B) / 2) * (1 / (d : ℝ) - 1 / (M : ℝ)) ≤
      gain d M B := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  induction hdM with
  | refl => simp [div_self hd'.ne', gain]
  | @step i hdi ih =>
    have hi : 0 < (i : ℝ) := Nat.cast_pos.mpr (hd.trans_le hdi)
    rw [Real.log_div hi.ne' hd'.ne'] at ih
    rw [gain_succ hdi, Nat.cast_succ, Real.log_div (by positivity) hd'.ne']
    linarith only [ih, gain_step_lower hi hB]

theorem gain_third : Real.log 2 + 1.3295 ≤ gain 8 64 0.0631 := by
  have split : gain 8 64 0.0631 = gain 8 32 0.0631 + gain 32 64 0.0631 :=
    (sum_Ioc_consecutive _ (show 8 ≤ 32 by decide) (show 32 ≤ 64 by decide)).symm
  have first : (1.3379 : ℝ) ≤ gain 8 32 0.0631 := by
    unfold gain
    rw [show Ioc 8 32 = Ico 9 33 from rfl, sum_Ico_eq_sum_range]
    norm_num
  have last := gain_lower (d := 32) (M := 64) (B := 0.0631)
    (by decide) (by decide) (by norm_num)
  rw [split]
  norm_num at last
  linarith only [first, last]

theorem gain_fourth : (1.6863 : ℝ) ≤ gain 4 24 0.0696 := by
  unfold gain
  rw [show Ioc 4 24 = Ico 5 25 from rfl, sum_Ico_eq_sum_range]
  norm_num

end Six.BlockGain
