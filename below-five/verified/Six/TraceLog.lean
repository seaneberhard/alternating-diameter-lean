import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar inequalities for the common test vector, paper.tex lines 2088–2104.
The logarithm in the denominator cancels in the second part of (onetrace). -/

noncomputable section

namespace Six.TraceLog

open Real

/-- Twice the logarithmic threshold for the selected eigenvalues, divided by the power. -/
def scale (k N : ℕ) : ℝ := 4 * log (2 * (k : ℝ)) / N

variable {k N M : ℕ}

theorem log_pos_of_index (hk : 0 < k) : 0 < log (2 * (k : ℝ)) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact Real.log_pos (by linarith)

theorem scale_pos (hk : 0 < k) (hN : 0 < N) : 0 < scale k N := by
  have := log_pos_of_index hk
  unfold scale
  positivity

theorem scale_eq (k N : ℕ) : scale k N = 2 * log (4 * (k : ℝ)^2) / N := by
  rw [scale, show 4 * (k : ℝ)^2 = (2 * k)^2 by ring, Real.log_pow]
  push_cast
  ring

/-- An eigenvalue above the selected threshold has small displacement. -/
theorem initial (hk : 0 < k) (hN : 0 < N) {v : ℝ} (hv : 0 ≤ v)
    (h : 1 / (4 * (k : ℝ)^2) ≤ v ^ N) :
    2 * (1 - v) ≤ scale k N := by
  have hp : 0 < 1 / (4 * (k : ℝ)^2) := by positivity
  have hv' : 0 < v := by
    rcases hv.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_pow hN.ne'] at h
      exact (hp.not_ge h).elim
    · exact hpos
  have hlog := Real.log_le_log hp h
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow v] at hlog
  rw [scale_eq, le_div_iff₀ (by positivity : (0 : ℝ) < N)]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hv')
    (Nat.cast_nonneg (α := ℝ) N)]

/-- Taking the Mth root of the normalized spectral moment. -/
theorem root_bound (hk : 0 < k) (hM : 0 < M) {a : ℝ}
    (ha : a ^ M ≤ 1 / (2 * (k : ℝ))) :
    a ≤ (2 * (k : ℝ)) ^ (-(1 : ℝ) / M) := by
  have hM' : (0 : ℝ) < M := by positivity
  have hp : 0 < 2 * (k : ℝ) := by positivity
  rw [Real.rpow_def_of_pos hp]
  apply le_of_pow_le_pow_left₀ hM.ne' (Real.exp_pos _).le
  rw [← Real.exp_nat_mul, show (M : ℝ) * (log (2 * k) * (-1 / M)) = -log (2 * k) by
    field_simp, Real.exp_neg, Real.exp_log hp, ← one_div]
  exact ha

private theorem log_le_increment (hk : 0 < k) (hM : 0 < M) :
    log (2 * (k : ℝ)) ≤
      (M + log (2 * (k : ℝ))) * (1 - (2 * (k : ℝ)) ^ (-(1 : ℝ) / M)) := by
  have hM' : (0 : ℝ) < M := by positivity
  rw [Real.rpow_def_of_pos (by positivity : 0 < 2 * (k : ℝ)),
    show log (2 * (k : ℝ)) * (-1 / M) = -(log (2 * k) / M) by ring, Real.exp_neg]
  set L := log (2 * (k : ℝ))
  have aux : (M : ℝ) + L ≤ M * exp (L / M) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (L / M)) hM'.le
    rwa [mul_add, mul_div_cancel₀ _ hM'.ne', mul_one, add_comm L] at h
  have h := (mul_inv_le_iff₀ (Real.exp_pos (L / M))).mpr aux
  linarith

/-- Explicit power comparison, valid even when the testing power is small. -/
theorem power_bound (hk : 0 < k) (hN : 0 < N) (hM : 0 < M) {s : ℝ}
    (h : 2 * (1 - (2 * (k : ℝ)) ^ (-(1 : ℝ) / M)) ≤ scale k N * s^2) :
    (N : ℝ) ≤ 2 * s^2 * (M + log (2 * (k : ℝ))) := by
  have hp := log_pos_of_index hk
  have hN' : (0 : ℝ) < N := by positivity
  have h' : 2 * log (2 * (k : ℝ)) ≤
      (M + log (2 * (k : ℝ))) * (scale k N * s^2) := by
    have ha := mul_le_mul_of_nonneg_left h
      (show 0 ≤ M + log (2 * (k : ℝ)) by positivity)
    linarith [log_le_increment hk hM]
  rw [scale, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hN'] at h'
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem power_bound_six (hk : 0 < k) (hN : 0 < N) (hM : 0 < M) {s : ℝ}
    (h : 2 * (1 - (2 * (k : ℝ)) ^ (-(1 : ℝ) / M)) ≤ scale k N * s^2)
    (hsize : log (2 * (k : ℝ)) ≤ 2 * M) :
    (N : ℝ) ≤ 6 * s^2 * M := by
  have := power_bound hk hN hM h
  linarith [mul_le_mul_of_nonneg_left hsize (sq_nonneg s)]

end Six.TraceLog
