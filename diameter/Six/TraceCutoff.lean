import Six.TraceChebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The radius of the Chebyshev truncation at the parameters of
paper.tex lines 2086 and 3228, including both ceiling operations. -/

namespace Six.TraceCutoff

open Six.TraceChebyshev Filter

/-- A sufficient finite bound on the logarithm for the final parameters. -/
theorem cutoff_lt {x : ℝ} (hx : 2 ≤ x) (hl : Real.log x ≤ 1 / 72 * x ^ (0.001 : ℝ)) :
    (cutoff ⌈x ^ (8.187 : ℝ)⌉₊ (x * Real.log x) : ℝ) * x ^ (1.626 : ℝ) <
      x ^ (6.22 : ℝ) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_nonneg hx1
  let N := ⌈x ^ (8.187 : ℝ)⌉₊
  have hN : (N : ℝ) ≤ 2 * x ^ (8.187 : ℝ) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ x ^ (8.187 : ℝ))
    have h1 := Real.self_le_rpow_of_one_le hx1 (by norm_num : (1 : ℝ) ≤ 8.187)
    unfold N
    linarith
  have hsq : (x ^ (4.594 : ℝ)) ^ 2 = x ^ (8.187 : ℝ) * x * x ^ (0.001 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add_one hx0.ne', ← Real.rpow_add hx0]
    norm_num
  have hbase : (N : ℝ) * (x * Real.log x) ≤ (x ^ (4.594 : ℝ) / 6) ^ 2 := by
    calc
      _ ≤ 2 * x ^ (8.187 : ℝ) * (x * (1 / 72 * x ^ (0.001 : ℝ))) :=
        mul_le_mul hN (mul_le_mul_of_nonneg_left hl hx0.le) (by positivity) (by positivity)
      _ = _ := by rw [div_pow, hsq]; ring
  have hs := Real.sqrt_le_iff.mpr ⟨by positivity, hbase⟩
  have hc : (cutoff N (x * Real.log x) : ℝ) < x ^ (4.594 : ℝ) := by
    unfold cutoff
    have h2 := Real.self_le_rpow_of_one_le hx1 (by norm_num : (1 : ℝ) ≤ 4.594)
    have hceil := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 3 * Real.sqrt ((N : ℝ) * (x * Real.log x)))
    linarith
  calc
    _ < x ^ (4.594 : ℝ) * x ^ (1.626 : ℝ) := mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hx0]; norm_num

/-- The loss from the two ceilings and the logarithm is absorbed by
the difference between 6.2195 and 6.22. -/
theorem eventually_cutoff : ∀ᶠ n : ℕ in atTop,
    (cutoff ⌈(n : ℝ) ^ (8.187 : ℝ)⌉₊ ((n : ℝ) * Real.log n) : ℝ) *
      (n : ℝ) ^ (1.626 : ℝ) < (n : ℝ) ^ (6.22 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.001)).bound
    (by norm_num : (0 : ℝ) < 1 / 72)
  have hsmall : ∀ᶠ x : ℝ in atTop,
      (cutoff ⌈x ^ (8.187 : ℝ)⌉₊ (x * Real.log x) : ℝ) * x ^ (1.626 : ℝ) <
        x ^ (6.22 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), h] with x hx hl
    apply cutoff_lt hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ x ^ (0.001 : ℝ))] at hl
    exact (le_abs_self _).trans hl
  exact tendsto_natCast_atTop_atTop.eventually hsmall

end Six.TraceCutoff
