import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Uniform concentration estimates for the independent training lists in
short-conjugates.tex, lines 1995–2011 and 3021–3056, with the parameters of
lines 3126–3149. After dividing by the number of samples, both variance
terms of PromoRetention.failed_count fit a single small error allowance.
-/

namespace Six.CostTrialConcentration

open Real

/-- The reclaim inequality forces the volume to be large compared with log n. -/
theorem scale {U V n : ℝ} {k : ℕ} (hL : 10^60 ≤ log n)
    (hk : (log n)^2 ≤ (k:ℝ)) (reclaim : 0.498*(k:ℝ)*log n ≤ U)
    (hu' : U ≤ 0.065*V) : 10^119*log n ≤ V := by
  have h₀ : 0 ≤ log n := by linarith only [hL]
  have hsize : ((10:ℝ)^60)^2 ≤ k :=
    (pow_le_pow_left₀ (by norm_num) hL 2).trans hk
  linarith only [mul_le_mul_of_nonneg_right hsize h₀, h₀, reclaim, hu']

/-- Bounds both the four narrow training losses and the wide probability
cost. The table has at most 23 tests in any column. -/
theorem concentration {U V n a : ℝ} {m l i : ℕ}
    (hL : 10^60 ≤ log n) (hu : 0 < U) (hu' : U ≤ 0.065*V)
    (hV : 10^119*log n ≤ V) (ha : 0.0069 ≤ a) (hm : m = ⌈U/(a*log n)⌉₊)
    (he : l ≤ m) (hi : i ≤ 23) :
    4 * (l:ℝ) * (2 * log n)^2 / (0.0001*V)^2 +
      (l:ℝ) * (2 * ((i:ℝ) * (2 * log n)))^2 / (0.0001*V)^2 ≤ (10:ℝ)^(-102:ℤ) := by
  have h₀ : 0 < log n := by linarith only [hL]
  have hv : 0 < V := by linarith only [hu, hu']
  have ha' : 0 < a := by linarith only [ha]
  have hl : (l:ℝ) * log n ≤ 10 * V := by
    have hc : (l:ℝ) ≤ U/(a*log n) + 1 := by
      apply (Nat.cast_le.mpr he).trans
      rw [hm]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hq : U/a ≤ 9.5 * V := by
      rw [div_le_iff₀ ha']
      linarith only [hu', hv, mul_le_mul_of_nonneg_left ha hv.le]
    have hprod := mul_le_mul_of_nonneg_right hc h₀.le
    rw [add_mul, one_mul, ← div_div, div_mul_cancel₀ _ h₀.ne'] at hprod
    linarith only [hprod, hq, hV, hv]
  have hi' : (i:ℝ)^2 ≤ 23^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg i) (by exact_mod_cast hi) _
  have hb := mul_le_mul_of_nonneg_right hi' (show 0 ≤ (l:ℝ)*(log n)^2 by positivity)
  rw [← add_div, div_le_iff₀ (by positivity)]
  norm_num
  linarith only [hb, mul_le_mul_of_nonneg_right hl h₀.le,
    mul_le_mul_of_nonneg_left hV hv.le, sq_nonneg V]

end Six.CostTrialConcentration
