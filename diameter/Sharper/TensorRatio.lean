import Coordinates
import Shared.LinearAlgebra.Binomial

/-!
For the tensor of a degree-`p+1` eigenvector, the clipping bound on distinct
faces is `2 / (n)ₚ`.  The birthday bound converts this into the counting
bound `4 / n^p` before multiplying the tensor entries by `√(n^p)`.
For the repeated grids, apply `grid_tail` after the union bound over the
`n²` ordered output pairs.
-/

open Filter Real Babai.Alt
namespace Diameter250.Faster.Independent.TensorRatio
open Diameter250.Faster.Independent.Core

/-- The conversion also holds for varying degrees with `p(p-1) ≤ n`. -/
theorem tuple_ratio_of_le {n p : ℕ} (hn : 0 < n)
    (hp : (p : ℝ) * ((p : ℝ) - 1) ≤ (n : ℝ)) :
    2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n : ℝ)^p := by
  rw [tuple_card]
  have half : (1 : ℝ) / 2 ≤ (n.descFactorial p : ℝ) / (n : ℝ)^p := by
    apply le_trans _ (Nat.one_sub_le_descFactorial_div_pow hn p)
    have frac : (p : ℝ) * ((p : ℝ) - 1) / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hp]
    linarith only [frac]
  rw [le_div_iff₀ (by positivity)] at half
  have pos : 0 < (n.descFactorial p : ℝ) := lt_of_lt_of_le (by positivity) half
  rw [div_le_div_iff₀ pos (by positivity)]
  linarith only [half]

theorem tuple_ratio (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 / (Fintype.card (Tuples n p) : ℝ) ≤ 4 / (n : ℝ)^p := by
  filter_upwards [eventually_ge_atTop (p^2 + 1)] with n hn
  apply tuple_ratio_of_le (by omega)
  have h : (p : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast (by omega : p^2 ≤ n)
  linarith only [h, Nat.cast_nonneg (α := ℝ) p]

/-- Eight log repetitions already suffice for the required failure probability. -/
theorem grid_tail_of_le {n K : ℕ} (hn : 2 ≤ n)
    (hK : 8 * log (n : ℝ) ≤ (K : ℝ)) :
    (n : ℝ)^2 * (1/2 : ℝ)^K ≤ 1/4 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n : ℝ) := by linarith only [hn']
  have power : (n : ℝ)^4 ≤ 2^K := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    have half : (1 : ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    linarith only [hK, mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) K)]
  rw [one_div (2 : ℝ), inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  apply le_trans _ power
  have hsq : (4 : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hn']
  linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (n : ℝ))]

theorem grid_tail :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^2 * (1/2 : ℝ)^⌈10 * log (n : ℝ)⌉₊ ≤ 1/4 := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply grid_tail_of_le hn
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  linarith only [log_nonneg h, Nat.le_ceil (10 * log (n : ℝ))]


end Diameter250.Faster.Independent.TensorRatio
