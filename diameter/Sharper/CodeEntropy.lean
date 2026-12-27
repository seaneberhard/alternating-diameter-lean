import Five

namespace Diameter250.Faster.Independent.CodeEntropy

/-- The Hamming ball estimate after conditioning on at most a quarter
of the bits being predicted incorrectly. -/
theorem entropy (K : ℕ) (hK : 20 ≤ K) :
    (4 / 3 : ℝ) * (3 : ℝ) ^ (K / 4) * (2 / 3 : ℝ) ^ K ≤ Real.exp (-(K : ℝ) / 10) := by
  have cond : (4 / 3 : ℝ) ≤ (45 / 44 : ℝ) ^ K :=
    (show (4 / 3 : ℝ) ≤ (45 / 44 : ℝ) ^ 20 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) hK)
  have quarter : (3 : ℝ) ^ (K / 4) ≤ (33 / 25 : ℝ) ^ K := by
    refine (pow_le_pow_left₀ (by norm_num)
      (show (3 : ℝ) ≤ (33 / 25 : ℝ) ^ 4 by norm_num) (K / 4)).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have rate : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
    linarith only [Real.add_one_le_exp (-1 / 10)]
  calc
    _ ≤ (45 / 44 : ℝ) ^ K * (33 / 25 : ℝ) ^ K * (2 / 3 : ℝ) ^ K :=
      mul_le_mul_of_nonneg_right (mul_le_mul cond quarter (by positivity) (by positivity))
        (by positivity)
    _ = (9 / 10 : ℝ) ^ K := by
      rw [← mul_pow, ← mul_pow, show (45 / 44 : ℝ) * (33 / 25) * (2 / 3) = 9 / 10 by norm_num]
    _ ≤ Real.exp (-1 / 10) ^ K := pow_le_pow_left₀ (by norm_num) rate K
    _ = Real.exp (-(K : ℝ) / 10) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

end Diameter250.Faster.Independent.CodeEntropy
