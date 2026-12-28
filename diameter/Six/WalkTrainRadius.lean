import Six.RouteCoset

/-! Training radii for the coset reading estimates, paper.tex lines
2246–2250 and 3107. The ratio bound 0.0272 retains the slack needed
in the squared radius inequality. -/

noncomputable section
namespace Six.WalkTrainRadius

open Six.RouteCoset

def K (i : ℕ) : ℝ := 4.86 * 1.434 ^ i - 2.445

theorem K_mono : Monotone K := by
  intro i j hij
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.434) hij)
    (by norm_num : (0 : ℝ) ≤ 4.86)) _

theorem K_low (i : ℕ) : 1 ≤ K i :=
  (show 1 ≤ K 0 by norm_num [K]).trans (K_mono (Nat.zero_le i))

theorem K_high {i : ℕ} (h : i ≤ 224) : K i ≤ 10 ^ 40 := by
  refine (K_mono h).trans ?_
  norm_num [K]

theorem K_growth (i d : ℕ) : 1.434 ^ d * K i ≤ K (i + d) := by
  unfold K
  rw [pow_add]
  linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.434) (n := d)]

variable {r : ℝ}

theorem pos (i : ℕ) (hr : 0 < r) : 0 < K i * r :=
  mul_pos (zero_lt_one.trans_le (K_low i)) hr

theorem ratio_tight (i : ℕ) (hr : 0 < r) :
    K i * r ≤ 0.0272 * (K (i + 10) * r) := by
  have hc : (1 : ℝ) ≤ 0.0272 * 1.434 ^ 10 := by norm_num
  have hi : 0 ≤ K i := zero_le_one.trans (K_low i)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  calc
    K i ≤ 0.0272 * 1.434 ^ 10 * K i := le_mul_of_one_le_left hi hc
    _ ≤ 0.0272 * K (i + 10) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (K_growth i 10) (by norm_num)

theorem ratio (i : ℕ) (hr : 0 < r) :
    K i * r ≤ 0.03 * (K (i + 10) * r) :=
  (ratio_tight i hr).trans (mul_le_mul_of_nonneg_right (by norm_num) (pos _ hr).le)

private theorem radius_tight {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s ≤ 0.0272 * t) : radiusSq s t 0.0004 ≤ (1.434 * t) ^ 2 := by
  unfold radiusSq
  linarith only [pow_le_pow_left₀ hs h 2, mul_le_mul_of_nonneg_right h ht, sq_nonneg t]

theorem shift (i : ℕ) (hr : 0 < r) :
    radiusSq (K i * r) (K (i + 10) * r) 0.0004 ≤ (K (i + 10 + 1) * r) ^ 2 := by
  refine (radius_tight (pos i hr).le (pos _ hr).le (ratio_tight i hr)).trans ?_
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pos _ hr).le) _ 2
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  simpa only [pow_one] using K_growth (i + 10) 1

theorem direct (i : ℕ) (hr : 0 < r) :
    radiusSq (K i * r) (K i * r) 0.01 ≤ (K (i + 5) * r) ^ 2 := by
  refine short_radius.trans ?_
  apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pos i hr).le) _ 2
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  refine le_trans ?_ (K_growth i 5)
  exact mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans (K_low i))

end Six.WalkTrainRadius
