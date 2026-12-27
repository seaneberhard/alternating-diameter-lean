import LargeBall

/-! Numerical hypotheses of StartFive. Apply early at the selected grid point
in Section 6, or budget26 and budget47 at the two examples of Corollary 5.2.
The triple of exponents in StartFive is ordered by degree, radius and time. -/
noncomputable section
open Real
namespace Diameter250.Faster.Independent.ProfileBudget

/-- The cost is decreasing throughout the interval used by the grid. -/
theorem decreasing {x y : ℝ} (lo : 11/100 ≤ y) (le : y ≤ x) (hi : x ≤ 26/100) :
    2*(2+2*x+4/1000)+x+20073/10000*log (1/(x-3/10000)) ≤
    2*(2+2*y+4/1000)+y+20073/10000*log (1/(y-3/10000)) := by
  have hy : 0 < y-3/10000 := by linarith only [lo]
  have hx : 0 < x-3/10000 := by linarith only [hy,le]
  have slope : (y-3/10000)/(x-3/10000) ≤ 1-3*(x-y) := by
    rw [div_le_iff₀ hx]
    linarith only [mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ 1-3*(x-3/10000) by linarith only [hi])]
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  rw [one_div,one_div,log_inv,log_inv]
  linarith only [h,slope,le]

/-- Taking a fifth power puts the logarithm near the multiple 16 log 2. -/
theorem early_strict {x : ℝ} (lo : 11/100 ≤ x) (hi : x ≤ 26/100) :
    2*(2+2*x+4/1000)+x+20073/10000*log (1/(x-3/10000)) < 8995/1000 := by
  apply lt_of_le_of_lt (decreasing le_rfl lo hi)
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(11/100-3/10000))^5/2^16)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem early {x : ℝ} (lo : 11/100 ≤ x) (hi : x ≤ 26/100) :
    2*(2+2*x+4/1000)+x+20073/10000*log (1/(x-3/10000)) ≤ 89995/10000 := by
  exact (early_strict lo hi).le.trans (by norm_num)

theorem budget26 :
    2*(3004/1000:ℝ)+26/100+20073/10000*log (1/(2597/10000)) ≤ 89995/10000 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1/(2597/10000))/2^2)
  rw [log_div (by norm_num) (by norm_num),log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem budget47 :
    2*(3504/1000:ℝ)+47/100+20073/10000*log (1/(4697/10000)) ≤ 89995/10000 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1/(4697/10000))/2)
  rw [log_div (by norm_num) (by norm_num)] at h
  linarith only [h,Real.log_two_lt_d9]

end Diameter250.Faster.Independent.ProfileBudget
end
