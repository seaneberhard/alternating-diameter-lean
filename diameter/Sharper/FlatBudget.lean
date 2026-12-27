import LargeBall

/-! Apply finish to the price field of StartFive in the volume test at
radius n². The degree exponent is x - 3/1000000, the radius exponent
is 2 and the exponent for walk steps is 2*x + 12/1000000. -/
noncomputable section
open Real
namespace Diameter250.Faster.Independent.FlatBudget

theorem decreasing {x y : ℝ} (lo : 9070/100000 ≤ y) (le : y ≤ x) (hi : x ≤ 11/100) :
    4+2*x+12/1000000+20073/10000*log (1/(x-3/1000000)) ≤
    4+2*y+12/1000000+20073/10000*log (1/(y-3/1000000)) := by
  have hy : 0 < y-3/1000000 := by linarith only [lo]
  have hx : 0 < x-3/1000000 := by linarith only [hy,le]
  have slope : (y-3/1000000)/(x-3/1000000) ≤ 1-(x-y) := by
    rw [div_le_iff₀ hx]
    linarith only [mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ 1-(x-3/1000000) by linarith only [hi])]
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  rw [one_div,one_div,log_inv,log_inv]
  linarith only [h,slope,le]

/-- At the lower endpoint the thirteenth power of the logarithm's
argument is between 2^45 and 1.012 times 2^45. -/
theorem strict {x : ℝ} (lo : 9070/100000 ≤ x) (hi : x ≤ 11/100) :
    4+2*x+12/1000000+20073/10000*log (1/(x-3/1000000)) < 899941/100000 := by
  apply lt_of_le_of_lt (decreasing le_rfl lo hi)
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(9070/100000-3/1000000))^13/2^45)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem budget {x : ℝ} (lo : 9070/100000 ≤ x) (hi : x ≤ 11/100) :
    4+2*x+12/1000000+20073/10000*log (1/(x-3/1000000)) ≤ 89995/10000 := by
  exact (strict lo hi).le.trans (by norm_num)

theorem finish {x : ℝ} (lo : 9070/100000 ≤ x) (hi : x ≤ 11/100) :
    2*2+(2*x+12/1000000)+20073/10000*log (1/(x-3/1000000)) ≤ 89995/10000 := by
  linarith only [budget lo hi]

end Diameter250.Faster.Independent.FlatBudget
end
