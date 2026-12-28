import Six.CycleCostDraw

/-!
# Size of the assignment and its exponential saving

Paper.tex, lines 154–168. The joint moment is of order
floor(λ/10) · floor(λ/20).
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleConcentration Six.CycleTrue Six.CycleSecond
open Six.CycleCostDraw
namespace Six.CycleCost

variable {n m q : ℕ}

lemma product_cost (sc : Scale n m) :
    40*log (n:ℝ) ≤ (quota n m:ℝ)*count n m := by
  have hn := sc.room
  have lp := hn.plus
  have low := large_rate sc
  have a : CycleTrue.rate n m / 20 ≤ (quota n m:ℝ) :=
    by unfold quota; linarith only [low,Nat.lt_floor_add_one (CycleTrue.rate n m/10)]
  have b : CycleTrue.rate n m / 40 ≤ (count n m:ℝ) :=
    by unfold count; linarith only [low,Nat.lt_floor_add_one (CycleTrue.rate n m/20)]
  have c : log (n:ℝ)^(2/3:ℝ) ≤ CycleTrue.rate n m :=
    (le_div_iff₀ hn.pos).mpr ((div_le_iff₀ sc.mp).mp (Nat.le_ceil _))
  have d : 32000 ≤ log (n:ℝ)^(1/3:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) lp.le (by norm_num)]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    linarith only [hn.long]
  have e := mul_le_mul_of_nonneg_right d lp.le
  have eq : log (n:ℝ)^(1/3:ℝ)*log (n:ℝ) = (log (n:ℝ)^(2/3:ℝ))^2 := by
    rw [← Real.rpow_add_one lp.ne',←Real.rpow_mul_natCast lp.le]
    norm_num
  rw [eq] at e
  linarith only [e,pow_le_pow_left₀ (by positivity) c 2,
    mul_le_mul a b (by linarith only [low]) (by positivity)]

lemma log_cost (sc : Scale n m) :
    log (2*CycleTrue.rate n m) ≤ (count n m:ℝ)/20 := by
  have low := large_rate sc
  have pos : 0 < CycleTrue.rate n m := by linarith only [low]
  have b : CycleTrue.rate n m / 40 ≤ (count n m:ℝ) := by
    unfold count
    linarith only [low,Nat.lt_floor_add_one (CycleTrue.rate n m/20)]
  have d : 10000 ≤ √(2*CycleTrue.rate n m) := Real.le_sqrt_of_sq_le (by linarith only [low])
  have smooth := Real.log_le_rpow_div (by positivity : 0 ≤ 2*CycleTrue.rate n m) (by norm_num : (0:ℝ) < 1/2)
  rw [←Real.sqrt_eq_rpow] at smooth
  have e := mul_le_mul_of_nonneg_right d (Real.sqrt_nonneg (2*CycleTrue.rate n m))
  rw [←sq,Real.sq_sqrt (by positivity)] at e
  linarith only [smooth,e,b,low]

lemma decay (sc : Scale n m) :
    2*(2*CycleTrue.rate n m)^(quota n m)*(9/10)^(quota n m*count n m) ≤ 1/(1000000000*(n:ℝ)) := by
  have hn := sc.room
  have np := hn.pos
  have pos : 0 < CycleTrue.rate n m := by linarith only [large_rate sc]
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,
    log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity),log_one,log_mul (by norm_num) np.ne']
  push_cast
  have x := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/10)
  linarith only [hn.long,product_cost sc,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000000000),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left (log_cost sc) (Nat.cast_nonneg (quota n m)),
    mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ (quota n m:ℝ)*count n m)]

end Six.CycleCost
end
