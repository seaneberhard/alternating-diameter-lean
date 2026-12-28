import Six.CycleJoint

/-!
# Size of the assignment and its exponential saving

Paper.tex, lines 154–168. The joint moment is of order
floor(λ/10) · floor(λ/20).
-/

noncomputable section
open Real Finset Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleConcentration Six.CycleTrue Six.CycleSecond
namespace Six.CycleCostDraw

set_option maxHeartbeats 180000

variable {n m q : ℕ}

def count (n m : ℕ) := ⌊CycleTrue.rate n m / 20⌋₊

lemma draws (sc : Scale n m) :
    2*(quota n m*(count n m+1)) ≤ start n := by
  have hn := sc.room
  have hp := hn.plus
  have lo := large_rate sc
  have a : (quota n m:ℝ) ≤ 9*log (n:ℝ) := by
    have hi : (quota n m:ℝ) ≤ CycleTrue.rate n m / 10 := Nat.floor_le (by linarith only [lo])
    linarith only [lo,rate_upper sc,hi]
  have b : (count n m:ℝ)+1 ≤ 9*log (n:ℝ) := by
    have hi : (count n m:ℝ) ≤ CycleTrue.rate n m / 20 := Nat.floor_le (by linarith only [lo])
    linarith only [lo,rate_upper sc,hi]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  linarith only [mul_le_mul a b (by positivity) (by positivity),show (1000*log (n:ℝ))^2 ≤ (start n:ℝ) from Nat.le_ceil _,sq_nonneg (log (n:ℝ))]

lemma denominator (hn : Room n) (hk : 2*q ≤ start n) :
    ((99/100*(n:ℝ))^2)^q ≤ (n.descFactorial (2*q):ℝ) := by
  have gap : 100 * start n ≤ n := by
    have h := hn.power (x:=0) (y:=1) (by norm_num)
    rw [rpow_zero,rpow_one,mul_one] at h
    have low : 100 ≤ log (n:ℝ)^5 :=
      (by linarith only [hn.long] : 100 ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide : (5:ℕ) ≠ 0))
    have e := mul_le_mul low hn.toLarge.start_le (Nat.cast_nonneg _) (by positivity)
    rw [←pow_add] at e
    exact_mod_cast e.trans h
  have low : 99*(n:ℝ) ≤ 100*((n+1-2*q:ℕ):ℝ) :=
    by exact_mod_cast (show 99*n ≤ 100*(n+1-2*q) by omega)
  rw [←pow_mul]
  apply le_trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [low] : 99/100*(n:ℝ) ≤ ((n+1-2*q:ℕ):ℝ)) _)
  exact_mod_cast Nat.pow_sub_le_descFactorial n (2*q)


end Six.CycleCostDraw
end
