import PowerJoint

/-! The budget for the .08980 starting exponent with tuple-size exponent x − .000001. -/
noncomputable section
open Real GroupDiameter
namespace Diameter250.Faster.Independent.FinePowerBudget

theorem decreasing {x y : ℝ} (lo : 8980/100000 ≤ y) (le : y ≤ x) (hi : x ≤ 11/100) :
    4+2*x+12/1000000+2000002/1000000*log (1/(x-1/1000000)) ≤
    4+2*y+12/1000000+2000002/1000000*log (1/(y-1/1000000)) := by
  have hy : 0 < y-1/1000000 := by linarith only [lo]
  have hx : 0 < x-1/1000000 := by linarith only [hy,le]
  have slope : (y-1/1000000)/(x-1/1000000) ≤ 1-(x-y) := by
    rw [div_le_iff₀ hx]
    linarith only [mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ 1-(x-1/1000000) by linarith only [hi])]
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  rw [one_div (x-1/1000000), one_div (y-1/1000000), log_inv, log_inv]
  linarith only [h,slope,le]

/-- Apply log z ≤ z − 1 to z = (1/.089799)^21 / 2^73, close to one. -/
theorem strict {x : ℝ} (lo : 8980/100000 ≤ x) (hi : x ≤ 11/100) :
    4+2*x+12/1000000+2000002/1000000*log (1/(x-1/1000000)) < 8999997/1000000 := by
  apply lt_of_le_of_lt (decreasing le_rfl lo hi)
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(8980/100000-1/1000000))^21/2^73)
  rw [log_div (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,Real.log_two_lt_d9]

theorem finish {x : ℝ} (lo : 8980/100000 ≤ x) (hi : x ≤ 11/100) :
    2*2+(2*x+12/1000000)+2000002/1000000*log (1/(x-1/1000000)) ≤ 8999997/1000000 := by
  linarith only [strict lo hi]

variable {n t H : ℕ} {a c x : ℝ}

theorem past (hn : Room n) (ha : 8/100 ≤ a) (ha' : a ≤ 1) :
    PastThreshold n ⌈(n:ℝ)^a⌉₊ ∧
      a * log (n:ℝ) ≤ log (⌈(n:ℝ)^a⌉₊:ℝ) := by
  let degree := fun (r : ℕ) (b : ℝ) => ⌈(r:ℝ)^b⌉₊
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have low : (n:ℝ)^a ≤ degree n a := Nat.le_ceil _
  have loglow : a * log (n:ℝ) ≤ log (degree n a:ℝ) := by
    rw [← log_rpow hn.pos]
    exact log_le_log (rpow_pos_of_pos hn.pos a) low
  refine ⟨⟨?_,?_,?_⟩, loglow⟩
  · have top := hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [ha] : 1/10^12 ≤ a)).trans low)
    have l := le_self_pow₀ L (by decide : (10:ℕ) ≠ 0)
    exact_mod_cast (show (2:ℝ) ≤ (degree n a:ℝ) by linarith only [hn.L,l,top])
  · apply Nat.ceil_le.mpr
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn.one.le ha'
  · have top := hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [ha] : 1/10^12 ≤ a)).trans low)
    have wide : (10:ℝ)^6 ≤ log (n:ℝ)^8 :=
      (show (10:ℝ)^6 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ L (by decide))
    have one : 1 ≤ log (degree n a:ℝ) := by
      linarith only [loglow, hn.L, mul_le_mul_of_nonneg_right ha hn.plus.le]
    apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg _) one)
    linarith only [top,mul_le_mul_of_nonneg_right wide (sq_nonneg (log (n:ℝ)))]

private lemma ceil_power {j : ℕ} {y : ℝ} (hn : Room n) (hy : 0 ≤ y)
    (hj : j = ⌈(n : ℝ)^y⌉₊) : (j : ℝ) ≤ 2 * (n : ℝ)^y := by
  subst j
  have h := one_le_rpow hn.one.le hy
  exact (Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg n) y)).le.trans
    (by linarith only [h])

/-- The two rounded powers cost at most 4 n^(2x + .000009).
The remaining slack absorbs the three logarithms, the constant and the last ceiling. -/
theorem steps (hn : Room n) (lo : 8980/100000 ≤ x)
    (hH : H = ⌈(n : ℝ)^(x + 1/100000)⌉₊)
    (ht : t = ⌈(n : ℝ)^(x - 1/1000000)⌉₊)
    (hc : 0 < c) (big : 8 / c ≤ log (n : ℝ)) :
    (⌈(H : ℝ) * t * log (n : ℝ)^3 / c⌉₊ : ℝ) ≤ (n : ℝ)^(2*x + 12/1000000) := by
  let y := x + 1/100000 + (x - 1/1000000)
  let z := (n : ℝ)^y
  have z1 : 1 ≤ z := one_le_rpow hn.one.le (by unfold y; linarith only [lo])
  have zp := zero_lt_one.trans_le z1
  have l1 : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have lp := hn.plus
  have ht' := ceil_power (y := x - 1/1000000) hn (by linarith only [lo]) ht
  have hH' := ceil_power (y := x + 1/100000) hn (by linarith only [lo]) hH
  have both : (H : ℝ) * t ≤ 4 * z := by
    apply (mul_le_mul hH' ht' (by positivity) (by positivity)).trans
    unfold z y
    rw [rpow_add hn.pos (x + 1/100000) (x - 1/1000000)]
    exact le_of_eq (by ring)
  have mult : (H : ℝ) * t * log (n : ℝ)^3 / c ≤ log (n : ℝ)^4 * z / 2 := by
    rw [div_le_iff₀ hc]
    have B := (div_le_iff₀ hc).mp big
    linarith only [mul_le_mul_of_nonneg_right both (pow_nonneg lp.le 3),
      mul_le_mul_of_nonneg_right B (mul_nonneg (pow_nonneg lp.le 3) zp.le)]
  have two : 2 ≤ log (n : ℝ)^4 * z :=
    (show 2 ≤ log (n : ℝ) by linarith only [hn.L]).trans
      ((le_self_pow₀ l1 (by decide : 4 ≠ (0 : ℕ))).trans
        (le_mul_of_one_le_right (pow_nonneg lp.le 4) z1))
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  apply le_trans _ (hn.power (show y + 1/10^12 ≤ 2*x + 12/1000000 by unfold y; linarith))
  have scale := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ l1 (by decide : 4 ≤ (10 : ℕ))) zp.le
  change _ ≤ log (n : ℝ)^10 * z
  linarith only [mult, two, scale]

end Diameter250.Faster.Independent.FinePowerBudget
end
