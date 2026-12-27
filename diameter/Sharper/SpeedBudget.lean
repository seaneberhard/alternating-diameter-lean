import FinePowerBudget
/-! Time H depends on the first available flat-law test. The degree
of the collision test may be substantially smaller. -/
noncomputable section
open Real GroupDiameter
namespace Diameter250.Faster.Independent.SpeedBudget

variable {n t H : ℕ} {a c x : ℝ}

theorem past (hn : Room n) (ha : 1/1000 ≤ a) (ha' : a ≤ 1) :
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

theorem steps (hn : Room n) (lo : 1/100 ≤ x)
    (hH : H = ⌈(n : ℝ)^((8981/100000:ℝ))⌉₊)
    (ht : t = ⌈(n : ℝ)^(x - 1/1000000)⌉₊)
    (hc : 0 < c) (big : 8 / c ≤ log (n : ℝ)) :
    (⌈(H : ℝ) * t * log (n : ℝ)^3 / c⌉₊ : ℝ) ≤ (n : ℝ)^(x + 89812/1000000) := by
  let y := (8981/100000:ℝ) + (x - 1/1000000)
  let z := (n : ℝ)^y
  have z1 : 1 ≤ z := one_le_rpow hn.one.le (by unfold y; linarith only [lo])
  have zp := zero_lt_one.trans_le z1
  have l1 : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have lp := hn.plus
  have ht' := ceil_power (y := x - 1/1000000) hn (by linarith only [lo]) ht
  have hH' := ceil_power (y := (8981/100000:ℝ)) hn (by norm_num) hH
  have both : (H : ℝ) * t ≤ 4 * z := by
    apply (mul_le_mul hH' ht' (by positivity) (by positivity)).trans
    unfold z y
    rw [rpow_add hn.pos ((8981/100000:ℝ)) (x - 1/1000000)]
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
  apply le_trans _ (hn.power (show y + 1/10^12 ≤ x + 89812/1000000 by unfold y; linarith))
  have scale := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ l1 (by decide : 4 ≤ (10 : ℕ))) zp.le
  change _ ≤ log (n : ℝ)^10 * z
  linarith only [mult, two, scale]


end Diameter250.Faster.Independent.SpeedBudget
end
