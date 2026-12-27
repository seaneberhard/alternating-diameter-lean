import LargeBall

/-!
The last step of the volume profile argument.  Put a = x - 3/10000,
b = x and c = 2 + 2*x + 4/1000 for the finite list in Section 6.
The uniform theorem `of_damps` needs only Room n on that list.  The
eventual version also allows arbitrarily close fixed a < b in Section 5.
Only the number of walk steps pays for the logarithm in the collision test.
-/
noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ProfileFinish

variable {n : ℕ} {a b c R r : ℝ} {S : Finset (A n)}

abbrev degree (n : ℕ) (a : ℝ) : ℕ := ⌈(n:ℝ)^a⌉₊

abbrev steps (n : ℕ) (a : ℝ) : ℕ :=
  ⌈(degree n a:ℝ) * log (n:ℝ) / (1/896)⌉₊

structure Bounds (n : ℕ) (a b : ℝ) : Prop where
  past : PastThreshold n (degree n a)
  lower : a * log (n:ℝ) ≤ log (degree n a:ℝ)
  count : (steps n a:ℝ) ≤ (n:ℝ)^b

theorem numbers_of_cost (hn : Room n) (ha : 1/10 ≤ a) (ha' : a ≤ 1)
    (cost : 1793 * log (n:ℝ) * (n:ℝ)^a ≤ (n:ℝ)^b) : Bounds n a b := by
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have low : (n:ℝ)^a ≤ degree n a := Nat.le_ceil _
  have loglow : a * log (n:ℝ) ≤ log (degree n a:ℝ) := by
    rw [← log_rpow hn.pos]
    exact log_le_log (rpow_pos_of_pos hn.pos a) low
  refine ⟨⟨?_,?_,?_⟩, loglow, ?_⟩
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
  · have x : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le (by linarith only [ha])
    have large := le_mul_of_one_le_right hn.plus.le x
    have top : (degree n a:ℝ) ≤ 2 * (n:ℝ)^a :=
      (Nat.ceil_lt_add_one (zero_le_one.trans x)).le.trans (by linarith only [x])
    have l := hn.plus
    apply (Nat.ceil_lt_add_one (by positivity :
      0 ≤ (degree n a:ℝ) * log (n:ℝ) / (1/896))).le.trans
    apply le_trans _ cost
    linarith only [mul_le_mul_of_nonneg_right top l.le,large,L]

/-- Uniform in the profile parameters throughout the Section 6 range. -/
theorem numbers (hn : Room n) (ha : 1/10 ≤ a) (hab : 3/10000 ≤ b-a)
    (hb : b < 1) : Bounds n a b := by
  have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have big : 1793 ≤ log (n:ℝ)^9 :=
    (show 1793 ≤ log (n:ℝ) by linarith only [hn.L]).trans
      (le_self_pow₀ L (by decide))
  apply numbers_of_cost hn ha (by linarith only [hab,hb])
  apply le_trans _ (hn.power (by linarith only [hab] : a + 1/10^12 ≤ b))
  apply mul_le_mul_of_nonneg_right _ (rpow_pos_of_pos hn.pos _).le
  simpa only [← pow_succ] using mul_le_mul_of_nonneg_right big hn.plus.le

/-- No lower bound on the fixed distance b - a is needed here. -/
theorem eventually_numbers (ha : 1/10 ≤ a) (hab : a < b) (hb : b < 1) :
    ∀ᶠ n : ℕ in atTop, Bounds n a b := by
  let e := (b-a)/2
  have he : 0 < e := by unfold e; linarith only [hab]
  filter_upwards [eventually_room, absorb (1793 / e) he] with n hn h
  apply numbers_of_cost hn ha (hab.trans hb).le
  have aux : 1793 * log (n:ℝ) ≤ (n:ℝ)^e * (n:ℝ)^e := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h (rpow_pos_of_pos hn.pos e).le)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (log_le_rpow_div hn.pos.le he) (by norm_num)
  apply (mul_le_mul_of_nonneg_right aux (rpow_pos_of_pos hn.pos a).le).trans
  rw [← rpow_add hn.pos, ← rpow_add hn.pos, show e+e+a = b by unfold e; ring]

theorem start (data : Bounds n a b) (ha : 1/10 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ 399/100) (pay : 2*c + b + 20073/10000 * log (1/a) ≤ 89995/10000)
    (len : R + r ≤ (n:ℝ)^c)
    (walk : ∃ w : Babai.Law (ball S (R+r)), w.Damps (Tuples n (degree n a)) ((1-1/896)^2)) :
    StartFive S := by
  obtain ⟨w,hd⟩ := walk
  refine ⟨degree n a, steps n a, a, c, b, liftLaw w, data.past, by linarith only [ha],
    data.lower, hc, hb, data.count, pay, ?_, ?_⟩
  · intro g hg
    obtain ⟨v,hv,eq⟩ := liftLaw_support w hg
    exact ⟨v,ball_mono len hv,eq⟩
  · have hn : 1 ≤ n := by have := data.past.two_le; have := data.past.le; omega
    exact FromGap.collision hn data.past.le (by norm_num : (1:ℝ)/896 ≤ 1) hd
      ((div_le_iff₀ (by norm_num : (0:ℝ) < 1/896)).mp (Nat.le_ceil _))

theorem of_damps (hn : Room n) (ha : 1/10 ≤ a) (hab : 3/10000 ≤ b-a) (hb : b < 1)
    (hc : c ≤ 399/100) (pay : 2*c + b + 20073/10000 * log (1/a) ≤ 89995/10000)
    (len : R + r ≤ (n:ℝ)^c)
    (walk : ∃ w : Babai.Law (ball S (R+r)), w.Damps (Tuples n (degree n a)) ((1-1/896)^2)) :
    StartFive S :=
  start (numbers hn ha hab hb) ha (by linarith only [ha,hab]) hc pay len walk

theorem eventually_start (ha : 1/10 ≤ a) (hab : a < b) (hb : b < 1)
    (hc : c ≤ 399/100) (pay : 2*c + b + 20073/10000 * log (1/a) ≤ 89995/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R r : ℝ}, R + r ≤ (n:ℝ)^c →
      (∃ w : Babai.Law (ball S (R+r)), w.Damps (Tuples n (degree n a)) ((1-1/896)^2)) →
      StartFive S := by
  filter_upwards [eventually_numbers ha hab hb] with n data
  exact fun {_ _ _} len walk => start data ha (by linarith only [ha,hab]) hc pay len walk

end Diameter250.Faster.Independent.ProfileFinish
end
