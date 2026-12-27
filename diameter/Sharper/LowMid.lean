import LowEnd

/-! The two local volume tests of Faster/Mid with the lower
terminal price. Expose the upper test and tuple choice for reuse. -/
noncomputable section
open Real Filter GroupDiameter Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster.Independent.LowMid
variable {n t : ℕ} {S : Finset (A n)} {r a d e c p : ℝ}

lemma small_cost : ∀ᶠ n : ℕ in atTop, EndCost n (19899/10000000) (6720/1000) := by
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(19899/10000000))/(2^2*5^3))
  rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  exact LowClimb.end_cost_quick (a:=19899/10000000) (b:=124396/10000)
    (by norm_num) (by linarith only [h,Real.log_two_lt_d9,Real.log_five_lt_d9]) (by norm_num) (by norm_num)

lemma routed_cost : ∀ᶠ n : ℕ in atTop, EndCost n (199998/100000000) (6715/1000) := by
  have h := log_le_sub_one_of_pos
    (by norm_num : (0:ℝ) < (1/(199998/100000000))/(2^2*5^3))
  rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  exact LowClimb.end_cost_quick (a:=199998/100000000) (b:=124296/10000)
    (by norm_num) (by linarith only [h,Real.log_two_lt_d9,Real.log_five_lt_d9]) (by norm_num) (by norm_num)

lemma mid_end_large : ∀ᶠ n : ℕ in atTop, EndCost n (25/10000) (657/100) := by
  have h : log (1 / (25/10000 : ℝ)) ≤ 6 := by
    rw [show 1 / (25/10000 : ℝ) = (2:ℝ)^2 * 10^2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow,
      show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    push_cast
    linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]
  exact Fast.end_cost (a:=25/10000) (b:=121/10) (p:=657/100)
    (by norm_num) (by linarith only [h]) (by norm_num) (by norm_num)

lemma mid_scale (hn : Room n) (ha : 1/10^11 ≤ a)
    (had : a + 2/10^12 ≤ d) (hd : d ≤ 1/100) :
    ∃ t : ℕ, start n < t ∧ 3*t ≤ n ∧ (↑(2*t):ℝ) * log (n:ℝ) < (n:ℝ)^d ∧
      a*log (n:ℝ) ≤ log (t:ℝ) ∧ (t:ℝ) ≤ (n:ℝ)^d ∧ PastThreshold n t := by
  let t : ℕ := ⌈(n:ℝ)^a⌉₊
  have p := hn.pos
  have l := hn.plus
  have long := hn.L
  have hL : 1 ≤ log (n:ℝ) := by linarith only [long]
  have k : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le (by linarith only [ha])
  have low : (n:ℝ)^a ≤ t := Nat.le_ceil _
  have top : (t:ℝ) ≤ 2*(n:ℝ)^a :=
    (Nat.ceil_lt_add_one (zero_le_one.trans k)).le.trans (by linarith only [k])
  have envelope : 4 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have m : (10000:ℝ) ≤ log (n:ℝ)^9 := long.trans (le_self_pow₀ hL (by decide))
    linarith only [l, mul_le_mul_of_nonneg_right m l.le]
  have pol : log (n:ℝ)^10 ≤ (t:ℝ) :=
    hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [ha] : 1/10^12 ≤ a)).trans low)
  have more : start n < t := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact hn.start_le.trans_lt ((pow_lt_pow_right₀ (by linarith only [long])
      (by decide : (5:ℕ) < 10)).trans_le pol)
  have hlow : a*log (n:ℝ) ≤ log (t:ℝ) := by
    rw [← log_rpow p]
    exact log_le_log (rpow_pos_of_pos p a) low
  have tt : 1 ≤ log (t:ℝ) := by
    linarith only [hlow,hn.long,mul_le_mul_of_nonneg_right ha l.le]
  have bound : (t:ℝ) ≤ (n:ℝ)^d := by
    apply top.trans
    exact (mul_le_mul_of_nonneg_right (by linarith only [envelope,long] : 2 ≤ log (n:ℝ)^10)
      (zero_le_one.trans k)).trans (hn.power (by linarith only [had]))
  have third : 3*t ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have b := hn.power (by linarith only [hd] : d + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    exact (mul_le_mul (by linarith only [envelope,long]) bound (by positivity)
      (by positivity : 0 ≤ log (n:ℝ)^10)).trans b
  refine ⟨t, more, third, ?_, hlow, bound, ?_⟩
  · push_cast
    have main := hn.power (x:=a) (y:=a+1/10^12) le_rfl
    apply lt_of_le_of_lt _ (rpow_lt_rpow_of_exponent_lt hn.one
      (by linarith only [had] : a+1/10^12 < d))
    linarith only [main,mul_le_mul_of_nonneg_right top l.le,
      mul_le_mul_of_nonneg_right envelope (zero_le_one.trans k)]
  have wide : (10:ℝ)^6 ≤ log (n:ℝ)^8 := by
    apply le_trans _ (le_self_pow₀ hL (by decide : (8:ℕ) ≠ 0))
    linarith only [hn.long]
  refine ⟨by have := hn.start_low; omega, by omega, ?_⟩
  apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg t) tt)
  linarith only [pol,mul_le_mul_of_nonneg_right wide (sq_nonneg (log (n:ℝ)))]

private lemma mid_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (he : 0 ≤ e) (pay : e + d * (↑(3:ℕ):ℝ) + 1/10^12 ≤ c)
    (top : (t:ℝ) ≤ (n:ℝ)^d) :
    (repetitions n t:ℝ) * ((2*(n:ℝ)^e+2)*(12*(t:ℝ)^2*(2*r+2*r))) ≤
      (n:ℝ)^c*r := by
  have l := hn.plus
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  let H := (n:ℝ)^e
  have hH : 1 ≤ H := one_le_rpow hn.one.le he
  have ord : 2*H+2 ≤ 4*H := by linarith only [hH]
  have small : 4416 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^9 := hn.L.trans (le_self_pow₀ m (by decide))
    linarith only [l,mul_le_mul_of_nonneg_right b l.le]
  have b : H * ((n:ℝ)^d)^3 = (n:ℝ)^(e+d*(↑(3:ℕ):ℝ)) := by
    unfold H
    rw [← rpow_mul_natCast (by positivity), ← rpow_add y]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ 12*(t:ℝ)^2*(2*r+2*r)))
    (Nat.cast_nonneg (repetitions n t))).trans
  have hp : 0 < H := zero_lt_one.trans_le hH
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (4416*log (n:ℝ)) * (H*(t:ℝ)^3) * r := by ring
    _ ≤ log (n:ℝ)^10 * (H*((n:ℝ)^d)^3) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power pay) hr

private lemma mid_local (hn : Room n) (ht : 1 ≤ t) (kn : t+2 ≤ n) (hr : 0 < r)
    (he : 0 ≤ e) (pay : e + d * (↑(3:ℕ):ℝ) + 1/10^12 ≤ c)
    (top : (t:ℝ) ≤ (n:ℝ)^d)
    (reach : Reaches (ball S (12*(t:ℝ)^2*(2*r+2*r))) (Tuples n t))
    (small : volume S ((n:ℝ)^c*r) < (n:ℝ)^e) :
    Level S ((n:ℝ)^c*r) t := by
  have price := mid_price hn ht hr.le he pay top
  let H := (n:ℝ)^e
  let R := 12*(t:ℝ)^2*(2*r+2*r)
  have l := hn.plus
  have hp : 0 < H := rpow_pos_of_pos hn.pos _
  have tp : 0 < (t:ℝ) := by positivity
  have rp : 0 < R := by unfold R; positivity
  have large : 1 ≤ (repetitions n t:ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have paid : (2*H+2)*R ≤ (n:ℝ)^c*r :=
    (le_mul_of_one_le_left (by positivity) large).trans price
  have low := (volume_le (S:=S) (ball_mono paid)).trans small.le
  have tr := transitive kn
  obtain ⟨μ,hμ⟩ := @local_mix (A n) _ (Tuples n t) _ S R _ H _ tr
    hp.le rp low reach (repetitions n t)
  have y : Level S (repetitions n t * ((2*H+2)*R)) t :=
    ⟨kn,μ,hμ.weaken (enough_steps (by have := hn.size; omega))⟩
  exact y.radius price

private lemma mid_step (hn : Room n) (cost : EndCost n a p)
    (ha : 1/10^11 ≤ a) (had : a + 2/10^12 ≤ d) (hd : d ≤ 1/100)
    (he : 0 ≤ e) (pay : e + d * (↑(3:ℕ):ℝ) + 1/10^12 ≤ c) (hc : 0 ≤ c)
    (base : (650/100:ℝ) ≤ p+c)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (vol : (n:ℝ)^d ≤ volume S r)
    (small : volume S ((n:ℝ)^c*r) < (n:ℝ)^e) :
    diam S ≤ (n:ℝ)^(p+c)*r := by
  obtain ⟨t,more,third,slack,lower,top,past⟩ := mid_scale hn ha had hd
  have low := hn.start_low
  have pos := zero_lt_one.trans_le hr
  rcases XIII.cheap_six (t:=t) (u:=2*t) hn.toLarge gen hr lev (by omega) more
      third (by omega) (by omega) (slack.trans_le vol) (hn.ratio (by omega)) with fast | reach
  · have two : 2 ≤ (n:ℝ)^(50/100:ℝ) := by
      rw [rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hn.one.le base) pos.le)
    apply fast.trans
    rw [show (650/100:ℝ) = (↑(6:ℕ):ℝ)+50/100 by norm_num,
      rpow_add hn.pos, rpow_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two pos.le) (by positivity)
  have law := mid_local hn (by omega) (by omega) pos he pay top reach small
  have expand : r ≤ (n:ℝ)^c*r :=
    le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le hc)
  rw [rpow_add hn.pos, mul_assoc]
  exact cost gen (pos.le.trans expand) past lower law

lemma mid_upper (hn : Room n) (big : EndCost n (89/10000) (528/100))
    (cost : EndCost n (25/10000) (657/100))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (vol : (n:ℝ)^(3/1000:ℝ) ≤ volume S r) :
    diam S ≤ (n:ℝ)^(66/10:ℝ)*r := by
  have pos := zero_lt_one.trans_le hr
  have expand : r ≤ (n:ℝ)^(2/100:ℝ)*r :=
    le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le (by norm_num))
  by_cases high : (n:ℝ)^(9/1000:ℝ) ≤ volume S ((n:ℝ)^(2/100:ℝ)*r)
  · have low : 200000001 ≤ start n := by
      apply Nat.cast_le (α:=ℝ) |>.mp
      rw [Nat.cast_ofNat]
      exact (show 200000001 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        ((le_self_pow₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
          (by decide : (2:ℕ) ≠ 0)).trans (start_sq n))
    apply (XIII.high_exit hn big gen (hr.trans expand) (lev.radius expand) low le_rfl high).trans
    rw [← mul_assoc, ← rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le
  apply (mid_step (d:=3/1000) (e:=9/1000) (c:=2/100) hn cost
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gen hr lev vol (lt_of_not_ge high)).trans
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le

theorem mid_exit : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → ∀ {r : ℝ}, 1 ≤ r → Level S r (start n) →
      (n:ℝ)^(199/100000:ℝ) ≤ volume S r → diam S ≤ (n:ℝ)^(6729/1000:ℝ)*r := by
  filter_upwards [eventually_room, XIII.end_big, mid_end_large, small_cost] with
    n hn big large small
  intro S gen r hr lev vol
  have pos := zero_lt_one.trans_le hr
  have expand : r ≤ (n:ℝ)^(9/1000:ℝ)*r :=
    le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le (by norm_num))
  by_cases high : (n:ℝ)^(3/1000:ℝ) ≤ volume S ((n:ℝ)^(9/1000:ℝ)*r)
  · apply (mid_upper hn big large gen (hr.trans expand) (lev.radius expand) high).trans
    rw [← mul_assoc, ← rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le
  apply (mid_step (d:=199/100000) (e:=3/1000) (c:=9/1000) hn small
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gen hr lev vol (lt_of_not_ge high)).trans
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le


end Diameter250.Faster.Independent.LowMid
end
