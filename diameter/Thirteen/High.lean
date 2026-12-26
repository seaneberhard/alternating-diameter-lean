import Thirteen.Small
import Improved.FastEnd

/-!
# Finishing from logarithmic volume at least n^0.009

Use a larger fixing set than the target tuple. The ratio then suffices
even for a constant input width. The proof of the transport cost follows
Improved.Exit with the wider range of tuple lengths.
-/
noncomputable section
open Real GroupDiameter Vtlean.NonVN Babai.Alt
namespace Diameter250.XIII
variable {n k t u : ℕ} {r : ℝ} {S : Finset (A n)}

private lemma high_ceil (hn : Room n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : a + 1/10^12 ≤ b) :
    (⌈(n:ℝ)^a⌉₊ : ℝ) ≤ (n:ℝ)^b := by
  have l := hn.L
  have h : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le ha
  have h2 : 2 ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [l]).trans
      (le_self_pow₀ (by linarith only [l]) (by decide))
  apply le_trans _ (hn.power hb)
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h))
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith only [h])

private lemma high_ratio (hn : Room n) (low : 200000001 ≤ k)
    (tp : 0 < (t:ℝ)) (ht : (t:ℝ) ≤ (n:ℝ)^(891/100000:ℝ))
    (hu : (n:ℝ)^(895/100000:ℝ) ≤ (u:ℝ)) :
    ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have p := hn.pos
  have l := hn.plus
  have up : 0 < (u:ℝ) := lt_of_lt_of_le (by positivity) hu
  have x := log_le_log tp ht
  have y := log_le_log (by positivity) hu
  rw [log_rpow p] at x y
  have w : (200000000:ℝ) ≤ (↑(k-1) : ℝ) := by
    exact_mod_cast (show 200000000 ≤ k-1 by omega)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_inv, log_pow,
      log_div tp.ne' up.ne', Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_right w l.le,l]

private lemma high_scale (hn : Room n) (low : 200000001 ≤ k) (up : k ≤ start n) :
    ∃ t u : ℕ, k < t ∧ 3*t ≤ n ∧ t ≤ u ∧ u < n ∧
      (u:ℝ)*log (n:ℝ) < (n:ℝ)^(9/1000:ℝ) ∧
      ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹ ∧
      (89/10000:ℝ)*log (n:ℝ) ≤ log (t:ℝ) ∧
      (t:ℝ) ≤ (n:ℝ)^(9/1000:ℝ) ∧ PastThreshold n t := by
  let t : ℕ := ⌈(n:ℝ)^(89/10000:ℝ)⌉₊
  let u : ℕ := ⌈(n:ℝ)^(895/100000:ℝ)⌉₊
  have p := hn.pos
  have l := hn.plus
  have long := hn.L
  have hL : 1 ≤ log (n:ℝ) := by linarith only [long]
  have tl : (n:ℝ)^(89/10000:ℝ) ≤ t := Nat.le_ceil _
  have ul : (n:ℝ)^(895/100000:ℝ) ≤ u := Nat.le_ceil _
  have th : (t:ℝ) ≤ (n:ℝ)^(891/100000:ℝ) :=
    high_ceil hn (a:=89/10000) (by norm_num) (by norm_num)
  have uh : (u:ℝ) ≤ (n:ℝ)^(896/100000:ℝ) :=
    high_ceil hn (a:=895/100000) (by norm_num) (by norm_num)
  have pol : log (n:ℝ)^10 ≤ (t:ℝ) :=
    hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 89/10000)).trans tl)
  have more : start n < t := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    exact hn.start_le.trans_lt ((pow_lt_pow_right₀ (by linarith only [long])
      (by decide : (5:ℕ) < 10)).trans_le pol)
  have hlow : (89/10000:ℝ)*log (n:ℝ) ≤ log (t:ℝ) := by
    rw [← log_rpow p]
    exact log_le_log (rpow_pos_of_pos p _) tl
  have tt : 1 ≤ log (t:ℝ) := by linarith only [hlow,hn.long]
  have bound : (t:ℝ) ≤ (n:ℝ)^(9/1000:ℝ) :=
    th.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have third : 3*t ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    have b := hn.power (by norm_num : (9:ℝ)/1000 + 1/10^12 ≤ 1)
    rw [rpow_one] at b
    have h3 : 3 ≤ log (n:ℝ)^10 :=
      (show 3 ≤ log (n:ℝ) by linarith only [long]).trans (le_self_pow₀ hL (by decide))
    exact (mul_le_mul h3 bound (by positivity) (by positivity)).trans b
  have tu : t ≤ u := Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (89:ℝ)/10000 ≤ 895/100000))
  have un : u < n := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    have h := rpow_lt_rpow_of_exponent_lt hn.one (by norm_num : (896:ℝ)/100000 < 1)
    rw [rpow_one] at h
    exact uh.trans_lt h
  have slack : (u:ℝ)*log (n:ℝ) < (n:ℝ)^(9/1000:ℝ) := by
    rw [mul_comm]
    apply lt_of_le_of_lt _ (rpow_lt_rpow_of_exponent_lt hn.one
      (by norm_num : (897:ℝ)/100000 < 9/1000))
    exact (mul_le_mul (le_self_pow₀ hL (by decide : (10:ℕ) ≠ 0)) uh
      (by positivity) (by positivity)).trans (hn.power (by norm_num))
  have tp : 0 < (t:ℝ) := lt_of_lt_of_le (by positivity) tl
  refine ⟨t,u,up.trans_lt more,third,tu,un,slack,high_ratio hn low tp th ul,hlow,bound,?_⟩
  have wide : (10:ℝ)^6 ≤ log (n:ℝ)^8 := by
    apply le_trans _ (le_self_pow₀ hL (by decide : (8:ℕ) ≠ 0))
    linarith only [hn.long]
  refine ⟨by omega, by omega, ?_⟩
  apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg t) tt)
  linarith only [pol,mul_le_mul_of_nonneg_right wide (sq_nonneg (log (n:ℝ)))]

private lemma high_transport_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ (n:ℝ)^(9/1000:ℝ)) :
    Babai.mixRadius (A n) (12*(t:ℝ)^2*(2*r+2*r)) (repetitions n t) ≤
      (n:ℝ)^(1028/1000:ℝ) * r := by
  have l := hn.plus
  have s := hn.L
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [s]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  have ord : 2*log (Fintype.card (A n):ℝ)+2 ≤ 4*n*log (n:ℝ) := by
    linarith only [order_log n,one_le_mul_of_one_le_of_one_le hn.one.le m]
  have small : 4416 * log (n:ℝ)^2 ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^8 := s.trans (le_self_pow₀ m (by decide))
    linarith only [sq_nonneg (log (n:ℝ)),mul_le_mul_of_nonneg_right b (sq_nonneg (log (n:ℝ)))]
  have b : (n:ℝ) * ((n:ℝ)^(9/1000:ℝ))^3 = (n:ℝ)^(1027/1000:ℝ) := by
    rw [← rpow_mul_natCast (by positivity)]
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add y]
    norm_num
  unfold Babai.mixRadius
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ 12*(t:ℝ)^2*(2*r+2*r)))
    (Nat.cast_nonneg (repetitions n t))).trans
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (4416*log (n:ℝ)^2) * ((n:ℝ)* (t:ℝ)^3) * r := by ring
    _ ≤ log (n:ℝ)^10 * ((n:ℝ)* ((n:ℝ)^(9/1000:ℝ))^3) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power (by norm_num)) hr

theorem high_exit (hn : Room n) (cost : EndCost n (89/10000) (528/100))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r) (lev : Level S r k)
    (low : 200000001 ≤ k) (up : k ≤ start n)
    (high : (n:ℝ)^(9/1000:ℝ) ≤ volume S r) :
    diam S ≤ (n:ℝ)^(631/100:ℝ) * r := by
  obtain ⟨t,u,more,third,tu,un,slack,ratio,lower,top,past⟩ := high_scale hn low up
  have pos := zero_lt_one.trans_le hr
  have p := hn.pos
  rcases cheap_six hn.toLarge gen hr lev (by omega) more third tu un
      (slack.trans_le high) ratio with done | reach
  · have two : 2 ≤ (n:ℝ)^(31/100:ℝ) := by
      rw [rpow_def_of_pos p]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    apply done.trans
    rw [show (631/100:ℝ) = (↑(6:ℕ):ℝ)+31/100 by norm_num,
        rpow_add p,rpow_natCast,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two pos.le) (by positivity)
  have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have law := (law_of_transport (by omega) (by positivity) reach).radius
    (high_transport_price hn (by omega) pos.le top)
  apply (cost gen (by positivity) past lower law).trans
  rw [← mul_assoc,← Real.rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le

end Diameter250.XIII
