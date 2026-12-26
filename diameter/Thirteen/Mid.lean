import Thirteen.High
import Thirteen.EndCost
import Thirteen.Account

/-!
# The volume exit at exponent 0.001

Choose the tuple length and the size of the fixing set separately.
Their ratio suffices even for constant input width. At the larger radius
we either have enough volume for the global exit or can afford local mixing.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.XIII
variable {n k t : ℕ} {S : Finset (A n)} {r : ℝ}

private lemma mid_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)) :
    (repetitions n t:ℝ) * ((2*(n:ℝ)^(9/1000:ℝ)+2)*(12*(t:ℝ)^2*(2*r+2*r))) ≤
      (n:ℝ)^(13/1000:ℝ)*r := by
  have l := hn.plus
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  let H := (n:ℝ)^(9/1000:ℝ)
  have hH : 1 ≤ H := one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 9/1000)
  have ord : 2*H+2 ≤ 4*H := by linarith only [hH]
  have small : 4416 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^9 := hn.L.trans (le_self_pow₀ m (by decide))
    linarith only [l,mul_le_mul_of_nonneg_right b l.le]
  have b : H * ((n:ℝ)^(1/1000:ℝ))^3 = (n:ℝ)^(12/1000:ℝ) := by
    unfold H
    rw [← rpow_mul_natCast (by positivity), ← rpow_add y]
    norm_num
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ 12*(t:ℝ)^2*(2*r+2*r)))
    (Nat.cast_nonneg (repetitions n t))).trans
  have hp : 0 < H := zero_lt_one.trans_le hH
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (4416*log (n:ℝ)) * (H*(t:ℝ)^3) * r := by ring
    _ ≤ log (n:ℝ)^10 * (H*((n:ℝ)^(1/1000:ℝ))^3) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power (by norm_num)) hr

private lemma mid_local (hn : Room n) (ht : 1 ≤ t) (kn : t+2 ≤ n) (hr : 0 < r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ))
    (reach : Reaches (ball S (12*(t:ℝ)^2*(2*r+2*r))) (Tuples n t))
    (small : volume S ((n:ℝ)^(13/1000:ℝ)*r) < (n:ℝ)^(9/1000:ℝ)) :
    Level S ((n:ℝ)^(13/1000:ℝ)*r) t := by
  have price := mid_price hn ht hr.le top
  let H := (n:ℝ)^(9/1000:ℝ)
  let R := 12*(t:ℝ)^2*(2*r+2*r)
  have l := hn.plus
  have hp : 0 < H := rpow_pos_of_pos hn.pos _
  have tp : 0 < (t:ℝ) := by positivity
  have rp : 0 < R := by unfold R; positivity
  have large : 1 ≤ (repetitions n t:ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have paid : (2*H+2)*R ≤ (n:ℝ)^(13/1000:ℝ)*r :=
    (le_mul_of_one_le_left (by positivity) large).trans price
  have low := (volume_le (S:=S) (ball_mono paid)).trans small.le
  have tr := transitive kn
  obtain ⟨μ,hμ⟩ := @local_mix (A n) _ (Tuples n t) _ S R _ H _ tr
    hp.le rp low reach (repetitions n t)
  have y : Level S (repetitions n t * ((2*H+2)*R)) t :=
    ⟨kn,μ,hμ.weaken (enough_steps (by have := hn.size; omega))⟩
  exact y.radius price

private lemma mid_scale (hn : Room n) (low : 200000001 ≤ k) :
    ∃ t u : ℕ, Diameter250.Scale n t (999/1000000) (9991/10000000) ∧
      t ≤ u ∧ u < n ∧ (u:ℝ)*log (n:ℝ) < (n:ℝ)^(1/1000:ℝ) ∧
      ((t:ℝ)/u)^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  obtain ⟨t,ht⟩ := exists_scale (a:=999/1000000) (d:=9991/10000000)
    hn (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u,hu⟩ := exists_scale (a:=9995/10000000) (d:=9996/10000000)
    hn (by norm_num) (by norm_num) (by norm_num)
  have p := hn.pos
  have l := hn.plus
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by have := ht.more; omega)
  have up : 0 < (u:ℝ) := Nat.cast_pos.mpr (by have := hu.more; omega)
  have hL : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have top : (t:ℝ) ≤ (n:ℝ)^(9991/10000000:ℝ) := by
    have two : (t:ℝ) ≤ ↑(2*t) := Nat.cast_le.mpr (by omega)
    exact two.trans ((le_mul_of_one_le_right (Nat.cast_nonneg (2*t)) hL).trans ht.slack.le)
  have x := log_le_log tp top
  rw [log_rpow p] at x
  have y := hu.lower
  have tu : t ≤ u := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← log_le_log_iff tp up]
    linarith only [x,y,l]
  have un : u < n := by
    have third := hu.third
    have more := hu.more
    omega
  refine ⟨t,u,ht,tu,un,?_,?_⟩
  · have two : (u:ℝ) ≤ ↑(2*u) := Nat.cast_le.mpr (by omega)
    exact (mul_le_mul_of_nonneg_right two l.le).trans_lt
      (hu.slack.trans_le (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))
  have w : (200000000:ℝ) ≤ (↑(k-1) : ℝ) := by
    exact_mod_cast (show 200000000 ≤ k-1 by omega)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_inv, log_pow,
      log_div tp.ne' up.ne', Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) (k-1)),
    mul_le_mul_of_nonneg_right w l.le,l]

theorem mid_general (hn : Room n) (big : EndCost n (89/10000) (528/100))
    (mid : EndCost n (999/1000000) (748/100))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r) (lev : Level S r k)
    (low : 200000001 ≤ k) (up : k ≤ start n) (vol : (n:ℝ)^(1/1000:ℝ) ≤ volume S r) :
    diam S ≤ (n:ℝ)^(750/100:ℝ)*r := by
  have pos := zero_lt_one.trans_le hr
  have expand : r ≤ (n:ℝ)^(13/1000:ℝ)*r :=
    le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le (by norm_num))
  by_cases high : (n:ℝ)^(9/1000:ℝ) ≤ volume S ((n:ℝ)^(13/1000:ℝ)*r)
  · apply (high_exit hn big gen (hr.trans expand) (lev.radius expand) low up high).trans
    rw [← mul_assoc, ← rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le
  obtain ⟨t,u,h,tu,un,slack,ratio⟩ := mid_scale hn low
  have ht := up.trans_lt h.more
  have third := h.third
  rcases cheap_six hn.toLarge gen hr lev (by omega) ht third tu un
    (slack.trans_le vol) ratio with fast | reach
  · have two : 2 ≤ (n:ℝ)^(150/100:ℝ) := by
      rw [rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    apply fast.trans
    rw [show (750/100:ℝ) = (↑(6:ℕ):ℝ)+150/100 by norm_num,
      rpow_add hn.pos, rpow_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two pos.le) (by positivity)
  have law := mid_local hn (by omega) (by omega) pos h.upper reach (lt_of_not_ge high)
  apply (mid gen (pos.le.trans expand) h.threshold h.lower law).trans
  rw [← mul_assoc, ← rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) pos.le

theorem mid_exit : ∀ᶠ n : ℕ in atTop, MidExit n := by
  filter_upwards [eventually_room, end_big, end_mid] with n hn big mid
  intro S gen r hr lev vol
  have low : 200000001 ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_ofNat]
    exact (show 200000001 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      ((le_self_pow₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
        (by decide : (2:ℕ) ≠ 0)).trans (start_sq n))
  exact mid_general hn big mid gen hr lev low le_rfl vol

end Diameter250.XIII
