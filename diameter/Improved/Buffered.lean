import Improved.Local

/-!
# A local alternative to global mixing

At a small polynomial tuple level, transport can be turned into a law
at almost the same radius unless the ball is already large enough for
the faster terminal estimate.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Local
variable {n t : ℕ} {S : Finset (A n)} {r a d p q : ℝ}

lemma buffer_price (hn : Room n) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)) :
    (repetitions n t:ℝ) * ((2*(n:ℝ)^(1/1000:ℝ)+2)*(12*(t:ℝ)^2*(2*r+2*r))) ≤
      (n:ℝ)^(1/100:ℝ)*r := by
  have l := hn.plus
  have y := hn.pos
  have x : 1 ≤ (t:ℝ) := Nat.one_le_cast.mpr ht
  have m : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have rep : (repetitions n t:ℝ) ≤ 23*(t:ℝ)*log (n:ℝ) := by
    have u := Nat.ceil_lt_add_one (show 0 ≤ 22*(t:ℝ)*log (n:ℝ) by positivity)
    unfold repetitions
    linarith only [u,one_le_mul_of_one_le_of_one_le x m]
  let H := (n:ℝ)^(1/1000:ℝ)
  have ord : 2*H+2 ≤ 4*H := by linarith only [x,top]
  have small : 4416 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    have b : 10000 ≤ log (n:ℝ)^9 := hn.L.trans (le_self_pow₀ m (by decide))
    linarith only [l,mul_le_mul_of_nonneg_right b l.le]
  have b : H * H^3 = (n:ℝ)^(4/1000:ℝ) := by
    unfold H
    rw [← rpow_mul_natCast (by positivity), ← rpow_add y]
    norm_num
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ 12*(t:ℝ)^2*(2*r+2*r)))
    (Nat.cast_nonneg (repetitions n t))).trans
  have hp : 0 < H := by unfold H;positivity
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  calc
    _ = (4416*log (n:ℝ)) * (H* (t:ℝ)^3) * r := by ring
    _ ≤ log (n:ℝ)^10 * (H*H^3) * r := by gcongr
    _ ≤ _ := by
      rw [b]
      exact mul_le_mul_of_nonneg_right (hn.power (by norm_num)) hr

theorem buffered (hn : Room n) (ht : 1 ≤ t) (kn : t+2 ≤ n) (hr : 0 < r)
    (top : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ))
    (reach : Reaches (ball S (12*(t:ℝ)^2*(2*r+2*r))) (Tuples n t)) :
    Level S ((n:ℝ)^(1/100:ℝ)*r) t ∨
      (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(1/100:ℝ)*r) := by
  by_cases high : (n:ℝ)^(1/1000:ℝ) ≤ volume S ((n:ℝ)^(1/100:ℝ)*r)
  · exact .inr high
  left
  have price := buffer_price hn ht hr.le top
  let H := (n:ℝ)^(1/1000:ℝ)
  let R := 12*(t:ℝ)^2*(2*r+2*r)
  have l := hn.plus
  have hp : 0 < H := rpow_pos_of_pos hn.pos _
  have tp : 0 < (t:ℝ) := by positivity
  have rp : 0 < R := by unfold R;positivity
  have large : 1 ≤ (repetitions n t:ℝ) :=
    Nat.one_le_cast.mpr (Nat.ceil_pos.mpr (by positivity))
  have paid : (2*H+2)*R ≤ (n:ℝ)^(1/100:ℝ)*r :=
    (le_mul_of_one_le_left (by positivity) large).trans price
  have low := (volume_le (S:=S) (ball_mono paid)).trans (lt_of_not_ge high).le
  have tr := transitive kn
  obtain ⟨μ,hμ⟩ := @local_mix (A n) _ (Tuples n t) _ S R _ H _ tr
    hp.le rp low reach (repetitions n t)
  have y : Level S (repetitions n t * ((2*H+2)*R)) t :=
    ⟨kn,μ,hμ.weaken (enough_steps (by have := hn.size; omega))⟩
  exact y.radius price

lemma broad (hn : Room n) (quick : EndCost n (9/10000) 8)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^(1/1000:ℝ) ≤ volume S r) :
    diam S ≤ (n:ℝ)^11*r := by
  rw [← rpow_natCast]
  exact afford_exit hn (by norm_num) (by norm_num) le_rfl quick
    (by norm_num) (by norm_num) gen hr lev high

theorem save_power (hn : Room n) (ha : 1/10^11 ≤ a)
    (had : a + 2/10^12 ≤ d) (hd : d ≤ 1/1000)
    (cost : EndCost n a p) (quick : EndCost n (9/10000) 8)
    (h12 : 12 ≤ q) (price : p + 1/100 ≤ q)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (lev : Level S r (start n)) (high : (n:ℝ)^d ≤ volume S r) :
    diam S ≤ (n:ℝ)^q * r := by
  obtain ⟨t,h⟩ := exists_scale hn ha had hd
  have hn0 := hn.size
  have hs := hn.start_low
  have ht := h.more
  have third := h.third
  have pos := zero_lt_one.trans_le hr
  rcases cheap_volume (t:=t) (u:=2*t) hn.toLarge gen hr lev (by omega) ht
    third (by omega) (by omega) (h.slack.trans_le high) (hn.ratio (by omega)) with fast | reach
  · apply fast.trans
    have b : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    rw [← mul_assoc,←rpow_natCast (n:ℝ) 10]
    apply mul_le_mul_of_nonneg_right _ pos.le
    apply (mul_le_mul_of_nonneg_left b (rpow_pos_of_pos hn.pos _).le).trans
    rw [←rpow_add_one hn.pos.ne']
    exact rpow_le_rpow_of_exponent_le hn.one.le (by push_cast;linarith)
  rcases buffered hn (by omega) (by omega) pos h.upper reach with level|big
  · apply (cost gen (by positivity) h.threshold h.lower level).trans
    rw [← mul_assoc,← Real.rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le price) pos.le
  have up := le_mul_of_one_le_left pos.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 1/100))
  apply (broad hn quick gen (hr.trans up) (lev.radius up) big).trans
  rw [←mul_assoc,←rpow_natCast (n:ℝ) 11,←rpow_add hn.pos]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by push_cast;linarith)) pos.le

end Diameter250.Local
