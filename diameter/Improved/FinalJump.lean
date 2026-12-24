import Improved.BridgeBand
import Improved.Renew
import Improved.FirstTransport
import Improved.Buffered

/-!
# The last volume step in the initialization

The usual volume argument lets us pass from 10000 L/log L entries
to the intermediate range, then the adaptive shuffle applies.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Later
variable {n t k j : ℕ} {r R : ℝ} {S : Finset (A n)}

def Rich (S : Finset (A n)) (R : ℝ) : Prop :=
  log (n:ℝ)^(257/100:ℝ) ≤ volume S R

lemma Rich.marks (hn : Tall n) (h : Rich S R) :
    (Later.marks n:ℝ)*log (n:ℝ) < volume S R := by
  have l := hn.plus
  have e : 2 < log (n:ℝ)^(1/100:ℝ) := by
    rw [←log_lt_log_iff (by norm_num) (by positivity),log_rpow l]
    linarith only [hn.deep,Real.log_two_lt_d9]
  apply lt_of_lt_of_le _ h
  apply (mul_le_mul_of_nonneg_right (marks_hi hn) l.le).trans_lt
  apply (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right e
    (rpow_pos_of_pos l (156/100))) l).trans_le
  rw [←rpow_add l,←rpow_add_one l.ne',show (1:ℝ)/100+156/100+1 = 257/100 by norm_num]

lemma marks_small (hn : Tall n) : marks n ≤ start n := by
  refine Nat.ceil_le.mpr (le_trans ?_ (start_sq n))
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by linarith only [hn.L]) (by norm_num)

lemma reduction_ratio (hn : Tall n) :
    ((Shuffle.gate n:ℝ)/marks n)^(stop n-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have p := hn.pos
  have l := hn.plus
  have a : 0 < (Shuffle.gate n:ℝ) := Nat.cast_pos.mpr
    (by have := Shuffle.gate_large hn.toRoom;omega)
  have cap : log (n:ℝ)^(156/100:ℝ) ≤ marks n := Nat.le_ceil _
  have b : 0 < (marks n:ℝ) := lt_of_lt_of_le (by positivity) cap
  have d := log_le_log (by positivity) cap
  rw [log_rpow l,← ht hn] at d
  have u : (10000:ℝ)*log (n:ℝ) ≤ (stop n-1:ℕ)*height n := by
    rw [stop,Nat.add_sub_cancel]
    exact (div_le_iff₀ (zero_lt_one.trans_le (height_one n))).mp (Nat.le_ceil _)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,log_inv,log_pow,
    log_div a.ne' b.ne',Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (stop n-1)),
    mul_le_mul_of_nonneg_left (gate_log hn) (Nat.cast_nonneg (α:=ℝ) (stop n-1)),u,l]

lemma marks_low (hn : Tall n) : (marks n:ℝ) ≤ log (n:ℝ)^2 := by
  apply (marks_hi hn).trans
  have l := hn.plus
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_rpow l,log_pow]
  push_cast
  linarith only [hn.deep,log_two_lt_d9]

lemma stop_price (hn : Tall n) :
    log (n:ℝ)^15 * Cheap.boost n (stop n) ≤ (n:ℝ)^(1/100:ℝ) := by
  have l := hn.plus
  have p := hn.pos
  have t : 15000 ≤ (stop n:ℝ) := by exact_mod_cast (root_big hn).trans (root_stop hn)
  have u : 100*log (n:ℝ)/stop n ≤ log (n:ℝ)/150 := by
    rw [div_le_iff₀ (by linarith only [t] : 0 < (stop n:ℝ))]
    linarith only [mul_le_mul_of_nonneg_right t l.le]
  unfold Cheap.boost
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp,log_rpow p]
  push_cast
  linarith only [hn.logs,u,l]

lemma finish (hn : Tall n) (quick : EndCost n (9/10000) 8) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (v : Rich S r) (lev : Level S r (stop n)) :
    Outcome S ((n:ℝ)^(115/100:ℝ)*r) := by
  have l := root_big hn
  have u := root_stop hn
  have a := gate_le hn
  have b := marks_small hn
  have c := hn.toLarge.spare
  have p := hn.pos
  have q := zero_lt_one.trans_le hr
  have big := stop_gate hn
  have t0 : 0 < (Shuffle.gate n:ℝ) := Nat.cast_pos.mpr (by omega)
  have small : 4*Shuffle.gate n ≤ n := by
    have hi : (Shuffle.gate n:ℝ) ≤ log (n:ℝ)^4 :=
      (Nat.cast_le.mpr a).trans ((marks_low hn).trans
        (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide)))
    have y : 4*(Shuffle.gate n:ℝ) ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ)=6+4 by decide,pow_add]
      exact mul_le_mul ((by linarith only [hn.L] : 4 ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.L]) (by decide))) hi t0.le (by positivity)
    have e := hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 1))
    rw [rpow_one] at e
    exact_mod_cast y.trans e
  rcases Local.cheap_volume (u:=marks n) hn.toLarge gen hr lev (by omega) big
      (by omega) a (by omega) (v.marks hn) (reduction_ratio hn) with done|arrived
  · exact (pay_early hn.toRoom hr (le_mul_of_one_le_left q.le hn.one.le) done).radius
      (le_mul_of_one_le_left q.le (one_le_rpow hn.one.le (by norm_num)))
  have reach : Babai.Reaches (ball S ((n:ℝ)^(1/100:ℝ)*r)) (Tuples n (Shuffle.gate n)) := by
    apply arrived.mono
    apply ball_mono
    have e : (Shuffle.gate n:ℝ) ≤ log (n:ℝ)^2 :=
      (Nat.cast_le.mpr a).trans (marks_low hn)
    have price : 48*(Shuffle.gate n:ℝ)^2 ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ) = 6 + 2*2 by decide,pow_add,pow_mul]
      exact mul_le_mul (le_trans (by linarith only [hn.L] : 48 ≤ log (n:ℝ))
        (le_self_pow₀ (by linarith only [hn.L]) (by decide)))
        (pow_le_pow_left₀ t0.le e _) (by positivity) (by positivity)
    have bound := price.trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 1/100)))
    linarith only [mul_le_mul_of_nonneg_right bound q.le]
  have up := le_mul_of_one_le_left q.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 1/100))
  rcases renew hn.toRoom gen (by omega) (hr.trans up) (lev.radius up)
      big (a.trans b) reach with done|law
  · apply done.radius
    rw [← mul_assoc,←rpow_add p]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le
  have u' := law.radius (mul_le_mul_of_nonneg_right (stop_price hn) (q.le.trans up))
  let R := (n:ℝ)^(106/100:ℝ)*((n:ℝ)^(1/100:ℝ)*((n:ℝ)^(1/100:ℝ)*r))
  have z : 0 < R := by unfold R; positivity
  have top := hn.start_low
  have reach' : Babai.Reaches (ball S (12*(start n:ℝ)^2*(2*R+2*R)))
      (Tuples n (start n)) := by
    apply (Shuffle.gate_to_transport hn (by positivity) u').mono
    apply ball_mono
    change R ≤ _
    nlinarith only [z, mul_le_mul_of_nonneg_right (one_le_pow₀
      (Nat.one_le_cast.mpr (by omega : 1 ≤ start n)) (n:=2)) z.le]
  have base : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_rpow hn.one.le (by norm_num))
    (one_le_mul_of_one_le_of_one_le (one_le_rpow hn.one.le (by norm_num)) (hr.trans up))
  rcases Local.buffered hn.toRoom (by omega) (hn.toLarge.room le_rfl) z
      (cap_of_start hn.toRoom le_rfl) reach' with ok|big
  · right
    apply ok.radius
    unfold R
    rw [←mul_assoc,←mul_assoc,←mul_assoc,←rpow_add p,←rpow_add p,←rpow_add p]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le
  left
  have step := le_mul_of_one_le_left z.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 101/100))
  have hd : (n:ℝ)^(1/100:ℝ)*R ≤ (n:ℝ)^(101/100:ℝ)*R :=
    mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) z.le
  have law' := (law_of_transport (hn.toLarge.room le_rfl) (by positivity) reach').radius
    (transport_price hn.toRoom (by omega) z.le (cap_of_start hn.toRoom le_rfl))
  apply (Local.broad hn.toRoom quick gen (base.trans step) law'
    (big.trans (volume_le (ball_mono hd)))).trans
  unfold R
  rw [←rpow_natCast (n:ℝ) 11,←rpow_natCast (n:ℝ) 13]
  simp only [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le

end Diameter250.Later
