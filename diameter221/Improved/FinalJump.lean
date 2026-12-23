import Improved.SlicePrice
import Improved.FirstTransport

/-!
# The last volume step in the initialization

With the improved mode bound, 21 L/log L entries suffice to pass
directly to the intermediate range. The cost includes that range.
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
  refine Nat.ceil_mono ?_
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by linarith only [hn.L]) (by norm_num)

lemma reduction_ratio (hn : Tall n) :
    ((Shuffle.gate n:ℝ)/marks n)^(stop n-1) ≤ ((n:ℝ)^(17/2:ℝ))⁻¹ := by
  have p := hn.pos
  have l := hn.plus
  have a : 0 < (Shuffle.gate n:ℝ) := Nat.cast_pos.mpr
    (by have := Shuffle.gate_large hn.toRoom;omega)
  have cap : log (n:ℝ)^(156/100:ℝ) ≤ marks n := Nat.le_ceil _
  have b : 0 < (marks n:ℝ) := lt_of_lt_of_le (by positivity) cap
  have d := log_le_log (by positivity) cap
  rw [log_rpow l,← ht hn] at d
  have u : 21*log (n:ℝ) ≤ (stop n-1:ℕ)*height n := by
    rw [stop,Nat.add_sub_cancel]
    exact (div_le_iff₀ (zero_lt_one.trans_le (height_one n))).mp (Nat.le_ceil _)
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,log_inv,log_rpow p,
    log_div a.ne' b.ne']
  linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) (stop n-1)),
    mul_le_mul_of_nonneg_left (gate_log hn) (Nat.cast_nonneg (α:=ℝ) (stop n-1)),u,l]

lemma marks_low (hn : Tall n) : (marks n:ℝ) ≤ log (n:ℝ)^2 := by
  apply (marks_hi hn).trans
  have l := hn.plus
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_rpow l,log_pow]
  push_cast
  linarith only [hn.deep,log_two_lt_d9]

lemma cap_of_start (hn : Room n) (e : t ≤ start n) : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) :=
  (((Nat.cast_le.mpr e).trans hn.start_le).trans
    (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : 5 ≤ 10))).trans
    (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))

lemma finish (hn : Tall n) (hr : 1 ≤ r) (v : Rich S r)
    (lev : Level S r (stop n)) : Level S ((n:ℝ)^40*r) (start n) := by
  have l := root_big hn
  have u := root_stop hn
  have a := gate_le hn
  have b := marks_small hn
  have c := hn.toLarge.spare
  have p := hn.pos
  have q := zero_lt_one.trans_le hr
  have n48 : (48:ℝ) ≤ n := by linarith only [hn.huge]
  rcases Slices.volume_step (u:=marks n) hn.toRoom (by linarith : r ≤ 2*r) hr q.le lev
    (by omega) (stop_gate hn) (by omega) a (by have := hn.size;omega) (marks_low hn) (v.marks hn) (reduction_ratio hn)
    with done|reach
  · apply done.radius
    rw [show (40:ℕ)=32+8 by decide,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((by linarith only [n48] : (2:ℝ) ≤ n).trans (le_self_pow₀ hn.one.le (by decide))) q.le)
      (by positivity)
  have big := stop_gate hn
  have t0 : 0 < (Shuffle.gate n:ℝ) := Nat.cast_pos.mpr (by omega)
  have convert := law_of_transport (hn.toLarge.room (a.trans b)) (by positivity) reach
  have price := transport_price hn.toRoom (by omega) q.le (cap_of_start hn.toRoom (a.trans b))
  apply (Shuffle.gate_to_start hn (by positivity) (convert.radius price)).radius
  rw [←mul_assoc,← rpow_natCast (n:ℝ) 37,← rpow_add p,← rpow_natCast (n:ℝ) 40]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le

end Diameter250.Later
