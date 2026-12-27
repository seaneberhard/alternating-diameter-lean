import Faster.ShortRamp
import Improved.FromGrowth
import Thirteen.Mid

/-!
# Renewing the opening law

Adapted from Sean Eberhard's Improved.Renew, Improved.FinalJump,
Improved.Boot and Improved.FromGrowth at cbf53a6 via Thirteen.Renew.
Use the sixth power for small support. When local mixing fails, the
global law and the volume exit cost 1.01 + 7.50 at the input radius.
The output radius already includes 0.01 of this cost.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt

namespace Diameter250.Faster
variable {n k t : ℕ} {r R : ℝ} {S : Finset (A n)}

def Outcome (S : Finset (A n)) (r : ℝ) : Prop :=
  diam S ≤ (n:ℝ)^(850/100:ℝ)*r ∨ Level S r (start n)

lemma Outcome.radius (h : Outcome S r) (le : r ≤ R) : Outcome S R :=
  h.imp (fun a => a.trans (mul_le_mul_of_nonneg_left le (by positivity)))
    (fun a => a.radius le)

lemma pay_early (hn : Room n) (hr : 1 ≤ r) (h : 2*R ≤ n*r)
    (e : diam S ≤ (n:ℝ)^6*(2*R)) : Outcome S r := by
  have d : diam S ≤ (n:ℝ)^7*r := by
    rw [show (7:ℕ) = 6+1 by decide,pow_succ (n:ℝ) 6,mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [←rpow_natCast (n:ℝ) 7] at d
  exact .inl (d.trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (zero_le_one.trans hr)))

section
open Cheap
open Later (cap_of_start factor_price)

/-- With transport on the initial tuples we use the global mixing
bound only on the branch that already finishes the entire proof. -/
lemma recover (hn : Room n) (mid : XIII.MidExit n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (reach : Reaches (ball S (12*(start n:ℝ)^2*(2*r+2*r))) (Tuples n (start n))) :
    Outcome S ((n:ℝ)^(1/100:ℝ)*r) := by
  have z := zero_lt_one.trans_le hr
  have p := hn.pos
  have top := hn.toLarge.start_low
  rcases Local.buffered hn (by omega) (hn.toLarge.room le_rfl) z
      (cap_of_start hn le_rfl) reach with ok|big
  · exact .inr ok
  left
  have step := le_mul_of_one_le_left z.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 101/100))
  have hd : (n:ℝ)^(1/100:ℝ)*r ≤ (n:ℝ)^(101/100:ℝ)*r :=
    mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) z.le
  have law' := (law_of_transport (hn.toLarge.room le_rfl) (by positivity) reach).radius
    (transport_price hn (by omega) z.le (cap_of_start hn le_rfl))
  apply (mid gen (hr.trans step) law'
    (big.trans (volume_le (ball_mono hd)))).trans
  simp only [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) z.le

lemma high (hn : Room n) (mid : XIII.MidExit n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r) (l : Level S r k) (v : k < start n)
    (highVol : (Cheap.cut n k:ℝ)*log (n:ℝ) < volume S (Cheap.factor n k*r)) :
    Outcome S ((n:ℝ)^(1/10:ℝ)*r) := by
  have top := hn.toLarge
  have a := one_le_mul_of_one_le_of_one_le (factor_one (k:=k) top) hr
  have r0 := zero_lt_one.trans_le hr
  have p := hn.pos
  have z : 2*(n:ℝ)^(8/100:ℝ) ≤ n := by
    rw [← log_le_log_iff (by positivity) p,log_mul (by norm_num) (by positivity),log_rpow p]
    linarith only [hn.long,log_two_lt_d9]
  have f : 2*(factor n k*r) ≤ n*r := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (factor_price hn hk) (by norm_num)).trans z) r0.le
  rcases XIII.cheap_six top gen a (l.radius (le_mul_of_one_le_left r0.le
      (factor_one top))) (by omega) v top.spare (cut_start top) (cut_lt top hk)
      highVol (ratio top hk) with e|e
  · exact (pay_early hn hr f e).radius (le_mul_of_one_le_left r0.le
      (one_le_rpow hn.one.le (by norm_num)))
  apply (recover hn mid gen a e).radius
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (factor_price hn hk) r0.le) (by positivity : 0 ≤ (n:ℝ)^(1/100:ℝ))).trans
  rw [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) r0.le

lemma renew (hn : Room n) (mid : XIII.MidExit n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r)
    (l : Level S r k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S r) (Tuples n t)) :
    Outcome S ((n:ℝ)^(1/10:ℝ)*r) ∨ Level S (log (n:ℝ)^15 * boost n k * r) t := by
  by_cases h : volume S (Cheap.factor n k*r) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · exact .inr (short hn.toLarge ht hr walk h)
  exact .inl (high hn mid gen hk hr l (kt.trans_le ht) (lt_of_not_ge h))

end

open Babai.Alt.Boot Babai.Alt.Slot
open Later (Rich Far stop root_big root_stop ramp_le permits permits_small permits_low
  stop_ramp reduction_ratio stop_first)

private lemma renew_stop_price (hn : Tall n) :
    log (n:ℝ)^15 * Cheap.boost n (stop n) ≤ (n:ℝ)^(1/10000:ℝ) := by
  have l := hn.plus
  have p := hn.pos
  have z : 0 < Cheap.boost n (stop n) := exp_pos _
  rw [←log_le_log_iff (by positivity) (by positivity), log_rpow p]
  linarith only [Initial.refresh hn (Initial.width_top hn), Initial.width_charge hn, l]

lemma finish (hn : Tall n) (mid : XIII.MidExit n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (v : Rich S r) (lev : Level S r (stop n)) :
    Outcome S ((n:ℝ)^(1892/10000:ℝ)*r) := by
  have l := root_big hn
  have u := root_stop hn
  have a := ramp_le hn
  have b := permits_small hn
  have c := hn.toLarge.spare
  have p := hn.pos
  have q := zero_lt_one.trans_le hr
  have big := stop_ramp hn
  have t0 : 0 < (Shuffle.ramp n:ℝ) := Nat.cast_pos.mpr (by omega)
  have small : 4*Shuffle.ramp n ≤ n := by
    have hi : (Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^4 :=
      (Nat.cast_le.mpr a).trans ((permits_low hn).trans
        (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide)))
    have y : 4*(Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ)=6+4 by decide,pow_add]
      exact mul_le_mul ((by linarith only [hn.L] : 4 ≤ log (n:ℝ)).trans
        (le_self_pow₀ (by linarith only [hn.L]) (by decide))) hi t0.le (by positivity)
    have e := hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 1))
    rw [rpow_one] at e
    exact_mod_cast y.trans e
  rcases XIII.cheap_six (u:=permits n) hn.toLarge gen hr lev (by omega) big
      (by omega) a (by omega) (v.permits hn) (reduction_ratio hn) with done|arrived
  · have p2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.size;omega)
    exact (pay_early hn.toRoom hr (mul_le_mul_of_nonneg_right p2 q.le) done).radius
      (le_mul_of_one_le_left q.le (one_le_rpow hn.one.le (by norm_num)))
  have reach : Babai.Reaches (ball S ((n:ℝ)^(1/10000:ℝ)*r)) (Tuples n (Shuffle.ramp n)) := by
    apply arrived.mono
    apply ball_mono
    have e : (Shuffle.ramp n:ℝ) ≤ log (n:ℝ)^2 :=
      (Nat.cast_le.mpr a).trans (permits_low hn)
    have price : 48*(Shuffle.ramp n:ℝ)^2 ≤ log (n:ℝ)^10 := by
      rw [show (10:ℕ) = 6 + 2*2 by decide,pow_add,pow_mul]
      exact mul_le_mul (le_trans (by linarith only [hn.L] : 48 ≤ log (n:ℝ))
        (le_self_pow₀ (by linarith only [hn.L]) (by decide)))
        (pow_le_pow_left₀ t0.le e _) (by positivity) (by positivity)
    have bound := price.trans (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/10^12 ≤ 1/10000)))
    linarith only [mul_le_mul_of_nonneg_right bound q.le]
  have up := le_mul_of_one_le_left q.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 1/10000))
  rcases renew hn.toRoom mid gen (by omega) (hr.trans up) (lev.radius up)
      big (a.trans b) reach with done|law
  · apply done.radius
    rw [← mul_assoc,←rpow_add p]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le
  have u' := law.radius (mul_le_mul_of_nonneg_right (renew_stop_price hn) (q.le.trans up))
  let R := (n:ℝ)^(179/1000:ℝ)*((n:ℝ)^(1/10000:ℝ)*((n:ℝ)^(1/10000:ℝ)*r))
  have z : 0 < R := by unfold R; positivity
  have top := hn.start_low
  have reach' : Babai.Reaches (ball S (12*(start n:ℝ)^2*(2*R+2*R)))
      (Tuples n (start n)) := by
    apply (Shuffle.short_ramp hn (by positivity) u').mono
    apply ball_mono
    change R ≤ _
    nlinarith only [z, mul_le_mul_of_nonneg_right (one_le_pow₀
      (Nat.one_le_cast.mpr (by omega : 1 ≤ start n)) (n:=2)) z.le]
  have base : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_rpow hn.one.le (by norm_num))
    (one_le_mul_of_one_le_of_one_le (one_le_rpow hn.one.le (by norm_num)) (hr.trans up))
  apply (recover hn.toRoom mid gen base reach').radius
  unfold R
  rw [←mul_assoc,←mul_assoc,←mul_assoc,←rpow_add p,←rpow_add p,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) q.le

section
open Initial (Ample width width_big bill step_size step)

private lemma renew_charge (hn : Tall n) (base : width n ≤ k) :
    exp (bill n (k+width n) - 508/10000*log (n:ℝ)) *
      (log (n:ℝ)^15 * Cheap.boost n k) * step n^width n ≤
      exp (bill n k - 508/10000*log (n:ℝ)) := by
  rw [exp_sub,exp_sub,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Initial.charge hn base) (exp_pos _).le

private lemma renew_last (hn : Tall n) (top : k ≤ stop n) :
    (n:ℝ)^(1/10:ℝ) * step n^width n ≤ exp (bill n k - 508/10000*log (n:ℝ)) := by
  have p := hn.pos
  have a := zero_lt_one.trans_le (step_size hn).1
  rw [←log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_rpow p,log_pow]
  linarith only [hn.plus,Initial.floor_bill top,Initial.width_charge hn,
    mul_le_mul_of_nonneg_left (step_size hn).2 (Nat.cast_nonneg (α:=ℝ) (width n))]

/-- Each renewal preserves the radius needed for the next block. -/
lemma run {k : ℕ} {r : ℝ} (mid : XIII.MidExit n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hn : Tall n) (amp : Ample n) (rad : (n:ℝ)^(161/100:ℝ) ≤ r)
    (chargeR : Initial.Tri.cost S ≤ r)
    (v : Rich S (n:ℝ)) (far : Far S) (base : width n ≤ k) (cap : k ≤ stop n+width n)
    (mix : Level S r (min k (stop n))) :
    Outcome S (exp (bill n k - 508/10000*log (n:ℝ))*r) := by
  have u := width_big hn
  have hr : 1 ≤ r := (one_le_rpow hn.one.le (by norm_num)).trans rad
  have p := zero_lt_one.trans_le hr
  rcases le_or_gt (stop n) k with top|low
  · rw [min_eq_right top] at mix
    have e : (n:ℝ) ≤ r := ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))).trans rad
    have rich : Rich S r := le_trans v (volume_le (ball_mono e))
    apply (finish hn mid gen hr rich mix).radius
    apply mul_le_mul_of_nonneg_right _ p.le
    rw [←log_le_iff_le_exp (by have := hn.pos;positivity),log_rpow hn.pos]
    have z : 0 ≤ (stop n:ℝ) - k + width n := by
      have y := Nat.cast_le (α:=ℝ) |>.mpr cap
      rw [Nat.cast_add] at y
      linarith only [y]
    unfold bill
    linarith only [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 11/10^8)
      (zero_le_one.trans (height_one n))) z]
  rw [min_eq_left low.le] at mix
  let t := min (k+width n) (stop n)
  have a : k < t := lt_min (by omega) low
  have b : t ≤ stop n := min_le_right _ _
  have c : t ≤ start n := b.trans ((stop_first hn).trans (first_stage hn.toLarge).top)
  have stepR := le_mul_of_one_le_left p.le (one_le_pow₀ (step_size hn).1 (n:=width n))
  have reach := Initial.on_block_quick hn amp chargeR v far (by omega) mix a.le (min_le_left _ _) b
  rcases renew hn.toRoom mid gen (u.trans base) (hr.trans stepR) (mix.radius stepR) a c reach
    with done|lev
  · rw [←mul_assoc] at done
    exact done.radius (mul_le_mul_of_nonneg_right (renew_last hn low.le) p.le)
  have bound : 1 ≤ log (n:ℝ)^15 * Cheap.boost n k := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith only [hn.L])) (Cheap.boost_one hn.toLarge)
  have grow := stepR.trans (le_mul_of_one_le_left (le_trans p.le stepR) bound)
  have res := run (k:=k+width n) mid gen hn amp (rad.trans grow) (chargeR.trans grow)
    v far (by omega) (by omega) lev
  rw [←mul_assoc,←mul_assoc] at res
  exact res.radius (mul_le_mul_of_nonneg_right (renew_charge hn base) p.le)
termination_by stop n - k

end

open Later Initial in
private lemma width_price (hn : Tall n) :
    bill n (width n) - 508/10000*log (n:ℝ) ≤ 1907/10000*log (n:ℝ) := by
  have hp := zero_lt_one.trans_le (height_one n)
  have l := hn.plus
  have h : (stop n:ℝ)*height n ≤ (10000:ℝ)*log (n:ℝ)+2*height n := by
    have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ (10000:ℝ)*log (n:ℝ)/height n)
    rw [stop,Nat.cast_add,Nat.cast_one]
    have q := mul_le_mul_of_nonneg_right x.le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne'] at q
    linarith only [q]
  have y := hn.logs
  rw [←ht hn] at y
  unfold bill
  linarith only [h,y,l]

lemma from_width (mid : XIII.MidExit n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hn : Tall n)
    (amp : Initial.Ample n) (v : Rich S (n:ℝ)) (far : Far S)
    (rad : (n:ℝ)^(161/100:ℝ) ≤ r) (chargeR : Initial.Tri.cost S ≤ r)
    (y : Level S r (Initial.width n)) :
    Outcome S ((n:ℝ)^(1907/10000:ℝ)*r) := by
  have w := Initial.width_top hn
  rw [← min_eq_left w] at y
  apply (run mid gen hn amp rad chargeR v far le_rfl (by omega) y).radius
  apply mul_le_mul_of_nonneg_right _ (le_trans (by positivity) rad)
  rw [←Real.le_log_iff_exp_le (by have := hn.pos; positivity),log_rpow hn.pos]
  exact width_price hn

end Diameter250.Faster
