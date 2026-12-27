import Improved.TwoToThree

/-!
# Word length of the first transports on triples and quadruples

The obstruction uses words of at most quadratic length. When the
volume condition holds earlier we can shorten these words. The
passage from expansion to transport takes polylogarithmically many steps.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

lemma spare_factor (hn : Tall n) : 6*(n:ℝ)^2 ≤ (n:ℝ)^(203/100:ℝ) := by
  have t := hn.pos
  rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_rpow t]
  push_cast
  linarith only [hn.L,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

lemma available (hn : Tall n) : cost S ≤ (n:ℝ)^(203/100:ℝ) := by
  apply le_trans _ (spare_factor hn)
  have b := le_self_pow₀ hn.one.le (by decide : (2:ℕ) ≠ 0)
  have a := anchor_le hn S
  unfold cost
  linarith only [b,a,mul_le_mul_of_nonneg_left a hn.pos.le]

lemma cost_quick (hn : Tall n)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ))) :
    cost S ≤ (n:ℝ)^(161/100:ℝ) := by
  have c : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)*(n:ℝ) :=
    le_mul_of_one_le_right (by positivity) hn.one.le
  have e : 6*((n:ℝ)^(1/1000:ℝ)*(n:ℝ)) ≤ (n:ℝ)^(161/100:ℝ) := by
    have pos := hn.pos
    rw [←rpow_add_one pos.ne',←log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow hn.pos,log_rpow hn.pos]
    linarith only [hn.L,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  rw [cost,anchor_eq v]
  linarith only [c,e]

lemma pay_quick (hn : Tall n) : 122*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/1000:ℝ) := by
  have l := hn.plus
  have t := hn.pos
  have n1 : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have price_pos : 0 < margin n := by have := (margin_size hn).1;omega
  let u := (margin n:ℝ)^5
  have pos : 1 ≤ u := one_le_pow₀ (Nat.one_le_cast.mpr price_pos)
  have u0 := zero_lt_one.trans_le pos
  have x : 1 ≤ log (n:ℝ)^2 := one_le_pow₀ n1
  have c : (countSteps n (margin n^5):ℝ) ≤ 5*u*log (n:ℝ)^2 := by
    rw [countSteps,Nat.cast_pow]
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    change (u+1)*(log (n:ℝ)^2+1)+1 ≤ _
    nlinarith only [pos,x,mul_le_mul pos x zero_le_one u0.le,
      le_mul_of_one_le_left (by positivity : 0 ≤ log (n:ℝ)^2) pos,
      le_mul_of_one_le_right u0.le x]
  have m : (margin n:ℝ) ≤ 101*log (n:ℝ)^2 := by
    unfold margin
    linarith only [x,Nat.ceil_lt_add_one (show 0 ≤ 100*log (n:ℝ)^2 by positivity)]
  have k := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr price_pos) m
  rw [log_mul (by norm_num) (by positivity),log_pow] at k
  apply (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 122)).trans
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) u0.ne',log_pow,log_rpow t]
  rw [log_pow]
  push_cast at k ⊢
  have fee : 12*log (log (n:ℝ)) + 1000 ≤ 1/1000*log (n:ℝ) := by
    linarith only [hn.long,hn.toRoom.logs,hn.deep]
  linarith! only [k,fee,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 122),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101)]

lemma pay (hn : Tall n) : 122*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/100:ℝ) :=
  (pay_quick hn).trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))

theorem third (hn : Tall n) (mix : Level S ((n:ℝ)^(201/100:ℝ)) 2)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 3 ≤ stop n) :
    Reaches (ball S ((n:ℝ)^(202/100:ℝ))) (Tuples n 3) := by
  have t := hn.pos
  let r := (n:ℝ)^(201/100:ℝ)
  have hr : (n:ℝ) ≤ r := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have b : Grows S (r+(3*(10*r)+3*(10*r))) 3 (margin n^5*1) :=
    Duo.expansion hn hr mix v far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (pay hn)
    (show 0 ≤ (n:ℝ)^(201/100:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [←rpow_add t]
  norm_num

theorem fourth (hn : Tall n) (mix : Level S ((n:ℝ)^(203/100:ℝ)) 3)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 4 ≤ stop n) :
    Reaches (ball S ((n:ℝ)^(204/100:ℝ))) (Tuples n 4) := by
  have t := hn.pos
  let r := (n:ℝ)^(203/100:ℝ)
  have c : 14*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/100:ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ) ≤ 122)
      (Nat.cast_nonneg _)).trans (pay hn)
  have b : Grows S (r+(3*r+3*r)) 4 (margin n^5*1) := expansion hn (available hn) mix v far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right c
    (show 0 ≤ (n:ℝ)^(203/100:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [←rpow_add t]
  norm_num

theorem third_quick (hn : Tall n) (mix : Level S ((n:ℝ)^(1613/1000:ℝ)) 2)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 3 ≤ stop n) :
    Reaches (ball S ((n:ℝ)^(1614/1000:ℝ))) (Tuples n 3) := by
  have t := hn.pos
  let r := (n:ℝ)^(1613/1000:ℝ)
  have hr : (n:ℝ) ≤ r := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have b : Grows S (r+(3*(10*r)+3*(10*r))) 3 (margin n^5*1) :=
    Duo.expansion hn hr mix v far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (pay_quick hn)
    (show 0 ≤ (n:ℝ)^(1613/1000:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [←rpow_add t]
  norm_num

theorem fourth_quick (hn : Tall n) (mix : Level S ((n:ℝ)^(1617/1000:ℝ)) 3)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) (far : Far S) (top : 4 ≤ stop n)
    (hr : cost S ≤ (n:ℝ)^(1617/1000:ℝ)) :
    Reaches (ball S ((n:ℝ)^(1618/1000:ℝ))) (Tuples n 4) := by
  have t := hn.pos
  let r := (n:ℝ)^(1617/1000:ℝ)
  have c : 14*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/1000:ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ) ≤ 122)
      (Nat.cast_nonneg _)).trans (pay_quick hn)
  have b : Grows S (r+(3*r+3*r)) 4 (margin n^5*1) := expansion hn hr mix v far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  unfold r
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right c
    (show 0 ≤ (n:ℝ)^(1617/1000:ℝ) by positivity)).trans_eq ?_)
  · exact le_of_eq (by ring)
  rw [←rpow_add t]
  norm_num

end Diameter250.Initial.Tri
