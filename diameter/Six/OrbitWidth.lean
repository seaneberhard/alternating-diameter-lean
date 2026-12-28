import Improved.Boot
import Improved.TwoToThree
import Improved.ThreeToFour
import Six.OrbitConversion

/-!
# The low volume branch at the reduced radius

Adapted from Sharper/NextBase.lean, lines 244–374 at af8021f. We replace the
volume test with the one in paper.tex lines 454–456, 2475–2479 and 3211–3226,
leaving the starting radius and all actual route lengths unchanged.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
open Diameter250 Six.OrbitConversion

namespace Six.OrbitWidth
variable {n : ℕ} {u : ℝ} {S : Finset (A n)}

section
open Diameter250.Initial Diameter250.Initial.Tri

lemma tiny_cost (hn : Tall n)
    (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ))) :
    cost S ≤ (n:ℝ)^(100101/100000:ℝ) := by
  have c : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(1/1000:ℝ)*(n:ℝ) :=
    le_mul_of_one_le_right (by positivity) hn.one.le
  have e : 6*((n:ℝ)^(1/1000:ℝ)*(n:ℝ)) ≤ (n:ℝ)^(100101/100000:ℝ) := by
    have pos := hn.pos
    rw [←rpow_add_one pos.ne',←log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow hn.pos,log_rpow hn.pos]
    linarith only [hn.long,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  rw [cost,anchor_eq v]
  linarith only [c,e]

private lemma tiny_pay (hn : Tall n) : 122*(countSteps n (margin n^5):ℝ) ≤ (n:ℝ)^(1/100000:ℝ) := by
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
  have fee : 12*log (log (n:ℝ)) + 1000 ≤ 1/100000*log (n:ℝ) := by
    linarith only [hn.long,hn.toRoom.logs,hn.deep]
  linarith! only [k,fee,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 122),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 101)]


private lemma third (hn : Tall n) (lo : 100101/100000 ≤ u)
    (mix : Level S ((n:ℝ)^(u+11/1000000)) 2)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S) (top : 3 ≤ Later.stop n) :
    Reaches (ball S ((n:ℝ)^(u+21/1000000))) (Tuples n 3) := by
  let R := (n:ℝ)^(u+11/1000000)
  have hr : (n:ℝ) ≤ R := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo]))
  have b : Grows S (R+(3*(10*R)+3*(10*R))) 3 (Tri.margin n^5*1) :=
    Duo.expansion hn hr mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (tiny_pay hn)
    (show 0 ≤ (n:ℝ)^(u+11/1000000) by positivity)).trans_eq ?_)
  · unfold R
    exact le_of_eq (by ring)
  rw [←rpow_add hn.pos, show (1:ℝ)/100000+(u+11/1000000) = u+21/1000000 by ring]

private lemma fourth (hn : Tall n) (mix : Level S ((n:ℝ)^(u+32/1000000)) 3)
    (v : Later.Rich S (n:ℝ)) (far : Later.Far S) (top : 4 ≤ Later.stop n)
    (hr : Tri.cost S ≤ (n:ℝ)^(u+32/1000000)) :
    Reaches (ball S ((n:ℝ)^(u+42/1000000))) (Tuples n 4) := by
  have c : 14*(countSteps n (Tri.margin n^5):ℝ) ≤ (n:ℝ)^(1/100000:ℝ) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (14:ℝ) ≤ 122)
      (Nat.cast_nonneg _)).trans (tiny_pay hn)
  let R := (n:ℝ)^(u+32/1000000)
  have b : Grows S (R+(3*R+3*R)) 4 (Tri.margin n^5*1) :=
    Tri.expansion hn hr mix (v.small hn.toRoom) far top
  rw [mul_one] at b
  apply (b.transport hn (by positivity) (by push_cast;linarith only [hn.L])).mono
  apply ball_mono
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right c
    (show 0 ≤ (n:ℝ)^(u+32/1000000) by positivity)).trans_eq ?_)
  · unfold R
    exact le_of_eq (by ring)
  rw [←rpow_add hn.pos, show (1:ℝ)/100000+(u+32/1000000) = u+42/1000000 by ring]

end

theorem quick_width (hn : Tall n) (amp : Initial.Ample n)
    (v : Later.Rich S ((n:ℝ)^(1/1000:ℝ))) (far : Later.Far S)
    (lo : 100101/100000 ≤ u) (_hi : u ≤ 2)
    (small : volume S ((n:ℝ)^(u+221/10000)) < (n:ℝ)^(1/100000:ℝ))
    (pair : Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2)) :
    Level S ((n:ℝ)^(u+65/1000000)) (Initial.width n) := by
  have w := Initial.width_top hn
  have z := Initial.width_big hn
  have t := w.trans ((Later.stop_first hn).trans (first_stage hn.toLarge).top)
  have radius : (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ) :=
    (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq
      (rpow_one _)
  have rich : Later.Rich S (n:ℝ) := le_trans v (volume_le (ball_mono radius))
  have short := tiny_cost hn (v.small hn.toRoom)
  have two := mix_at (e:=u+11/1000000) hn small (by decide : 1 ≤ 2) (by omega)
    (by linarith) (by linarith) pair
  have three := mix_at (d:=u+21/1000000) (e:=u+32/1000000) hn small (by decide : 1 ≤ 3)
    (by omega) (by linarith) (by linarith) (third hn lo two rich far (by omega))
  have ok : Initial.Tri.cost S ≤ (n:ℝ)^(u+32/1000000) :=
    short.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [lo]))
  have four := mix_at (d:=u+42/1000000) (e:=u+53/1000000) hn small (by decide : 1 ≤ 4)
    (by omega) (by linarith) (by linarith) (fourth hn three rich far (by omega) ok)
  have rad : Initial.Tri.cost S ≤ (n:ℝ)^(u+53/1000000) :=
    ok.trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))
  have reach := Initial.on_block_quick hn amp rad rich far (by decide) four
    (by omega : 4 ≤ Initial.width n) (by omega) w
  have price : Initial.step n^Initial.width n*(n:ℝ)^(u+53/1000000) ≤ (n:ℝ)^(u+54/1000000) := by
    have p := hn.pos
    have pos := zero_lt_one.trans_le (Initial.step_size hn).1
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow p,log_rpow p]
    linarith only [Initial.width_charge hn,mul_le_mul_of_nonneg_left (Initial.step_size hn).2
      (Nat.cast_nonneg (α:=ℝ) (Initial.width n)),hn.plus]
  exact mix_at (d:=u+54/1000000) hn small (by omega) t (by linarith) (by linarith)
    (reach.mono (ball_mono price))

theorem ramp_law (hn : Tall n)
    (small : volume S ((n:ℝ)^(u+221/10000)) < (n:ℝ)^(1/100000:ℝ))
    (reach : Babai.Reaches (ball S ((n:ℝ)^(u+66/1000000))) (Tuples n (Shuffle.ramp n))) :
    Level S ((n:ℝ)^(u+77/1000000)) (Shuffle.ramp n) :=
  mix_at hn small (by have := Shuffle.ramp_large hn.toRoom; omega)
    ((Later.ramp_le hn).trans (Later.permits_small hn)) (by linarith) (by linarith) reach

end Six.OrbitWidth
