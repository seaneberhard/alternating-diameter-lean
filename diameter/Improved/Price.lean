import Improved.Layout
import Improved.Average

/-!
# Paying for the temporary coordinates

Each of the ordinary block fee and the moment of the free cycle count
costs at most exp(j/10000). The discounted fee for a shortage is at most
one. These estimates have ample slack for the shortening step.
-/
noncomputable section
open Real Filter Babai.Alt GroupDiameter
namespace Diameter250.Shuffle
variable {n t b h k m s j v : ℕ}

lemma log_fee (d : Room t) (mt : m ≤ t) :
    log (fee t m s) ≤ 16 + 6*s*log (t:ℝ) := by
  have p := d.pos
  have a : (m:ℝ)*t+1 ≤ (t:ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr mt) p.le,
      mul_le_mul_of_nonneg_right (show 2 ≤ (t:ℝ) by linarith only [d.long,Real.log_le_sub_one_of_pos d.pos]) (sq_nonneg (t:ℝ)),
      one_le_pow₀ (n:=2) d.one.le]
  have l := log_le_log (by positivity) a
  rw [log_pow] at l
  unfold fee
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast at l ⊢
  linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) s),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]

namespace Layout
variable (a : Layout n t b h k m s j)
include a

lemma j_small : 1000*j ≤ t := by
  exact_mod_cast (show 1000*(j:ℝ) ≤ t by
    linarith only [a.limit,a.band.positive,a.band.tiny])

lemma j_large : 10^6 * (toll n t * log (t:ℝ)) ≤ j := by
  have y := a.band.roomy
  have l : log (t:ℝ) ≤ log (t:ℝ)^5 := le_self_pow₀ (by linarith only [y.L]) (by decide)
  have p : 0 < toll n t := exp_pos _
  linarith only [mul_le_mul_of_nonneg_left l p.le,a.band.enough,a.added,
    mul_pos p y.plus]

lemma j_log : 10^6 * log (t:ℝ) ≤ j := by
  have p := a.band.roomy
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left p.plus.le
    a.band.toll_big) (by norm_num)).trans a.j_large

lemma sj : s ≤ j :=
  (Nat.le_mul_of_pos_right s a.mp).trans_eq a.size

lemma mt : m ≤ t := by
  have h : 0 < j := Nat.cast_pos (α:=ℝ) |>.mp
    (lt_of_lt_of_le (by have := a.band.roomy.plus; positivity) a.j_log)
  have e : 0 < s := Nat.pos_of_mul_pos_right (a.size.symm ▸ h : 0 < s*m)
  have := a.j_small
  exact (Nat.le_mul_of_pos_left m e).trans (a.size.le.trans (by omega))

lemma regular : fee t m s ≤ exp ((j:ℝ)/10000) := by
  have p := a.band.roomy
  have ms : 10^6 * log (t:ℝ) ≤ m := by
    nlinarith only [p.long,a.low,p.plus]
  have q : (s:ℝ)*m = j := by exact_mod_cast a.size
  rw [← log_le_iff_le_exp (by unfold fee; positivity)]
  linarith only [a.j_log,p.L,log_fee (s:=s) p a.mt,q,
    mul_le_mul_of_nonneg_left ms (Nat.cast_nonneg (α:=ℝ) s)]

lemma exponent : (n:ℝ)^(2*j/(h:ℝ)) ≤ toll n t := by
  have d := a.band
  have hp : 0 < (h:ℝ) := Nat.cast_pos.mpr a.hp
  have lp := d.tall.plus
  rw [← log_le_log_iff (Real.rpow_pos_of_pos d.tall.pos _) (show 0 < toll n t from exp_pos _),
    log_rpow d.tall.pos,toll,log_exp,div_mul_eq_mul_div,div_le_iff₀ hp]
  have lim := a.limit
  unfold amount at lim
  rw [← mul_div_assoc, le_div_iff₀ lp] at lim
  linarith only [lim, mul_le_mul_of_nonneg_right a.wide (zero_le_one.trans d.room),
    mul_pos d.roomy.pos (zero_lt_one.trans_le d.room)]

lemma moment : ((h+1:ℝ)^((n:ℝ)^(2*j/(h:ℝ)))) ≤ exp ((j:ℝ)/10000) := by
  have y := a.band.roomy
  have ht : h+1 ≤ t := by have := a.half; have := a.hp; omega
  have hlog : log ((h:ℝ)+1) ≤ log (t:ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast ht)
  rw [← log_le_iff_le_exp (by positivity), log_rpow (by positivity)]
  apply (mul_le_mul a.exponent hlog (log_nonneg (by simp)) (zero_le_one.trans a.band.toll_big)).trans
  linarith only [a.j_large,Nat.cast_nonneg (α:=ℝ) j]

lemma room_fee : 10^6 * log (t:ℝ)^6 ≤ log (n:ℝ) := by
  have p := a.band.roomy
  have d := a.band
  have x := d.tall
  have l := x.plus
  have r : 10^6 * log (t:ℝ)^6 ≤ log (t:ℝ)^10 := by
    rw [show (10:ℕ) = 4+6 by decide,pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (show 10^6 ≤ log (t:ℝ) by linarith only [p.long]).trans
      (le_self_pow₀ (by linarith only [p.L]) (by decide))
  apply (r.trans p.spare).trans
  apply (Real.rpow_le_rpow p.pos.le d.upper (by norm_num : (0:ℝ) ≤ 1/10^12)).trans
  rw [← rpow_natCast_mul l.le]
  exact (rpow_le_rpow_of_exponent_le (by linarith only [x.L])
    (by norm_num : (↑(4:ℕ):ℝ)*(1/10^12) ≤ 1)).trans (rpow_one _).le

lemma tail : 8*j*log (t:ℝ) ≤ b/(2*(m:ℝ)) := by
  have p := a.band.roomy
  have tp := p.pos
  have lp := p.plus
  have nl := a.band.tall.plus
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr a.mp
  have large : 4000*(j:ℝ)*log (t:ℝ)*m^2 ≤ t := by
    have limit : (j:ℝ) ≤ 245/1000 * ((t:ℝ)*log (t:ℝ)/log (n:ℝ)) := by
      apply a.limit.trans
      unfold amount
      gcongr
      exact a.band.dist_le
    have cost := mul_le_mul limit (pow_le_pow_left₀ mp.le a.cap 2)
      (sq_nonneg (m:ℝ)) (by have := a.band.positive; positivity)
    have z := mul_le_mul_of_nonneg_left cost lp.le
    field_simp at z
    apply le_of_mul_le_mul_right _ nl
    linarith only [mul_le_mul_of_nonneg_right z lp.le,mul_le_mul_of_nonneg_left a.room_fee tp.le,
      mul_pos tp nl]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ mp
  linarith only [large,a.many]

lemma exceptional : fee t 1 j * 2^s * exp (-(b:ℝ)/(2*m)) ≤ 1 := by
  have p := a.band.roomy
  have js : (s:ℝ) ≤ j := Nat.cast_le.mpr a.sj
  have l : (j:ℝ) ≤ j*log (t:ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [p.L])
  have y := a.tail
  rw [← log_le_log_iff (by unfold fee; positivity) (by norm_num),log_one,
    log_mul (by unfold fee; positivity) (by positivity),log_exp,
    log_mul (by unfold fee;positivity) (by positivity),log_pow,neg_div]
  linarith only [y,js,l,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) s),
    log_fee (s:=j) p (by have := p.size; omega : 1 ≤ t),a.j_log,p.L]

end Layout
end Diameter250.Shuffle
