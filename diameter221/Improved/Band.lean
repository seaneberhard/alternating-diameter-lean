import Improved.Jump
import Improved.Trial

/-!
# The intermediate range of tuple levels

Here log(n)^(23/20) ≤ t ≤ log(n)^4. In this band we can reserve
(log t)^2 indices for each rotating block, without losing the gain
from appending short cycles.
-/
noncomputable section
open Real Filter Babai.Alt
namespace Diameter250

structure Tall (n : ℕ) : Prop extends Room n where
  deep : 10^60 ≤ Real.log (Real.log (n:ℝ))

lemma eventually_tall : ∀ᶠ n : ℕ in atTop, Tall n := by
  filter_upwards [eventually_room,eventually_log (exp (10^60))] with n hn h
  exact ⟨hn,(le_log_iff_exp_le hn.plus).mpr h⟩

namespace Shuffle
variable {n t : ℕ}

def gate (n : ℕ) := ⌈log (n:ℝ)^(23/20:ℝ)⌉₊

structure Band (n t : ℕ) : Prop where
  tall : Tall n
  above : gate n ≤ t
  below : t < start n

def amount (n t : ℕ) := (t:ℝ)*log (t:ℝ)/log (n:ℝ)

namespace Band
variable (d : Band n t)
include d

lemma lower : log (n:ℝ)^(23/20:ℝ) ≤ t :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr d.above)

lemma upper : (t:ℝ) ≤ log (n:ℝ)^4 :=
  (Nat.lt_ceil.mp d.below).le

lemma big : log (n:ℝ) ≤ (t:ℝ) :=
  (rpow_one _).symm.le.trans ((rpow_le_rpow_of_exponent_le
    (by linarith only [d.tall.L]) (by norm_num : (1:ℝ) ≤ 23/20)).trans d.lower)

lemma roomy : Room t := by
  have x := d.tall
  have y : 10^60 ≤ log (t:ℝ) := x.deep.trans (log_le_log x.plus d.big)
  have z : 10000 ≤ t := by exact_mod_cast (x.L.trans d.big)
  exact ⟨⟨z, (by norm_num : (10:ℝ)^20 ≤ 10^60).trans y⟩,y⟩

lemma ratio : 1000*log (t:ℝ) ≤ log (n:ℝ) := by
  have h := log_le_log d.roomy.pos d.upper
  rw [log_pow] at h
  push_cast at h
  linarith only [h,d.tall.ll,d.tall.logs]

lemma n_room : 6*t ≤ n := by
  have x := d.tall
  have l : 1 ≤ log (n:ℝ) := by linarith only [x.L]
  have r : 6*(t:ℝ) ≤ log (n:ℝ)^10 := by
    have a : 6 ≤ log (n:ℝ)^6 := (by linarith only [x.L] : 6 ≤ log (n:ℝ)).trans
      (le_self_pow₀ l (by decide))
    convert mul_le_mul a d.upper (by positivity) (by positivity) using 1
    ring
  have h := x.spare.trans (rpow_le_rpow_of_exponent_le x.one.le
    (by norm_num : (1:ℝ)/10^12 ≤ 1))
  rw [rpow_one] at h
  exact_mod_cast r.trans h

lemma spare : 10^8 * log (t:ℝ)^5 ≤ (t:ℝ)^(1/100:ℝ) := by
  have y := d.roomy
  have r : 10^8 ≤ log (t:ℝ)^5 :=
    (by linarith only [y.long] : 10^8 ≤ log (t:ℝ)).trans
      (le_self_pow₀ (by linarith only [y.L]) (by decide))
  apply (mul_le_mul_of_nonneg_right r (by have := y.plus; positivity : 0 ≤ log (t:ℝ)^5)).trans
  rw [← pow_add]
  exact y.spare.trans (rpow_le_rpow_of_exponent_le y.one.le (by norm_num))

lemma enough : (t:ℝ)^(3/25:ℝ) * (10^8*log (t:ℝ)^5) ≤ amount n t := by
  have x := d.tall
  have y := d.roomy
  have h : log (n:ℝ) ≤ (t:ℝ)^(20/23:ℝ) := by
    apply le_trans _ (rpow_le_rpow (by have := x.plus;positivity) d.lower
      (by norm_num : (0:ℝ) ≤ 20/23))
    rw [← rpow_mul x.plus.le,show (23:ℝ)/20*(20/23) = 1 by norm_num,rpow_one]
  unfold amount
  rw [le_div_iff₀ x.plus]
  have a := y.plus
  have b := x.plus
  have c := y.pos
  apply (mul_le_mul (mul_le_mul_of_nonneg_left d.spare (by positivity)) h b.le
    (by positivity)).trans
  rw [← rpow_add c,← rpow_add c]
  apply le_trans _ (le_mul_of_one_le_right c.le (by linarith only [y.L]))
  simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le y.one.le
    (by norm_num : (3:ℝ)/25+1/100+20/23 ≤ 1))

lemma enough_small : 10^8*log (t:ℝ)^5 ≤ amount n t := by
  have p := d.roomy.plus
  exact (le_mul_of_one_le_left (by positivity)
    (one_le_rpow d.roomy.one.le (by norm_num : (0:ℝ) ≤ 3/25))).trans d.enough

lemma positive : 0 < amount n t := by
  have p := d.roomy.plus
  exact lt_of_lt_of_le (by positivity) d.enough_small

lemma tiny : 1000*amount n t ≤ t := by
  unfold amount
  rw [← mul_div_assoc,div_le_iff₀ d.tall.plus]
  linarith only [mul_le_mul_of_nonneg_left d.ratio d.roomy.pos.le]

lemma spare_fifth : 10^8 * log (t:ℝ)^5 ≤ log (n:ℝ) := by
  have x := d.tall
  have l := x.plus
  apply d.spare.trans
  apply (Real.rpow_le_rpow d.roomy.pos.le d.upper (by norm_num : (0:ℝ) ≤ 1/100)).trans
  rw [← rpow_natCast_mul l.le]
  exact (rpow_le_rpow_of_exponent_le (by linarith only [x.L])
    (by norm_num : (↑(4:ℕ):ℝ)*(1/100) ≤ 1)).trans (rpow_one _).le

end Band
end Shuffle
end Diameter250
