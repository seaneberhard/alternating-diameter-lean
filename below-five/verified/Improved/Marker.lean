import Improved.BridgeBand
import Improved.Trial
import Reduction.Rotation

/-!
# Three landmarks for the initial tuple law

We advance one entry per step. After each block of steps we renew
the sampling law. At 10000 log n / log log n a single volume estimate
takes us to the intermediate doubling argument.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Alt.Boot Babai.Alt.Slot
namespace Diameter250.Later
variable {n t k j : ℕ} {r R : ℝ} {S : Finset (A n)}

def root (n : ℕ) := ⌈√(log (n:ℝ))⌉₊
def stop (n : ℕ) := ⌈(10000:ℝ) * log (n:ℝ)/height n⌉₊ + 1
def permits (n : ℕ) := ⌈log (n:ℝ)^(1893/1000:ℝ)⌉₊

lemma ht (hn : Tall n) : height n = log (log (n:ℝ)) :=
  max_eq_right (by linarith only [hn.deep])

lemma lowerH (hn : Tall n) : 10^60 ≤ height n := by rw [ht hn];exact hn.deep

lemma hs (hn : Tall n) : 10^12 * height n ≤ √(log (n:ℝ)) := by
  have p := hn.plus
  have h := Real.log_le_rpow_div p.le (show (0:ℝ) < 1/4 by norm_num)
  have v : 4*10^12 ≤ log (n:ℝ)^(1/4:ℝ) := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos p _),log_rpow p]
    apply (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4*10^12)).trans
    linarith only [hn.deep]
  have w := mul_le_mul_of_nonneg_right v (rpow_pos_of_pos p (1/4)).le
  rw [← rpow_add p,show (1:ℝ)/4 + 1/4 = 1/2 by norm_num,← Real.sqrt_eq_rpow] at w
  rw [ht hn]
  linarith only [h,w]

lemma root_lo (hn : Tall n) : 10^12*height n ≤ (root n:ℝ) :=
  (hs hn).trans (Nat.le_ceil _)

lemma root_big (hn : Tall n) : 15000 ≤ root n := by
  exact_mod_cast (show (15000:ℝ) ≤ root n by linarith only [root_lo hn,lowerH hn])

lemma root_hi (hn : Tall n) : (root n:ℝ) ≤ 2 * √(log (n:ℝ)) := by
  have u := Nat.ceil_lt_add_one (sqrt_nonneg (log (n:ℝ)))
  unfold root
  linarith only [hs hn,lowerH hn,u]

lemma root_stop (hn : Tall n) : root n ≤ stop n := by
  have v := hs hn
  have y := mul_le_mul_of_nonneg_right v (sqrt_nonneg (log (n:ℝ)))
  rw [← sq,Real.sq_sqrt hn.plus.le] at y
  have u : (root n:ℝ) ≤ (10000:ℝ) * log (n:ℝ)/height n := by
    have p := zero_lt_one.trans_le (height_one n)
    rw [le_div_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_right (root_hi hn) p.le,y,hn.plus]
  exact (Nat.cast_le (α:=ℝ) |>.mp (u.trans (Nat.le_ceil _))).trans (Nat.le_succ _)

lemma short_stop (hn : Tall n) : 10^8 * (stop n:ℝ) ≤ log (n:ℝ) := by
  have p := zero_lt_one.trans_le (height_one n)
  have x := hn.plus
  have a : 10^10*((10000:ℝ)*log (n:ℝ)/height n) ≤ log (n:ℝ) := by
    rw [← mul_div_assoc,div_le_iff₀ p]
    linarith only [mul_le_mul_of_nonneg_left (lowerH hn) x.le,x]
  have b := Nat.ceil_lt_add_one (by positivity : 0 ≤ (10000:ℝ)*log (n:ℝ)/height n)
  rw [stop,Nat.cast_add,Nat.cast_one]
  linarith only [a,b,hn.long]

lemma stop_first (hn : Tall n) : stop n ≤ first n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  linarith only [short_stop hn,hn.plus]

lemma stop_ramp (hn : Tall n) : stop n < Shuffle.ramp n := by
  have y : log (n:ℝ) ≤ log (n:ℝ)^(1886/1000:ℝ) := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_le (by linarith only [hn.L]) (by norm_num))
  exact Nat.lt_ceil.mpr (lt_of_lt_of_le (by linarith only [short_stop hn,hn.plus]) y)

lemma ramp_le (hn : Tall n) : Shuffle.ramp n ≤ permits n :=
  Nat.ceil_mono (rpow_le_rpow_of_exponent_le (by linarith only [hn.L]) (by norm_num))

lemma permits_hi (hn : Tall n) : (permits n:ℝ) ≤ 2 * log (n:ℝ)^(1893/1000:ℝ) := by
  have h : 1 ≤ log (n:ℝ)^(1893/1000:ℝ) :=
    one_le_rpow (by linarith only [hn.L]) (by norm_num)
  unfold permits
  linarith only [Nat.ceil_lt_add_one (zero_le_one.trans h),h]

lemma ramp_log (hn : Tall n) :
    log (Shuffle.ramp n:ℝ) ≤ 1887/1000 * height n := by
  have l := hn.plus
  have h : 1 ≤ log (n:ℝ)^(1886/1000:ℝ) :=
    one_le_rpow (by linarith only [hn.L]) (by norm_num)
  have a : (Shuffle.ramp n:ℝ) ≤ 2 * log (n:ℝ)^(1886/1000:ℝ) := by
    unfold Shuffle.ramp
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans h),h]
  apply (log_le_log (Nat.cast_pos.mpr (by have := Shuffle.ramp_large hn.toRoom;omega)) a).trans
  rw [log_mul (by norm_num) (by positivity),log_rpow l,ht hn]
  linarith only [hn.deep,Real.log_two_lt_d9]

end Diameter250.Later
