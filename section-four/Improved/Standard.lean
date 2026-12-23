import Improved.Exit
import GroupDiameter.WholeGroup

/-!
# Two elementary estimates for the last tuple levels

Only the prefactor for bounded degrees depends on the unspecified absolute
constant in the whole-group theorem.  The exponent is numerical.
-/
noncomputable section
open Real Filter GroupDiameter Vtlean.NonVN Babai.Alt
namespace Diameter250
variable {n t : ℕ} {a p C : ℝ}

lemma absorb (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ)^e := by
  filter_upwards [eventually_room, eventually_log (log (max C 1) / e)] with n hn h
  apply (le_max_left C 1).trans
  rw [← log_le_log_iff (zero_lt_one.trans_le (le_max_right _ _))
    (rpow_pos_of_pos hn.pos _),log_rpow hn.pos, mul_comm]
  exact (div_le_iff₀ he).mp h

lemma log_decimal (k : ℕ) {x : ℝ} (hx : 0 < x) :
    log (x * (10:ℝ)^k) ≤ (x-1) + k * (2303/1000:ℝ) := by
  have ten : log 10 ≤ 2303/1000 := by
    rw [show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9,Real.log_five_lt_d9]
  rw [log_mul hx.ne' (by positivity),log_pow]
  exact add_le_add (log_le_sub_one_of_pos hx) (mul_le_mul_of_nonneg_left ten (Nat.cast_nonneg _))

end Diameter250
