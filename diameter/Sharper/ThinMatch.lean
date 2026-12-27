import MotionVolume
import WeightedMove

noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinMatch
open GridVolume (K)

/-- The number of grid restrictions times the largest permitted atom
eventually leaves at least three quarters of the mass off the diagonal. -/
theorem matching (q : ℕ) {a α : ℝ} (ha : 0 ≤ a) (hab : a < α) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^(K n * q * ⌈(n : ℝ)^a⌉₊) *
      exp (-((n : ℝ)^α)/10) ≤ 1/4 := by
  filter_upwards [eventually_room, eventually_log (660 * (q : ℝ)),
    MotionVolume.log_power 3 hab, absorb 30 (ha.trans_lt hab)] with n hn hq grow large
  have L : 1 ≤ log (n : ℝ) := by linarith only [hn.L]
  have lp := hn.plus
  have one : 1 ≤ (n : ℝ)^a := one_le_rpow hn.one.le ha
  have kp : (K n : ℝ) ≤ 11 * log (n : ℝ) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * log (n : ℝ))).le.trans
      (by linarith only [L])
  have width : (⌈(n : ℝ)^a⌉₊ : ℝ) ≤ 2 * (n : ℝ)^a :=
    (Nat.ceil_lt_add_one (zero_le_one.trans one)).le.trans (by linarith only [one])
  have count : ((K n * q * ⌈(n : ℝ)^a⌉₊ : ℕ) : ℝ) ≤
      (n : ℝ)^α / (30 * log (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have prod := mul_le_mul (mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg q))
      width (Nat.cast_nonneg _) (by positivity)
    have cost := mul_le_mul_of_nonneg_right hq
      (show 0 ≤ log (n : ℝ)^2 * (n : ℝ)^a by positivity)
    linarith only [mul_le_mul_of_nonneg_right prod lp.le, cost, grow]
  have hn2 : 2 ≤ n := by have := hn.size; omega
  exact (WeightedMove.matching hn2 le_rfl count le_rfl large).trans (by norm_num)

end Diameter250.Faster.Independent.ThinMatch
end
