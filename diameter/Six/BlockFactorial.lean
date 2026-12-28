import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The factorial estimate for two matchings in paper.tex 1643–1656.
We use all h places, so b counts singleton cycles as well.
-/

namespace Six.BlockFactorial

open Real

/-- At fixed even sum the product of the factorials is smallest in the middle. -/
theorem balanced_factorial {f g b : ℕ} (h : f + g = b + b) :
    b.factorial * b.factorial ≤ f.factorial * g.factorial := by
  have hc := Nat.choose_le_middle g (f + g)
  rw [show (f + g) / 2 = b by omega] at hc
  apply le_of_mul_le_mul_left _ (Nat.choose_pos (show g ≤ f + g by omega))
  calc
    _ ≤ (f + g).choose b * (b.factorial * b.factorial) := Nat.mul_le_mul_right _ hc
    _ = (f + g).factorial := by rw [h, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
    _ = _ := by rw [← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]

theorem matching_factorial (u v : ℕ) :
    (u + v).factorial ≤ 2 ^ (u + v) * u.factorial * v.factorial := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial u v]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

/-- The exponential series gives the needed factorial estimate without asymptotics. -/
theorem power_bound {h a b : ℕ} (hb : 0 < b) (hha : h ≤ a) :
    (h : ℝ)^b ≤ (exp 1 * a / b)^b * (b.factorial : ℝ) := by
  have hp : 0 < (b : ℝ) := by exact_mod_cast hb
  have hq := Real.pow_div_factorial_le_exp (b : ℝ) hp.le b
  have hf : 0 < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hr := (div_le_iff₀ hf).mp hq
  have he : exp (b : ℝ) = exp 1 ^ b := by rw [← Real.exp_nat_mul, mul_one]
  rw [he] at hr
  rw [div_pow, mul_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hp b)).mpr
  calc
    _ ≤ (a : ℝ)^b * (exp 1 ^ b * (b.factorial : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hha) _) hr
        (by positivity) (by positivity)
    _ = _ := by ring

theorem factorial_bound_pos {h a b u v : ℕ} (hb : 0 < b) (hbh : b ≤ h) (hha : h ≤ a)
    (huv : u + v = h - b) (hu : 2 * u ≤ h) (hv : 2 * v ≤ h) :
    (h.factorial : ℝ) * (h : ℝ)^b ≤ exp (2 * b * log (exp 1 * a / b)) *
      (((h - 2 * u).factorial * 2^u * u.factorial : ℕ) : ℝ) *
      (((h - 2 * v).factorial * 2^v * v.factorial : ℕ) : ℝ) := by
  have hab : 0 < a := hb.trans_le (hbh.trans hha)
  have hq : 0 < exp 1 * a / b := by positivity
  have he : exp (2 * b * log (exp 1 * a / b)) = ((exp 1 * a / b)^b)^2 := by
    rw [mul_assoc, two_mul, exp_add, Real.exp_nat_mul, Real.exp_log hq, pow_two]
  have hd : (h.factorial : ℝ) ≤ ((h - b).factorial : ℝ) * (h : ℝ)^b := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hbh).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow h b))
  have hm : (h - b).factorial * b.factorial^2 ≤
      ((h - 2 * u).factorial * 2^u * u.factorial) *
      ((h - 2 * v).factorial * 2^v * v.factorial) := by
    rw [← huv, pow_two]
    apply (Nat.mul_le_mul (matching_factorial u v) (balanced_factorial
      (f := h - 2 * u) (g := h - 2 * v) (b := b) (by omega))).trans
    rw [pow_add]
    exact le_of_eq (by ring)
  rw [he, mul_assoc]
  calc
    _ ≤ ((h - b).factorial : ℝ) * ((h : ℝ)^b)^2 := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ ((h - b).factorial : ℝ) * ((exp 1 * a / b)^b * (b.factorial : ℝ))^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (power_bound hb hha) 2) (by positivity)
    _ = ((exp 1 * a / b)^b)^2 * (((h - b).factorial : ℝ) * (b.factorial : ℝ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)

theorem factorial_bound {h a b u v : ℕ} (hb : 2 ≤ b) (hbh : b ≤ h) (hha : h ≤ a)
    (huv : u + v = h - b) (hu : 2 * u ≤ h) (hv : 2 * v ≤ h) :
    (h.factorial : ℝ) * (h : ℝ)^b ≤ exp (2 * b * log (exp 1 * a / b)) *
      (((h - 2 * u).factorial * 2^u * u.factorial : ℕ) : ℝ) *
      (((h - 2 * v).factorial * 2^v * v.factorial : ℕ) : ℝ) :=
  factorial_bound_pos (by omega) hbh hha huv hu hv

end Six.BlockFactorial
