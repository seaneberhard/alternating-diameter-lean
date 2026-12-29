import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary binomial estimates for shortening a tuple

An integer-power proof of the low degree comparison is enough. The
round number 99 in the lower bound leaves a large margin.
-/

noncomputable section
namespace Ten.Harmonic

variable {r t v l m : ℕ}

theorem choose_rec (t i : ℕ) :
    (t.choose (i+1) : ℝ) * (i+1:ℕ) = (t.choose i : ℝ) * (((t-i:ℕ):ℝ) : ℝ) := by
  exact_mod_cast Nat.choose_succ_right_eq t i

theorem ratio {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i < r, (((v-i:ℕ):ℝ) : ℝ) ≤ a * ((t-i:ℕ):ℝ)) :
    (v.choose r : ℝ) ≤ a^r * t.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((r+1:ℕ):ℝ) by positivity)
    rw [choose_rec, mul_assoc,choose_rec]
    refine (mul_le_mul (ih (fun i hi => h _ (Nat.lt_succ_of_lt hi))) (h r (by omega))
      (by positivity) (by positivity)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem many (h : 100*r ≤ t) : (99:ℝ)^r ≤ t.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((r+1:ℕ):ℝ) by positivity)
    rw [choose_rec,pow_succ,mul_assoc]
    refine mul_le_mul (ih (by omega)) ?_ (by positivity) (by positivity)
    exact_mod_cast (show 99*(r+1) ≤ t-r by omega)

theorem small_ratio (hm : 0 < m) (htv : t ≤ v) (hv : m * (v-t) ≤ t)
    (h : 100*r ≤ t) :
    (v.choose r : ℝ) ≤ (1+2/(m:ℝ))^r * t.choose r := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  apply ratio (by positivity)
  intro i hi
  have tv : (m:ℝ) * ((v:ℝ)-t) ≤ t := by
    rw [← Nat.cast_sub htv]
    exact_mod_cast hv
  have ti : 2 * (i:ℝ) ≤ t := by exact_mod_cast (show 2*i ≤ t by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  field_simp
  nlinarith

theorem large_ratio (hl : 0 < l) (hv : v ≤ l) (r : ℕ) :
    (v.choose r : ℝ) ≤ ((v:ℝ)/l)^r * l.choose r := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  apply ratio (by positivity)
  intro i hi
  by_cases h : i ≤ v
  · rw [Nat.cast_sub h, Nat.cast_sub (h.trans hv)]
    have h' : (v:ℝ) ≤ l := by exact_mod_cast hv
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) i)]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    positivity

theorem factor_bound (hm : 0 < m) : (1+2/(m:ℝ))^m ≤ 9 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  calc
    _ ≤ Real.exp (2/(m:ℝ))^m := by
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    _ ≤ 9 := by
      have he := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1]

end Ten.Harmonic

#print axioms Ten.Harmonic.factor_bound
