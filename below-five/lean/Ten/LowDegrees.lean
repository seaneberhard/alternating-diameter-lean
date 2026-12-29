import Ten.ChooseRatios
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Comparing small harmonic degrees at consecutive powers

Work with integer powers. The binomial denominator bounds each individual
eigenvalue after normalization.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic


def decay (m : ℕ) : ℝ := 1 - (3:ℝ) / (4*m)

variable {t v r m : ℕ}

theorem decay_range (hm : 0 < m) : 0 ≤ decay m ∧ 1/4 ≤ decay m ^ m := by
  have e : (1:ℝ) ≤ m := by exact_mod_cast hm
  have p : (0:ℝ) < m := by linarith
  have d : (3:ℝ)/(4*m) ≤ 3/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨by unfold decay;linarith,?_⟩
  have g := one_add_mul_le_pow (a:=-(3:ℝ)/(4*m)) (by rw [le_div_iff₀ (by positivity)];linarith) m
  rw [neg_div,← sub_eq_add_neg] at g
  unfold decay
  refine le_trans ?_ g
  field_simp
  linarith

theorem low_scalar (hm : 0 < m) (h₁ : t ≤ v) (h₂ : m * (v-t) ≤ t)
    (hr : 0 < r) (hs : 100*r ≤ t) (x : ℝ) (hx : 0 ≤ x)
    (h : (t.choose r:ℝ) * x^m ≤ 2) :
    (v.choose r:ℝ) * x^(m+1) ≤ decay m * ((t.choose r:ℝ) * x^m) := by
  let d : ℝ := (1+2/(m:ℝ))^r
  have price : 11 * d^m ≤ (t.choose r:ℝ) := by
    have e := le_self_pow₀ (show (1:ℝ) ≤ 11 by norm_num) hr.ne'
    refine le_trans ?_ (many hs)
    unfold d
    rw [← pow_mul,Nat.mul_comm r m,pow_mul,show (99:ℝ) = 11*9 by norm_num,mul_pow]
    exact mul_le_mul e (pow_le_pow_left₀ (by positivity) (factor_bound hm) _)
      (by positivity) (by positivity)
  have dx : d*x ≤ decay m := by
    apply le_of_pow_le_pow_left₀ hm.ne' (decay_range hm).1
    rw [mul_pow]
    refine le_trans ?_ (decay_range hm).2
    have low := (mul_le_mul_of_nonneg_right price (pow_nonneg hx m)).trans h
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right (small_ratio hm h₁ h₂ hs)
    (pow_nonneg hx (m+1))) ?_
  change (d * (t.choose r:ℝ)) * x^(m+1) ≤ _
  rw [pow_succ,show d * (t.choose r:ℝ) * (x ^ m * x) =
    (d*x) * ((t.choose r:ℝ) * x ^ m) by ring]
  exact mul_le_mul_of_nonneg_right dx (by positivity)

theorem low_sum (hm : 0 < m) (h₁ : t ≤ v) (h₂ : m * (v-t) ≤ t)
    (hr : 0 < r) (hs : 100*r ≤ t) {J : Type*} [Fintype J] (x : J → ℝ)
    (hx : ∀ i, 0 ≤ x i) (h : (t.choose r:ℝ) * ∑ i, x i ^ m ≤ 2) :
    (v.choose r:ℝ) * ∑ i, x i ^ (m+1) ≤
      decay m * ((t.choose r:ℝ) * ∑ i, x i ^ m) := by
  simp only [mul_sum] at h ⊢
  refine sum_le_sum fun i _ => low_scalar hm h₁ h₂ hr hs _ (hx i) (le_trans ?_ h)
  exact single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx j) _))
    (mem_univ i)

end Ten.Harmonic

#print axioms Ten.Harmonic.low_sum
