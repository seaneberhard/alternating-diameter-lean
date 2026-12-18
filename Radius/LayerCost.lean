import Radius.Moves

/-! The word-length and error budgets for short normal generation. -/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] {S : Finset G} {R r b : ℝ}

variable {x V : ℝ} {m : ℕ}

lemma square_exp (hx : 1000 ≤ x) : 10^16*x^2 ≤ exp x := by
  have h := Real.pow_div_factorial_le_exp x (by linarith) 10
  norm_num [Nat.factorial] at h
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hx 8
  linarith only [h,mul_le_mul_of_nonneg_right hh (sq_nonneg x),sq_nonneg x]

lemma depth_budget (hx : 1000 ≤ x) (hm : (m:ℝ) ≤ exp x) :
    (4:ℝ)^depth (3*x) * (2*exp x+2*(m:ℝ)+m) ≤ exp (2*x) := by
  have h := depth_cost (show 1 ≤ 3*x by linarith)
  have hc : (4:ℝ)^depth (3*x) * 5 ≤ exp x := by
    linarith only [h,square_exp hx,sq_nonneg x]
  rw [two_mul x,exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (exp_pos x).le)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma milnor_budget (hx : 100 ≤ x) (hm : (m:ℝ) ≤ exp x) :
    (m:ℝ)*(m+4*exp (2*x)+1) ≤ exp (440*x) := by
  have hu : exp x ≤ exp (2*x) := exp_le_exp.mpr (by linarith)
  have hv : (m:ℝ)+4*exp (2*x)+1 ≤ exp (3*x) :=
    le_trans (by linarith [large_exp hx] : (m:ℝ)+4*exp (2*x)+1 ≤ 6*exp (2*x))
      (exp_coeff (x:=x) (by linarith [large_exp hx]) (by linarith))
  refine (mul_le_mul hm hv (by positivity) (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]; linarith

lemma seed_budget (hx : 100 ≤ x) (hm : (m:ℝ) ≤ exp x) :
    (m:ℝ)*(m+2*exp x+1) ≤ exp (440*x) := by
  have hu : exp x ≤ exp (2*x) := exp_le_exp.mpr (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [exp_pos x] :
    (m:ℝ)+2*exp x+1 ≤ m+4*exp (2*x)+1) (Nat.cast_nonneg _)) (milnor_budget hx hm)

def error (x : ℝ) (m : ℕ) := 10*(exp (2*x)+(m:ℝ))*exp (-9*x)

lemma error_bound (hx : 100 ≤ x) (hm : (m:ℝ) ≤ exp x) :
    error x m ≤ exp (-6*x) := by
  have hu : exp x ≤ exp (2*x) := exp_le_exp.mpr (by linarith)
  have hb : 10*(exp (2*x)+(m:ℝ)) ≤ exp (3*x) :=
    le_trans (by linarith : 10*(exp (2*x)+(m:ℝ)) ≤ 20*exp (2*x))
      (exp_coeff (x:=x) (by linarith [large_exp hx]) (by linarith))
  refine (mul_le_mul_of_nonneg_right hb (exp_pos (-9*x)).le).trans ?_
  rw [←exp_add,exp_le_exp]; linarith

lemma error_small (hx : 100 ≤ x) (hm : (m:ℝ) ≤ exp x) : error x m ≤ 1/1000 := by
  refine (error_bound hx hm).trans ?_
  rw [neg_mul,exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by
      have g := Real.pow_div_factorial_le_exp (6*x) (by linarith) 2
      norm_num [Nat.factorial] at g
      nlinarith)

lemma starts_small (hx : 100 ≤ x) (hm : (m:ℝ) ≤ exp x) :
    1/1000 + 2*(exp x+(m:ℝ))*exp (-9*x) ≤ 1/100 := by
  have hu : exp x ≤ exp (2*x) := exp_le_exp.mpr (by linarith)
  have he := error_small hx hm
  unfold error at he
  have hh : 2*(exp x+(m:ℝ)) ≤ 10*(exp (2*x)+(m:ℝ)) := by linarith [exp_pos x,Nat.cast_nonneg (α:=ℝ) m]
  linarith only [he,mul_le_mul_of_nonneg_right hh (exp_pos (-9*x)).le]

lemma penultimate (hx : 100 ≤ x) (hm : (m:ℝ) ≤ exp x) :
    displacementBudget (error x m) (depth (3*x) - 1) ≤ exp (-5*x) := by
  have hd := depth_decay (show 1 ≤ 3*x by linarith)
  have hc : 3 * exp (-6*x) ≤ exp (-5*x) :=
    exp_coeff (x:=x) (by linarith [large_exp hx]) (by linarith)
  rw [show -2*(3*x) = -6*x by ring] at hd
  unfold displacementBudget
  linarith only [hc,error_bound hx hm,hd,exp_pos (-6*x)]

end Babai
