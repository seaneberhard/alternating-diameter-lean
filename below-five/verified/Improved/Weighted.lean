import GroupDiameter.Tuples
import Improved.Transfer

/-!
# A weighted square estimate for products of independent permutations

A block is the quotient of two independent steps with the same law.
Its action factors through a single average and the adjoint average.
This gives a Gaussian distance bound using only finite sums, even when
the individual step law is neither symmetric nor uniform.
-/
noncomputable section
open Real Finset GroupDiameter
namespace Diameter250.Walk
variable {G X : Type} {μ : Law G} {z : ℝ}

lemma mgf (μ : Law G) {h : G → ℝ} {b : ℝ} (small : z ≤ 1)
    (lip : ∀ a ∈ μ.support, |h a - b| ≤ z) :
    μ.ex (fun a => exp (h a)) ≤ exp (μ.ex h + z^2) := by
  have point (a : G) (ha : a ∈ μ.support) :
      exp (h a) ≤ exp b * (1 + (h a-b) + z^2) := by
    have u := lip a ha
    have v := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (u.trans small))).2
    have w := pow_le_pow_left₀ (abs_nonneg _) u 2
    rw [sq_abs] at w
    conv_lhs => rw [show h a = b + (h a-b) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [v,w]) (exp_pos _).le
  apply (μ.ex_mono_support point).trans
  rw [Law.ex_const_mul,Law.ex_add,Law.ex_add,Law.ex_const,Law.ex_sub,Law.ex_const,Law.ex_const]
  have a := add_one_le_exp (μ.ex h-b+z^2)
  apply (mul_le_mul_of_nonneg_left (show 1+(μ.ex h-b)+z^2 ≤ exp (μ.ex h-b+z^2)
    by linarith only [a]) (exp_pos b).le).trans
  rw [←exp_add,show b+(μ.ex h-b+z^2) = μ.ex h+z^2 by ring]

lemma local_bound (μ : Law G) {h : G → ℝ} {b : ℝ} (small : z ≤ 1)
    (lip : ∀ a ∈ μ.support, |h a - b| ≤ z) (f : G → ℝ) :
    μ.ex (fun a => exp (h a)) * (μ.ex f)^2 ≤
      exp (2*z^2) * μ.ex (fun a => exp (h a) * (f a)^2) := by
  have q := mgf (h:=fun a => -h a) (b:= -b) μ small (by
    intro a ha
    rw [neg_sub_neg,abs_sub_comm]
    exact lip a ha)
  rw [Law.ex_neg] at q
  have left := μ.ex_nonneg (fun a => exp (h a)) (fun _ => (exp_pos _).le)
  have right := μ.ex_nonneg (fun a => exp (-h a)) (fun _ => (exp_pos _).le)
  have hmul := mul_le_mul (mgf μ small lip) q right (exp_pos _).le
  rw [←exp_add,show μ.ex h+z^2+(-μ.ex h+z^2) = 2*z^2 by ring] at hmul
  have cs := μ.ex_mul_sq_le (fun a => exp (-(h a/2))) (fun a => exp (h a/2)*f a)
  have prod (x y : ℝ) : exp (-(x/2)) * (exp (x/2)*y) = y := by
    rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul]
  have pos (x : ℝ) : exp (x/2)^2 = exp x := by rw [sq,←exp_add,add_halves]
  have neg (x : ℝ) : exp (-(x/2))^2 = exp (-x) := by rw [←neg_div,pos]
  simp only [prod,mul_pow,pos,neg] at cs
  apply (mul_le_mul_of_nonneg_left cs left).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hmul (μ.ex_nonneg _ fun a => by positivity)

variable [Group G] [MulAction G X] [Fintype X]

def step (μ : Law G) (f : X → ℝ) (x : X) := μ.ex fun a => f (a • x)

def energy (h f : X → ℝ) := ∑ x, exp (h x) * (f x)^2

lemma adjoint (μ : Law G) (p q : X → ℝ) :
    (∑ x, p x * step μ q x) = ∑ y, (μ.ex fun a => p (a⁻¹ • y)) * q y := by
  unfold step
  simp only [←Law.ex_const_mul,←Law.ex_mul_const]
  rw [←μ.ex_sum univ (fun x a => p x * q (a • x)),
      ←μ.ex_sum univ (fun y a => p (a⁻¹ • y) * q y)]
  apply μ.ex_congr
  intro a
  conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm a)]
  simp only [MulAction.toPerm_apply,inv_smul_smul]

lemma square_step (μ : Law G) (h f : X → ℝ) (small : z ≤ 1)
    (lip : ∀ a ∈ μ.support, ∀ y, |h (a⁻¹ • y) - h y| ≤ z) :
    energy h (step (symmetrize μ) f) ≤ exp (2*z^2)*energy h f := by
  let u : X → ℝ := fun y => μ.ex fun a => f (a⁻¹ • y)
  have a : step (symmetrize μ) f = step μ u := by
    funext x
    unfold step symmetrize u
    rw [ex_mul,Law.ex_map]
    simp only [mul_smul]
    exact μ.ex_comm μ (fun a b => f (a⁻¹ • b • x))
  rw [a]
  unfold energy
  calc
    _ ≤ ∑ x, exp (h x) * step μ (fun y => (u y)^2) x :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (μ.ex_sq_le (fun a => u (a • x))) (exp_pos _).le
    _ = ∑ y, (μ.ex fun a => exp (h (a⁻¹ • y))) * (u y)^2 :=
      adjoint μ (fun x => exp (h x)) (fun y => (u y)^2)
    _ ≤ ∑ y, exp (2*z^2) * (μ.ex fun a => exp (h (a⁻¹ • y)) * (f (a⁻¹ • y))^2) :=
      sum_le_sum fun y _ => local_bound μ small (fun a ha => lip a ha y)
        (fun a => f (a⁻¹ • y))
    _ = _ := by
      rw [←mul_sum,←μ.ex_sum univ (fun y a => exp (h (a⁻¹ • y)) * (f (a⁻¹ • y))^2)]
      have fix (a : G) : (∑ y, exp (h (a⁻¹ • y)) * (f (a⁻¹ • y))^2) =
          ∑ x, exp (h x) * (f x)^2 :=
        Equiv.sum_comp (MulAction.toPerm a⁻¹) (fun x => exp (h x) * (f x)^2)
      simp only [fix,Law.ex_const]

lemma square_many (μ : Law G) (h f : X → ℝ) (small : z ≤ 1)
    (lip : ∀ a ∈ μ.support, ∀ y, |h (a⁻¹ • y) - h y| ≤ z) (m : ℕ) :
    energy h (step (symmetrize μ ^ m) f) ≤ exp (m*(2*z^2))*energy h f := by
  induction m with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,exp_zero,one_mul]
    have a : step (1 : Law G) f = f := funext fun x => show f ((1:G) • x) = f x by rw [one_smul]
    rw [a]
  | succ m ih =>
    have a : step (symmetrize μ ^ (m+1)) f =
        step (symmetrize μ) (step (symmetrize μ ^ m) f) := by
      funext x
      unfold step
      rw [pow_succ,ex_mul]
      simp only [mul_smul]
      exact Law.ex_comm _ _ (fun a b => f (a • b • x))
    rw [a,Nat.cast_succ,add_mul,one_mul,add_comm (_ * _),exp_add,mul_assoc]
    exact (square_step μ h _ small lip).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)

lemma point (μ : Law G) (h : X → ℝ) (small : z ≤ 1)
    (lip : ∀ a ∈ μ.support, ∀ y, |h (a⁻¹ • y) - h y| ≤ z) (m : ℕ) (x y : X) :
    exp (h x) * ((symmetrize μ ^ m).pr (fun a => a • x = y))^2 ≤
      exp (m*(2*z^2) + h y) := by
  classical
  let f : X → ℝ := fun u => if u = y then 1 else 0
  have u : energy h f = exp (h y) := by simp [energy,f]
  rw [exp_add,←u]
  apply le_trans _ (square_many μ h f small lip m)
  rw [Law.pr_eq]
  exact single_le_sum (f:=fun w => exp (h w)*(step (symmetrize μ ^ m) f w)^2)
    (fun i _ => by positivity) (mem_univ x)

end Diameter250.Walk
