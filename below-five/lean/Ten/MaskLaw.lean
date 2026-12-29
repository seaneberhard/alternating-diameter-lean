import Ten.MaskPower
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The reference word for a power of any positive average

The quantity cost is twice the quadratic form of the Cayley transform
of the square of the original positive contraction. Both endpoint
increments may be chosen deterministically. The estimate has no
mixed term between the radius of the mask and that of the endpoints.
-/

open Finset Module
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Reference

theorem scalar_cost {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) {k : ℕ} (hk : 2 ≤ k)
    (x a b : ℝ) :
    (x+a)^2 + (x+b)^2 - 2*(t^k*(x+a)*(x+b)) ≤
      (k:ℝ) * (2*valAt t 2*x^2) + 2*(a^2+b^2) := by
  have e : 4*valAt t k*x^2 + 2*(a^2+b^2) -
      ((x+a)^2 + (x+b)^2 - 2*(t^k*(x+a)*(x+b))) =
      (1+t^k)/2 * (a+b-2*valAt t k*x)^2 + (1-t^k)/2 * (a-b)^2 := by
    unfold valAt
    field_simp
    ring
  have h := mul_nonneg (show 0 ≤ (1-t^k)/2 from
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht hu)) (by norm_num)) (sq_nonneg (a-b))
  have g := mul_nonneg (show 0 ≤ (1+t^k)/2 by positivity) (sq_nonneg (a+b-2*valAt t k*x))
  linarith [mul_le_mul_of_nonneg_right (scale_val ht hu hk) (sq_nonneg x)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Module.End ℝ E} (s : P.IsSymmetric)

abbrev Index (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (Module.finrank ℝ E)

def coeff (x : E) (i : Index E) := (s.eigenvectorBasis rfl).repr x i

def cost (x : E) := ∑ i : Index E, 2 * valAt (s.eigenvalues rfl i) 2 * (coeff s x i)^2

theorem inner_coeff (x y : E) : ⟪x,y⟫ = ∑ i, coeff s x i * coeff s y i := by
  rw [← (s.eigenvectorBasis rfl).repr.inner_map_map x y,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,coeff,mul_comm]

theorem norm_coeff (x : E) : ‖x‖^2 = ∑ i, (coeff s x i)^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_coeff s]
  simp only [pow_two]

theorem coeff_add (x y : E) (i : Index E) :
    coeff s (x+y) i = coeff s x i + coeff s y i := by
  simp [coeff]

theorem coeff_iterate (k : ℕ) (x : E) (i : Index E) :
    coeff s ((P^k) x) i = (s.eigenvalues rfl i)^k * coeff s x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ',mul_assoc,← ih]
    exact s.eigenvectorBasis_apply_self_apply rfl _ i

theorem reference_word (pos : ∀ y, 0 ≤ ⟪P y,y⟫) (upper : ∀ y, ⟪P y,y⟫ ≤ ‖y‖^2)
    {k : ℕ} (hk : 2 ≤ k) (x a b : E) :
    ‖x+a‖^2 + ‖x+b‖^2 - 2*⟪(P^k) (x+a),x+b⟫ ≤
      (k:ℝ) * cost s x + 2 * (‖a‖^2 + ‖b‖^2) := by
  rw [norm_coeff s,norm_coeff s,inner_coeff s,cost,norm_coeff s,norm_coeff s]
  simp only [← sum_add_distrib,mul_sum,← sum_sub_distrib,coeff_iterate,coeff_add]
  refine sum_le_sum fun i _ => ?_
  have h := pos (s.eigenvectorBasis rfl i)
  have e := upper (s.eigenvectorBasis rfl i)
  simp only [s.apply_eigenvectorBasis, real_inner_smul_left,
    real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one,one_pow,mul_one] at h e
  exact scalar_cost h e hk _ _ _

end Ten.Reference

#print axioms Ten.Reference.reference_word
