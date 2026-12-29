import Ten.ClassKernel
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A norm bound on a joint eigenspace of the class sums

The vectors W h may vary arbitrarily with h. Only their lengths and the
result of averaging the Gram matrix of Y enter.
-/
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Twist
variable {H : Type*} [Group H] [Fintype H]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def applyKernel (c : H → ℝ) (W : H → E) (a : H) :=
  ∑ x, c (a⁻¹*x) • W x

theorem energy {c : H → ℝ} (hc : Spherical c) (W : H → E) :
    ∑ a, ⟪applyKernel c W a, applyKernel c W a⟫ =
      mass c * ∑ x, ⟪W x, applyKernel c W x⟫ := by
  simp only [applyKernel, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← sum_mul, projector hc]
  rw [real_inner_comm (W x) (W y)]

theorem compression {c : H → ℝ} (hc : Spherical c) (W : H → E) :
    ∑ x, ⟪W x, applyKernel c W x⟫ ≤ mass c * ∑ x, ⟪W x, W x⟫ := by
  apply le_of_mul_le_mul_left _ hc.pos
  have h : 0 ≤ ∑ a, ⟪mass c • W a - applyKernel c W a,
                        mass c • W a - applyKernel c W a⟫ :=
    sum_nonneg fun a _ => by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (W _) (applyKernel c W _), sum_sub_distrib, ← mul_sum, energy hc] at h
  linarith only [h]

theorem single_bound {c : H → ℝ} (hc : Spherical c) (W Y : H → E) (z : E)
    (size : ∀ x, ⟪W x, W x⟫ = ⟪z,z⟫)
    (gram : ∀ x y, ⟪Y x,Y y⟫ = c (x⁻¹*y) * ⟪W x,W y⟫) :
    (∑ x, ⟪Y x,z⟫)^2 ≤ (Fintype.card H : ℝ) * (mass c * ⟪z,z⟫^2) := by
  have h : ⟪∑ x, Y x, ∑ x, Y x⟫ ≤ mass c * (Fintype.card H * ⟪z,z⟫) := by
    have h' := compression hc W
    rw [sum_inner]
    simpa only [applyKernel, inner_sum, gram, size, real_inner_smul_right,
      sum_const, card_univ, nsmul_eq_mul] using h'
  rw [← sum_inner, sq]
  apply (real_inner_mul_inner_self_le _ _).trans
  refine (mul_le_mul_of_nonneg_right h (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end Ten.Twist

#print axioms Ten.Twist.single_bound
