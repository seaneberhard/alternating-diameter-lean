import Ten.ClassKernel
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Collecting the contributions of distinct joint eigenspaces

Any list of representatives meeting every conjugacy class suffices.
No assertion about irreducible representations is used.
-/
open Finset
noncomputable section
namespace Ten.Twist
variable {H B I : Type*} [Group H] [Fintype H] [Fintype B] [Fintype I]
variable {c : I → H → ℝ} (hc : ∀ i, Spherical (c i)) (hd : Function.Injective c)

include hc hd

theorem extract (w : I → ℝ) (i : I) :
    ∑ a, (∑ j, w j * c j a) * c i a = w i * mass (c i) := by
  classical
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_single i]
  · simp only [mass, sq]
  · intro j _ hji
    rw [orthogonal (hc j) (hc i) (hd.ne hji), mul_zero]
  · simp

theorem class_count (f : B → H) (hall : ∀ x, ∃ b g, g * f b * g⁻¹ = x) :
    Fintype.card I ≤ Fintype.card B := by
  have li : LinearIndependent ℝ (fun i : I => fun b => c i (f b)) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have zero_all (x : H) : ∑ j, w j * c j x = 0 := by
      obtain ⟨b, g, rfl⟩ := hall x
      have zero := congrFun hw b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at zero
      exact (sum_congr rfl fun j _ => congrArg (w j * ·) ((hc j).conj g (f b))).trans zero
    have hh := extract hc hd w i
    simp only [zero_all, zero_mul, sum_const_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (hc i).pos.ne'
  simpa using li.fintype_card_le_finrank

theorem parseval (w : I → ℝ) :
    ∑ a, (∑ i, w i * c i a)^2 = ∑ i, mass (c i) * (w i)^2 := by
  calc
    _ = ∑ a, ∑ j, w j * ((∑ i, w i * c i a) * c j a) := by
      refine sum_congr rfl fun a _ => ?_
      rw [sq, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum, extract hc hd w j]
      ring

theorem collect (f : B → H) (hall : ∀ x, ∃ b g, g * f b * g⁻¹ = x)
    (w z : I → ℝ) (h : ∀ i, (z i)^2 ≤ Fintype.card H * (mass (c i) * (w i)^2)) :
    (∑ i, z i)^2 ≤ Fintype.card B * ((Fintype.card H : ℝ) * ∑ a, (∑ i, w i * c i a)^2) := by
  apply (sq_sum_le_card_mul_sum_sq (s := univ) (f := z)).trans
  rw [card_univ, parseval hc hd w, mul_sum _ _ (Fintype.card H : ℝ)]
  exact mul_le_mul (Nat.cast_le.mpr (class_count hc hd f hall))
    (sum_le_sum fun i _ => h i) (sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)

end Ten.Twist

#print axioms Ten.Twist.collect
