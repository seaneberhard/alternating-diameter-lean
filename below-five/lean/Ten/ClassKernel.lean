import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Kernels from the conjugacy averages of a finite group

The kernels are real. All hypotheses below follow from the joint eigenvalue
equations of the conjugacy averages in an orthogonal action of an ambivalent
finite group. We use counting measure throughout.
-/
open Finset
noncomputable section
namespace Ten.Twist

variable {H : Type*} [Group H] [Fintype H]

structure Spherical (c : H → ℝ) : Prop where
  at_one : c 1 = 1
  inv : ∀ a, c a⁻¹ = c a
  conj : ∀ a b, c (a * b * a⁻¹) = c b
  product : ∀ x y, ∑ a, c (x * a * y * a⁻¹) = (Fintype.card H : ℝ) * (c x * c y)

def mass (c : H → ℝ) := ∑ a, c a ^ 2

theorem card_pos (H : Type*) [Group H] [Fintype H] : (0 : ℝ) < Fintype.card H :=
  Nat.cast_pos.mpr Fintype.card_pos

variable {c d : H → ℝ}

theorem Spherical.pos (hc : Spherical c) : 0 < mass c := by
  have e := single_le_sum (s := univ) (f := fun a => c a ^ 2)
    (fun a _ => sq_nonneg _) (mem_univ 1)
  rw [hc.at_one, one_pow] at e
  exact lt_of_lt_of_le zero_lt_one e

theorem Spherical.slide (hc : Spherical c) (x y : H) : c (x*y) = c (y*x) := by
  simpa [mul_assoc] using hc.conj x (y*x)

theorem reproduce (hc : Spherical c) (hd : Spherical d) (x : H) :
    ∑ a, c a * d (x * a⁻¹) = (∑ a, c a * d a) * d x := by
  apply mul_left_cancel₀ (card_pos H).ne'
  calc
    _ = ∑ b : H, ∑ a, c a * d (x * a⁻¹) := by simp
    _ = ∑ b : H, ∑ a, c a * d (x * b * a⁻¹ * b⁻¹) := by
      refine sum_congr rfl fun b _ => ?_
      symm
      refine Fintype.sum_equiv ((Equiv.mulLeft b).trans (Equiv.mulRight b⁻¹)) _ _ fun a => ?_
      change c a * _ = c (b*a*b⁻¹) * d (x*(b*a*b⁻¹)⁻¹)
      rw [hc.conj]
      congr 2
      group
    _ = _ := by
      rw [sum_comm, sum_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, hd.product, hd.inv]
      ring

theorem orthogonal (hc : Spherical c) (hd : Spherical d) (hne : c ≠ d) :
    ∑ a, c a * d a = 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  have h : (∑ a, c a * d a) * d x = (∑ a, c a * d a) * c x := by
    rw [← reproduce hc hd, show ∑ a, c a * d a = ∑ a, d a * c a by
      exact sum_congr rfl fun a _ => mul_comm _ _, ← reproduce hd hc]
    refine Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulLeft x)) _ _ fun a => ?_
    change _ = d (x * a⁻¹) * c (x * (x * a⁻¹)⁻¹)
    rw [show x * (x * a⁻¹)⁻¹ = x * a * x⁻¹ by group, hc.conj, mul_comm]
  exact (mul_eq_mul_left_iff.mp h).resolve_left (Ne.symm hx)

theorem projector (hc : Spherical c) (x y : H) :
    ∑ a, c (a⁻¹*x) * c (a⁻¹*y) = mass c * c (x⁻¹*y) := by
  have hh := reproduce hc hc (x⁻¹*y)
  simp only [mass, sq]
  refine Eq.trans ?_ hh
  refine Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ _ fun a => ?_
  change _ = c (x⁻¹ * a) * c (x⁻¹ * y * (x⁻¹ * a)⁻¹)
  rw [← hc.inv (a⁻¹*x), mul_inv_rev, inv_inv, hc.slide (x⁻¹*y),
      show (x⁻¹*a)⁻¹*(x⁻¹*y) = a⁻¹*y by group]

end Ten.Twist

#print axioms Ten.Twist.projector
#print axioms Ten.Twist.orthogonal
