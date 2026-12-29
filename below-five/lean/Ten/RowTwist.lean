import Ten.PermTrace
import Mathlib.Analysis.Matrix.Order

/-!
# A bound for any positive matrix commuting with the slot permutations

The right hand side uses the number of classes of H and the ordinary
mean square on H. Here H acts inside each nonfinal row of a set of chains.
The length-one chains contribute no active rows.
-/

open Finset Equiv
open scoped MatrixOrder
noncomputable section
namespace Ten.Twist

variable {Ω X H A B : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype X]
    [Group H] [Fintype H] [Fintype B]

theorem rows (π : Perm Ω →* Perm X) (K : Matrix X X ℝ) (pos : K.PosSemidef)
    (inv : ∀ g x y, K (π g x) (π g y) = K x y)
    (p : Perm Ω) (T : Chains p A) (i : H →* Perm Ω)
    (realH : ∀ h : H, ∃ g, g * h * g⁻¹ = h⁻¹)
    (allowed : ∀ h, T.allowed (i h))
    (f : B → H) (classes : ∀ x, ∃ b g, g * f b * g⁻¹ = x) :
    (Fintype.card H : ℝ) * (tw π K p)^2 ≤ Fintype.card B * ∑ h, (tw π K (i h))^2 := by
  classical
  choose k hk hconj using fun h => T.closed (allowed h)
  have comm (h g : H) : i g * k h = k h * i g :=
    T.disjoint_commute (allowed g) (hk h)
  obtain ⟨Y,he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.nonneg
  have eq (x y : X) : ∑ z, Y z x * Y z y = K x y := by
    rw [he]
    simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  have bound := average (slots π) i realH f classes p k comm hconj (vec_central π Y)
    (fun g => Fintype.card (Perm Ω) * tw π K g) (gram π K Y eq inv)
  simp only [mul_pow, ← mul_sum] at bound
  apply le_of_mul_le_mul_left _ (pow_pos (card_pos (Perm Ω)) 2)
  convert bound using 1 <;> ring

end Ten.Twist

#print axioms Ten.Twist.rows
