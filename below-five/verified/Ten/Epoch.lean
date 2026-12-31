import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Displacement in a product of self-adjoint contractions

The proof uses only the quadratic forms of the Cayley transforms.
If x = k + A k then d(A)x = k - A k, for d(A) = (I-A)/(I+A).
A chain z(i+1) = A(i)z(i) implements the product on z(0). Taking
x = z(0) + z(m) gives the quadratic form on the left for the product.
Self-adjointness of the product is unnecessary. The individual factors
must be self-adjoint, and need not commute with one another.
-/

open scoped RealInnerProductSpace
namespace Ten.Epoch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The error in each comparison is an explicit nonnegative term. -/
theorem remainder (A : E →ₗ[ℝ] E) (symm : ∀ a b, ⟪A a,b⟫ = ⟪A b,a⟫)
    (z k x : E) (hx : k + A k = x) :
    (‖z‖ ^ 2 - ‖A z‖ ^ 2) + ⟪k - A k,x⟫ - 2 * ⟪z - A z,x⟫ =
        ‖z-k‖ ^ 2 - ‖A (z-k)‖ ^ 2 := by
  subst x
  simp only [map_sub, norm_sub_sq_real, inner_add_right, inner_sub_left,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm k (A k), real_inner_comm (A k) z, symm k z]
  ring

theorem local_bound (A : E →ₗ[ℝ] E) (symm : ∀ a b, ⟪A a,b⟫ = ⟪A b,a⟫)
    (hA : ∀ v, ‖A v‖ ≤ ‖v‖) (z k x : E) (hx : k + A k = x) :
    2 * ⟪z - A z,x⟫ ≤ (‖z‖ ^ 2 - ‖A z‖ ^ 2) + ⟪k - A k,x⟫ := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (hA (z-k)) 2
  linarith [remainder A symm z k x hx]

theorem telescope (m : ℕ) (x : E) (z : ℕ → E) (c : ℕ → ℝ)
    (hi : ∀ i < m, 2 * ⟪z i - z (i+1),x⟫ ≤
                     (‖z i‖^2 - ‖z (i+1)‖^2) + c i) :
    2 * ⟪z 0 - z m,x⟫ ≤ (‖z 0‖^2 - ‖z m‖^2) + ∑ i ∈ Finset.range m, c i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := hi m (Nat.lt_succ_self _)
    have t := ih fun i hi' => hi i (Nat.lt_succ_of_lt hi')
    rw [Finset.sum_range_succ, inner_sub_left]
    rw [inner_sub_left] at t h
    linarith

/-- Subadditivity of the quadratic form for a finite product, including
the empty product. The equations for k and z encode the relevant inverse
images of x under I plus each factor and I plus the product. -/
theorem product (m : ℕ) (A : ℕ → E →ₗ[ℝ] E)
    (symm : ∀ i < m, ∀ a b, ⟪A i a,b⟫ = ⟪A i b,a⟫)
    (hA : ∀ i < m, ∀ v, ‖A i v‖ ≤ ‖v‖)
    (x : E) (z k : ℕ → E) (hz : ∀ i < m, z (i+1) = A i (z i))
    (hx : z 0 + z m = x) (hk : ∀ i < m, k i + A i (k i) = x) :
    ⟪z 0 - z m,x⟫ ≤ ∑ i ∈ Finset.range m, ⟪k i - A i (k i),x⟫ := by
  have e : ⟪z 0 - z m,x⟫ = ‖z 0‖ ^ 2 - ‖z m‖ ^ 2 := by
    rw [← hx, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (z m) (z 0)]
    ring
  have h := telescope m x z (fun i => ⟪k i - A i (k i),x⟫) (by
    intro i hi
    rw [hz i hi]
    exact local_bound (A i) (symm i hi) (hA i hi) (z i) (k i) x (hk i hi))
  linarith

end Ten.Epoch

#print axioms Ten.Epoch.remainder
#print axioms Ten.Epoch.product

