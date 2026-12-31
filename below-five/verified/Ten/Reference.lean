import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The reference prediction word

D is identity minus the positive average of the mask. Subtract and add
half the two endpoint increments. A single positivity estimate accounts
for the cross term. Scaling is chosen so that c is Λ / √2. -/

namespace Ten.Reference
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expected squared distance with an averaged isometry I - D. -/
def value (D : E →ₗ[ℝ] E) (p q : E) : ℝ :=
  ‖p‖^2 + ‖q‖^2 - 2 * ⟪p - D p,q⟫

theorem expansion (D : E →ₗ[ℝ] E) (symm : ∀ a b, ⟪D a,b⟫ = ⟪D b,a⟫)
    (x m d : E) :
    value D (x + (m+d)) (x + (m-d)) =
      2 * ⟪D x,x⟫ + 4 * ⟪D x,m⟫ + 2 * ⟪D m,m⟫ + 4 * ‖d‖^2 - 2 * ⟪D d,d⟫ := by
  simp only [value, norm_add_sq_real, norm_sub_sq_real, map_add,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_self_eq_norm_sq]
  rw [symm m x, symm d x, symm d m]
  simp only [real_inner_comm d x, real_inner_comm m x, real_inner_comm d m]
  ring

theorem cross (D : E →ₗ[ℝ] E) (symm : ∀ a b, ⟪D a,b⟫ = ⟪D b,a⟫)
    (pos : ∀ v, 0 ≤ ⟪D v,v⟫) (x m : E) {c : ℝ} (hc : 0 < c)
    (hx : ⟪D x,x⟫ ≤ c ^ 2) :
    2 * ⟪D x,m⟫ ≤ c + c * ⟪D m,m⟫ := by
  have hh := pos (x - c • m)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, symm m x] at hh
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem radius (D : E →ₗ[ℝ] E) (symm : ∀ a b, ⟪D a,b⟫ = ⟪D b,a⟫)
    (pos : ∀ v, 0 ≤ ⟪D v,v⟫) (hD : ∀ v, ⟪D v,v⟫ ≤ ‖v‖^2)
    (x m d : E) {c : ℝ} (hc : 1 ≤ c) (hx : ⟪D x,x⟫ ≤ c ^ 2)
    (h₁ : ‖m+d‖^2 ≤ 1) (h₂ : ‖m-d‖^2 ≤ 1) :
    value D (x + (m+d)) (x + (m-d)) ≤ 2 * (c+1) ^ 2 := by
  rw [expansion D symm]
  rw [norm_add_sq_real] at h₁
  rw [norm_sub_sq_real] at h₂
  have hm : ‖m‖^2 + ‖d‖^2 ≤ 1 := by linarith
  have hc0 : 0 < c := by linarith
  have h₃ := mul_le_mul_of_nonneg_left (hD m) hc0.le
  have h₄ := mul_le_mul_of_nonneg_left hm hc0.le
  have h₅ := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖d‖)
  linarith [cross D symm pos x m hc0 hx, hD m, pos d]

end
end Ten.Reference

