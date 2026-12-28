import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The common test vector of paper.tex, lines 2086–2104. The squared norm
in the direct sum is written as the sum of the squared coordinate norms.
-/

noncomputable section
open Finset
open scoped InnerProductSpace

namespace Six.TraceDisplacement

variable {G E : Type*} [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {k : ℕ} {b : ℝ}

/-- The displacement identity needs only total mass one and a linear isometric
action for each atom. It does not require symmetry of the law. -/
theorem mean_sq (ρ : G → E →ₗᵢ[ℝ] E) (p : G → ℝ) (T : E →ₗ[ℝ] E)
    (hp : ∑ g, p g = 1) (hT : ∀ v, T v = ∑ g, p g • ρ g v) (v : E) :
    (∑ g, p g * ‖ρ g v - v‖ ^ 2) = 2 * (‖v‖ ^ 2 - ⟪v, T v⟫_ℝ) := by
  calc
    _ = ∑ g, 2 * (p g * ‖v‖ ^ 2 - p g * ⟪v, ρ g v⟫_ℝ) := by
      refine sum_congr rfl fun g _ => ?_
      rw [norm_sub_sq_real, (ρ g).norm_map, real_inner_comm v]
      ring
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib, ← sum_mul, hp, one_mul, hT, inner_sum]
      simp only [real_inner_smul_right]

/-- The coordinates of the vector in the direct sum of k copies. -/
def scaled (b : ℝ) (V : Fin k → E) (i : Fin k) : E :=
  (Real.sqrt (b * (k : ℝ)))⁻¹ • V i

/-- A single set of unit vectors can be tested against different walks. -/
theorem displacement (ρ : G → E →ₗᵢ[ℝ] E) (p : G → ℝ) (T : E →ₗ[ℝ] E) (V : Fin k → E)
    (hk : 0 < k) (hb : 0 < b) (hp : ∑ g, p g = 1)
    (hT : ∀ v, T v = ∑ g, p g • ρ g v) (hV : ∀ i, ‖V i‖ = 1) :
    b * (∑ g, p g * ∑ i, ‖ρ g (scaled b V i) - scaled b V i‖ ^ 2) =
      2 * (1 - (∑ i, ⟪V i, T (V i)⟫_ℝ) / (k : ℝ)) := by
  have hbk : 0 < b * (k : ℝ) := by positivity
  have coord (i : Fin k) :
      (∑ g, p g * ‖ρ g (scaled b V i) - scaled b V i‖ ^ 2) =
        (b * (k : ℝ))⁻¹ * (2 * (1 - ⟪V i, T (V i)⟫_ℝ)) := by
    rw [mean_sq ρ p T hp hT, scaled, map_smul, norm_smul, hV, mul_one, Real.norm_eq_abs,
      sq_abs, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      inv_pow, Real.sq_sqrt hbk.le]
    ring
  calc
    _ = b * ∑ i, ∑ g, p g * ‖ρ g (scaled b V i) - scaled b V i‖ ^ 2 := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ = _ := by
      simp_rw [coord]
      rw [← mul_sum, ← mul_sum, sum_sub_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hk' : 0 < (k : ℝ) := by positivity
      field_simp

end Six.TraceDisplacement
