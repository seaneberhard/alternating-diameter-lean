import PowerWalk

/-! The suffix in the coding argument has the law of a symmetric walk.
Sum the scalar Dirichlet bounds over all coordinates of the test function. -/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.CodePower
open PowerBase

variable {G Ω J : Type*} [Group G] [Fintype Ω] [MulAction G Ω] [Fintype J]

theorem displacement (F : J → Ω → ℝ) (μ : Law G) :
    μ.ex (fun g => ∑ j, ∑ x, (F j (g • x) - F j x)^2) = 2 * ∑ j, D μ (F j) := by
  rw [μ.ex_sum univ (fun j g => ∑ x, (F j (g • x) - F j x)^2), mul_sum]
  exact sum_congr rfl fun j _ => PowerBase.displacement μ (F j)

theorem defect_walk (F : J → Ω → ℝ) (μ : Law G) (hμ : PowerBase.Symm μ) (i : ℕ) :
    (walk μ i).ex (fun g => ∑ j, ∑ x, (F j (g • x) - F j x)^2) ≤
      (i : ℝ) * μ.ex (fun g => ∑ j, ∑ x, (F j (g • x) - F j x)^2) := by
  rw [displacement F, displacement F, mul_left_comm (i : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum]
  exact sum_le_sum fun j _ => PowerWalk.D_walk_le μ hμ i (F j)

theorem defect_le (F : J → Ω → ℝ) (μ : Law G) (hμ : PowerBase.Symm μ) (K : ℕ)
    (hd : μ.ex (fun g => ∑ j, ∑ x, (F j (g • x) - F j x)^2) ≤ 1 / (32 * (K : ℝ)))
    (i : ℕ) :
    (walk μ i).ex (fun g => ∑ j, ∑ x, (F j (g • x) - F j x)^2) ≤
      (i : ℝ) / (32 * (K : ℝ)) := by
  refine (defect_walk F μ hμ i).trans ?_
  simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg i)

/-- A uniform bound on supported increments suffices, including the identity step. -/
theorem defect_le_of_support (F : J → Ω → ℝ) (μ : Law G) (hμ : PowerBase.Symm μ) (K : ℕ)
    (hd : ∀ g ∈ μ.support, (∑ j, ∑ x, (F j (g • x) - F j x)^2) ≤ 1 / (32 * (K : ℝ)))
    (i : ℕ) :
    (walk μ i).ex (fun g => ∑ j, ∑ x, (F j (g • x) - F j x)^2) ≤
      (i : ℝ) / (32 * (K : ℝ)) :=
  defect_le F μ hμ K (μ.ex_le_const_support hd) i

end Diameter250.Faster.Independent.CodePower
end
