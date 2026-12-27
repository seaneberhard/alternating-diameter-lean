import PowerBase

/-! Comparing Dirichlet forms via mean square displacement. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.PowerDom
open PowerBase BuildWalk

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

theorem D_dom {μ ν : Law G} {C : ℝ} (h : ∀ g, μ.mass g ≤ C * ν.mass g)
    (f : X → ℝ) : D μ f ≤ C * D ν f := by
  classical
  let d : G → ℝ := fun g => ∑ x, (f (g • x) - f x)^2
  have hd (ρ : Law G) : ρ.ex d = 2 * D ρ f := PowerBase.displacement ρ f
  have bound : μ.ex d ≤ C * ν.ex d := by
    let s := μ.support ∪ ν.support
    have hm : μ.support ⊆ s := subset_union_left
    have hn : ν.support ⊆ s := subset_union_right
    rw [μ.ex_eq_sum_of_subset hm, ν.ex_eq_sum_of_subset hn, mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h g) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [hd, hd, mul_left_comm C] at bound
  exact le_of_mul_le_mul_left bound (by norm_num)

theorem D_conv_le (μ ν : Law G) (f : X → ℝ) :
    D (conv μ ν) f ≤ 2 * (D μ f + D ν f) := by
  let d : G → ℝ := fun g => ∑ x, (f (g • x) - f x)^2
  have hd (ρ : Law G) : ρ.ex d = 2 * D ρ f := PowerBase.displacement ρ f
  have prod (g h : G) : d (g * h) ≤ 2 * (d g + d h) := by
    have e : (∑ x, (f (g • (h • x)) - f (h • x))^2) = d g :=
      Equiv.sum_comp (MulAction.toPerm h : Equiv.Perm X) (fun x => (f (g • x) - f x)^2)
    rw [← e]
    unfold d
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_smul]
    nlinarith only [sq_nonneg (f (g • (h • x)) - 2 * f (h • x) + f x)]
  have bound : (conv μ ν).ex d ≤ 2 * (μ.ex d + ν.ex d) := by
    rw [conv_ex]
    calc
      _ ≤ μ.ex (fun g => ν.ex fun h => 2 * (d g + d h)) :=
        μ.ex_mono fun g => ν.ex_mono (prod g)
      _ = _ := by simp only [Law.ex_const_mul, Law.ex_add, Law.ex_const]
  rw [hd, hd, hd, ← mul_add] at bound
  exact le_of_mul_le_mul_left bound (by norm_num)

theorem D_inv (μ : Law G) (f : X → ℝ) :
    D (μ.map fun g => g⁻¹) f = D μ f := by
  unfold D
  rw [Law.ex_map, μ.ex_congr (corr_inv f f)]


end Diameter250.Faster.Independent.PowerDom
end
