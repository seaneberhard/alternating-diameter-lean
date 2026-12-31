import Formation.Step32

/-!
# Using both orientations of the first differences

For a fixed centre η, translate the output vectors by z − (η − z)/3.
One of g and its inverse has small translated squared norm. The exact
defect in the two-orientation estimate is a squared norm.
-/

namespace Six.Centred
open Real Finset Six.WalkStabiliser
open scoped Classical RealInnerProductSpace
noncomputable section

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem twoVectors (u e f : V) (same : ‖f‖ = ‖e‖) :
    ‖u + f + (1/3:ℝ) • e‖^2 + ‖e - u + (1/3:ℝ) • f‖^2 ≤
      8/3 * ‖u‖^2 + 32/9 * ‖e‖^2 := by
  have gap := sq_nonneg ‖u-(f-e)‖
  simp only [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
    real_inner_smul_right,inner_add_left,inner_sub_left,inner_sub_right,same,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)] at gap ⊢
  simp only [real_inner_comm f e,real_inner_comm e u] at gap ⊢
  linarith only [gap]

def target (z η : V) := z - (1/3:ℝ) • (η-z)

theorem orientation (m : Metric G V) (g : G) (η : V) {r : ℝ} (hg : len m g ≤ r) :
    ‖m.ρ g η-target m.z η‖^2 ≤ 4/3*r^2 + 16/9*‖η-m.z‖^2 ∨
    ‖m.ρ g⁻¹ η-target m.z η‖^2 ≤ 4/3*r^2 + 16/9*‖η-m.z‖^2 := by
  let e := η-m.z
  let u := m.ρ g m.z-m.z
  have size : ‖u‖^2 ≤ r^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (max_le_iff.mp hg).1 _
  have t := twoVectors u e (m.ρ g e) ((m.ρ g).norm_map _)
  have h₁ : m.ρ g η-target m.z η = u + m.ρ g e + (1/3:ℝ) • e := by
    unfold target u e
    rw [map_sub]
    abel
  have h₂ : m.ρ g (m.ρ g⁻¹ η-target m.z η) = e-u+(1/3:ℝ) • m.ρ g e := by
    have inv : m.ρ g (m.ρ g⁻¹ η) = η := by
      change (m.ρ g * m.ρ g⁻¹) η = η
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [map_sub,inv,target,map_sub,map_smul]
    unfold u e
    abel
  rw [h₁,← (m.ρ g).norm_map (m.ρ g⁻¹ η-target m.z η),h₂]
  change _ ≤ 4/3*r^2 + 16/9*‖e‖^2 ∨ _ ≤ 4/3*r^2 + 16/9*‖e‖^2
  by_contra! bad
  linarith only [t,bad.1,bad.2,size]

variable [Fintype G]

def halfBall (m : Metric G V) (η : V) (r : ℝ) :=
  (ball m r).filter (fun g => ‖m.ρ g η-target m.z η‖^2 ≤ 4/3*r^2 + 16/9*‖η-m.z‖^2)

theorem half (m : Metric G V) (η : V) (r : ℝ) :
    (ball m r).card ≤ 2*(halfBall m η r).card := by
  have cover : ball m r ⊆ (halfBall m η r) ∪ (halfBall m η r).image Inv.inv := by
    intro g hg
    have le := (mem_ball m).mp hg
    rcases orientation m g η le with left | right
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,left⟩)
    · have inv : len m g⁻¹ = len m g := TraceQuotients.ell_inv _ _ _ m.inv _
      exact mem_union_right _ (mem_image.mpr ⟨g⁻¹,
        mem_filter.mpr ⟨(mem_ball m).mpr (inv.trans_le le),right⟩,inv_inv _⟩)
  rw [two_mul]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

end
end Six.Centred
#print axioms Six.Centred.half

