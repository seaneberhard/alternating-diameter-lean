import Refine.Centre

/-!
# Short conjugates measured at the centre

The large displacement is measured from the original vector to the image
of the centre. The resulting conjugate is measured at the centre itself.
The auxiliary word length keeps its original normalization.
-/

noncomputable section
open Finset Real Six.WalkStabiliser Six.TraceShort Six.RouteCoset
open scoped Classical RealInnerProductSpace
namespace Six.Centred
variable {G V X : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (m : Metric G V) {r : ℝ}

def moved (η : V) : Metric G V := { m with z := η }

theorem recenter (a : G) (η : V) (hr : ‖η-m.z‖ ≤ r) {s : ℝ} (h : len m a ≤ s) :
    len (moved m η) a ≤ s+2*r := by
  obtain ⟨norm,word⟩ := max_le_iff.mp h
  have rp : 0 ≤ r := le_trans (norm_nonneg _) hr
  refine max_le ?_ (word.trans (le_add_of_nonneg_right (by positivity)))
  change ‖m.ρ a η - η‖ ≤ _
  calc
    _ = ‖m.ρ a (η-m.z)+(m.ρ a m.z - m.z) + (m.z-η)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖m.ρ a (η-m.z) + (m.ρ a m.z - m.z)‖ + ‖m.z-η‖ := norm_add_le _ _
    _ ≤ _ := by
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      rw [(m.ρ a).norm_map,norm_sub_rev m.z η]
      linarith only [hr,norm]

theorem recenter_back (a : G) (η : V) (hr : ‖η-m.z‖ ≤ r) {s : ℝ} (h : len (moved m η) a ≤ s) :
    len m a ≤ s+2*r :=
  recenter (moved m η) a m.z ((norm_sub_rev _ _).trans_le hr) h

theorem asym_conjugate (η : V) (g u : G) (d : ℕ) (i : ℕ) (hr : 0 < r)
    {b : ℝ} (h₀ : 0 ≤ b) (h₁ : b ≤ 1)
    (small : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.00001*r)
    (cheap : m.L g / m.R ≤ (F i 1+1)*r^2)
    (near : ‖m.ρ g η-m.z‖^2 ≤ 1.0002*((F i b+b)*r^2)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 10000 ∧
      len (moved m η) (conjugate (u^(j*d)) g) ≤ √(F (i+1) b)*r ∧
      m.L (conjugate (u^(j*d)) g) / m.R ≤ F (i+1) 1*r^2 := by
  obtain ⟨j,hj,up,h⟩ := short_power (m.ρ (u^d)) (m.ρ g η - m.z)
  rw [← map_pow,← pow_mul,Nat.mul_comm d j,map_sub] at h
  let a := u^(j*d)
  have ha : len m a ≤ 0.00001*r := small j hj up
  have hi := pos i h₁
  have g1 : 1 ≤ √(F i b+b) := Real.one_le_sqrt.mpr (by linarith only [lower i h₁,h₀])
  have plus : 2.004*((F i b+b)*r^2) ≤ F (i+1) b*r^2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (next i h₀) (sq_nonneg _)
  have cost : m.L (g⁻¹*a*g) / m.R ≤ F (i+1) 1*r^2 := by
    have aprice : m.L a / m.R ≤ (0.00001*r)^2 :=
      (sqrt_le_iff.mp (max_le_iff.mp ha).2).2
    have p : m.L (g⁻¹*a*g) / m.R ≤ (m.L g/m.R + m.L a/m.R)+m.L g/m.R := by
      rw [← add_div,← add_div]
      exact div_le_div_of_nonneg_right ((m.sub _ _).trans
        (add_le_add ((m.sub _ _).trans_eq (by rw [m.inv])) le_rfl)) m.pos.le
    have jump := mul_le_mul_of_nonneg_right (next i (a:=1) zero_le_one) (sq_nonneg r)
    linarith only [p,aprice,cheap,jump,mul_nonneg (pos i le_rfl).le (sq_nonneg r),sq_nonneg r]
  refine ⟨j,hj,up,max_le ?_ ?_,cost⟩
  · have id : ‖m.ρ (g⁻¹*a*g) η - η‖ = ‖m.ρ a (m.ρ g η) - m.ρ g η‖ := by
      rw [← (m.ρ g).norm_map (m.ρ (g⁻¹*a*g) η - η), map_sub]
      change ‖(m.ρ g * m.ρ (g⁻¹*a*g)) η - m.ρ g η‖ = _
      rw [← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,map_mul]
      rfl
    have y : ‖m.ρ g η-m.z‖ ≤ 1.0001 * √(F i b+b) * r := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, sq_sqrt (by linarith only [lower i h₁,h₀])]
      linarith only [near,mul_nonneg hi.le (sq_nonneg r),mul_nonneg h₀ (sq_nonneg r),sq_nonneg r]
    change ‖m.ρ (g⁻¹*a*g) η - η‖ ≤ _
    calc
      _ = _ := id
      _ = ‖(m.ρ a (m.ρ g η) - m.ρ a m.z - (m.ρ g η - m.z)) + (m.ρ a m.z-m.z)‖ :=
        by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ 1.415 * ‖m.ρ g η - m.z‖ + 0.00001*r :=
        add_le_add h ((max_le_iff.mp ha).1)
      _ ≤ 1.4152 * √(F i b+b) * r := by
        linarith only [y,hr,mul_le_mul_of_nonneg_right g1 hr.le]
      _ ≤ √(F (i+1) b)*r := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by linarith only [lower i h₁,h₀]),sq_sqrt (pos _ h₁).le]
        linarith only [plus,mul_nonneg hi.le (sq_nonneg r),mul_nonneg h₀ (sq_nonneg r),sq_nonneg r]
  · change √(m.L (g⁻¹*a*g) / m.R) ≤ _
    rw [sqrt_le_iff,mul_pow,sq_sqrt (pos _ h₁).le]
    exact ⟨by positivity,cost.trans (mul_le_mul_of_nonneg_right (dom _ h₁) (sq_nonneg r))⟩

end Six.Centred
end
#print axioms Six.Centred.asym_conjugate
