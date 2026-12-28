import Six.RouteExitKernel
import Six.RouteExitEnergy
import Six.BlockSpectrum

/-! Energy of the initial walk in paper.tex lines 1726, 2138 and 3236–3244.
We prove the linear bound for every symmetric law, even for odd powers.
The proof uses only the contraction and symmetry of the mean operator. -/

noncomputable section

namespace Six.SeedEnergy
open GroupDiameter Babai.Alt OnAlt RouteExitKernel WalkCondition WalkPotential WithLp
open scoped InnerProductSpace

section Defect
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {T : X →ₗ[ℝ] X} (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hc : ∀ x, ‖T x‖ ≤ ‖x‖)

include hs hc in
private theorem defect_decreases (x : X) : defect T (T x) ≤ defect T x := by
  have hn : ∀ y, ‖(-T) y‖ ≤ ‖y‖ := fun y => by simpa using hc y
  have h := defect_nonneg hn (x - T x)
  simp only [defect, LinearMap.neg_apply, map_sub, inner_sub_left, inner_neg_left,
    inner_sub_right] at h ⊢
  linarith only [h, hs (T x) x, hs x x]

include hs hc in
/-- The increment at power j is the mixed defect of x and T^j x.
It is bounded by the average of their two diagonal defects. -/
theorem defect_power (x : X) (j : ℕ) :
    defect (T ^ j) x ≤ j * defect T x := by
  have dec : ∀ i : ℕ, defect T ((T ^ i) x) ≤ defect T x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      exact (defect_decreases hs hc _).trans ih
  induction j with
  | zero => simp [defect]
  | succ j ih =>
    rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
    let y := (T ^ j) x
    have hy : defect T y ≤ defect T x := dec j
    have h := defect_nonneg hc (x - y)
    have hmix : ⟪y - T y, x⟫_ℝ ≤ defect T x := by
      simp only [defect, map_sub, inner_sub_left, inner_sub_right] at h hy ⊢
      linarith only [h, hy, hs x y, real_inner_comm x (T y), real_inner_comm x y]
    change ⟪x - T y, x⟫_ℝ ≤ _
    rw [show x - T y = (x - y) + (y - T y) by abel, inner_add_left]
    exact add_le_add ih hmix

end Defect

variable {n k j : ℕ}

/-- Symmetry suffices, without a positivity condition on the spectrum. -/
theorem symmetric_power (z : OnAlt.Vector n k) (μ : Law (A n))
    (hs : PowerBase.Symm μ) (j : ℕ) :
    Energy z (μ ^ j) ≤ (j:ℝ) * Energy z μ := by
  have hi : ∀ g, μ.mass g⁻¹ = μ.mass g := by
    intro g
    have h := hs (fun a => if a = g then 1 else 0)
    simp only [inv_eq_iff_eq_inv] at h
    simpa only [Law.mass_def, Law.pr_eq] using h
  let ρ := TraceFinal.copies (A n) k
  have hr : ∀ g h x, ρ (g*h) x = ρ g (ρ h x) := by
    intro g h x
    rw [map_mul]
    rfl
  have hμ : IsLaw μ.mass := ⟨μ.mass_nonneg, μ.sum_mass⟩
  have hl : IsLaw (μ ^ j).mass := ⟨(μ ^ j).mass_nonneg, (μ ^ j).sum_mass⟩
  rw [Energy, Energy, TraceFinal.energy_eq, TraceFinal.energy_eq]
  unfold TraceFinal.D
  rw [mean_displacement ρ hl, mean_displacement ρ hμ,
    BlockSpectrum.mass_power, mean_power ρ hr]
  have hh := defect_power (mean_symmetric ρ hr hi) (mean_contraction ρ hμ) (toLp 2 z) j
  linarith only [hh]

/-- A single step of the seed uses one short route and the opening law.
The half wait offsets the factor two of the squared triangle inequality. -/
theorem bound (z : OnAlt.Vector n k) (p V : Law (A n)) {r : ℝ}
    (hr : 1 ≤ r) (hshort : ∀ g ∈ p.support, TraceFinal.D z g ≤ r) (hV : Energy z V ≤ 4) :
    Energy z ((PowerBase.W₁ p V) ^ j) ≤ (j:ℝ) * (10 * r^2) := by
  refine (symmetric_power z (PowerBase.W₁ p V) (BuildWalk.reversible _) j).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hp : Energy z p ≤ r ^ 2 := by
    rw [RouteExitEnergy.energy_expectation]
    exact p.ex_le_const_support (fun g hg => pow_le_pow_left₀ (norm_nonneg _) (hshort g hg) 2)
  rw [RouteExitEnergy.lazy_energy z (b := p) (V := V) (a := PowerBase.W₁ p V) (by
    intro f
    rw [PowerBase.W₁, BuildWalk.step_ex, BuildWalk.moving_ex]
    rfl)]
  linarith only [RouteExitEnergy.energy_mul z p V, hp, hV, one_le_pow₀ hr (n := 2)]

end Six.SeedEnergy
